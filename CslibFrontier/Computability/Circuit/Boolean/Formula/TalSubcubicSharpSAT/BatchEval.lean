/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `#SAT` preservation, asymptotic regime, and trajectory bounds for Tal `#FormulaSAT`

Semantic `#SAT` preservation and bad-node bounds (`shrinkRound_spec`), distinct-formula counting
after radix-sort deduplication (`talFinalUniq_length_le`), asymptotic parameter existence
(`exists_talParamsOK`), and multi-round trajectory/branch-size bounds (`talSharpSAT_eq_satCount`,
`talSharpSAT_le_two_pow`, `talSharpSAT_branch_bounds`).

## Main definitions

* `TalParamsOK`: bundled asymptotic parameter regime for a given `q ≥ 17`.
* `talInitState`: initial round state built from a De Morgan formula.
* `talSrCost`: one-round step cost expression for `shrinkRound q C_nat`.

## Main results

* `exists_talParamsOK`: existence of valid asymptotic parameters for every `q ≥ 17`.
* `exists_tal_hastad_shrinkage_const`: instantiates Håstad's shrinkage bound at
  `p = 1 / 2 ^ talA n` into the integer-constant bound required by `talSharpSAT`.
* `talSharpSAT_eq_satCount`, `talSharpSAT_le_two_pow`: exact `#SAT` correctness and `2 ^ n` bound
  for `talSharpSAT`.
* `talSharpSAT_branch_bounds`: multi-round list-size, leaf-size, and bit-length trajectory bounds
  driving the native `ComputableInO` upper bound.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

private theorem card_bitString_update_eq {n : ℕ} (f : BitString n → Bool) (i : Fin n) (b : Bool) :
    #{x : BitString n | f (Function.update x i b) = true} =
      2 * #{x : BitString n | f x = true ∧ x i = b} := by
  let S0 := Finset.univ.filter fun x : BitString n => f x = true ∧ x i = b
  let S1 := Finset.univ.filter fun x : BitString n => f (Function.update x i b) = true ∧ x i = b
  let S2 := Finset.univ.filter fun x : BitString n => f (Function.update x i b) = true ∧ x i = !b
  have hpart : Finset.univ.filter (fun x : BitString n => f (Function.update x i b) = true) =
      S1 ∪ S2 := by
    ext x
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> cases b <;> simp
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.2 fun x _ h1 h2 => by
    rw [h1.2] at h2; cases b <;> cases h2.2
  have hS1 : S1 = S0 := by
    ext x
    simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2, Function.update_eq_self] at h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2, Function.update_eq_self], h2⟩
  have hS2 : S2.card = S0.card := by
    refine Finset.card_bij (fun x _ => Function.update x i b) (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun y hy => ?_)
    · simp only [S2, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by simp⟩
    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext j
      by_cases hj : j = i
      · subst hj; rw [hx₁.2, hx₂.2]
      · have := congrFun heq j; simpa [hj] using this
    · simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨Function.update y i (!b), ⟨?_, by simp⟩, ?_⟩
      · rw [Function.update_idem, ← hy.2, Function.update_eq_self]; exact hy.1
      · rw [Function.update_idem, ← hy.2, Function.update_eq_self]
  rw [hpart, Finset.card_union_of_disjoint hdisj, hS1, hS2, two_mul]

/-- Summing satisfying counts of both single-coordinate `Function.update` restrictions doubles the
satisfying count of `f : BitString n → Bool`. -/
private theorem card_bitString_update_add {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    #{x : BitString n | f (Function.update x i false) = true} +
      #{x : BitString n | f (Function.update x i true) = true} =
      2 * #{x : BitString n | f x = true} := by
  have hsplit : #{x : BitString n | f x = true} =
      #{x : BitString n | f x = true ∧ x i = false} +
      #{x : BitString n | f x = true ∧ x i = true} := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h1 h2 => by
      rw [h1.2] at h2; cases h2.2)]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> simp
  rw [card_bitString_update_eq f i false, card_bitString_update_eq f i true, hsplit, mul_add]

/-- Run-length accumulation lemma for `dedupRun` over a constant-key block. -/
private theorem dedupRun_sameKey (k0 : List Bool) (t0 : List NnfTok) (c : ℕ) (blk : List KeyTok)
    (hblk : ∀ x ∈ blk, x.1 = k0) (rest : List (Option KeyTok)) :
    dedupRun (some ((k0, t0), c)) (blk.map some ++ rest) =
      dedupRun (some ((k0, t0), c + blk.length)) rest := by
  induction blk generalizing c with
  | nil => simp
  | cons a xs ih =>
    have ha : a.1 = k0 := hblk a (List.mem_cons_self ..)
    simp only [List.map_cons, List.cons_append, dedupRun, dedupEmit, dedupNext, ha, ↓reduceIte,
      List.nil_append, List.length_cons]
    rw [ih (c + 1) (fun x hx => hblk x (List.mem_cons_of_mem _ hx)), show c + 1 + xs.length =
      c + (xs.length + 1) by omega]

private theorem dedupSorted_nodup_of_radixSort {b : ℕ} (ts : List (List NnfTok))
    (hb : ∀ t ∈ ts, (encNnfToks t).length < b) :
    let sorted := radixSortLSB b (ts.map fun t => (toksKey t, t))
    ((dedupSorted sorted).map Prod.fst).Nodup := by
  intro sorted
  let B : ℕ → List KeyTok := fun k =>
    (ts.map fun t => (toksKey t, t)).filter fun p => evalBits b p.1 == k
  have hB_mem : ∀ {k x}, x ∈ B k → ∃ t ∈ ts, x = (toksKey t, t) ∧ evalBits b (toksKey t) = k := by
    intro k x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
    exact ⟨t, ht, rfl, beq_iff_eq.1 h2⟩
  have hB_eq : ∀ k, ∀ x ∈ B k, ∀ y ∈ B k, x.1 = y.1 ∧ x.2 = y.2 := by
    intro k x hx y hy
    obtain ⟨t₁, ht₁, rfl, he1⟩ := hB_mem hx
    obtain ⟨t₂, ht₂, rfl, he2⟩ := hB_mem hy
    have ht : t₁ = t₂ := evalBits_toksKey_inj (hb t₁ ht₁) (hb t₂ ht₂) (he1.trans he2.symm)
    exact ⟨congrArg toksKey ht, ht⟩
  have hB_disj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ x ∈ B k₁, ∀ y ∈ B k₂, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    intro k₁ k₂ hne x hx y hy
    obtain ⟨t₁, _, rfl, he1⟩ := hB_mem hx
    obtain ⟨t₂, _, rfl, he2⟩ := hB_mem hy
    have h1 : toksKey t₁ ≠ toksKey t₂ := fun h => hne (by rw [← he1, ← he2, h])
    exact ⟨h1, fun h => h1 (congrArg toksKey h)⟩
  have hrun_blocks : ∀ (ks : List ℕ) (st : DedupSt),
      ks.Nodup →
      (∀ kt0 c, st = some (kt0, c) → ∀ k ∈ ks, ∀ x ∈ B k, x.1 ≠ kt0.1 ∧ x.2 ≠ kt0.2) →
      ((dedupRun st ((ks.flatMap B).map some ++ [none])).map Prod.fst).Nodup ∧
      (∀ t ∈ (dedupRun st ((ks.flatMap B).map some ++ [none])).map Prod.fst,
        (∃ k ∈ ks, ∃ x ∈ B k, t = x.2) ∨ ∃ kt0 c, st = some (kt0, c) ∧ t = kt0.2) := by
    intro ks
    induction ks with
    | nil =>
      intro st _ _
      cases st with
      | none => simp [dedupRun, dedupEmit]
      | some q =>
        rcases q with ⟨kt0, c⟩
        simp [dedupRun, dedupEmit]
    | cons k ks ih =>
      intro st hnd hst
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.map_append, List.append_assoc]
      cases hBk : B k with
      | nil =>
        simp only [List.map_nil, List.nil_append]
        obtain ⟨h1, h2⟩ := ih st hnd.2 fun kt0 c hs k' hk' =>
          hst kt0 c hs k' (List.mem_cons_of_mem _ hk')
        refine ⟨h1, fun t ht => ?_⟩
        rcases h2 t ht with ⟨k', hk', x, hx, rfl⟩ | hst'
        · exact Or.inl ⟨k', List.mem_cons_of_mem _ hk', x, hx, rfl⟩
        · exact Or.inr hst'
      | cons a blk =>
        have ha_mem : a ∈ B k := hBk ▸ List.mem_cons_self ..
        have hblk_k : ∀ x ∈ blk, x.1 = a.1 := fun x hx =>
          (hB_eq k x (hBk ▸ List.mem_cons_of_mem _ hx) a ha_mem).1
        have ha_disj_ks : ∀ k' ∈ ks, ∀ x ∈ B k', x.1 ≠ a.1 ∧ x.2 ≠ a.2 := fun k' hk' x hx =>
          hB_disj k' k (fun h => hnd.1 (h ▸ hk')) x hx a ha_mem
        obtain ⟨h1, h2⟩ := ih (some (a, 1 + blk.length)) hnd.2 fun kt0 c hEq => by
          cases Option.some.inj hEq
          exact ha_disj_ks
        have htail_mem : ∀ t ∈ (dedupRun (some (a, 1 + blk.length))
            ((ks.flatMap B).map some ++ [none])).map Prod.fst,
            ∃ k' ∈ k :: ks, ∃ x ∈ B k', t = x.2 := fun t ht => by
          rcases h2 t ht with ⟨k', hk', x, hx, rfl⟩ | ⟨kt0, c, hEq, rfl⟩
          · exact ⟨k', List.mem_cons_of_mem _ hk', x, hx, rfl⟩
          · obtain rfl := congrArg Prod.fst (Option.some.inj hEq)
            exact ⟨k, List.mem_cons_self .., a, ha_mem, rfl⟩
        simp only [List.map_cons, List.cons_append, dedupRun]
        cases st with
        | none =>
          simp only [dedupEmit, dedupNext, List.nil_append]
          rw [dedupRun_sameKey a.1 a.2 1 blk hblk_k]
          exact ⟨h1, fun t ht => Or.inl (htail_mem t ht)⟩
        | some q =>
          rcases q with ⟨kt0, c⟩
          have hne_a := hst kt0 c rfl k (List.mem_cons_self ..) a ha_mem
          simp only [dedupEmit, dedupNext, hne_a.1, ↓reduceIte, List.singleton_append]
          rw [dedupRun_sameKey a.1 a.2 1 blk hblk_k, List.map_cons, List.nodup_cons]
          refine ⟨⟨fun hmem => ?_, h1⟩, fun t ht => ?_⟩
          · obtain ⟨k', hk', x, hx, heq⟩ := htail_mem kt0.2 hmem
            exact (hst kt0 c rfl k' hk' x hx).2 heq.symm
          · rcases List.mem_cons.1 ht with rfl | ht'
            · exact Or.inr ⟨kt0, c, rfl, rfl⟩
            · exact Or.inl (htail_mem t ht')
  rw [dedupSorted, show sorted = (List.range (2 ^ b)).flatMap B from radixSortLSB_eq b _]
  exact (hrun_blocks (List.range (2 ^ b)) none List.nodup_range fun _ _ h => by cases h).1

private theorem occ_nnfRestrict_le {n : ℕ} (ρ : PartialAssignment (Fin n))
    (i : Fin n) (G : DMFormula n) :
    (nnfRestrict ρ G).occ i ≤ G.occ i := by
  induction G with
  | const _ => simp [nnfRestrict, DMFormula.occ]
  | lit j p => cases h : ρ j <;> simp [nnfRestrict, h, DMFormula.occ]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRestrict, DMFormula.occ]; omega

private theorem restrictNnfToks_single_spec {n : ℕ} (vi : Fin n) (b : Bool) (H : DMFormula n) :
    let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
    let Hb := nnfSimplify (nnfRestrict ρ H)
    restrictNnfToks [(vi.val, b)] (nnfToTokens H) = nnfToTokens Hb ∧
    ((∃ c, Hb = .const c) ∨ Hb.NoConst) ∧
    Hb.leafSize ≤ H.leafSize ∧
    (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
    Hb.occ vi = 0 := by
  intro ρ Hb
  have hρ : ∀ i : Fin n,
      (([(vi.val, b)].find? fun p => decide (p.1 = i.val)).map Prod.snd) = ρ i := fun i => by
    by_cases hi : i = vi
    · subst hi; simp [ρ]
    · simp [ρ, hi, show vi.val ≠ i.val from fun h => hi (Fin.ext h.symm)]
  refine ⟨restrictNnfToks_eq ρ [(vi.val, b)] hρ H, nnfSimplify_isConstOrNoConst _,
    (leafSize_nnfSimplify_le _).trans (leafSize_nnfRestrict_le _ _),
    fun i => (occ_nnfSimplify_le i _).trans (occ_nnfRestrict_le ρ i H),
    Nat.le_zero.1 ((occ_nnfSimplify_le vi _).trans
      (by rw [occ_nnfRestrict_eq_zero ρ (by simp [ρ]) H]))⟩

private theorem two_pow_mul_satCountOnVars {n : ℕ} :
    ∀ (vars : List ℕ) (H : DMFormula n),
      vars.Nodup → (∀ u ∈ vars, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) →
      2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H) =
        #{x : BitString n | H.eval x = true} := by
  intro vars
  induction vars with
  | nil =>
    intro H _ _ hvars
    have hdep : DependsOn H.eval (∅ : Finset (Fin n)) :=
      dependsOn_nnf_of_occ_zero (S := ∅) fun i _ => by
        by_contra h0; exact List.not_mem_nil (hvars i h0)
    have hconst : ∀ x : BitString n, H.eval x = evalNnfToks [] (nnfToTokens H) := fun x => by
      have hev := evalNnfToks_eq H (fun _ => false) [] (fun _ => by simp)
      rw [hev]
      exact hdep fun i hi => by simp at hi
    simp only [List.length_nil, Nat.sub_zero, satCountOnVars]
    cases hc : evalNnfToks [] (nnfToTokens H)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; rw [hconst x, hc]; decide
    · simp only [↓reduceIte, mul_one]
      have hall : Finset.univ.filter (fun x : BitString n => H.eval x = true) = Finset.univ := by
        ext x; simp [hconst x, hc]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  | cons v vs ih =>
    intro H hnd hlt hvars
    rw [List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    let vi : Fin n := ⟨v, hvlt⟩
    have hvlen : (v :: vs).length ≤ n := by
      have hcard : (v :: vs).toFinset.card ≤ n := by
        have hsub : (v :: vs).toFinset ⊆ Finset.range n := fun u hu =>
          Finset.mem_range.2 (hlt u (List.mem_toFinset.1 hu))
        exact (Finset.card_le_card hsub).trans (by simp)
      rwa [List.toFinset_card_of_nodup (List.nodup_cons.2 hnd)] at hcard
    have hbranch : ∀ b : Bool,
        let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
        let Hb := nnfSimplify (nnfRestrict ρ H)
        restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
        2 ^ (n - vs.length) * satCountOnVars vs (nnfToTokens Hb) =
          #{x : BitString n | Hb.eval x = true} ∧
        #{x : BitString n | Hb.eval x = true} =
          #{x : BitString n | H.eval (Function.update x vi b) = true} := by
      intro b ρ Hb
      obtain ⟨htok, _, _, hdeg_le, hvi0⟩ := restrictNnfToks_single_spec vi b H
      have hHb_vars : ∀ i : Fin n, Hb.occ i ≠ 0 → i.val ∈ vs := fun i hi => by
        have hne : i ≠ vi := fun heq => hi (heq ▸ hvi0)
        rcases List.mem_cons.1 (hvars i (fun h0 => hi (Nat.le_zero.1 ((hdeg_le i).trans h0.le))))
          with h | h
        · exact absurd (Fin.ext h) hne
        · exact h
      have hih := ih Hb hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hHb_vars
      have hcard : #{x : BitString n | Hb.eval x = true} =
          #{x : BitString n | H.eval (Function.update x vi b) = true} := by
        have hHb_ev : ∀ x : BitString n, Hb.eval x = H.eval (Function.update x vi b) := fun x => by
          rw [eval_nnfSimplify, eval_nnfRestrict]
          congr 1; funext j
          by_cases hj : j = vi
          · subst hj; simp [ρ, PartialAssignment.fill]
          · simp [ρ, hj, PartialAssignment.fill]
        simp_rw [hHb_ev]
      exact ⟨htok, hih, hcard⟩
    obtain ⟨ht0, hih0, hc0⟩ := hbranch false
    obtain ⟨ht1, hih1, hc1⟩ := hbranch true
    have hadd := card_bitString_update_add H.eval vi
    have hpow : 2 ^ (n - vs.length) = 2 * 2 ^ (n - (v :: vs).length) := by
      have : n - vs.length = (n - (v :: vs).length) + 1 := by
        simp only [List.length_cons] at hvlen ⊢; omega
      rw [this, pow_succ']
    simp only [satCountOnVars, ht0, ht1]
    rw [hpow] at hih0 hih1
    have h2 : 2 * (2 ^ (n - (v :: vs).length) *
        (satCountOnVars vs (nnfToTokens (nnfSimplify (nnfRestrict
          (fun i => if i = vi then some false else none) H))) +
         satCountOnVars vs (nnfToTokens (nnfSimplify (nnfRestrict
          (fun i => if i = vi then some true else none) H))))) =
        2 * #{x : BitString n | H.eval x = true} := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

private theorem bruteForceWeighted_eq (steps : ℕ) :
    ∀ L : List WeightedNode, (∀ p ∈ L, p.vars.length = steps) →
      bruteForceWeighted steps L =
        (L.map fun p => p.weight * satCountOnVars p.vars p.toks).sum := by
  induction steps with
  | zero =>
    intro L hL
    unfold bruteForceWeighted
    simp only [Function.iterate_zero, id_eq]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hnil : p.vars = [] := List.eq_nil_of_length_eq_zero (hL p hp)
    rw [hnil, satCountOnVars]
    cases evalNnfToks [] p.toks <;> simp
  | succ s ih =>
    intro L hL
    unfold bruteForceWeighted
    rw [Function.iterate_succ_apply]
    have hlen' : ∀ q ∈ branchWeightedPass L, q.vars.length = s := by
      intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
      have hpl := hL p hp
      cases hvs : p.vars with
      | nil => simp [hvs] at hpl
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqp
        rcases hqp with rfl | rfl <;> simp [hvs] at hpl ⊢ <;> omega
    have h1 := ih (branchWeightedPass L) hlen'
    unfold bruteForceWeighted at h1
    rw [h1]
    clear h1 hlen' ih
    induction L with
    | nil => rfl
    | cons p ps ihL =>
      have hpl := hL p (List.mem_cons_self ..)
      cases hvs : p.vars with
      | nil => simp [hvs] at hpl
      | cons v vs =>
        simp only [branchWeightedPass, List.flatMap_cons, branchWeightedStep,
          hvs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, satCountOnVars, mul_add]
        have := ihL (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        dsimp only [branchWeightedPass] at this
        omega

/-- Literal degree counted in `nnfToTokens H` matches `DMFormula.occ i H`. -/
private theorem varDegToks_nnfToTokens {n : ℕ} (i : Fin n) (H : DMFormula n) :
    varDegToks i.val (nnfToTokens H) = H.occ i := by
  induction H with
  | const c => cases c <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
  | lit j p =>
    by_cases hji : j = i
    · subst hji; cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ, hji, hne]
  | and A B ihA ihB =>
    simp only [varDegToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.occ, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, decide_false,
      Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega
  | or A B ihA ihB =>
    simp only [varDegToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.occ, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, decide_false,
      Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega

/-- Semantic invariant for a surviving good node on `n` total variables with `nCur` active
variables and leaf size `≤ lCur`. -/
def GoodNodeInv (n nCur lCur : ℕ) (node : FormulaNode) : Prop :=
  ∃ H : DMFormula n,
    node.toks = nnfToTokens H ∧ ((∃ c, H = .const c) ∨ H.NoConst) ∧
    H.leafSize ≤ lCur ∧ node.vars.length = nCur ∧ node.vars.Nodup ∧
    (∀ u ∈ node.vars, u < n) ∧ (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ node.vars)

private theorem eraseDupsBy_append_take {l₁ l₂ : List ℕ} (hnd : l₁.Nodup) :
    ((l₁ ++ l₂).eraseDupsBy fun a b => decide (a = b)).take l₁.length = l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.cons_append, List.eraseDupsBy_cons, List.length_cons, List.take_succ_cons]
    congr 1
    rw [List.filter_append, List.filter_eq_self.2 fun y hy => by
      simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]]
    exact ih hnd.2

/-- Heavy/light variable partition specification for `splitHeavyNode`. -/
theorem splitHeavyNode_spec {n nCur lCur : ℕ} (hnCur : 1 ≤ nCur)
    {node : FormulaNode} (hinv : GoodNodeInv n nCur lCur node) :
    let hCnt := nCur / 10
    let dMax := 10 * lCur / nCur
    let res := splitHeavyNode hCnt dMax node
    res.heavyVars.length = hCnt ∧ res.lightVars.length = nCur - hCnt ∧
    res.heavyVars.Nodup ∧ res.lightVars.Nodup ∧
    (∀ u, u ∈ res.heavyVars → u ∉ res.lightVars) ∧
    (∀ u, u ∈ res.heavyVars ∨ u ∈ res.lightVars ↔ u ∈ node.vars) ∧
    (∀ u ∈ res.lightVars, varDegToks u node.toks ≤ dMax) := by
  classical
  obtain ⟨H, htok, _, hHL, hlen, hnd, hlt, _⟩ := hinv
  have hsum : ∑ i : Fin n, varDegToks i.val node.toks ≤ lCur := by
    rw [htok]
    simp_rw [varDegToks_nnfToTokens]
    rwa [DMFormula.sum_occ_eq_leafSize]
  intro hCnt dMax
  dsimp only [splitHeavyNode]
  set heavyCand := node.vars.filter fun v => decide (dMax < varDegToks v node.toks)
  set ded := (heavyCand ++ node.vars).eraseDupsBy fun a b => decide (a = b)
  set hv := ded.take hCnt
  set vL := node.vars.filter fun v => !(hv.contains v)
  have hcand_nd : heavyCand.Nodup := hnd.filter _
  have hcand_sub : ∀ u ∈ heavyCand, u ∈ node.vars := fun u hu => (List.mem_filter.1 hu).1
  have hcand_le : heavyCand.length ≤ hCnt := by
    let emb : Fin heavyCand.length ↪ Fin n :=
      ⟨fun j => ⟨heavyCand[j.val], hlt _ (hcand_sub _ (List.getElem_mem j.isLt))⟩,
        fun _ _ heq => List.nodup_iff_injective_getElem.1 hcand_nd (congrArg Fin.val heq)⟩
    have hsum_cand : heavyCand.length * (dMax + 1) ≤ lCur :=
      calc heavyCand.length * (dMax + 1)
          = ∑ _j : Fin heavyCand.length, (dMax + 1) := by simp
        _ ≤ ∑ j : Fin heavyCand.length, varDegToks (emb j).val node.toks :=
            Finset.sum_le_sum fun j _ =>
              of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.isLt)).2
        _ = ∑ i ∈ Finset.univ.map emb, varDegToks i.val node.toks :=
            (Finset.sum_map Finset.univ emb fun i => varDegToks i.val node.toks).symm
        _ ≤ ∑ i : Fin n, varDegToks i.val node.toks :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ lCur := hsum
    have h1 : 10 * lCur < (dMax + 1) * nCur := by
      have := Nat.lt_mul_div_succ (10 * lCur) (by omega : 0 < nCur)
      dsimp only [dMax]
      nlinarith
    have h3 : (dMax + 1) * nCur < (dMax + 1) * (10 * (hCnt + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by dsimp only [hCnt]; omega) (Nat.succ_pos _)
    by_contra hgt
    have := Nat.mul_le_mul_right (dMax + 1) (show hCnt + 1 ≤ heavyCand.length by omega)
    nlinarith
  have hded_nd : ded.Nodup := List.nodup_eraseDupsBy_eq _
  have hded_mem : ∀ u, u ∈ ded ↔ u ∈ node.vars := fun u => by
    simp only [ded, List.mem_eraseDupsBy_eq, List.mem_append]
    exact ⟨fun h => h.elim (hcand_sub u) id, Or.inr⟩
  have hded_len : ded.length = nCur := by
    have hperm : ded.toFinset = node.vars.toFinset := by
      ext u
      simp only [List.mem_toFinset, hded_mem]
    rw [← List.toFinset_card_of_nodup hded_nd, hperm, List.toFinset_card_of_nodup hnd, hlen]
  have hh_len : hv.length = hCnt := by
    simp only [hv, List.length_take, hded_len]
    dsimp only [hCnt]
    omega
  have hh_nd : hv.Nodup := (List.take_sublist _ _).nodup hded_nd
  have hh_sub : ∀ u ∈ hv, u ∈ node.vars := fun u hu => (hded_mem u).1 (List.mem_of_mem_take hu)
  have hdisj : ∀ u, u ∈ hv → u ∉ vL := fun u hu hvL => by
    have h2 := (List.mem_filter.1 hvL).2
    rw [List.contains_iff_mem.2 hu] at h2
    cases h2
  have hor : ∀ u, u ∈ hv ∨ u ∈ vL ↔ u ∈ node.vars := fun u =>
    ⟨fun h => h.elim (hh_sub u) fun h2 => (List.mem_filter.1 h2).1, fun hu => by
      by_cases h1 : u ∈ hv
      · exact Or.inl h1
      · exact Or.inr (List.mem_filter.2 ⟨hu, by simp [h1]⟩)⟩
  have hvL_len : vL.length = nCur - hCnt := by
    have hnd_app : (hv ++ vL).Nodup := List.nodup_append.2 ⟨hh_nd, hnd.filter _, fun a ha b hb h =>
      hdisj a ha (h ▸ hb)⟩
    have hperm : (hv ++ vL).toFinset = node.vars.toFinset := by
      ext u
      simp only [List.mem_toFinset, List.mem_append, hor]
    have hsum_len : hv.length + vL.length = nCur := by
      rw [← List.length_append, ← List.toFinset_card_of_nodup hnd_app, hperm,
        List.toFinset_card_of_nodup hnd, hlen]
    omega
  have hdeg : ∀ u ∈ vL, varDegToks u node.toks ≤ dMax := fun u hu => by
    by_contra hgt
    have hcm : u ∈ heavyCand := List.mem_filter.2 ⟨(List.mem_filter.1 hu).1,
      decide_eq_true (by omega)⟩
    rw [← eraseDupsBy_append_take (l₂ := node.vars) hcand_nd] at hcm
    exact hdisj u ((List.take_prefix_take_left hcand_le).subset hcm) hu
  exact ⟨hh_len, hvL_len, hh_nd, hnd.filter _, hdisj, hor, hdeg⟩

private theorem satCountOnVars_congr_set {n : ℕ} {vars₁ vars₂ : List ℕ} (H : DMFormula n)
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (hlt₁ : ∀ u ∈ vars₁, u < n) (hlt₂ : ∀ u ∈ vars₂, u < n)
    (hlen : vars₁.length = vars₂.length)
    (hv₁ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₁)
    (hv₂ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₂) :
    satCountOnVars vars₁ (nnfToTokens H) = satCountOnVars vars₂ (nnfToTokens H) := by
  have h1 := two_pow_mul_satCountOnVars vars₁ H hnd₁ hlt₁ hv₁
  have h2 := two_pow_mul_satCountOnVars vars₂ H hnd₂ hlt₂ hv₂
  rw [hlen] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (h1.trans h2.symm)

private theorem card_fin_filter_mem_list {n : ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hlt : ∀ u ∈ l, u < n) :
    (Finset.univ.filter fun i : Fin n => i.val ∈ l).card = l.length := by
  rw [← Fintype.card_fin l.length, ← Finset.card_univ]
  refine Finset.card_bij
    (fun i hi => ⟨l.idxOf i.val, List.idxOf_lt_length_of_mem (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1' := (Finset.mem_filter.1 hi₁).2
      have h2' := (Finset.mem_filter.1 hi₂).2
      have hv := congrArg Fin.val heq
      ext
      calc i₁.val = l[l.idxOf i₁.val]'(List.idxOf_lt_length_of_mem h1') :=
            (List.getElem_idxOf _).symm
        _ = l[l.idxOf i₂.val]'(List.idxOf_lt_length_of_mem h2') := by congr 1
        _ = i₂.val := List.getElem_idxOf _)
    (fun j _ => ⟨⟨l[j.val], hlt _ (List.getElem_mem j.isLt)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, List.getElem_mem j.isLt⟩,
      Fin.ext (hnd.idxOf_getElem j.val j.isLt)⟩)

private theorem card_piFinset_ite_bool {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Bool) :
    (Fintype.piFinset fun i : Fin n =>
      if i ∈ S then (Finset.univ : Finset Bool) else {g i}).card = 2 ^ S.card := by
  rw [Fintype.card_piFinset]
  have hpt : ∀ i : Fin n,
      #(if i ∈ S then (Finset.univ : Finset Bool) else {g i}) =
        if i ∈ S then 2 else 1 := fun i => by
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hpt]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private theorem renameNnfToks_nnfToTokens {n m : ℕ} {vars : List ℕ} {σ : Fin n → Fin m}
    (hσ : ∀ i : Fin n, i.val ∈ vars → (σ i).val = vars.idxOf i.val) :
    ∀ F : DMFormula n, (∀ i, F.occ i ≠ 0 → i.val ∈ vars) →
      renameNnfToks vars (nnfToTokens F) = nnfToTokens (nnfRename σ F) := by
  intro F
  induction F with
  | const c =>
    intro _
    cases c <;> rfl
  | lit i p =>
    intro hf
    have him := hf i (by simp [DMFormula.occ])
    cases p <;> simp [renameNnfToks, renameTok, nnfToTokens, nnfRename, hσ i him]
  | and A B ihA ihB | or A B ihA ihB =>
    intro hf
    simp only [renameNnfToks, nnfToTokens, nnfRename, List.map_cons, List.map_append] at ihA ihB ⊢
    rw [ihA fun i hi => hf i (by simp only [DMFormula.occ]; omega),
      ihB fun i hi => hf i (by simp only [DMFormula.occ]; omega)]
    rfl

/-- Renaming active variables to `0, …, vars.length - 1` preserves `satCountOnVars`. -/
theorem satCountOnVars_rename {n : ℕ} {vars : List ℕ} (H : DMFormula n)
    (hnd : vars.Nodup) (hlt : ∀ u ∈ vars, u < n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) :
    satCountOnVars (List.range vars.length) (renameNnfToks vars (nnfToTokens H)) =
      satCountOnVars vars (nnfToTokens H) := by
  classical
  cases hve : vars with
  | nil =>
    have hren : renameNnfToks [] (nnfToTokens H) = nnfToTokens H := by
      simpa only [renameNnfToks, List.map_id] using
        List.map_congr_left (l := nnfToTokens H) (g := id) fun t ht => by
          unfold renameTok
          split_ifs with htg
          · have hlt_v : t.varIdx < n :=
              mem_varsOfNnfToks_of_nnfToTokens
                (mem_varsOfNnfToks_iff.2 ⟨t, ht, by simpa using htg, rfl⟩)
            have hpos : 0 < H.occ ⟨t.varIdx, hlt_v⟩ := by
              rw [← varDegToks_nnfToTokens]
              exact List.countP_pos_iff.2 ⟨t, ht, by simp [htg]⟩
            exact absurd (hve ▸ hvars ⟨t.varIdx, hlt_v⟩ hpos.ne') List.not_mem_nil
          · rfl
    simp [hren]
  | cons v0 vs0 =>
    rw [← hve]
    have hm_pos : 0 < vars.length := by rw [hve]; simp
    let m := vars.length
    let σ : Fin n → Fin m := fun i =>
      if h : i.val ∈ vars then ⟨vars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩ else ⟨0, hm_pos⟩
    let Hloc : DMFormula m := nnfRename σ H
    have hren : renameNnfToks vars (nnfToTokens H) = nnfToTokens Hloc :=
      renameNnfToks_nnfToTokens (fun i hi => by simp [σ, hi]) H hvars
    have h1 := two_pow_mul_satCountOnVars (List.range m) Hloc List.nodup_range
      (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
    simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
    have h2 := two_pow_mul_satCountOnVars vars H hnd hlt hvars
    let proj : BitString n → BitString m := fun x j =>
      x ⟨vars[j.val], hlt _ (List.getElem_mem j.isLt)⟩
    have heval : ∀ x : BitString n, Hloc.eval (proj x) = H.eval x := fun x => by
      rw [eval_nnfRename]
      refine dependsOn_nnf_of_occ_zero (S := Finset.univ.filter fun i : Fin n => i.val ∈ vars)
        (fun i hi => by
          by_contra h0
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvars i h0⟩)) fun i hi => ?_
      have him : i.val ∈ vars := (Finset.mem_filter.1 hi).2
      simp only [Function.comp_apply, proj, σ, him, ↓reduceDIte]
      exact congrArg x (Fin.ext (List.getElem_idxOf _))
    let varSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ vars
    have hcard_eq : #{x : BitString n | H.eval x = true} =
        2 ^ (n - m) * #{y : BitString m | Hloc.eval y = true} := by
      have hS : Finset.univ.filter (fun x : BitString n => H.eval x = true) =
          Finset.univ.filter (fun x : BitString n => proj x ∈
            Finset.univ.filter fun y : BitString m => Hloc.eval y = true) := by
        ext x
        simp [heval]
      rw [hS, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj)
        (t := Finset.univ.filter fun y : BitString m => Hloc.eval y = true)
        (fun x hx => (Finset.mem_filter.1 hx).2)]
      have hfib : ∀ y ∈ Finset.univ.filter (fun y : BitString m => Hloc.eval y = true),
          ∑ _x ∈ (Finset.univ.filter fun x : BitString n => proj x ∈
              Finset.univ.filter fun y : BitString m => Hloc.eval y = true).filter
              (fun x => proj x = y), 1 = 2 ^ (n - m) := by
        intro y hy
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hf : (Finset.univ.filter fun x : BitString n => proj x ∈
              Finset.univ.filter fun y : BitString m => Hloc.eval y = true).filter
              (fun x => proj x = y) =
            Fintype.piFinset fun i : Fin n =>
              if i ∈ varSetᶜ then Finset.univ else {y (σ i)} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
            Finset.mem_compl, varSet]
          refine ⟨fun ⟨_, hxy⟩ i => ?_, fun hx => ?_⟩
          · split_ifs with hmem
            · rw [Finset.mem_singleton, ← hxy]
              simp only [proj, σ, hmem, ↓reduceDIte]
              exact congrArg x (Fin.ext (List.getElem_idxOf _).symm)
            · exact Finset.mem_univ _
          · have hp : proj x = y := funext fun j => by
              have hmem := List.getElem_mem j.isLt
              have hxj := hx ⟨vars[j.val], hlt _ hmem⟩
              simp only [hmem, not_true_eq_false, ↓reduceIte, Finset.mem_singleton, σ,
                ↓reduceDIte] at hxj
              exact hxj.trans (congrArg y (Fin.ext (hnd.idxOf_getElem j.val j.isLt)))
            exact ⟨hp ▸ (Finset.mem_filter.1 hy).2, hp⟩
        rw [hf, card_piFinset_ite_bool, Finset.card_compl, Fintype.card_fin,
          card_fin_filter_mem_list hnd hlt]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hren, h1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n - m)) (by rw [h2, hcard_eq])

/-- Exact branching invariant for `heavyBranchPass^[hv.length]` on a single `HeavyNode`. -/
theorem heavyBranchPass_spec {n : ℕ} :
    ∀ (hv vL : List ℕ) (H : DMFormula n),
      ((∃ c, H = .const c) ∨ H.NoConst) →
      (hv ++ vL).Nodup → (∀ u ∈ hv ++ vL, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ hv ++ vL) →
      let out := heavyBranchPass^[hv.length] [⟨hv, vL, nnfToTokens H⟩]
      out.length = 2 ^ hv.length ∧
      (∀ q ∈ out, q.heavyVars = [] ∧ q.lightVars = vL ∧
        ∃ H' : DMFormula n, q.toks = nnfToTokens H' ∧
          ((∃ c, H' = .const c) ∨ H'.NoConst) ∧
          H'.leafSize ≤ H.leafSize ∧
          (∀ i : Fin n, H'.occ i ≤ H.occ i) ∧
          (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)) ∧
      (out.map fun q => satCountOnVars q.lightVars q.toks).sum =
        satCountOnVars (hv ++ vL) (nnfToTokens H) := by
  have hflat : ∀ (k : ℕ) (L₁ L₂ : List HeavyNode),
      heavyBranchPass^[k] (L₁ ++ L₂) = heavyBranchPass^[k] L₁ ++ heavyBranchPass^[k] L₂ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ihk =>
      intro L₁ L₂
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [heavyBranchPass, List.flatMap_append]
      exact ihk _ _
  intro hv
  induction hv with
  | nil =>
    intro vL H hcf _ _ hvars
    refine ⟨rfl, fun q hq => ?_, rfl⟩
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq; subst hq
    exact ⟨rfl, rfl, H, rfl, hcf, le_rfl, fun _ => le_rfl, fun i hi => by simpa using hvars i hi⟩
  | cons v vs ih =>
    intro vL H _ hnd hlt hvars
    simp only [List.cons_append, List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    let vi : Fin n := ⟨v, hvlt⟩
    have hstep : heavyBranchPass^[vs.length + 1] [⟨v :: vs, vL, nnfToTokens H⟩] =
        heavyBranchPass^[vs.length] [⟨vs, vL, restrictNnfToks [(v, false)] (nnfToTokens H)⟩] ++
        heavyBranchPass^[vs.length] [⟨vs, vL, restrictNnfToks [(v, true)] (nnfToTokens H)⟩] := by
      rw [Function.iterate_succ_apply]
      change heavyBranchPass^[vs.length]
        ([⟨vs, vL, restrictNnfToks [(v, false)] (nnfToTokens H)⟩] ++
         [⟨vs, vL, restrictNnfToks [(v, true)] (nnfToTokens H)⟩]) = _
      exact hflat vs.length _ _
    have hbr : ∀ b : Bool,
        let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
        let Hb := nnfSimplify (nnfRestrict ρ H)
        restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
        ((∃ c, Hb = .const c) ∨ Hb.NoConst) ∧
        Hb.leafSize ≤ H.leafSize ∧
        (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
        (∀ i : Fin n, Hb.occ i ≠ 0 → i.val ∈ vs ++ vL) := by
      intro b ρ Hb
      obtain ⟨htok, hcf', hsz', hdeg_le, hvi0⟩ := restrictNnfToks_single_spec vi b H
      refine ⟨htok, hcf', hsz', hdeg_le, fun i hi => ?_⟩
      have hne : i ≠ vi := fun heq => hi (heq ▸ hvi0)
      rcases List.mem_cons.1 (hvars i (fun h0 => hi (Nat.le_zero.1 ((hdeg_le i).trans h0.le))))
        with h | h
      · exact absurd (Fin.ext h) hne
      · exact h
    obtain ⟨ht0, hcf0, hsz0, hd0, hv0⟩ := hbr false
    obtain ⟨ht1, hcf1, hsz1, hd1, hv1⟩ := hbr true
    obtain ⟨hl0, hm0, hs0⟩ := ih vL _ hcf0 hnd.2
      (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv0
    obtain ⟨hl1, hm1, hs1⟩ := ih vL _ hcf1 hnd.2
      (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv1
    simp only [List.length_cons, hstep, ht0, ht1]
    refine ⟨by rw [List.length_append, hl0, hl1, pow_succ]; omega, fun q hq => ?_, ?_⟩
    · rcases List.mem_append.1 hq with hq0 | hq1
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm0 q hq0
        exact ⟨a, b, H', h1, h2, h3.trans hsz0, fun i => (h4 i).trans (hd0 i), h5⟩
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm1 q hq1
        exact ⟨a, b, H', h1, h2, h3.trans hsz1, fun i => (h4 i).trans (hd1 i), h5⟩
    · rw [List.map_append, List.sum_append, hs0, hs1]
      simp only [List.cons_append, satCountOnVars, ht0, ht1]

/-- First-key lookup is invariant under `List.reverse` when the keys are duplicate-free. -/
private theorem find?_reverse_of_nodup_fst {l : List (ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup)
    (u : ℕ) :
    l.reverse.find? (fun p => decide (p.1 = u)) = l.find? (fun p => decide (p.1 = u)) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.reverse_cons, List.find?_append, ih hnd.2]
    by_cases hu : a.1 = u
    · subst hu
      have hnone : xs.find? (fun p => decide (p.1 = a.1)) = none := by
        rw [List.find?_eq_none]
        intro p hp
        have hne : p.1 ≠ a.1 := fun h => hnd.1 (List.mem_map.2 ⟨p, hp, h⟩)
        simp [hne]
      simp [hnone]
    · simp only [List.find?_cons, decide_eq_false hu, List.find?_nil]
      cases xs.find? (fun p => decide (p.1 = u)) <;> simp

private theorem fixBranchPass_spec (mt : List MacroTok) (J : List ℕ) :
    ∀ (fv : List ℕ) (acc : List (ℕ × Bool)) (F : List (ℕ × Bool) → ℕ),
      let out := fixBranchPass^[fv.length] [⟨mt, J, fv, acc⟩]
      out.length = 2 ^ fv.length ∧
      (∀ q ∈ out, q.macroToks = mt ∧ q.freeVars = J ∧ q.fixVars = []) ∧
      (out.map fun q => F q.rho).sum =
        ∑ z : BitString fv.length, F ((assocOfFixList fv (List.ofFn z)).reverse ++ acc) := by
  have hflat : ∀ (k : ℕ) (L₁ L₂ : List FixNode),
      fixBranchPass^[k] (L₁ ++ L₂) = fixBranchPass^[k] L₁ ++ fixBranchPass^[k] L₂ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ihk =>
      intro L₁ L₂
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [fixBranchPass, List.flatMap_append]
      exact ihk _ _
  have hgen : ∀ (fv : List ℕ) (acc : List (ℕ × Bool)),
      let out := fixBranchPass^[fv.length] [⟨mt, J, fv, acc⟩]
      out.length = 2 ^ fv.length ∧
      (∀ q ∈ out, ∃ z : BitString fv.length,
        q = ⟨mt, J, [], (assocOfFixList fv (List.ofFn z)).reverse ++ acc⟩) ∧
      ∀ F : List (ℕ × Bool) → ℕ,
        (out.map fun q => F q.rho).sum =
          ∑ z : BitString fv.length, F ((assocOfFixList fv (List.ofFn z)).reverse ++ acc) := by
    intro fv
    induction fv with
    | nil =>
      intro acc
      refine ⟨rfl, fun q hq => ?_, fun F => by simp [assocOfFixList]⟩
      simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq
      subst hq
      exact ⟨Fin.elim0, by simp [assocOfFixList]⟩
    | cons v vs ih =>
      intro acc
      have hstep_iter : fixBranchPass^[vs.length + 1] [⟨mt, J, v :: vs, acc⟩] =
          fixBranchPass^[vs.length] [⟨mt, J, vs, (v, false) :: acc⟩] ++
          fixBranchPass^[vs.length] [⟨mt, J, vs, (v, true) :: acc⟩] := by
        rw [Function.iterate_succ_apply]
        have h1 : fixBranchPass [⟨mt, J, v :: vs, acc⟩] =
            [⟨mt, J, vs, (v, false) :: acc⟩] ++ [⟨mt, J, vs, (v, true) :: acc⟩] := rfl
        rw [h1]
        exact hflat vs.length _ _
      have hcons_eq : ∀ (b : Bool) (w : BitString vs.length),
          (assocOfFixList (v :: vs) (List.ofFn (Fin.cons b w))).reverse ++ acc =
            (assocOfFixList vs (List.ofFn w)).reverse ++ (v, b) :: acc := fun b w => by
        have hass : assocOfFixList (v :: vs) (List.ofFn (Fin.cons b w)) =
            (v, b) :: assocOfFixList vs (List.ofFn w) := by
          simp only [assocOfFixList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
            List.zip_cons_cons]
        rw [hass, List.reverse_cons, List.append_assoc, List.singleton_append]
      obtain ⟨hl0, hm0, hs0⟩ := ih ((v, false) :: acc)
      obtain ⟨hl1, hm1, hs1⟩ := ih ((v, true) :: acc)
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [hstep_iter, List.length_append, hl0, hl1, pow_succ]; omega
      · intro q hq
        simp only [List.length_cons] at hq
        change q ∈ fixBranchPass^[vs.length + 1] [⟨mt, J, v :: vs, acc⟩] at hq
        rw [hstep_iter, List.mem_append] at hq
        rcases hq with hq0 | hq1
        · obtain ⟨w, rfl⟩ := hm0 q hq0
          exact ⟨Fin.cons false w, by rw [hcons_eq false w]⟩
        · obtain ⟨w, rfl⟩ := hm1 q hq1
          exact ⟨Fin.cons true w, by rw [hcons_eq true w]⟩
      · intro F
        simp only [List.length_cons]
        rw [hstep_iter, List.map_append, List.sum_append, hs0 F, hs1 F]
        let e : BitString (vs.length + 1) ≃ Bool × BitString vs.length :=
          ⟨fun z => (z 0, fun j => z j.succ),
           fun p => Fin.cons p.1 p.2,
           fun z => by funext i; refine Fin.cases rfl (fun _ => rfl) i,
           fun ⟨b, w⟩ => by ext <;> rfl⟩
        rw [Fintype.sum_equiv e _
          (fun p : Bool × BitString vs.length =>
            F ((assocOfFixList (v :: vs) (List.ofFn (Fin.cons p.1 p.2))).reverse ++ acc))
          (fun z => by
            dsimp only [e]; congr 5; funext i; refine Fin.cases rfl (fun _ => rfl) i)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        simp_rw [hcons_eq]
  intro fv acc F
  obtain ⟨hlen, hmem, hsum⟩ := hgen fv acc
  exact ⟨hlen, fun q hq => by obtain ⟨_, rfl⟩ := hmem q hq; exact ⟨rfl, rfl, rfl⟩, hsum F⟩

/-- Reversing a duplicate-free assignment association list preserves `reassembleMacroTree`. -/
private theorem reassembleMacroTree_reverse_assoc {v : ℕ} (table : List MinNnfEntry)
    {fv : List ℕ} (hnd : fv.Nodup) (z : BitString fv.length) (mt : List MacroTok) :
    reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)).reverse mt =
      reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)) mt := by
  have hfst : ((assocOfFixList fv (List.ofFn z)).map Prod.fst).Nodup := by
    have heq : (assocOfFixList fv (List.ofFn z)).map Prod.fst = fv := by
      unfold assocOfFixList
      rw [List.map_fst_zip (by simp)]
    rwa [heq]
  have hfind : ∀ u, ((assocOfFixList fv (List.ofFn z)).reverse.find? fun p => decide (p.1 = u)) =
      ((assocOfFixList fv (List.ofFn z)).find? fun p => decide (p.1 = u)) :=
    find?_reverse_of_nodup_fst hfst
  have hrest : ∀ toks, restrictNnfToks (assocOfFixList fv (List.ofFn z)).reverse toks =
      restrictNnfToks (assocOfFixList fv (List.ofFn z)) toks := fun toks => by
    unfold restrictNnfToks
    congr 1
    refine List.map_congr_left fun t _ => ?_
    unfold substTok
    simp only [hfind]
  unfold reassembleMacroTree
  congr 1
  refine List.flatMap_congr fun tok _ => ?_
  unfold reassembleMacroTok
  split_ifs <;> simp [hrest]

/-- Every literal token surviving `simplifyNnfToks l` already occurred in `l`. -/
private theorem mem_of_mem_simplifyNnfToks_lit (l : List NnfTok) (t : NnfTok)
    (ht : t ∈ simplifyNnfToks l) (htg : t.tag = 0 ∨ t.tag = 1) : t ∈ l := by
  have hbin : ∀ (isOr : Bool) (u v : List NnfTok) (y : NnfTok),
      y ∈ (if isOr then mkOrNnfToks u v else mkAndNnfToks u v) → (y.tag = 0 ∨ y.tag = 1) →
      y ∈ u ∨ y ∈ v := fun isOr u v y hy hyt => by
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte, mkAndNnfToks] at hy
      split_ifs at hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simp at hyt
      · exact Or.inr hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simp at hyt
      · exact Or.inl hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · simp at hyt
        · exact List.mem_append.1 hy'
    · simp only [↓reduceIte, mkOrNnfToks] at hy
      split_ifs at hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simp at hyt
      · exact Or.inr hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simp at hyt
      · exact Or.inl hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · simp at hyt
        · exact List.mem_append.1 hy'
  have hstep : ∀ (xs : List NnfTok) (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ x ∈ a, (x.tag = 0 ∨ x.tag = 1) → x ∈ l) → (∀ x ∈ xs, x ∈ l) →
      ∀ a ∈ xs.foldl simplifyNnfStep stk, ∀ x ∈ a, (x.tag = 0 ∨ x.tag = 1) → x ∈ l := by
    intro xs
    induction xs with
    | nil =>
      intro stk hs _
      exact hs
    | cons x xs ihx =>
      intro stk hs hxs
      refine ihx _ (fun a ha y hy hyt => ?_) fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      unfold simplifyNnfStep at ha
      have hpop : ∀ isOr : Bool,
          a ∈ (match stk with
            | u :: v :: r' => (if isOr then mkOrNnfToks u v else mkAndNnfToks u v) :: r'
            | _ => stk) →
          y ∈ l := fun isOr ha' => by
        cases stk with
        | nil => exact hs a ha' y hy hyt
        | cons u r =>
          cases r with
          | nil => exact hs a ha' y hy hyt
          | cons v r' =>
            rcases List.mem_cons.1 ha' with rfl | ha''
            · exact (hbin isOr u v y hy hyt).elim
                (fun hu => hs u (List.mem_cons_self ..) y hu hyt)
                (fun hv => hs v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) y hv hyt)
            · exact hs a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'')) y hy hyt
      split_ifs at ha
      · exact hpop false ha
      · exact hpop true ha
      · rcases List.mem_cons.1 ha with rfl | ha'
        · rw [List.mem_singleton] at hy
          exact hy ▸ hxs x (List.mem_cons_self ..)
        · exact hs a ha' y hy hyt
  unfold simplifyNnfToks at ht
  cases hfd : l.reverse.foldl simplifyNnfStep [] with
  | nil =>
    rw [hfd, List.headD_nil, List.mem_singleton] at ht
    subst ht
    simp at htg
  | cons a r =>
    rw [hfd] at ht
    exact hstep l.reverse [] (fun _ h => by simp at h) (fun x hx => List.mem_reverse.1 hx)
      a (hfd ▸ List.mem_cons_self ..) t ht htg

/-- Every surviving variable of `reassembleMacroTree` on `nnfDecomp k H` under `fv`-assignment `z`
belongs to `J` (when `J, fv` partition `vL`). -/
private theorem reassembleMacroTree_vars_in_J {n k cap : ℕ} (hk : 1 ≤ k)
    (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (H Hz : DMFormula n) (vL J fv : List ℕ)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) (z : BitString fv.length)
    (hHz_tok : reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
      (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H)) = nnfToTokens Hz)
    (hHz_vars : ∀ i : Fin n, Hz.occ i ≠ 0 → partialOfFixList n fv z i = none) :
    ∀ i : Fin n, Hz.occ i ≠ 0 → i.val ∈ J := by
  obtain ⟨hMsz, _, _, hMvar⟩ := nnfDecomp_spec hk H
  intro i hi
  have hnone := hHz_vars i hi
  have hnot_fv : i.val ∉ fv := fun hmem => by simp [partialOfFixList, hmem] at hnone
  have hdep : i.val ∈ vL := by
    by_contra hnot
    have hM_sub : ∀ G ∈ (nnfDecomp k H).leaves, ∀ u ∈ varsOfNnfToks (nnfToTokens G), u ∈ vL := by
      intro G hG u hu
      have hult := mem_varsOfNnfToks_of_nnfToTokens hu
      have hGpos : 0 < G.occ ⟨u, hult⟩ := by
        rw [← varDegToks_nnfToTokens]
        obtain ⟨t, ht, htg, htu⟩ := mem_varsOfNnfToks_iff.1 hu
        exact List.countP_pos_iff.2 ⟨t, ht, by rcases htg with h | h <;> simp [h, htu]⟩
      have hsum_pos : 0 < ((nnfDecomp k H).leaves.map (DMFormula.occ ⟨u, hult⟩)).sum :=
        lt_of_lt_of_le hGpos (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩))
      have := hMvar ⟨u, hult⟩
      exact hH_vars ⟨u, hult⟩ (by omega)
    have hi_tok : ∃ t ∈ nnfToTokens Hz, (t.tag = 0 ∨ t.tag = 1) ∧ t.varIdx = i.val := by
      have hpos : 0 < varDegToks i.val (nnfToTokens Hz) := by
        rw [varDegToks_nnfToTokens]
        omega
      obtain ⟨t, ht, hp⟩ := List.countP_pos_iff.1 hpos
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
      exact ⟨t, ht, hp.1, hp.2⟩
    rw [← hHz_tok] at hi_tok
    obtain ⟨t, ht, htg, htv⟩ := hi_tok
    have hmem_fm := mem_of_mem_simplifyNnfToks_lit _ t ht htg
    rw [List.mem_flatMap] at hmem_fm
    obtain ⟨mtok, hmtok, ht_in⟩ := hmem_fm
    unfold reassembleMacroTok at ht_in
    split_ifs at ht_in with h0 h1
    · have hG_mem : mtok.comp ∈ (nnfDecomp k H).leaves.map nnfToTokens := by
        rw [← macroLeafComps_toTokens]
        exact List.mem_map.2 ⟨mtok, List.mem_filter.2 ⟨hmtok, decide_eq_true h0⟩, rfl⟩
      obtain ⟨G, hG, hGtok⟩ := List.mem_map.1 hG_mem
      rw [← hGtok] at ht_in
      have hGr_ev : (nnfSimplify (nnfRestrict (partialOfFixList n fv z) G)).leafSize ≤ 2 * k :=
        (leafSize_nnfSimplify_le _).trans ((leafSize_nnfRestrict_le _ _).trans (hMsz G hG))
      obtain ⟨HG, hHG_tok, _, _, _, _, hHG_vars⟩ := canonWithTable_spec hcap _ hGr_ev
      rw [restrictNnfToks_eq (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
        (find?_assocOfFixList z) G, hHG_tok] at ht_in
      have hHG_pos : HG.occ i ≠ 0 := by
        rw [← varDegToks_nnfToTokens]
        have hpos : 0 < varDegToks i.val (nnfToTokens HG) :=
          List.countP_pos_iff.2 ⟨t, ht_in, by rcases htg with h | h <;> simp [h, htv]⟩
        omega
      have hmem_G := hHG_vars i hHG_pos
      have hmem_v : i.val ∈ varsOfNnfToks (nnfToTokens G) := by
        obtain ⟨t1, ht1, htg1, htv1⟩ := mem_varsOfNnfToks_iff.1 hmem_G
        have h1'' : t1 ∈ (nnfToTokens G).map (substTok (assocOfFixList fv (List.ofFn z))) := by
          rw [← restrictNnfToks_eq (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
            (find?_assocOfFixList z) G] at ht1
          exact mem_of_mem_simplifyNnfToks_lit _ t1 ht1 htg1
        obtain ⟨t2, ht2, hsub2⟩ := List.mem_map.1 h1''
        unfold substTok at hsub2
        by_cases ht2g : (t2.tag = 0 || t2.tag = 1) = true
        · simp only [ht2g, ↓reduceIte] at hsub2
          cases hfn : (assocOfFixList fv (List.ofFn z)).find?
              (fun p => decide (p.1 = t2.varIdx)) with
          | none =>
            rw [hfn] at hsub2
            subst hsub2
            exact mem_varsOfNnfToks_iff.2 ⟨t2, ht2, htg1, htv1⟩
          | some q =>
            rcases q with ⟨_, b⟩
            rw [hfn] at hsub2
            dsimp only at hsub2
            split_ifs at hsub2 <;> subst hsub2 <;> simp at htg1
        · simp only [ht2g, Bool.false_eq_true, ↓reduceIte] at hsub2
          subst hsub2
          exact mem_varsOfNnfToks_iff.2 ⟨t2, ht2, htg1, htv1⟩
      exact hnot (hM_sub G hG i.val hmem_v)
    · simp only [List.mem_singleton] at ht_in
      subst ht_in
      simp at htg
    · simp only [List.mem_singleton] at ht_in
      subst ht_in
      simp at htg
  exact ((hor i.val).2 hdep).resolve_right hnot_fv

/-- Exact `#SAT` preservation across one macro-tree restriction/reassembly step over `fixVars`. -/
theorem sum_satCountOnVars_reassemble {n k cap : ℕ} (hk : 1 ≤ k)
    (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (H : DMFormula n) (vL J fv : List ℕ)
    (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hJ_nd : J.Nodup) (hfv_nd : fv.Nodup) (hdisj : ∀ u, u ∈ J → u ∉ fv)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) :
    ∑ z : BitString fv.length,
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
      satCountOnVars vL (nnfToTokens H) := by
  classical
  obtain ⟨hMsz, hMev, _, _⟩ := nnfDecomp_spec hk H
  have hJ_lt : ∀ u ∈ J, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inl hu))
  have hfv_lt : ∀ u ∈ fv, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inr hu))
  have hlen_sum : J.length + fv.length = vL.length := by
    have hnd_app : (J ++ fv).Nodup := List.nodup_append.2 ⟨hJ_nd, hfv_nd, fun a ha b hb heq =>
      hdisj a ha (heq ▸ hb)⟩
    have hperm : (J ++ fv).toFinset = vL.toFinset := by
      ext u
      simp only [List.mem_toFinset, List.mem_append, hor]
    rw [← List.length_append, ← List.toFinset_card_of_nodup hnd_app, hperm,
      List.toFinset_card_of_nodup hvL_nd]
  have hvL_le_n : vL.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hvL_nd]
    exact (Finset.card_le_card fun u hu =>
      Finset.mem_range.2 (hvL_lt u (List.mem_toFinset.1 hu))).trans (by simp)
  have hterm : ∀ z : BitString fv.length,
      2 ^ (n - J.length) *
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length *
          #{x : BitString n | H.eval x = true ∧
            ∀ j : Fin fv.length, x ⟨fv[j.val], hfv_lt _ (List.getElem_mem j.isLt)⟩ = z j} := by
    intro z
    obtain ⟨Hz, hHz_tok, hHz_ev, _, _, hHz_vars⟩ := reassembleMacroTree_spec hcap
      (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z)) (find?_assocOfFixList z)
      (nnfDecomp k H) hMsz
    have hHz_in_J := reassembleMacroTree_vars_in_J hk hcap H Hz vL J fv hH_vars hor z
      hHz_tok hHz_vars
    rw [hHz_tok, two_pow_mul_satCountOnVars J Hz hJ_nd hJ_lt hHz_in_J]
    have hHz_eq : ∀ x : BitString n, Hz.eval x = H.eval ((partialOfFixList n fv z).fill x) :=
      fun x => (hHz_ev x).trans (hMev _)
    let S0 := Finset.univ.filter fun x : BitString n =>
      H.eval x = true ∧ ∀ j : Fin fv.length, x ⟨fv[j.val], hfv_lt _ (List.getElem_mem j.isLt)⟩ = z j
    let fvSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ fv
    let fillFn : BitString n → BitString n := (partialOfFixList n fv z).fill
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x : BitString n => Hz.eval x = true),
        fillFn x ∈ S0 := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hHz_eq] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, fun j => ?_⟩
      simp only [fillFn, PartialAssignment.fill, partialOfFixList, List.getElem_mem j.isLt,
        ↓reduceDIte]
      exact congrArg z (Fin.ext (hfv_nd.idxOf_getElem j.val j.isLt))
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ y ∈ S0,
        ∑ _x ∈ (Finset.univ.filter fun x : BitString n => Hz.eval x = true).filter
            (fun x => fillFn x = y), 1 = 2 ^ fv.length := fun y hy => by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hy' := Finset.mem_filter.1 hy
      have hf : (Finset.univ.filter fun x : BitString n => Hz.eval x = true).filter
            (fun x => fillFn x = y) =
          Fintype.piFinset fun i : Fin n => if i ∈ fvSet then Finset.univ else {y i} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hHz_eq]
        refine ⟨fun ⟨_, hxy⟩ i => ?_, fun hx => ?_⟩
        · split_ifs with him
          · exact Finset.mem_univ _
          · simp only [fvSet, Finset.mem_filter, Finset.mem_univ, true_and] at him
            rw [← hxy]
            simp [fillFn, partialOfFixList, him]
        · have hfeq : fillFn x = y := funext fun i => by
            by_cases him : i.val ∈ fv
            · simp only [fillFn, PartialAssignment.fill, partialOfFixList, him, ↓reduceDIte]
              have hidx := List.idxOf_lt_length_of_mem him
              have hj := hy'.2.2 ⟨fv.idxOf i.val, hidx⟩
              rw [show (⟨fv[fv.idxOf i.val]'hidx, hfv_lt _ (List.getElem_mem hidx)⟩ : Fin n) =
                i from Fin.ext (List.getElem_idxOf hidx)] at hj
              exact hj.symm
            · have hxi := hx i
              simp only [fvSet, Finset.mem_filter, Finset.mem_univ, true_and, him, ↓reduceIte,
                Finset.mem_singleton] at hxi
              simp [fillFn, partialOfFixList, him, hxi]
          exact ⟨by change H.eval (fillFn x) = true; rw [hfeq]; exact hy'.2.1, hfeq⟩
      rw [hf, card_piFinset_ite_bool, card_fin_filter_mem_list hfv_nd hfv_lt]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_eq :
      2 ^ (n - J.length) *
        ∑ z : BitString fv.length,
          satCountOnVars J
            (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
              (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length * #{x : BitString n | H.eval x = true} := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    let proj : BitString n → BitString fv.length := fun x j =>
      x ⟨fv[j.val], hfv_lt _ (List.getElem_mem j.isLt)⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, funext_iff]
  rw [show 2 ^ (n - J.length) = 2 ^ fv.length * 2 ^ (n - vL.length) by
      rw [← pow_add]; congr 1; omega,
    Nat.mul_assoc, ← two_pow_mul_satCountOnVars vL H hvL_nd hvL_lt hH_vars] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hsum_eq)

private theorem inv_two_pow_rpow_le {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (1 / (2 ^ a : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤
      1 / (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) := by
  set eShrink := 2 * a - (a / (2 * q) + 1)
  have he_le : (eShrink : ℝ) ≤ (a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
    have hdiv_ge : (a : ℝ) / (2 * q : ℝ) ≤ (a / (2 * q) + 1 : ℕ) :=
      (div_le_iff₀ (by positivity)).2 (by
        have hlt := Nat.lt_mul_div_succ a (by omega : 0 < 2 * q)
        cast_linarith [hlt])
    have hsub : a / (2 * q) + 1 ≤ 2 * a := by
      have : a / (2 * q) ≤ a / 2 := Nat.div_le_div_left (by omega) (by omega)
      omega
    have he_cast : (eShrink : ℝ) = 2 * (a : ℝ) - ((a / (2 * q) + 1 : ℕ) : ℝ) := by
      dsimp only [eShrink]; rw [Nat.cast_sub hsub]; push_cast; ring
    have hring : (a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) = 2 * (a : ℝ) - (a : ℝ) / (2 * q : ℝ) := by
      ring
    linarith
  have hpow_le : (2 ^ eShrink : ℝ) ≤ (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
    rw [← Real.rpow_natCast 2 eShrink, ← Real.rpow_natCast 2 a, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
  rw [one_div (2 ^ a : ℝ), Real.inv_rpow (by positivity), one_div (2 ^ eShrink : ℝ)]
  exact inv_anti₀ (by positivity) hpow_le

/-- Expected post-restriction formula size across `nnfDecomp (talK n) H'` is strictly less than
`bX / 3` under Håstad shrinkage `hC` and the bound `9 / talK n ≤ p ^ (2 - 1 / (2 * q))`. -/
private theorem nnfDecomp_expect_formulaSize_lt {q C_nat n lCur : ℕ} (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    {H' : DMFormula n} (hH'L : H'.leafSize ≤ lCur) :
    let a := talA n
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    2 * ((nnfDecomp (talK n) H').leaves.map fun G =>
          ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum <
      (bX : ℝ) := by
  classical
  intro a eShrink bX
  have hk1 : 1 ≤ talK n := le_max_left _ _
  have ha1 : 1 ≤ a := le_max_left _ _
  have hp_le_inv : (1 / (2 ^ a : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ 1 / (2 ^ eShrink : ℝ) :=
    inv_two_pow_rpow_le hq ha1
  obtain ⟨_, _, hK_le, hvar_le⟩ := nnfDecomp_spec hk1 H'
  set M := nnfDecomp (talK n) H'
  have hsum_leaf : (M.leaves.map DMFormula.leafSize).sum ≤ 2 * lCur := by
    have haux : ∀ Gs : List (DMFormula n),
        (Gs.map DMFormula.leafSize).sum = ∑ i : Fin n, (Gs.map (DMFormula.occ i)).sum := by
      intro Gs
      induction Gs with
      | nil => simp
      | cons G Gs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib,
          DMFormula.sum_occ_eq_leafSize]
    rw [haux M.leaves]
    calc ∑ i : Fin n, (M.leaves.map (DMFormula.occ i)).sum
        ≤ ∑ i : Fin n, 2 * H'.occ i := Finset.sum_le_sum fun i _ => hvar_le i
      _ = 2 * ∑ i : Fin n, H'.occ i := (Finset.mul_sum _ _ _).symm
      _ = 2 * H'.leafSize := by rw [DMFormula.sum_occ_eq_leafSize]
      _ ≤ 2 * lCur := Nat.mul_le_mul_left 2 hH'L
  have hsum_nn : 0 ≤ (M.leaves.map fun G =>
        ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨G, _, rfl⟩ := List.mem_map.1 hx
      exact Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (rpWeight_nonneg (by positivity)
          ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.one_le_two_pow)) ρ)
          (Nat.cast_nonneg _)
  set p_pow : ℝ := (1 / (2 ^ a : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  have hsum_le : (M.leaves.map fun G => ∑ ρ : PartialAssignment (Fin n),
        rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum ≤
      ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (2 * (lCur : ℝ)) + 3 * (M.leaves.length : ℝ) := by
    have h1 : ∀ l : List (DMFormula n),
        (l.map fun G => ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * ((l.map DMFormula.leafSize).sum : ℝ) +
          3 * (l.length : ℝ) := fun l => by
      induction l with
      | nil => simp
      | cons G Gs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hC G]
    have hnn : 0 ≤ ((C_nat : ℝ) / 2 - 1 / 2) * p_pow := by
      have hC_ge : (1 : ℝ) ≤ C_nat := by exact_mod_cast hC1
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
    have hsl_r : ((M.leaves.map DMFormula.leafSize).sum : ℝ) ≤ 2 * (lCur : ℝ) := by
      exact_mod_cast hsum_leaf
    nlinarith [h1 M.leaves]
  have hK_r : (3 * (M.leaves.length : ℝ)) ≤ 9 / (talK n : ℝ) * (lCur : ℝ) + 3 := by
    have hkpos : (0 : ℝ) < talK n := by positivity
    have hKr : (talK n : ℝ) * (M.leaves.length : ℝ) ≤ 3 * (lCur : ℝ) + (talK n : ℝ) := by
      exact_mod_cast hK_le.trans (by omega)
    have hdiv : (M.leaves.length : ℝ) ≤ (3 * (lCur : ℝ) + (talK n : ℝ)) / (talK n : ℝ) :=
      (le_div_iff₀ hkpos).2 (by linarith)
    have hsp : 3 * ((3 * (lCur : ℝ) + (talK n : ℝ)) / (talK n : ℝ)) =
        9 / (talK n : ℝ) * (lCur : ℝ) + 3 := by
      field_simp
      ring
    linarith
  have h9k_l : 9 / (talK n : ℝ) * (lCur : ℝ) ≤ p_pow * (lCur : ℝ) :=
    mul_le_mul_of_nonneg_right h9k (Nat.cast_nonneg _)
  have h3_le : 3 * (((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (2 * (lCur : ℝ)) +
      p_pow * (lCur : ℝ) + 3) = 3 * (C_nat : ℝ) * p_pow * (lCur : ℝ) + 9 := by ring
  have hdiv_lt : (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) <
      ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hnr := Nat.lt_mul_div_succ (3 * C_nat * lCur) (Nat.two_pow_pos eShrink)
    cast_linarith [hnr]
  have hp_mul : 3 * (C_nat : ℝ) * p_pow * (lCur : ℝ) ≤
      (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hp_le_inv
      (by positivity : 0 ≤ 3 * (C_nat : ℝ) * (lCur : ℝ))
    linarith [show 3 * (C_nat : ℝ) * (lCur : ℝ) * p_pow = 3 * (C_nat : ℝ) * p_pow * (lCur : ℝ) by
        ring,
      show 3 * (C_nat : ℝ) * (lCur : ℝ) * (1 / (2 ^ eShrink : ℝ)) =
        (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) by ring]
  have hbX_cast : (bX : ℝ) = ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 16 := by
    dsimp only [bX]
    push_cast
    rfl
  linarith

private theorem sum_flatMap_nat {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem iterate_flatMap_eq {α : Type} (pass : List α → List α) (step : α → List α)
    (hpass : ∀ l, pass l = l.flatMap step) (k : ℕ) (L : List α) :
    pass^[k] L = L.flatMap fun p => pass^[k] [p] := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, hpass, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun p _ => ?_
    rw [Function.iterate_succ_apply, hpass, List.flatMap_singleton, ih]

private theorem list_sum_map_nat_cast_le_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℝ)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ c) : ((l.map f).sum : ℝ) ≤ (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    linarith

private theorem length_filter_map_eq_sum_ite {α β : Type} (l : List α) (f : α → β)
    (p : β → Bool) :
    ((l.map f).filter p).length = (l.map fun a => if p (f a) then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    cases p (f a) <;> simp [ih, Nat.add_comm]

private theorem list_sum_filter_le_add_gt {α : Type} (l : List α) (w v : α → ℕ) (b : ℕ) :
    ((l.filter fun a => decide (v a ≤ b)).map w).sum +
    ((l.filter fun a => decide (b < v a)).map w).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : v a ≤ b
    · have hgt : ¬(b < v a) := by omega
      simp only [List.filter_cons, h, hgt, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hgt : b < v a := by omega
      simp only [List.filter_cons, h, hgt, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]
      omega

private theorem fixBranchPass_mem_exists_bitString (mt : List MacroTok) (J fv : List ℕ)
    (acc : List (ℕ × Bool)) (p : FixNode)
    (hp : p ∈ fixBranchPass^[fv.length] [⟨mt, J, fv, acc⟩]) :
    ∃ z : BitString fv.length, p.rho = (assocOfFixList fv (List.ofFn z)).reverse ++ acc := by
  induction fv generalizing acc with
  | nil =>
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hp
    subst hp
    exact ⟨fun i => i.elim0, by simp [assocOfFixList]⟩
  | cons v vs ih =>
    have hsp : fixBranchPass^[vs.length + 1] [⟨mt, J, v :: vs, acc⟩] =
        fixBranchPass^[vs.length] [⟨mt, J, vs, (v, false) :: acc⟩] ++
        fixBranchPass^[vs.length] [⟨mt, J, vs, (v, true) :: acc⟩] := by
      rw [Function.iterate_succ_apply]
      change fixBranchPass^[vs.length]
        ([⟨mt, J, vs, (v, false) :: acc⟩] ++ [⟨mt, J, vs, (v, true) :: acc⟩]) = _
      rw [iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl)]
      simp
    rw [List.length_cons, hsp, List.mem_append] at hp
    have hstep : ∀ b : Bool, p ∈ fixBranchPass^[vs.length] [⟨mt, J, vs, (v, b) :: acc⟩] →
        ∃ z : BitString (v :: vs).length,
          p.rho = (assocOfFixList (v :: vs) (List.ofFn z)).reverse ++ acc := fun b hb => by
      obtain ⟨w, hw⟩ := ih ((v, b) :: acc) hb
      refine ⟨Fin.cons b w, ?_⟩
      rw [hw]
      simp only [assocOfFixList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hp.elim (hstep false) (hstep true)

private theorem card_bad_zero_of_deg_mul_leaf_zero {n k dMax lCur : ℕ} (hk : 1 ≤ k)
    {H' : DMFormula n} {vL fv : List ℕ}
    (hvL_lt : ∀ u ∈ vL, u < n) (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax)
    (hzero : dMax * lCur = 0) (lNext : ℕ) :
    #{z : BitString fv.length |
      lNext < ((nnfDecomp k H').leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} = 0 := by
  have hH'0 : H'.leafSize = 0 := by
    rcases Nat.mul_eq_zero.1 hzero with hd0 | hl0
    · rw [← DMFormula.sum_occ_eq_leafSize]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hne
      have him := hH'vars i hne
      have hidx := List.idxOf_lt_length_of_mem him
      have hj := hH'deg ⟨vL.idxOf i.val, hidx⟩
      rw [show (⟨vL[vL.idxOf i.val]'hidx, hvL_lt _ (List.getElem_mem hidx)⟩ : Fin n) = i from
        Fin.ext (List.getElem_idxOf hidx), hd0] at hj
      omega
    · omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  have hsum0 : ((nnfDecomp k H').leaves.map fun G =>
      Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum = 0 := by
    refine List.sum_eq_zero_iff.2 fun x hx => ?_
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hx
    have hG0 : G.leafSize = 0 := by
      rw [← DMFormula.sum_occ_eq_leafSize]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : G.occ i ≤ ((nnfDecomp k H').leaves.map (DMFormula.occ i)).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩)
      have h2 := (nnfDecomp_spec hk H').2.2.2 i
      have h4 := Finset.single_le_sum (f := fun j => H'.occ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [DMFormula.sum_occ_eq_leafSize, hH'0] at h4
      omega
    have hfsG : Boolean.formulaSize G.eval ≤ G.leafSize := by
      rw [← DMFormula.leafSize_toFormula G]
      exact formulaSize_le (DMFormula.eval_toFormula G)
    have := (formulaSize_comp_fill_le G.eval (partialOfFixList n fv z)).trans (hfsG.trans hG0.le)
    omega
  rw [hsum0]
  omega

/-- Semantic specification of the light-node macro-tree fix-and-reassemble stage
(`decompAndChoose`, `fixBranchPass^[fCnt]`, and `reassembleMacroTree`). -/
theorem decompAndChoose_fixBranch_reassemble_spec {q C_nat n n' lCur dMax : ℕ}
    (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hbinom : Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4)
    {vL : List ℕ} (hvL_len : vL.length = n') (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    {ln : FormulaNode} {H' : DMFormula n}
    (hln1 : ln.vars = vL) (hH'tok : ln.toks = nnfToTokens H') (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let a := talA n
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    let lNext := 2 * bX
    let out := (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
      (⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ : FormulaNode)
    out.length = 2 ^ fCnt ∧
    (∀ q ∈ out, q.vars.length = mLo ∧
      (leafCountToks q.toks ≤ lNext → GoodNodeInv n mLo lNext q)) ∧
    (out.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars ln.vars ln.toks ∧
    ((out.filter fun p => decide (lNext < leafCountToks p.toks)).length : ℝ) ≤
      (2 ^ fCnt : ℝ) *
        (if dMax * lCur = 0 then 0
         else Real.exp (-(2 * (bX : ℝ) ^ 2 /
           ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  classical
  intro table a mLo fCnt eShrink bX lNext out
  have hk1 : 1 ≤ talK n := le_max_left _ _
  set M := nnfDecomp (talK n) H'
  have hmt_eq : macroTreeDecompToks (talK n) ln.toks = macroTreeToTokens M := by
    rw [hH'tok]
    exact macroTreeDecompToks_eq hk1 H'
  obtain ⟨hJ_len, hfv_len, hJ_nd, hfv_nd, hJ_disj, hJ_or, hmc⟩ :=
    chooseFreeSet_spec (n := n) (k := talK n) (cap := n + 64) (a := a)
      (dMax := dMax) (L_cur := lCur) (B_X := bX) (mLo := mLo) hk1 hcap
      vL hvL_nd hvL_lt (by rw [hvL_len]) H' hH'L hH'vars hH'deg
      (nnfDecomp_expect_formulaSize_lt hq hC1 hC h9k hH'L) (by rw [hvL_len]; exact hbinom)
  set res := chooseFreeSet (2 * talK n) table a bX mLo vL (macroLeafComps (macroTreeToTokens M))
  set J := res.1
  set fv := res.2
  have hfv_fCnt : fv.length = fCnt := by rw [hfv_len, hvL_len]
  have hdec_eq : decompAndChoose n table bX mLo ln = ⟨macroTreeToTokens M, J, fv, []⟩ := by
    unfold decompAndChoose
    dsimp only
    rw [hln1, hmt_eq]
  have hJ_lt : ∀ u ∈ J, u < n := fun u hu => hvL_lt u ((hJ_or u).1 (Or.inl hu))
  have hfb_len_mem := fixBranchPass_spec (macroTreeToTokens M) J fv [] (fun _ => 1)
  have hfb_sat := fixBranchPass_spec (macroTreeToTokens M) J fv []
    (fun acc => satCountOnVars J (reassembleMacroTree (2 * talK n) table acc (macroTreeToTokens M)))
  have hfb_bad := fixBranchPass_spec (macroTreeToTokens M) J fv []
    (fun acc => if lNext < leafCountToks
      (reassembleMacroTree (2 * talK n) table acc (macroTreeToTokens M)) then 1 else 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [out]
    rw [hdec_eq, List.length_map, ← hfv_fCnt]
    exact hfb_len_mem.1
  · intro q hq
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
    rw [hdec_eq, ← hfv_fCnt] at hfn
    obtain ⟨hmt_fn, hJ_eq, _⟩ := hfb_len_mem.2.1 fn hfn
    refine ⟨by rw [hJ_eq, hJ_len], fun hlc => ?_⟩
    obtain ⟨z, hz⟩ := fixBranchPass_mem_exists_bitString (macroTreeToTokens M) J fv [] fn hfn
    rw [List.append_nil] at hz
    rw [hJ_eq, hmt_fn, hz, reassembleMacroTree_reverse_assoc table hfv_nd z] at hlc ⊢
    obtain ⟨Hz, hHz_tok, _, _, hHz_cf, hHz_vars⟩ := reassembleMacroTree_spec hcap
      (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
      (find?_assocOfFixList z) M (nnfDecomp_spec hk1 H').1
    have hHz_in_J := reassembleMacroTree_vars_in_J hk1 hcap H' Hz vL J fv hH'vars
      hJ_or z hHz_tok hHz_vars
    rw [hHz_tok, leafCountToks_nnfToTokens] at hlc
    exact ⟨Hz, hHz_tok, hHz_cf, hlc, hJ_len, hJ_nd, hJ_lt, hHz_in_J⟩
  · dsimp only [out]
    rw [hdec_eq, List.map_map, ← hfv_fCnt]
    have hcongr : List.map ((fun p : FormulaNode => satCountOnVars p.vars p.toks) ∘ fun p =>
        ⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩)
        (fixBranchPass^[fv.length] [⟨macroTreeToTokens M, J, fv, []⟩]) =
        (fixBranchPass^[fv.length] [⟨macroTreeToTokens M, J, fv, []⟩]).map fun p =>
          satCountOnVars J (reassembleMacroTree (2 * talK n) table p.rho (macroTreeToTokens M)) :=
      List.map_congr_left fun p hp => by
        obtain ⟨h1a, h1b, _⟩ := hfb_len_mem.2.1 p hp
        simp only [Function.comp_apply, h1a, h1b]
    rw [hcongr, hfb_sat.2.2]
    have hrev : ∑ z : BitString fv.length,
        satCountOnVars J (reassembleMacroTree (2 * talK n) table
          ((assocOfFixList fv (List.ofFn z)).reverse ++ []) (macroTreeToTokens M)) =
        ∑ z : BitString fv.length,
          satCountOnVars J (reassembleMacroTree (2 * talK n) table
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens M)) :=
      Finset.sum_congr rfl fun z _ => by
        rw [List.append_nil, reassembleMacroTree_reverse_assoc table hfv_nd z]
    rw [hrev, hln1, hH'tok]
    exact sum_satCountOnVars_reassemble hk1 hcap H' vL J fv hvL_nd hvL_lt hH'vars hJ_nd
      hfv_nd hJ_disj hJ_or
  · dsimp only [out]
    rw [hdec_eq, ← hfv_fCnt, length_filter_map_eq_sum_ite]
    have hcongr : ((fixBranchPass^[fv.length] [⟨macroTreeToTokens M, J, fv, []⟩]).map fun p =>
        if decide (lNext < leafCountToks
          (reassembleMacroTree (2 * talK n) table p.rho p.macroToks)) = true then 1 else 0).sum =
        ((fixBranchPass^[fv.length] [⟨macroTreeToTokens M, J, fv, []⟩]).map fun p =>
          if lNext < leafCountToks
            (reassembleMacroTree (2 * talK n) table p.rho (macroTreeToTokens M)) then 1
          else 0).sum := by
      congr 1
      refine List.map_congr_left fun p hp => ?_
      simp only [(hfb_len_mem.2.1 p hp).1, decide_eq_true_eq]
    rw [hcongr, hfb_bad.2.2]
    have hrev_bad : ∑ z : BitString fv.length,
        (if lNext < leafCountToks (reassembleMacroTree (2 * talK n) table
          ((assocOfFixList fv (List.ofFn z)).reverse ++ []) (macroTreeToTokens M)) then 1
         else 0) ≤
        #{z : BitString fv.length |
          lNext < (M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [List.append_nil, reassembleMacroTree_reverse_assoc table hfv_nd z]
      obtain ⟨Hz, hHz_tok, _, hHz_le, _, _⟩ := reassembleMacroTree_spec hcap
        (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
        (find?_assocOfFixList z) M (nnfDecomp_spec hk1 H').1
      rw [hHz_tok, leafCountToks_nnfToTokens]
      split_ifs <;> omega
    refine (Nat.cast_le.2 hrev_bad).trans ?_
    split_ifs with hzero
    · rw [card_bad_zero_of_deg_mul_leaf_zero hk1 hvL_lt hH'L hH'vars hH'deg hzero lNext]
      simp
    · have hmc' := hmc lNext (by dsimp [lNext]; omega)
      rw [show (lNext : ℝ) - (bX : ℝ) = (bX : ℝ) by dsimp only [lNext]; push_cast; ring] at hmc'
      exact hmc'.trans_eq (by rw [hfv_fCnt])

private def roundNodeReass (n : ℕ) (table : List MinNnfEntry)
    (hCnt dMax bX mLo fCnt : ℕ) (node : FormulaNode) : List FormulaNode :=
  let lns := (heavyBranchPass^[hCnt] [splitHeavyNode hCnt dMax node]).map fun p =>
    (⟨p.lightVars, p.toks⟩ : FormulaNode)
  let fns := (lns.map (decompAndChoose n table bX mLo)).flatMap fun p => fixBranchPass^[fCnt] [p]
  fns.map fun p => ⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩

private theorem roundNodeReass_spec {q C_nat n nCur lCur : ℕ} (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hactive : ¬(nCur < 8 * 2 ^ talA n * talStop q n ∨ nCur < 20))
    (hbinom : Real.exp (-(((nCur - nCur / 10 : ℕ) : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤
      1 / 4)
    {node : FormulaNode} (hgood : GoodNodeInv n nCur lCur node) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let a := talA n
    let hCnt := nCur / 10
    let n' := nCur - hCnt
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let dMax := 10 * lCur / nCur
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    let lNext := 2 * bX
    let R := roundNodeReass n table hCnt dMax bX mLo fCnt node
    R.length = 2 ^ (nCur - mLo) ∧
    (∀ q ∈ R, q.vars.length = mLo ∧
      (leafCountToks q.toks ≤ lNext → GoodNodeInv n mLo lNext q)) ∧
    (R.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars node.vars node.toks ∧
    ((R.filter fun p => decide (lNext < leafCountToks p.toks)).length : ℝ) ≤
      (2 ^ (nCur - mLo) : ℝ) *
        (if dMax * lCur = 0 then 0
         else Real.exp (-(2 * (bX : ℝ) ^ 2 /
           ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  intro table a hCnt n' mLo fCnt dMax eShrink bX lNext R
  have hmLo_le_n' : mLo ≤ n' := Nat.div_le_self _ _
  obtain ⟨hh_len, hvL_len, hh_nd, hvL_nd, hdisj, hor, hdeg_vL⟩ :=
    splitHeavyNode_spec (nCur := nCur) (lCur := lCur) (by omega) hgood
  obtain ⟨H, htok, hcf, hHL, hlen, hnd, hlt, hvars⟩ := hgood
  set sp := splitHeavyNode hCnt dMax node
  set hv := sp.heavyVars
  set vL := sp.lightVars
  have hvL_lt : ∀ u ∈ vL, u < n := fun u hu => hlt u ((hor u).1 (Or.inr hu))
  have hhv_vL_nd : (hv ++ vL).Nodup := List.nodup_append.2 ⟨hh_nd, hvL_nd, fun u hu w hw heq =>
    hdisj u hu (heq ▸ hw)⟩
  have hhv_vL_lt : ∀ u ∈ hv ++ vL, u < n := fun u hu => hlt u ((hor u).1 (List.mem_append.1 hu))
  have hhv_vL_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ hv ++ vL := fun i hi =>
    List.mem_append.2 ((hor i.val).2 (hvars i hi))
  obtain ⟨hhb_len, hhb_mem, hhb_sum⟩ :=
    heavyBranchPass_spec hv vL H hcf hhv_vL_nd hhv_vL_lt hhv_vL_vars
  have hsp_eq : sp = ⟨hv, vL, nnfToTokens H⟩ := by
    dsimp only [sp, splitHeavyNode, hv, vL]
    rw [htok]
  set lns := (heavyBranchPass^[hCnt] [sp]).map fun p => (⟨p.lightVars, p.toks⟩ : FormulaNode)
  have hlns_len : lns.length = 2 ^ hCnt := by
    dsimp only [lns, hCnt]
    rw [List.length_map, hsp_eq, ← hh_len]
    exact hhb_len
  let lightReass : FormulaNode → List FormulaNode := fun ln =>
    (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
      ⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩
  have hR_eq : R = lns.flatMap lightReass := by
    dsimp only [R, roundNodeReass, lns, lightReass]
    rw [List.flatMap_map, List.map_flatMap]
  have hln_spec : ∀ ln ∈ lns,
      (lightReass ln).length = 2 ^ fCnt ∧
      (∀ q ∈ lightReass ln, q.vars.length = mLo ∧
        (leafCountToks q.toks ≤ lNext → GoodNodeInv n mLo lNext q)) ∧
      ((lightReass ln).map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars ln.vars ln.toks ∧
      (((lightReass ln).filter fun p => decide (lNext < leafCountToks p.toks)).length : ℝ) ≤
        (2 ^ fCnt : ℝ) *
          (if dMax * lCur = 0 then 0
           else Real.exp (-(2 * (bX : ℝ) ^ 2 /
             ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := fun ln hln => by
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hln
    dsimp only [hCnt] at hq'
    rw [hsp_eq, ← hh_len] at hq'
    obtain ⟨_, hq2, H', h1, _, h3, h4, h5⟩ := hhb_mem q hq'
    refine decompAndChoose_fixBranch_reassemble_spec hq hC1 hcap hC h9k hbinom hvL_len hvL_nd
      hvL_lt hq2 h1 (h3.trans hHL) h5 fun j => ?_
    have hdeg0 := hdeg_vL vL[j.val] (List.getElem_mem j.isLt)
    rw [htok] at hdeg0
    have hv_eq := varDegToks_nnfToTokens ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ H
    have := h4 ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩
    dsimp only at hv_eq
    omega
  have hpow_tot : 2 ^ hCnt * 2 ^ fCnt = 2 ^ (nCur - mLo) := by
    rw [← pow_add]
    congr 1
    dsimp only [fCnt, n', hCnt]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR_eq, List.length_flatMap_of_forall_length_eq fun ln hln => (hln_spec ln hln).1,
      hlns_len, hpow_tot]
  · intro q hq'
    rw [hR_eq, List.mem_flatMap] at hq'
    obtain ⟨ln, hln, hqln⟩ := hq'
    exact (hln_spec ln hln).2.1 q hqln
  · rw [hR_eq, List.map_flatMap, sum_flatMap_nat]
    rw [show (lns.map fun ln => ((lightReass ln).map fun p => satCountOnVars p.vars p.toks).sum) =
        lns.map fun ln => satCountOnVars ln.vars ln.toks from
      List.map_congr_left fun ln hln => (hln_spec ln hln).2.2.1]
    dsimp only [lns, hCnt]
    rw [List.map_map, hsp_eq, ← hh_len]
    change ((heavyBranchPass^[hv.length] [⟨hv, vL, nnfToTokens H⟩]).map
        fun p => satCountOnVars p.lightVars p.toks).sum = _
    rw [hhb_sum, htok]
    exact satCountOnVars_congr_set H hhv_vL_nd hnd hhv_vL_lt hlt
      (by
        rw [List.length_append, hh_len, hvL_len, hlen]
        omega)
      hhv_vL_vars hvars
  · rw [hR_eq, List.filter_flatMap, List.length_flatMap]
    have hsum_r := list_sum_map_nat_cast_le_mul lns
      (fun ln => ((lightReass ln).filter fun p => decide (lNext < leafCountToks p.toks)).length)
      _ fun ln hln => (hln_spec ln hln).2.2.2
    refine hsum_r.trans_eq ?_
    rw [hlns_len, ← mul_assoc]
    congr 1
    exact_mod_cast hpow_tot

/-- Full single-round correctness, `GoodNodeInv` preservation, and bad-node tail bound for
`shrinkRound`. -/
theorem shrinkRound_spec {q C_nat n nCur lCur : ℕ} (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hactive : ¬(nCur < 8 * 2 ^ talA n * talStop q n ∨ nCur < 20))
    (hbinom : Real.exp (-(((nCur - nCur / 10 : ℕ) : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤
      1 / 4)
    (goodNodes : List FormulaNode) (badCount : ℕ)
    (hgood : ∀ node ∈ goodNodes, GoodNodeInv n nCur lCur node) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let a := talA n
    let hCnt := nCur / 10
    let n' := nCur - hCnt
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let dMax := 10 * lCur / nCur
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    let lNext := 2 * bX
    let heavy0 := goodNodes.map (splitHeavyNode hCnt dMax)
    let lightNodes := (heavyBranchPass^[hCnt] heavy0).map fun p =>
      (⟨p.lightVars, p.toks⟩ : FormulaNode)
    let fix0 := lightNodes.map (decompAndChoose n table bX mLo)
    let fixDone := fixBranchPass^[fCnt] fix0
    let reassembled := fixDone.map fun p =>
      (⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ : FormulaNode)
    let badNext := reassembled.filter fun p => decide (lNext < leafCountToks p.toks)
    let st' := shrinkRound q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    st'.env = ⟨n, table⟩ ∧ st'.nCur = mLo ∧ st'.lCur = lNext ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ node ∈ st'.good, GoodNodeInv n mLo lNext node) ∧
    st'.good.length ≤ goodNodes.length * 2 ^ (nCur - mLo) ∧
    (badNext.length : ℝ) ≤ (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) *
      (if dMax * lCur = 0 then 0
       else Real.exp (-(2 * (bX : ℝ) ^ 2 /
         ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  intro table a hCnt n' mLo fCnt dMax eShrink bX lNext heavy0 lightNodes fix0 fixDone reassembled
    badNext st'
  have hcond_false : (decide (nCur < 8 * 2 ^ a * talStop q n) || decide (nCur < 20)) = false := by
    have h1 : ¬(nCur < 8 * 2 ^ a * talStop q n) := fun h => hactive (Or.inl h)
    have h2 : ¬(nCur < 20) := fun h => hactive (Or.inr h)
    simp [h1, h2]
  have hst'_eq : st' = ⟨⟨n, table⟩, mLo, lNext,
      reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext),
      badCount + bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩)⟩ := by
    dsimp only [st', shrinkRound, shrinkRoundElse, roundStopFlag, roundHdr]
    have hc : (decide (nCur < 8 * 2 ^ talA n * talStop q n) || decide (nCur < 20)) = false :=
      hcond_false
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hreass_eq : reassembled =
      goodNodes.flatMap fun nd => roundNodeReass n table hCnt dMax bX mLo fCnt nd := by
    dsimp only [reassembled, fixDone, fix0, lightNodes, heavy0, roundNodeReass]
    rw [iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl),
      iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl)]
    simp only [List.flatMap_map, List.map_flatMap, List.flatMap_assoc, List.map_map]
  have hnode_spec := fun node hnode =>
    roundNodeReass_spec hq hC1 hcap hC h9k hactive hbinom (hgood node hnode)
  rw [hst'_eq]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hbad_eq : bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩) =
        (badNext.map fun p => satCountOnVars p.vars p.toks).sum := by
      rw [bruteForceWeighted_eq mLo _ fun q hq' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq'
        obtain ⟨nd, hnd', hpnd⟩ := List.mem_flatMap.1 (hreass_eq ▸ (List.mem_filter.1 hp).1)
        exact (hnode_spec nd hnd').2.1 p hpnd |>.1]
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun _ _ => by simp
    have hpart_sum := list_sum_filter_le_add_gt reassembled
      (fun p => satCountOnVars p.vars p.toks) (fun p => leafCountToks p.toks) lNext
    have hreass_sum : (reassembled.map fun p => satCountOnVars p.vars p.toks).sum =
        (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum := by
      rw [hreass_eq, List.map_flatMap, sum_flatMap_nat]
      congr 1
      exact List.map_congr_left fun nd hnd' => (hnode_spec nd hnd').2.2.1
    rw [hbad_eq]
    dsimp only [badNext] at hpart_sum ⊢
    omega
  · intro q hq'
    have hqm := List.mem_filter.1 hq'
    obtain ⟨nd, hnd', hqnd⟩ := List.mem_flatMap.1 (hreass_eq ▸ hqm.1)
    exact (hnode_spec nd hnd').2.1 q hqnd |>.2 (of_decide_eq_true hqm.2)
  · refine (List.length_filter_le _ _).trans ?_
    rw [hreass_eq, List.length_flatMap_of_forall_length_eq fun nd hnd' => (hnode_spec nd hnd').1]
  · dsimp only [badNext]
    rw [hreass_eq, List.filter_flatMap, List.length_flatMap, mul_assoc]
    refine list_sum_map_nat_cast_le_mul goodNodes _ _ fun nd hnd' => ?_
    have hnd_bound := (hnode_spec nd hnd').2.2.2
    dsimp only [table, a, hCnt, n', mLo, fCnt, dMax, eShrink, bX, lNext] at hnd_bound ⊢
    exact hnd_bound

/-- Exact invariant for `k ≤ nT` passes of `branchWeightedPass` on unit-weighted `GoodNodeInv`
nodes. -/
private theorem branchWeightedPass_good_inv {n nT lT : ℕ} :
    ∀ k, k ≤ nT → ∀ L : List WeightedNode,
      (∀ q ∈ L, q.weight = 1 ∧ GoodNodeInv n nT lT ⟨q.vars, q.toks⟩) →
      (branchWeightedPass^[k] L).length = L.length * 2 ^ k ∧
      (∀ q ∈ branchWeightedPass^[k] L, q.weight = 1 ∧ GoodNodeInv n (nT - k) lT ⟨q.vars, q.toks⟩) ∧
      ((branchWeightedPass^[k] L).map fun q => satCountOnVars q.vars q.toks).sum =
        (L.map fun q => satCountOnVars q.vars q.toks).sum := by
  intro k
  induction k with
  | zero =>
    intro _ L hL
    exact ⟨by simp, by simpa using hL, by simp⟩
  | succ k ih =>
    intro hk L hL
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall, hsum⟩ := ih (by omega) L hL
    have hstep1 : ∀ q ∈ branchWeightedPass^[k] L,
        (branchWeightedStep q).length = 2 ∧
        (∀ r ∈ branchWeightedStep q, r.weight = 1 ∧
          GoodNodeInv n (nT - (k + 1)) lT ⟨r.vars, r.toks⟩) ∧
        ((branchWeightedStep q).map fun r => satCountOnVars r.vars r.toks).sum =
          satCountOnVars q.vars q.toks := by
      intro q hq
      obtain ⟨hq2, H, htok, hcf, hHL, hlen, hnd, hlt, hvars⟩ := hall q hq
      dsimp only at htok hlen hnd hlt hvars
      cases hvs : q.vars with
      | nil =>
        rw [hvs, List.length_nil] at hlen
        omega
      | cons v vs =>
        rw [hvs, List.length_cons] at hlen
        rw [hvs, List.nodup_cons] at hnd
        have hvlt : v < n := hlt v (hvs ▸ List.mem_cons_self ..)
        let vi : Fin n := ⟨v, hvlt⟩
        have hbr : ∀ b : Bool,
            let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
            let Hb := nnfSimplify (nnfRestrict ρ H)
            restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
            GoodNodeInv n (nT - (k + 1)) lT ⟨vs, nnfToTokens Hb⟩ := by
          intro b ρ Hb
          obtain ⟨htok', hcf', hsz', hdeg_le, hvi0⟩ := restrictNnfToks_single_spec vi b H
          refine ⟨htok', Hb, rfl, hcf', hsz'.trans hHL, ?_, hnd.2,
            fun u hu => hlt u (hvs ▸ List.mem_cons_of_mem _ hu), fun i hi => ?_⟩
          · dsimp only
            omega
          have hne : i ≠ vi := fun heq => hi (heq ▸ hvi0)
          have hmem := hvars i (fun h0 => hi (Nat.le_zero.1 ((hdeg_le i).trans h0.le)))
          rw [hvs] at hmem
          rcases List.mem_cons.1 hmem with h | h
          · exact absurd (Fin.ext h) hne
          · exact h
        obtain ⟨ht0, hg0⟩ := hbr false
        obtain ⟨ht1, hg1⟩ := hbr true
        refine ⟨by simp [branchWeightedStep, hvs], fun r hr => ?_, ?_⟩
        · simp only [branchWeightedStep, hvs, List.mem_cons,
            List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · refine ⟨hq2, ?_⟩
            dsimp only
            rw [htok, ht0]
            exact hg0
          · refine ⟨hq2, ?_⟩
            dsimp only
            rw [htok, ht1]
            exact hg1
        · simp only [branchWeightedStep, hvs, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, satCountOnVars]
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · change ((branchWeightedPass^[k] L).flatMap branchWeightedStep).length = _
      rw [List.length_flatMap_of_forall_length_eq fun q hq => (hstep1 q hq).1, hl, pow_succ]
      ring
    · obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
      exact (hstep1 r hr).2.1 q hqr
    · change (((branchWeightedPass^[k] L).flatMap branchWeightedStep).map
        fun q => satCountOnVars q.vars q.toks).sum = _
      rw [List.map_flatMap, sum_flatMap_nat,
        show ((branchWeightedPass^[k] L).map fun q =>
            ((branchWeightedStep q).map fun r => satCountOnVars r.vars r.toks).sum) =
          ((branchWeightedPass^[k] L).map fun q => satCountOnVars q.vars q.toks) from
          List.map_congr_left fun q hq => (hstep1 q hq).2.2, hsum]

/-- Exact `#SAT` preservation of `talFinalStage`. -/
theorem talFinalStage_eq {n nT lT m bKey : ℕ} {stT : RoundState}
    (hnT : stT.nCur = nT) (hm : m ≤ nT)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n nT lT nd) :
    talFinalStage m bKey stT =
      stT.bad + (stT.good.map fun p => satCountOnVars p.vars p.toks).sum := by
  unfold talFinalStage talFinalUniq
  dsimp only
  rw [hnT]
  set leaves := branchWeightedPass^[nT - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set keyed := leaves.map fun q =>
    (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
  set sorted := radixSortLSB bKey keyed
  set uniq := dedupSorted sorted
  obtain ⟨_, hlv_inv, hlv_sum⟩ := branchWeightedPass_good_inv (n := n) (nT := nT) (lT := lT)
    (nT - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact ⟨rfl, hgood p hp⟩
  have hbf : bruteForceWeighted m (uniq.map fun p => ⟨List.range m, p.1, p.2⟩) =
      (uniq.map fun p => p.2 * satCountOnVars (List.range m) p.1).sum := by
    rw [bruteForceWeighted_eq m _ (fun q hq => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq; simp)]
    rw [List.map_map]; rfl
  have hkey_inj : ∀ a ∈ sorted, ∀ b ∈ sorted, a.1 = b.1 → a.2 = b.2 := by
    intro a ha b hb heq
    have ha' := (perm_radixSortLSB bKey keyed).mem_iff.1 ha
    have hb' := (perm_radixSortLSB bKey keyed).mem_iff.1 hb
    obtain ⟨qa, _, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨qb, _, rfl⟩ := List.mem_map.1 hb'
    exact encNnfToks.injective (List.append_cancel_right heq)
  have hded : (uniq.map fun p => p.2 * satCountOnVars (List.range m) p.1).sum =
      (sorted.map fun p => satCountOnVars (List.range m) p.2).sum :=
    dedupSorted_weighted_sum (satCountOnVars (List.range m)) sorted hkey_inj
  have hperm : (sorted.map fun p => satCountOnVars (List.range m) p.2).sum =
      (keyed.map fun p => satCountOnVars (List.range m) p.2).sum :=
    ((perm_radixSortLSB bKey keyed).map
      (fun p : KeyTok => satCountOnVars (List.range m) p.2)).sum_eq
  have hren : (keyed.map fun p => satCountOnVars (List.range m) p.2).sum =
      (leaves.map fun q => satCountOnVars q.vars q.toks).sum := by
    dsimp only [keyed]; rw [List.map_map]
    congr 1; refine List.map_congr_left fun q hq => ?_
    obtain ⟨_, H, htok, _, _, hlen, hnd, hlt, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hnd hlt hvars
    have hm_eq : q.vars.length = m := by omega
    simp only [Function.comp_apply, htok, ← hm_eq]
    exact satCountOnVars_rename H hnd hlt hvars
  have hinit_sum : ((stT.good.map fun p => (⟨p.vars, p.toks, 1⟩ : WeightedNode)).map
        fun q => satCountOnVars q.vars q.toks).sum =
      (stT.good.map fun p => satCountOnVars p.vars p.toks).sum := by
    rw [List.map_map]; rfl
  rw [hbf, hded, hperm, hren, hlv_sum, hinit_sum]

/-- Token-alphabet injection into `Fin (2 * m + 5)` (reserving `0` for list-end padding). -/
private def validTokCode (m : ℕ) (t : NnfTok) : Fin (2 * m + 5) :=
  if h0 : t.tag = 0 ∧ t.varIdx < m then ⟨1 + t.varIdx, by omega⟩
  else if h1 : t.tag = 1 ∧ t.varIdx < m then ⟨1 + m + t.varIdx, by omega⟩
  else if t.tag = 2 then ⟨2 * m + 1, by omega⟩
  else if t.tag = 3 then ⟨2 * m + 2, by omega⟩
  else if t.tag = 4 then ⟨2 * m + 3, by omega⟩
  else if t.tag = 5 then ⟨2 * m + 4, by omega⟩
  else ⟨0, by omega⟩

private def IsValidLocTok (m : ℕ) (t : NnfTok) : Prop :=
  (t.tag = 0 ∧ t.varIdx < m) ∨ (t.tag = 1 ∧ t.varIdx < m) ∨
  (t.tag = 2 ∧ t.varIdx = 0) ∨ (t.tag = 3 ∧ t.varIdx = 0) ∨
  (t.tag = 4 ∧ t.varIdx = 0) ∨ (t.tag = 5 ∧ t.varIdx = 0)

private theorem validTokCode_ne_zero {m : ℕ} {t : NnfTok} (ht : IsValidLocTok m t) :
    (validTokCode m t).val ≠ 0 := by
  unfold validTokCode
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [dite_eq_left ⟨h1, h2⟩]; dsimp only; omega
  · rw [dite_eq_right (by omega), dite_eq_left ⟨h1, h2⟩]; dsimp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h1]; dsimp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left h1]; dsimp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h1]; dsimp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]; dsimp only; omega

private theorem validTokCode_val_of_valid {m : ℕ} {t : NnfTok} (ht : IsValidLocTok m t) :
    (t.tag = 0 ∧ t.varIdx < m ∧ (validTokCode m t).val = 1 + t.varIdx) ∨
    (t.tag = 1 ∧ t.varIdx < m ∧ (validTokCode m t).val = 1 + m + t.varIdx) ∨
    (t.tag = 2 ∧ t.varIdx = 0 ∧ (validTokCode m t).val = 2 * m + 1) ∨
    (t.tag = 3 ∧ t.varIdx = 0 ∧ (validTokCode m t).val = 2 * m + 2) ∨
    (t.tag = 4 ∧ t.varIdx = 0 ∧ (validTokCode m t).val = 2 * m + 3) ∨
    (t.tag = 5 ∧ t.varIdx = 0 ∧ (validTokCode m t).val = 2 * m + 4) := by
  unfold validTokCode
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, by rw [dite_eq_left ⟨h1, h2⟩]⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by rw [dite_eq_right (by omega), dite_eq_left ⟨h1, h2⟩]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by
      rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h1]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by
      rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h1]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by
      rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left h1]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, by
      rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]⟩))))

private theorem validTokCode_inj {m : ℕ} {t₁ t₂ : NnfTok}
    (h1 : IsValidLocTok m t₁) (h2 : IsValidLocTok m t₂)
    (heq : validTokCode m t₁ = validTokCode m t₂) : t₁ = t₂ := by
  have hv := congrArg Fin.val heq
  rcases t₁ with ⟨tg1, v1⟩; rcases t₂ with ⟨tg2, v2⟩
  rcases validTokCode_val_of_valid h1 with
    ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ |
    ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
  rcases validTokCode_val_of_valid h2 with
    ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ |
    ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;>
  dsimp only at h1a h1b h1c h2a h2b h2c <;>
  (try omega) <;>
  exact congrArg₂ NnfTok.mk (by omega) (by omega)

private theorem mem_nnfToTokens_cases {n : ℕ} {F : DMFormula n} {u : NnfTok}
    (hu : u ∈ nnfToTokens F) :
    (∃ i : Fin n, F.occ i ≠ 0 ∧ (u.tag = 0 ∨ u.tag = 1) ∧ u.varIdx = i.val) ∨
    ((u.tag = 2 ∨ u.tag = 3 ∨ u.tag = 4 ∨ u.tag = 5) ∧ u.varIdx = 0) := by
  induction F with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at hu <;> subst hu <;> simp
  | lit i p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at hu <;> subst hu <;>
      exact Or.inl ⟨i, by simp [DMFormula.occ], by simp, rfl⟩
  | and A B ihA ihB | or A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hA | hB
    · exact Or.inr ⟨by simp, rfl⟩
    · rcases ihA hA with ⟨i, hi, h1, h2⟩ | h
      · exact Or.inl ⟨i, by simp [DMFormula.occ]; omega, h1, h2⟩
      · exact Or.inr h
    · rcases ihB hB with ⟨i, hi, h1, h2⟩ | h
      · exact Or.inl ⟨i, by simp [DMFormula.occ]; omega, h1, h2⟩
      · exact Or.inr h

/-- Cardinality bound on the deduplicated unique formula list `talFinalUniq`: at most
`(2 * m + 5) ^ (2 * lT + 1)` distinct formulas of leaf size `≤ lT` on `Fin m`. -/
theorem talFinalUniq_length_le {n nT lT m bKey : ℕ} {stT : RoundState}
    (hnT : stT.nCur = nT) (hm : m ≤ nT)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n nT lT nd)
    (hbKey : (2 * lT + 1) * (2 * (m.size + 11) + 1) < bKey) :
    (talFinalUniq m bKey stT).length ≤ (2 * m + 5) ^ (2 * lT + 1) := by
  classical
  unfold talFinalUniq
  dsimp only
  rw [hnT]
  set leaves := branchWeightedPass^[nT - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set ts := leaves.map fun q => renameNnfToks q.vars q.toks
  have hkey_eq : (leaves.map fun q =>
      (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)) =
      ts.map fun t => (toksKey t, t) := by
    dsimp only [ts]
    rw [List.map_map]
    rfl
  rw [hkey_eq]
  obtain ⟨_, hlv_inv, _⟩ := branchWeightedPass_good_inv (n := n) (nT := nT) (lT := lT)
    (nT - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨rfl, hgood p hp⟩
  have hts_valid : ∀ rt ∈ ts, rt.length ≤ 2 * lT + 1 ∧ (∀ t ∈ rt, IsValidLocTok m t) ∧
      (encNnfToks rt).length < bKey := by
    intro rt hrt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨_, H, htok, hcf, hHL, hlen, _, _, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hvars
    have hm_eq : q.vars.length = m := by omega
    have hrt_len : (renameNnfToks q.vars q.toks).length ≤ 2 * lT + 1 := by
      rw [renameNnfToks, List.length_map, htok]
      rcases hcf with ⟨c, rfl⟩ | hcf'
      · cases c <;> simp [nnfToTokens]
      · have := length_nnfToTokens_of_noConst hcf'
        omega
    have htok_val : ∀ t ∈ renameNnfToks q.vars q.toks, IsValidLocTok m t := by
      intro t ht
      rw [renameNnfToks, htok] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      rcases mem_nnfToTokens_cases hu with ⟨i, hi, htg, hvi⟩ | ⟨htg, hvi⟩
      · have hlt : q.vars.idxOf i.val < m := by
          rw [← hm_eq]
          exact List.idxOf_lt_length_of_mem (hvars i hi)
        rcases htg with h | h <;> simp [renameTok, IsValidLocTok, h, hvi, hlt]
      · rcases htg with h | h | h | h <;> simp [renameTok, IsValidLocTok, h, hvi]
    have henc_lt : (encNnfToks (renameNnfToks q.vars q.toks)).length < bKey := by
      have h1 : (encNnfToks (renameNnfToks q.vars q.toks)).length ≤
          (2 * lT + 1) * (2 * (m.size + 11) + 1) := by
        refine (length_encList_le encNnfTok _ (b := m.size + 11) fun t ht => ?_).trans
          (Nat.mul_le_mul_right _ hrt_len)
        rw [length_encNnfTok]
        rcases htok_val t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Nat.size_le_size h2.le
          omega
        · have := Nat.size_le_size h2.le
          omega
        all_goals
          rw [h1, h2, Nat.size_zero]
          omega
      omega
    exact ⟨hrt_len, htok_val, henc_lt⟩
  have hnd : ((dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map
      Prod.fst).Nodup :=
    dedupSorted_nodup_of_radixSort ts fun rt hrt => (hts_valid rt hrt).2.2
  have hsub : ∀ rt ∈ (dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map
      Prod.fst, rt ∈ ts := fun rt hrt => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨kt, hkt, hkt_eq⟩ := List.mem_map.1 (dedupSorted_mem_and_cnt _ p hp).1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey _).mem_iff.1 hkt)
    exact hkt_eq ▸ ht'
  let encVec : List NnfTok → (Fin (2 * lT + 1) → Fin (2 * m + 5)) := fun rt j =>
    match rt[j.val]? with
    | none => ⟨0, by omega⟩
    | some t => validTokCode m t
  have hinj : ∀ rt₁ ∈ ts, ∀ rt₂ ∈ ts, encVec rt₁ = encVec rt₂ → rt₁ = rt₂ := by
    intro rt₁ h1 rt₂ h2 heq
    obtain ⟨hlen1, hv1, _⟩ := hts_valid rt₁ h1
    obtain ⟨hlen2, hv2, _⟩ := hts_valid rt₂ h2
    have hget : ∀ j < 2 * lT + 1, rt₁[j]? = rt₂[j]? := fun j hj => by
      have h := congrFun heq ⟨j, hj⟩
      dsimp only [encVec] at h
      cases hg1 : rt₁[j]? <;> cases hg2 : rt₂[j]?
      · rfl
      · rw [hg1, hg2] at h
        exact absurd (congrArg Fin.val h).symm
          (validTokCode_ne_zero (hv2 _ (List.mem_of_getElem? hg2)))
      · rw [hg1, hg2] at h
        exact absurd (congrArg Fin.val h)
          (validTokCode_ne_zero (hv1 _ (List.mem_of_getElem? hg1)))
      · rw [hg1, hg2] at h
        exact congrArg some (validTokCode_inj (hv1 _ (List.mem_of_getElem? hg1))
          (hv2 _ (List.mem_of_getElem? hg2)) h)
    have hlen_eq : rt₁.length = rt₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hget rt₁.length (by omega)
        rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem hlt] at h
        cases h
      · have h := hget rt₂.length (by omega)
        rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none le_rfl] at h
        cases h
    refine List.ext_getElem hlen_eq fun j hj1 hj2 => ?_
    have h := hget j (by omega)
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h
    exact Option.some_injective _ h
  set U := (dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map Prod.fst
  have hcard : U.toFinset.card ≤ Fintype.card (Fin (2 * lT + 1) → Fin (2 * m + 5)) := by
    have himg : (U.toFinset.image encVec).card = U.toFinset.card :=
      Finset.card_image_of_injOn fun a ha b hb heq =>
        hinj a (hsub a (List.mem_toFinset.1 ha)) b (hsub b (List.mem_toFinset.1 hb)) heq
    rw [← himg]
    exact Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hcard
  simpa [U] using hcard

/-- Bundled large-`n` parameter inequalities ensuring every round of `shrinkRound` satisfies
Håstad shrinkage, McDiarmid concentration, and final radix-sort deduplication bounds. -/
structure TalParamsOK (q C_nat n : ℕ) : Prop where
  hn16 : 16 ≤ n
  hk16 : 16 ≤ talK n
  hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64
  h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2
  h84C : 84 * C_nat ≤ 2 ^ (talA n / (4 * q))
  h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2
  hm1 : 1 ≤ Nat.nthRoot q n
  hstop_lt_n : 8 * 2 ^ talA n * talStop q n < n
  hstop_rpow : ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ))
  hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
    (Nat.nthRoot q (n ^ (q - 10)) : ℝ)
  hdedup : (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
    2 ^ (n - talM q n)
  hm_le_half : 2 * talM q n ≤ n

private theorem eventually_talK_ge (K₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, K₀ ≤ talK n := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 2 1 1
    (K := (32 * K₀ : ℝ) + 1) (ε := 1 / 2) (by positivity) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hlog
  refine Filter.eventually_atTop.2 ⟨2 ^ (max L₀ 1), fun n hn => ?_⟩
  set ℓ := Nat.log 2 (n + 4)
  have hℓ_ge : max L₀ 1 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (hn.trans (by omega))
  have h1 := hL₀ ℓ ((le_max_left _ _).trans hℓ_ge)
  simp only [pow_one, Nat.cast_one] at h1
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (le_max_right L₀ 1).trans hℓ_ge
  have hsqrt : (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) := by
    calc (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      _ = (ℓ : ℝ) := Real.rpow_one _
  have hle_r : ((32 * K₀ : ℝ) + 1) * ((Nat.log 2 (ℓ + 2) : ℝ) + 1) ≤ (ℓ : ℝ) := h1.trans hsqrt
  have hle_nat : K₀ * (32 * (Nat.log 2 (ℓ + 2) + 1)) ≤ ℓ := by
    have hr : (K₀ : ℝ) * (32 * ((Nat.log 2 (ℓ + 2) : ℝ) + 1)) ≤ (ℓ : ℝ) := by
      have hpos : (0 : ℝ) ≤ (Nat.log 2 (ℓ + 2) : ℝ) + 1 := by positivity
      nlinarith only [hle_r, hpos]
    exact_mod_cast hr
  have hdiv : K₀ ≤ ℓ / (32 * (Nat.log 2 (ℓ + 2) + 1)) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 hle_nat
  exact hdiv.trans (le_max_right _ _)

private theorem eventually_talA_ge (A₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, A₀ ≤ talA n := by
  filter_upwards [eventually_talK_ge (2 ^ (3 * A₀ + 3))] with n hk
  have hlog : 3 * A₀ + 3 ≤ Nat.log 2 (talK n) := Nat.le_log_of_pow_le (by decide) hk
  have hdiv : A₀ ≤ 3 * Nat.log 2 (talK n) / 8 := by omega
  exact hdiv.trans (le_max_right _ _)

private theorem talM_cast_le_rpow {q n : ℕ} (hq : 1 ≤ q) :
    (talM q n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := by
  unfold talM
  push_cast
  have h1 : (Nat.nthRoot q n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    simpa only [one_div] using Nat.cast_nthRoot_le_rpow q n (by omega)
  calc (Nat.nthRoot q n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = ((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), show (1 : ℝ) / (q : ℝ) * 2 = 2 / (q : ℝ) by ring]

/-- Eventually the canonicalizer table size `(2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1)`
fits within `n + 64`. -/
theorem eventually_talK_table_cap_le :
    ∀ᶠ n : ℕ in Filter.atTop, (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64 := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), eventually_talK_ge (2 ^ 20)] with n hn64 hk20
  set ℓ := Nat.log 2 (n + 4)
  set d := 32 * (Nat.log 2 (ℓ + 2) + 1)
  have hk_eq : talK n = ℓ / d := by
    unfold talK
    refine max_eq_right ?_
    by_contra hlt
    have h0 : ℓ / d = 0 := Nat.eq_zero_of_not_pos hlt
    have hk1' : talK n = 1 := by
      unfold talK
      dsimp only [ℓ, d] at h0 ⊢
      rw [h0]
      rfl
    omega
  have hkd : talK n * d ≤ ℓ := hk_eq ▸ Nat.div_mul_le_self ℓ d
  have hbase_lt : 2 * (2 * talK n) + 5 ≤ 2 ^ (Nat.log 2 (ℓ + 2) + 1) := by
    have : 32 * talK n ≤ talK n * d := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by dsimp only [d]; omega)
    exact (show 2 * (2 * talK n) + 5 ≤ ℓ + 2 by omega).trans
      (Nat.lt_pow_succ_log_self one_lt_two (ℓ + 2)).le
  have hexp : (2 * (2 * talK n) + 1) * (Nat.log 2 (ℓ + 2) + 1) ≤ ℓ := by
    have h2 : 5 * talK n * (Nat.log 2 (ℓ + 2) + 1) ≤ talK n * d := by
      dsimp only [d]
      rw [show 5 * talK n * (Nat.log 2 (ℓ + 2) + 1) =
        talK n * (5 * (Nat.log 2 (ℓ + 2) + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul_right _ (by omega : 2 * (2 * talK n) + 1 ≤ 5 * talK n)).trans
      (h2.trans hkd)
  calc (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1)
      ≤ (2 ^ (Nat.log 2 (ℓ + 2) + 1)) ^ (2 * (2 * talK n) + 1) := Nat.pow_le_pow_left hbase_lt _
    _ = 2 ^ ((Nat.log 2 (ℓ + 2) + 1) * (2 * (2 * talK n) + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Nat.mul_comm _ _ ▸ hexp)
    _ ≤ n + 4 := Nat.pow_log_le_self 2 (by omega)
    _ ≤ n + 64 := by omega

/-- Eventually `2 * talM q n ≤ n` and the final radix-sort deduplication count times `2 ^ talM q n`
is at most `2 ^ (n - talM q n)`. -/
theorem eventually_talM_dedup_le {q : ℕ} (hq : 17 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * talM q n ≤ n ∧
      (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
        2 ^ (n - talM q n) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ev_log1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 1
    (K := 6) (ε := 10 / (q : ℝ)) (by norm_num) (by positivity)
  have ev_rpow_2q : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) + 5 ≤ (n : ℝ) / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) - 2 / (q : ℝ)))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by
        have : (2 : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).2 (by linarith)
        linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 14, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) - 2 / (q : ℝ)) := by
      rw [← Real.rpow_add hn_pos, show (2 : ℝ) / (q : ℝ) + (1 - 2 / (q : ℝ)) = 1 by ring,
        Real.rpow_one]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hn
      (Real.rpow_nonneg (Nat.cast_nonneg n) ((2 : ℝ) / (q : ℝ)))
    nlinarith [hsplit]
  have ev_rpow_1_10q : ∀ᶠ n : ℕ in Filter.atTop,
      (130 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) :=
    ((tendsto_rpow_atTop (by
      have : (10 : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).2 (by linarith)
      linarith : (0 : ℝ) < 1 - 10 / (q : ℝ))).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 130
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), ev_log1, ev_rpow_2q, ev_rpow_1_10q] with
      n hn64 hlog1 hr2q hr10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htalM_rpow : (talM q n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := talM_cast_le_rpow (by omega)
  have hm_le_half : 2 * talM q n ≤ n := by
    exact_mod_cast (show ((2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)
  refine ⟨hm_le_half, ?_⟩
  set M := Nat.nthRoot q (n ^ (q - 10))
  have hbase_le_n : 2 * talM q n + 5 ≤ n := by
    exact_mod_cast (show ((2 * talM q n + 5 : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)
  have hbase_pow : 2 * talM q n + 5 ≤ 2 ^ (Nat.log 2 n + 1) :=
    hbase_le_n.trans (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hM_rpow : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) := by
    have h1 : (Nat.nthRoot q (n ^ (q - 10)) : ℝ) ≤
        ((n ^ (q - 10) : ℕ) : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
      simpa only [one_div] using Nat.cast_nthRoot_le_rpow q (n ^ (q - 10)) (by omega)
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      Nat.cast_sub (by omega : 10 ≤ q)] at h1
    refine h1.trans_eq ?_
    congr 1
    push_cast
    field_simp
  have hprod_le : (Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n ≤ n := by
    simp only [Nat.add_zero, pow_one, Nat.cast_one] at hlog1
    have h2M1 : 2 * (M : ℝ) + 1 ≤ 3 * (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) := by linarith
    have h1 : 6 * ((Nat.log 2 n : ℝ) + 1) * (2 * (M : ℝ) + 1) ≤ 3 * (n : ℝ) := by
      calc 6 * ((Nat.log 2 n : ℝ) + 1) * (2 * (M : ℝ) + 1)
          ≤ (n : ℝ) ^ ((10 : ℝ) / (q : ℝ)) * (3 * (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ))) :=
            mul_le_mul hlog1 h2M1 (by positivity) (by positivity)
        _ = 3 * ((n : ℝ) ^ ((10 : ℝ) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ))) := by ring
        _ = 3 * (n : ℝ) := by
            rw [← Real.rpow_add hn_pos,
              show (10 : ℝ) / (q : ℝ) + (1 - 10 / (q : ℝ)) = 1 by ring, Real.rpow_one]
    exact_mod_cast (show (((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by
      cast_linarith)
  have hmul : 2 ^ talM q n * ((2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ talM q n) ≤
      2 ^ talM q n * 2 ^ (n - talM q n) := by
    calc 2 ^ talM q n * ((2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ talM q n)
        = (2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ (2 * talM q n) := by
            rw [show 2 * talM q n = talM q n + talM q n by omega, pow_add]
            ring
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (2 * M + 1) * 2 ^ (2 * talM q n) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_pow _)
      _ = 2 ^ ((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hprod_le
      _ = 2 ^ talM q n * 2 ^ (n - talM q n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

theorem exists_talParamsOK {q C_nat : ℕ} (hq : 17 ≤ q) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, TalParamsOK q C_nat n := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ev_log6 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 4 0 6
    (K := 3200) (ε := 1 / (4 * (q : ℝ))) (by norm_num) (by positivity)
  have ev_rpow_3_4q : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / (4 * (q : ℝ))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 / (4 * (q : ℝ)))).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have ev_rpow_1_10q : ∀ᶠ n : ℕ in Filter.atTop,
      (130 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) :=
    ((tendsto_rpow_atTop (by
      have : (10 : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).2 (by linarith)
      linarith : (0 : ℝ) < 1 - 10 / (q : ℝ))).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 130
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64),
    eventually_talK_ge (2 ^ 20),
    eventually_talA_ge (max (Nat.log 2 (12 * C_nat + 1) + 4)
      (4 * q * (Nat.log 2 (84 * C_nat + 1) + 1))),
    eventually_talK_table_cap_le, eventually_talM_dedup_le hq,
    ev_log6, ev_rpow_3_4q, ev_rpow_1_10q] with
    n hn64 hk20 ha_big hcap ⟨hm_le_half, hdedup⟩ hlog6 hr34 hr10
  have hn16 : 16 ≤ n := le_trans (by decide : 16 ≤ 2 ^ 64) hn64
  have hk16 : 16 ≤ talK n := le_trans (by decide : 16 ≤ 2 ^ 20) hk20
  have hlogK20 : 20 ≤ Nat.log 2 (talK n) := Nat.le_log_of_pow_le (by decide) hk20
  have ha_eq : talA n = 3 * Nat.log 2 (talK n) / 8 := max_eq_right (by omega)
  have ha_ge1 : Nat.log 2 (12 * C_nat + 1) + 4 ≤ talA n := (le_max_left _ _).trans ha_big
  have ha_ge2 : 4 * q * (Nat.log 2 (84 * C_nat + 1) + 1) ≤ talA n :=
    (le_max_right _ _).trans ha_big
  have h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
    have hnat : 9 * (2 ^ talA n) ^ 2 ≤ talK n := by
      calc 9 * (2 ^ talA n) ^ 2 ≤ 16 * 2 ^ (2 * talA n) := by
            rw [← pow_mul, Nat.mul_comm (talA n) 2]
            omega
        _ = 2 ^ (2 * talA n + 4) := by rw [pow_add]; ring
        _ ≤ 2 ^ Nat.log 2 (talK n) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ talK n := Nat.pow_log_le_self 2 (by omega)
    have h2a_ge1 : (1 : ℝ) ≤ (2 ^ talA n : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := talA n)
    have hrpow_le : (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ (2 ^ talA n : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le h2a_ge1 (by
        have : (0 : ℝ) ≤ 1 / (2 * q : ℝ) := by positivity
        linarith)).trans_eq (Real.rpow_natCast _ 2)
    have hprod : (9 : ℝ) * (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ (talK n : ℝ) :=
      (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans (by exact_mod_cast hnat)
    rw [one_div (2 ^ talA n : ℝ), Real.inv_rpow (by positivity),
      div_le_iff₀ (by positivity : (0 : ℝ) < talK n)]
    have hpos_p : (0 : ℝ) < (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by positivity
    calc (9 : ℝ) = ((2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))⁻¹ *
          ((9 : ℝ) * (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))) := by field_simp
      _ ≤ ((2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))⁻¹ * (talK n : ℝ) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  have halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2 := by
    have hdiv : talA n / (2 * q) ≤ talA n / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h12_le : 12 * C_nat ≤ 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) :=
      ((show 12 * C_nat < 12 * C_nat + 1 by omega).trans
        (Nat.lt_pow_succ_log_self one_lt_two _)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h12_r : 12 * (C_nat : ℝ) ≤ (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) := by
      exact_mod_cast h12_le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h84C : 84 * C_nat ≤ 2 ^ (talA n / (4 * q)) := by
    have hdiv : Nat.log 2 (84 * C_nat + 1) + 1 ≤ talA n / (4 * q) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_comm _ _ ▸ ha_ge2)
    exact ((show 84 * C_nat < 84 * C_nat + 1 by omega).trans
      (Nat.lt_pow_succ_log_self one_lt_two _)).le.trans (Nat.pow_le_pow_right (by decide) hdiv)
  have h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2 := by
    calc (2 ^ talA n) ^ 4 = 2 ^ (4 * talA n) := by rw [← pow_mul, Nat.mul_comm (talA n) 4]
      _ ≤ 2 ^ (2 * Nat.log 2 (talK n)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ Nat.log 2 (talK n)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (talK n) ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  have hm1 : 1 ≤ Nat.nthRoot q n := (Nat.le_nthRoot_iff (by omega)).2 (by
    simp only [one_pow]
    omega)
  have hstop_rpow : ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ)) := by
    have hnat_le : 8 * 2 ^ talA n * talStop q n ≤ 3200 * (Nat.log 2 (n + 4)) ^ 6 * talM q n := by
      unfold talStop
      have hklog : talK n ≤ Nat.log 2 (n + 4) := by
        have := two_mul_talK_le_log n
        omega
      calc 8 * 2 ^ talA n * (200 * talM q n * (talK n) ^ 5)
          ≤ 8 * (2 * talK n) * (200 * talM q n * (talK n) ^ 5) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (two_pow_talA_le n))
        _ = 3200 * (talK n) ^ 6 * talM q n := by ring
        _ ≤ 3200 * (Nat.log 2 (n + 4)) ^ 6 * talM q n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3200 (Nat.pow_le_pow_left hklog 6))
    simp only [Nat.cast_zero, add_zero] at hlog6
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ)
        ≤ (3200 * (Nat.log 2 (n + 4) : ℝ) ^ 6) * (talM q n : ℝ) := by exact_mod_cast hnat_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) :=
          mul_le_mul hlog6 (talM_cast_le_rpow (by omega)) (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / (4 * (q : ℝ))) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          field_simp
          ring
  have hstop_lt_n : 8 * 2 ^ talA n * talStop q n < n := by
    have hexp : (9 : ℝ) / (4 * (q : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hlt_r : (n : ℝ) ^ ((9 : ℝ) / (4 * (q : ℝ))) < (n : ℝ) :=
      (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) hexp).trans_eq
        (Real.rpow_one _)
    exact_mod_cast hstop_rpow.trans_lt hlt_r
  have hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
      (Nat.nthRoot q (n ^ (q - 10)) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_eq : ((n ^ (q - 10) : ℕ) : ℝ) ^ ((1 : ℝ) / (q : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        Nat.cast_sub (by omega : 10 ≤ q)]
      congr 1
      push_cast
      field_simp
    have hlo : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) - 1 ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ) := by
      rw [← hpow_eq, one_div]
      linarith [Real.rpow_lt_natCast_nthRoot_add_one q (n ^ (q - 10)) (by omega)]
    have hsplit : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))) *
        (n : ℝ) ^ ((3 : ℝ) / (4 * (q : ℝ))) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    have hmul := mul_le_mul_of_nonneg_left hr34
      (Real.rpow_nonneg hn_pos.le ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))))
    linarith
  exact ⟨hn16, hk16, hcap, h9k, halpha, h84C, h2a4, hm1, hstop_lt_n, hstop_rpow, hmargin,
    hdedup, hm_le_half⟩

/-- Single active-round step lemma factored out of `shrinkRound_trajectory` to keep elaboration
fast and well within default heartbeats. -/
private theorem TalParamsOK.stop_bounds {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) :
    1 ≤ talK n ∧ 1 ≤ talA n ∧ 1 ≤ talM q n ∧ talM q n ≤ talStop q n ∧ 200 ≤ talStop q n := by
  have hk1 : 1 ≤ talK n := by have := hp.hk16; omega
  have ha1 : 1 ≤ talA n := le_max_left _ _
  have hm1' : 1 ≤ talM q n := by unfold talM; exact Nat.one_le_pow _ _ hp.hm1
  have hk5 : 1 ≤ (talK n) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine ⟨hk1, ha1, hm1', ?_, ?_⟩
  · unfold talStop
    calc talM q n = 1 * talM q n * 1 := by ring
      _ ≤ 200 * talM q n * (talK n) ^ 5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hk5
  · unfold talStop
    calc 200 = 200 * 1 * 1 := by ring
      _ ≤ 200 * talM q n * (talK n) ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hm1') hk5

private theorem exp_neg_le_inv_two_pow (r : ℕ) :
    Real.exp (-(r : ℝ)) ≤ ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  calc ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
    _ ≤ (Real.exp 1) ^ r := pow_le_pow_left₀ (by norm_num) h2_le_exp1 r
    _ = Real.exp (r : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]

/-- Binomial tail bound `exp (-n' / (2 * (2 ^ talA n) ^ 2)) ≤ 1 / 4` whenever `1 ≤ talM q n` and
`7 * 2 ^ talA n * talStop q n ≤ n'`. -/
private theorem tal_binom_tail_le_quarter {q n n' : ℕ} (hm1 : 1 ≤ talM q n)
    (hn'_ge : 7 * 2 ^ talA n * talStop q n ≤ n') :
    Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4 := by
  set a := talA n
  have h2_le : (2 : ℝ) ≤ (n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : 4 * (2 ^ a) ^ 2 ≤ n' := by
      have h2a : 2 ^ a ≤ 2 * talK n := two_pow_talA_le n
      have h1 : 4 * (2 ^ a) ^ 2 = (4 * 2 ^ a) * 2 ^ a := by ring
      have h2 : 4 * 2 ^ a ≤ 8 * talK n := by omega
      have h3 : 8 * talK n ≤ 7 * talStop q n := by
        unfold talStop
        have : talK n ≤ (talK n) ^ 5 := Nat.le_self_pow (by decide) _
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hm1) this
        have h200 : 200 * 1 * talK n = 200 * talK n := by ring
        have h7 : 7 * (200 * talM q n * (talK n) ^ 5) ≥ 200 * talM q n * (talK n) ^ 5 := by omega
        omega
      have h4 : (4 * 2 ^ a) * 2 ^ a ≤ (7 * talStop q n) * 2 ^ a :=
        Nat.mul_le_mul_right _ (h2.trans h3)
      have h5 : (7 * talStop q n) * 2 ^ a = 7 * 2 ^ a * talStop q n := by ring
      omega
    cast_linarith [hnat]
  calc Real.exp (-((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2)))
      ≤ Real.exp (-(2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ ((2 ^ 2 : ℕ) : ℝ)⁻¹ := exp_neg_le_inv_two_pow 2
    _ = 1 / 4 := by norm_num

/-- McDiarmid tail bound for oversized nodes in one shrinkage round: at most
`(2 ^ (2 * talM q n))⁻¹`. -/
theorem tal_mcdiarmid_tail_le_inv_two_pow {q C_nat n nCur lCur : ℕ}
    (hC1 : 1 ≤ C_nat) (hp : TalParamsOK q C_nat n)
    (hnCur_ge : 8 * 2 ^ talA n * talStop q n ≤ nCur) :
    let a := talA n
    let k := talK n
    let dMax := 10 * lCur / nCur
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    (if dMax * lCur = 0 then (0 : ℝ)
      else Real.exp (-(2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) ≤
      ((2 ^ (2 * talM q n) : ℕ) : ℝ)⁻¹ := by
  intro a k dMax eShrink bX
  set m := talM q n
  obtain ⟨hk1, ha1, hm1', _, _⟩ := hp.stop_bounds
  have hnCur_pos : 0 < nCur := by
    have hstop_pos : 0 < talStop q n := by
      unfold talStop
      have hk5 : 1 ≤ (talK n) ^ 5 := Nat.one_le_pow _ _ hk1
      exact Nat.mul_pos (Nat.mul_pos (by decide) hm1') hk5
    have hpos8 : 0 < 8 * 2 ^ a * talStop q n :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos a)) hstop_pos
    exact hpos8.trans_le hnCur_ge
  split_ifs with h0
  · positivity
  · have hd_pos : 0 < dMax := by
      by_contra hd0; exact h0 (by rw [Nat.eq_zero_of_not_pos hd0, zero_mul])
    have hl_pos : 0 < lCur := by
      by_contra hl0; exact h0 (by rw [Nat.eq_zero_of_not_pos hl0, mul_zero])
    have hbX_ge : (lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ (bX : ℝ) := by
      have hlt_div : 3 * C_nat * lCur <
          2 ^ eShrink * ((3 * C_nat * lCur) / 2 ^ eShrink + 1) :=
        Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
      have h2e_le : 2 ^ eShrink ≤ (2 ^ a) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm a 2]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      have hnat : lCur ≤ (2 ^ a) ^ 2 * bX := by
        have h1 : lCur ≤ 3 * C_nat * lCur := by
          calc lCur = 1 * lCur := (Nat.one_mul _).symm
            _ ≤ (3 * C_nat) * lCur := Nat.mul_le_mul_right _ (by omega)
        have h2 : (3 * C_nat * lCur) / 2 ^ eShrink + 1 ≤ bX := by dsimp [bX]; omega
        exact h1.trans (hlt_div.le.trans (Nat.mul_le_mul h2e_le h2))
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hnat
    have hdMax_le_r : (dMax : ℝ) ≤ 10 * (lCur : ℝ) / (nCur : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have : dMax * nCur ≤ 10 * lCur := Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hexp_ge : ((2 * m : ℕ) : ℝ) ≤ 2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ))) := by
      have hden_pos : (0 : ℝ) < (2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)) := by
        positivity
      rw [le_div_iff₀ hden_pos]
      have hnum : 2 * ((lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) ^ 2 ≤ 2 * (bX : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbX_ge 2) (by norm_num)
      have hden_le : (2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)) ≤
          160 * (k : ℝ) ^ 2 * (lCur : ℝ) ^ 2 / (nCur : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdMax_le_r (by norm_num : (0 : ℝ) ≤ 4))
            (Nat.cast_nonneg lCur))
          (sq_nonneg (2 * (k : ℝ)))
        exact h1.trans_eq (by ring)
      have h2a4_r : ((2 ^ a : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) ^ 2 := by exact_mod_cast hp.h2a4
      have hnCur_r : (3200 : ℝ) * (m : ℝ) * (k : ℝ) ^ 5 ≤ (nCur : ℝ) := by
        have h1 : 3200 * m * k ^ 5 ≤ 8 * 2 ^ a * talStop q n := by
          unfold talStop
          have h2a2 : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
          have hmul := Nat.mul_le_mul_right (200 * m * k ^ 5)
            (Nat.mul_le_mul_left 8 h2a2)
          calc 3200 * m * k ^ 5 = 8 * 2 * (200 * m * k ^ 5) := by ring
            _ ≤ 8 * 2 ^ a * (200 * m * k ^ 5) := hmul
        exact_mod_cast h1.trans hnCur_ge
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hmain_r : (2 * (m : ℝ)) * (160 * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4) ≤
          2 * (nCur : ℝ) := by
        have h1 : (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
          calc (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4
              ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left h2a4_r (by positivity)
            _ = (k : ℝ) ^ 4 * 1 := by ring
            _ ≤ (k : ℝ) ^ 4 * (k : ℝ) :=
                mul_le_mul_of_nonneg_left hk_ge1 (by positivity)
            _ = (k : ℝ) ^ 5 := by ring
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 320 * (m : ℝ))
        linarith
      have hfinal : ((2 * m : ℕ) : ℝ) *
          (160 * (k : ℝ) ^ 2 * (lCur : ℝ) ^ 2 / (nCur : ℝ)) ≤
          2 * ((lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) ^ 2 := by
        rw [div_pow, ← pow_mul]
        have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) ^ 4 := by positivity
        have hn_pos : (0 : ℝ) < (nCur : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hmain_r
          (by positivity : (0 : ℝ) ≤ (lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4))
        have hL : ((2 * m : ℕ) : ℝ) *
            (160 * (k : ℝ) ^ 2 * (lCur : ℝ) ^ 2 / (nCur : ℝ)) =
            (2 * (m : ℝ)) * (160 * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4) *
            ((lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) := by
          push_cast; field_simp
        have hR : 2 * ((lCur : ℝ) ^ 2 / ((2 ^ a : ℕ) : ℝ) ^ (2 * 2)) =
            2 * (nCur : ℝ) * ((lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) := by
          field_simp
        rw [hL, hR]; exact hmul
      exact ((mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)).trans hfinal).trans hnum
    exact (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv_two_pow (2 * m))

/-- Instantiate Håstad's shrinkage bound (`Hastad.expected_formulaSize_restrict_le`) at restriction
probability `p = 1 / 2 ^ talA n` into the integer-constant `p ^ (2 - 1 / (2 * q))` bound required
by `talSharpSAT`. -/
theorem exists_tal_hastad_shrinkage_const {q : ℕ} (hq : 1 ≤ q) :
    ∃ C_nat : ℕ, 1 ≤ C_nat ∧
      ∀ {n : ℕ} (G : DMFormula n),
        ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
          ((C_nat : ℝ) / 2 - 1 / 2) *
            (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
            (G.leafSize : ℝ) + 3 := by
  set δ : ℝ := 1 / (2 * (q : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_r : ℝ := 24000 / (δ * Real.log 2) ^ 2 + 1
  refine ⟨2 * Nat.ceil C_r + 2, by omega, fun {n} G => ?_⟩
  set a : ℕ := talA n
  have ha1 : 1 ≤ a := le_max_left _ _
  set p : ℝ := 1 / (2 ^ a : ℝ)
  have hp0 : 0 < p := by positivity
  have h2a_ge2 : (2 : ℝ) ≤ (2 ^ a : ℝ) := by
    have : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hsh := Hastad.expected_formulaSize_restrict_le (p := p) hp0 hp1 G.toFormula
  rw [rpExpect, show G.toFormula.eval interpretation = G.eval from
    funext (DMFormula.eval_toFormula G), DMFormula.leafSize_toFormula] at hsh
  set L : ℝ := (G.leafSize : ℝ)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set M : ℝ := Real.logb 2 (max 2 (min (1 / p) L))
  have hinv_p : 1 / p = (2 ^ a : ℝ) := by simp [p]
  have hmax_ge2 : (2 : ℝ) ≤ max 2 (min (1 / p) L) := le_max_left _ _
  have hmax_le : max 2 (min (1 / p) L) ≤ (2 ^ a : ℝ) :=
    max_le h2a_ge2 ((min_le_left _ _).trans_eq hinv_p)
  have hM_ge1 : 1 ≤ M := by
    have h1 : Real.logb 2 2 ≤ M := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hmax_ge2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hM_le_a : M ≤ (a : ℝ) := by
    have h1 : M ≤ Real.logb 2 ((2 : ℝ) ^ a) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hmax_le
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hM_prod : M * Real.sqrt M ≤ (a : ℝ) ^ 2 := by
    have hsqrt_le : Real.sqrt M ≤ M := by
      have : M ≤ M ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by linarith))
    nlinarith
  have ha_sq_le : (a : ℝ) ^ 2 ≤ (2 / (δ * Real.log 2) ^ 2) * (2 ^ a : ℝ) ^ δ := by
    set x : ℝ := (a : ℝ) * δ * Real.log 2
    have hx0 : 0 ≤ x := by positivity
    have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    have hexp_eq : Real.exp x = (2 ^ a : ℝ) ^ δ := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [x]; ring
    rw [hexp_eq] at hexp_ge
    have hsq_eq : x ^ 2 / 2 = ((δ * Real.log 2) ^ 2 / 2) * (a : ℝ) ^ 2 := by
      dsimp only [x]; ring
    rw [hsq_eq] at hexp_ge
    have hcoeff_pos : 0 < (δ * Real.log 2) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hcoeff_pos]
    linarith
  have hp_rpow : p ^ 2 * (2 ^ a : ℝ) ^ δ = p ^ ((2 : ℝ) - δ) := by
    have hinv : (2 ^ a : ℝ) ^ δ = p ^ (-δ) := by
      rw [Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]
      simp [p]
    rw [hinv, ← Real.rpow_natCast p 2, ← Real.rpow_add hp0, Nat.cast_ofNat, ← sub_eq_add_neg]
  have hterm1 : 12000 * p ^ 2 * L * M * Real.sqrt M ≤
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L := by
    have h1 : 12000 * p ^ 2 * L * M * Real.sqrt M = 12000 * p ^ 2 * L * (M * Real.sqrt M) := by
      ring
    rw [h1]
    calc 12000 * p ^ 2 * L * (M * Real.sqrt M)
        ≤ 12000 * p ^ 2 * L * (a : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hM_prod (by positivity)
      _ ≤ 12000 * p ^ 2 * L * ((2 / (δ * Real.log 2) ^ 2) * (2 ^ a : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left ha_sq_le (by positivity)
      _ = (24000 / (δ * Real.log 2) ^ 2) * (p ^ 2 * (2 ^ a : ℝ) ^ δ) * L := by ring
      _ = (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L := by rw [hp_rpow]
  have hterm2 : 2 * p * Real.sqrt L ≤ p ^ ((2 : ℝ) - δ) * L + 3 := by
    have hamgm : 2 * p * Real.sqrt L ≤ p ^ 2 * L + 1 := by
      have hsq : 0 ≤ (p * Real.sqrt L - 1) ^ 2 := sq_nonneg _
      have hsq' : (p * Real.sqrt L - 1) ^ 2 = p ^ 2 * L - 2 * p * Real.sqrt L + 1 := by
        have := Real.sq_sqrt hL0
        nlinarith [mul_pow p (Real.sqrt L) 2]
      linarith
    have hp2_le : p ^ 2 ≤ p ^ ((2 : ℝ) - δ) := by
      rw [← Real.rpow_natCast p 2]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by cast_linarith)
    nlinarith [mul_le_mul_of_nonneg_right hp2_le hL0]
  have hCr_le : C_r ≤ ((2 * Nat.ceil C_r + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by
    cast_linarith [Nat.le_ceil C_r]
  have hpr_nn : 0 ≤ p ^ ((2 : ℝ) - δ) * L := mul_nonneg (Real.rpow_nonneg hp0.le _) hL0
  have hCr_mul := mul_le_mul_of_nonneg_right hCr_le hpr_nn
  have hCr_split : C_r * (p ^ ((2 : ℝ) - δ) * L) =
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L + p ^ ((2 : ℝ) - δ) * L := by
    dsimp only [C_r]; ring
  linarith

private theorem shrinkRound_active_step {q C_nat n l0 : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat n)
    (nCur lCur badCount : ℕ) (goodNodes : List FormulaNode)
    (hnCur_le : nCur ≤ n) (hlCur_le : lCur ≤ l0 + 64)
    (hgd : ∀ nd ∈ goodNodes, GoodNodeInv n nCur lCur nd)
    (hglen : goodNodes.length ≤ 2 ^ (n - nCur))
    (hfl : roundStopFlag q (roundHdr
      ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩, nCur, lCur, goodNodes, badCount⟩) =
      false) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st' := shrinkRound q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    st'.env = ⟨n, table⟩ ∧
    st'.nCur = (nCur - nCur / 10) / (2 * 2 ^ talA n) ∧
    st'.lCur = 2 * ((3 * C_nat * lCur) /
      2 ^ (2 * talA n - (talA n / (2 * q) + 1)) + 16) ∧
    talStop q n ≤ st'.nCur ∧ st'.nCur ≤ nCur / 2 ∧
    st'.lCur ≤ l0 + 64 ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ nd ∈ st'.good, GoodNodeInv n st'.nCur st'.lCur nd) ∧
    st'.good.length ≤ 2 ^ (n - st'.nCur) ∧
    roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - talM q n) := by
  intro table st'
  set m := talM q n
  obtain ⟨hk1, ha1, hm1', hm_le_stop, hstop_ge200⟩ := hp.stop_bounds
  have hact_not : ¬(nCur < 8 * 2 ^ talA n * talStop q n ∨ nCur < 20) := fun hor => by
    have ht : roundStopFlag q (roundHdr ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩) = true := by
      unfold roundStopFlag roundHdr
      rcases hor with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [ht] at hfl
    cases hfl
  have hnCur_ge : 8 * 2 ^ talA n * talStop q n ≤ nCur := by omega
  set a := talA n
  set hCnt := nCur / 10
  set n' := nCur - hCnt
  set mLo := n' / (2 * 2 ^ a)
  set dMax := 10 * lCur / nCur
  set eShrink := 2 * a - (a / (2 * q) + 1)
  set bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
  set lNext := 2 * bX
  have hn'_ge : 7 * 2 ^ a * talStop q n ≤ n' := by
    have h10 : 10 * n' ≥ 9 * nCur := by
      dsimp only [n', hCnt]
      omega
    have h8X : 8 * (2 ^ a * talStop q n) ≤ nCur := (Nat.mul_assoc 8 (2 ^ a) _).symm ▸ hnCur_ge
    have h7X : 7 * 2 ^ a * talStop q n = 7 * (2 ^ a * talStop q n) := by ring
    omega
  have hmLo_ge : talStop q n ≤ mLo := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have h1 : talStop q n * (2 * 2 ^ a) = 2 * (2 ^ a * talStop q n) := by ring
    have h2 : 7 * 2 ^ a * talStop q n = 7 * (2 ^ a * talStop q n) := by ring
    omega
  have hmLo_le_half : mLo ≤ nCur / 2 := by
    have h1 : 2 ≤ 2 * 2 ^ a := by
      have := Nat.one_le_two_pow (n := a)
      omega
    exact (Nat.div_le_div_left h1 (by decide)).trans (Nat.div_le_div_right (Nat.sub_le _ _))
  obtain ⟨h1, h2a, h2b, h3, h4, h5, h6⟩ :=
    shrinkRound_spec (q := q) (C_nat := C_nat) (n := n) (nCur := nCur) (lCur := lCur)
      (by omega) hC1 hp.hcap hC hp.h9k hact_not (tal_binom_tail_le_quarter hm1' hn'_ge)
      goodNodes badCount hgd
  have hlNext_le : lNext ≤ l0 + 64 := by
    have hr1 : (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) ≤
        (3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ) :=
      (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self (3 * C_nat * lCur) _)
    have hmul := mul_le_mul_of_nonneg_right hp.halpha (Nat.cast_nonneg lCur)
    have hcast : (lNext : ℝ) = 2 * (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) + 32 := by
      dsimp only [lNext, bX]
      push_cast
      ring
    have hring : 2 * ((3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ)) =
        (6 * (C_nat : ℝ)) / (2 ^ eShrink : ℝ) * (lCur : ℝ) := by ring
    have hle_r : (lNext : ℝ) ≤ ((l0 + 64 : ℕ) : ℝ) := by
      cast_linarith [hlCur_le]
    exact_mod_cast hle_r
  have hmLo_le_nCur : mLo ≤ nCur := hmLo_le_half.trans (Nat.div_le_self _ _)
  have hlen_next : st'.good.length ≤ 2 ^ (n - mLo) := by
    refine h5.trans ?_
    calc goodNodes.length * 2 ^ (nCur - mLo)
        ≤ 2 ^ (n - nCur) * 2 ^ (nCur - mLo) := Nat.mul_le_mul_right _ hglen
      _ = 2 ^ (n - mLo) := by
          rw [← pow_add]
          congr 1
          omega
  have hbad_work : (roundBadNext q C_nat
      ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩).length * 2 ^ mLo ≤ 2 ^ (n - m) := by
    have hbad_r : ((roundBadNext q C_nat
          ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩).length : ℝ) ≤
        (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) * ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ := by
      dsimp only [roundBadNext]
      rw [hfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h6.trans (mul_le_mul_of_nonneg_left
        (tal_mcdiarmid_tail_le_inv_two_pow hC1 hp hnCur_ge) (by positivity))
    set badN := roundBadNext q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    have hr : ((2 ^ (2 * m) : ℕ) : ℝ) * (badN.length : ℝ) ≤
        (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) := by positivity
      calc ((2 ^ (2 * m) : ℕ) : ℝ) * (badN.length : ℝ)
          ≤ ((2 ^ (2 * m) : ℕ) : ℝ) *
            ((goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) * ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hbad_r hpos.le
        _ = (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) := by field_simp
    have hnat : 2 ^ (2 * m) * badN.length ≤ goodNodes.length * 2 ^ (nCur - mLo) := by
      exact_mod_cast hr
    have hbad_mul : 2 ^ (2 * m) * (badN.length * 2 ^ mLo) ≤ 2 ^ (2 * m) * 2 ^ (n - 2 * m) := by
      calc 2 ^ (2 * m) * (badN.length * 2 ^ mLo)
          = (2 ^ (2 * m) * badN.length) * 2 ^ mLo := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ (n - nCur) * 2 ^ (nCur - mLo)) * 2 ^ mLo :=
            Nat.mul_le_mul_right _ (hnat.trans (Nat.mul_le_mul_right _ hglen))
        _ = 2 ^ n := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
        _ = 2 ^ (2 * m) * 2 ^ (n - 2 * m) := by rw [← pow_add, Nat.add_sub_of_le hp.hm_le_half]
    exact (Nat.le_of_mul_le_mul_left hbad_mul (Nat.two_pow_pos _)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hwork : roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - m) := by
    unfold roundWork
    rw [hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1' : goodNodes.length * 2 ^ (nCur - mLo) ≤ 2 ^ (n - m) := by
      calc goodNodes.length * 2 ^ (nCur - mLo)
          ≤ 2 ^ (n - nCur) * 2 ^ (nCur - mLo) := Nat.mul_le_mul_right _ hglen
        _ = 2 ^ (n - mLo) := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [mLo, n', hCnt, a] at h1' hbad_work
    omega
  exact ⟨h1, h2a, h2b, h2a ▸ hmLo_ge, h2a ▸ hmLo_le_half, h2b ▸ hlNext_le, h3,
    h2a ▸ h2b ▸ h4, h2a ▸ hlen_next, hwork⟩

/-- Initial round state built from a De Morgan formula `x`. -/
@[expose]
def talInitState (x : Σ n, Formula signature n) : RoundState :=
  ⟨⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩,
    x.1, leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)),
    [⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens)⟩], 0⟩

/-- One-round step cost expression for `shrinkRound q C_nat` at exponent `dSR`. -/
@[expose]
def talSrCost (q C_nat dSR : ℕ) (st : RoundState) : ℕ :=
  (encRoundState st).length + (roundWork q C_nat st + 1) *
    ((encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length + 1) ^ dSR

/-- Uniform invariants preserved across every iteration `t` of `shrinkRound q C_nat` starting from
`talInitState x`. -/
theorem shrinkRound_iterate_inv {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hp : TalParamsOK q C_nat x.1) (t : ℕ) :
    let n := x.1
    let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    let l0 := leafCountToks initToks
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st := (shrinkRound q C_nat)^[t] (talInitState x)
    st.env = ⟨n, table⟩ ∧
    talStop q n ≤ st.nCur ∧ st.nCur ≤ n ∧
    st.lCur ≤ l0 + 64 ∧
    st.bad + (st.good.map fun p => satCountOnVars p.vars p.toks).sum =
      satCountOnVars (List.range n) initToks ∧
    (∀ nd ∈ st.good, GoodNodeInv n st.nCur st.lCur nd) ∧
    st.good.length ≤ 2 ^ (n - st.nCur) ∧
    roundWork q C_nat st ≤ 2 * 2 ^ (n - talM q n) := by
  intro n initToks l0 table
  change TalParamsOK q C_nat n at hp
  have hinit_tok : initToks = nnfToTokens (nnfSimplify (nnfOfDeMorgan x.2)) := by
    dsimp only [initToks]
    rw [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  have hinit_l0 : l0 = (nnfSimplify (nnfOfDeMorgan x.2)).leafSize := by
    dsimp only [l0]
    rw [hinit_tok, leafCountToks_nnfToTokens]
  have hinit_good : GoodNodeInv n n l0 ⟨List.range n, initToks⟩ :=
    ⟨nnfSimplify (nnfOfDeMorgan x.2), hinit_tok, nnfSimplify_isConstOrNoConst _,
      hinit_l0.ge, List.length_range, List.nodup_range,
      fun u hu => List.mem_range.1 hu, fun i _ => List.mem_range.2 i.isLt⟩
  have hcore : ∀ k,
      let stk := (shrinkRound q C_nat)^[k] (talInitState x)
      stk.env = ⟨n, table⟩ ∧
      talStop q n ≤ stk.nCur ∧ stk.nCur ≤ n ∧
      stk.lCur ≤ l0 + 64 ∧
      stk.bad + (stk.good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range n) initToks ∧
      (∀ nd ∈ stk.good, GoodNodeInv n stk.nCur stk.lCur nd) ∧
      stk.good.length ≤ 2 ^ (n - stk.nCur) := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_, le_rfl, Nat.le_add_right _ _, by simp [talInitState, n, initToks],
        fun nd hnd => ?_, by simp [talInitState, n]⟩
      · exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hp.hstop_lt_n.le
      · simp only [Function.iterate_zero, id_eq, talInitState, List.mem_singleton] at hnd
        subst hnd
        exact hinit_good
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
      dsimp only
      rw [Function.iterate_succ_apply']
      cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[k] (talInitState x)))
      · rcases hst_eq : (shrinkRound q C_nat)^[k] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
        rw [hst_eq] at h1 h2 h3 h4 h5 h6 h7 hfl
        dsimp only at h1 h2 h3 h4 h5 h6 h7
        subst h1
        obtain ⟨a1, _, _, a4, a5, a6, a7, a8, a9, _⟩ :=
          shrinkRound_active_step hq hC1 hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
        exact ⟨a1, a4, a5.trans ((Nat.div_le_self _ _).trans h3), a6, a7.trans h5, a8, a9⟩
      · rw [shrinkRound, ite_eq_left hfl]
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcore t
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[t] (talInitState x)))
  · rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl
    dsimp only at h1 h3 h4 h6 h7
    subst h1
    exact (shrinkRound_active_step hq hC1 hC hp nCur lCur bc gds h3 h4 h6 h7 hfl).2.2.2.2.2.2.2.2.2
  · unfold roundWork
    rw [hfl]
    simp

/-- Active-round geometric decay of `nCur` and `lCur` across `t` active iterations of
`shrinkRound q C_nat`. -/
theorem shrinkRound_active_decay {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hp : TalParamsOK q C_nat x.1) (t : ℕ)
    (hall : ∀ s < t,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    let n := x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
    let st := (shrinkRound q C_nat)^[t] (talInitState x)
    (2 * 2 ^ talA n) ^ t * st.nCur ≤ n ∧
    (2 : ℝ) ^ t * (n : ℝ) ≤ (5 * (2 ^ talA n : ℝ)) ^ t * (st.nCur : ℝ) ∧
    (st.lCur : ℝ) ≤ α ^ t * (l0 : ℝ) + 64 := by
  intro n l0 α
  change TalParamsOK q C_nat n at hp
  obtain ⟨_, _, _, _, hstop_ge200⟩ := hp.stop_bounds
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, talInitState, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  | succ t ih =>
    obtain ⟨b1, b2, b3⟩ := ih fun s hs => hall s (by omega)
    have hfl := hall t (Nat.lt_succ_self t)
    obtain ⟨h1, _, h3, h4, _, h6, h7, _⟩ := shrinkRound_iterate_inv hq hC1 hC x hp t
    dsimp only
    rw [Function.iterate_succ_apply']
    rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl b1 b2 b3
    dsimp only at h1 h3 h4 h6 h7 b1 b2 b3
    subst h1
    obtain ⟨_, hn_eq, hl_eq, _, _, _, _, _, _, _⟩ :=
      shrinkRound_active_step hq hC1 hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
    rw [hn_eq, hl_eq]
    have hnCur_ge : 8 * 2 ^ talA n * talStop q n ≤ nCur := by
      by_contra hlt
      have ht : roundStopFlag q (roundHdr ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩,
          nCur, lCur, gds, bc⟩) = true := by
        unfold roundStopFlag roundHdr
        simp [show nCur < 8 * 2 ^ talA n * talStop q n by omega]
      rw [ht] at hfl
      cases hfl
    refine ⟨?_, ?_, ?_⟩
    · have hstep : (2 * 2 ^ talA n) * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) ≤ nCur :=
        (Nat.mul_comm _ _ ▸ Nat.div_mul_le_self (nCur - nCur / 10) _).trans (Nat.sub_le _ _)
      calc (2 * 2 ^ talA n) ^ (t + 1) * ((nCur - nCur / 10) / (2 * 2 ^ talA n))
          = (2 * 2 ^ talA n) ^ t *
            ((2 * 2 ^ talA n) * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) := by
              rw [pow_succ]
              ring
        _ ≤ (2 * 2 ^ talA n) ^ t * nCur := Nat.mul_le_mul_left _ hstep
        _ ≤ n := b1
    · have hstep_nat : 2 * nCur ≤ 5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) := by
        have hlt := Nat.lt_mul_div_succ (nCur - nCur / 10) (show 0 < 2 * 2 ^ talA n by positivity)
        have h20 : 20 * 2 ^ talA n ≤ nCur := by
          have := Nat.mul_le_mul_left (8 * 2 ^ talA n) hstop_ge200
          linarith
        have hlt10 := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 10)
        have h2 : 10 * (2 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n) + 1)) =
            4 * (5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) + 20 * 2 ^ talA n := by
          ring
        omega
      have hstep_r : (2 : ℝ) * (nCur : ℝ) ≤
          (5 * (2 ^ talA n : ℝ)) * (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ) := by
        exact_mod_cast hstep_nat
      calc (2 : ℝ) ^ (t + 1) * (n : ℝ)
          = 2 * ((2 : ℝ) ^ t * (n : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (5 * (2 ^ talA n : ℝ)) ^ t * (2 * (nCur : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (5 * (2 ^ talA n : ℝ)) ^ (t + 1) *
            (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hstep_r
              (by positivity : 0 ≤ (5 * (2 ^ talA n : ℝ)) ^ t)
            rw [pow_succ]
            linarith
    · have hdiv_r : (((3 * C_nat * lCur) /
          2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℕ) : ℝ) ≤
          (3 * (C_nat : ℝ) * (lCur : ℝ)) /
          (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) :=
        (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self _ _)
      have hstep_l : ((2 * ((3 * C_nat * lCur) /
          2 ^ (2 * talA n - (talA n / (2 * q) + 1)) + 16) : ℕ) : ℝ) ≤
          α * (lCur : ℝ) + 32 := by
        push_cast
        have hring : 2 * ((3 * (C_nat : ℝ) * (lCur : ℝ)) /
            (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)) = α * (lCur : ℝ) := by
          dsimp only [α]
          ring
        linarith
      have hα_nn : 0 ≤ α := by
        dsimp only [α]
        positivity
      calc ((2 * ((3 * C_nat * lCur) /
            2 ^ (2 * talA n - (talA n / (2 * q) + 1)) + 16) : ℕ) : ℝ)
          ≤ α * (lCur : ℝ) + 32 := hstep_l
        _ ≤ α * (α ^ t * (l0 : ℝ) + 64) + 32 := by linarith [mul_le_mul_of_nonneg_left b3 hα_nn]
        _ = α ^ (t + 1) * (l0 : ℝ) + (64 * α + 32) := by rw [pow_succ]; ring
        _ ≤ α ^ (t + 1) * (l0 : ℝ) + 64 := by linarith [hp.halpha]

/-- At the first stopping round `T` of `shrinkRound q C_nat`, the surviving leaf-size bound
`lCur` is at most `Nat.nthRoot q (x.1 ^ (q - 10))`. -/
theorem shrinkRound_halting_leaf_bound {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) (T : ℕ)
    (hT_stop : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[T] (talInitState x))) = true)
    (hT_min : ∀ s < T,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    ((shrinkRound q C_nat)^[T] (talInitState x)).lCur ≤ Nat.nthRoot q (x.1 ^ (q - 10)) := by
  set n := x.1
  set l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
  set α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
  set stT := (shrinkRound q C_nat)^[T] (talInitState x)
  change TalParamsOK q C_nat n at hp
  obtain ⟨_, ha1, _, _, hstop_ge200⟩ := hp.stop_bounds
  obtain ⟨hinv1, hinv2, _, _, _, _, _, _⟩ := shrinkRound_iterate_inv hq hC1 hC x hp T
  obtain ⟨hB1, hB2, hB3⟩ := shrinkRound_active_decay hq hC1 hC x hp T hT_min
  change stT.env = ⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩ at hinv1
  change talStop q n ≤ stT.nCur at hinv2
  change (2 * 2 ^ talA n) ^ T * stT.nCur ≤ n at hB1
  change (2 : ℝ) ^ T * (n : ℝ) ≤ (5 * (2 ^ talA n : ℝ)) ^ T * (stT.nCur : ℝ) at hB2
  change (stT.lCur : ℝ) ≤ α ^ T * (l0 : ℝ) + 64 at hB3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := hp.hn16
    positivity
  have hq17r : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnT_lt : stT.nCur < 8 * 2 ^ talA n * talStop q n := by
    have hge20 : ¬(stT.nCur < 20) := by omega
    have hn_stT : stT.env.n = n := congrArg RoundEnv.n hinv1
    change (decide (stT.nCur < 8 * 2 ^ talA stT.env.n * talStop q stT.env.n) ||
        decide (stT.nCur < 20)) = true at hT_stop
    rw [hn_stT] at hT_stop
    simp only [hge20, decide_false, Bool.or_false, decide_eq_true_eq] at hT_stop
    exact hT_stop
  have h2aT_le_n : (2 ^ talA n) ^ T ≤ n :=
    ((Nat.pow_le_pow_left (by omega) T).trans (Nat.le_mul_of_pos_right _ (by omega))).trans hB1
  have h84T : ((84 * C_nat : ℝ)) ^ T ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) := by
    have hnat : ((84 * C_nat) ^ T) ^ (4 * q) ≤ n := by
      calc ((84 * C_nat) ^ T) ^ (4 * q)
          ≤ ((2 ^ (talA n / (4 * q))) ^ T) ^ (4 * q) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hp.h84C T) (4 * q)
        _ = (2 ^ (4 * q * (talA n / (4 * q)))) ^ T := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, show talA n / (4 * q) * (T * (4 * q)) =
              4 * q * (talA n / (4 * q)) * T by ring]
        _ ≤ (2 ^ talA n) ^ T :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)) T
        _ ≤ n := h2aT_le_n
    have hr : (((84 * C_nat : ℝ) ^ T) ^ (4 * q)) ≤ (n : ℝ) := by exact_mod_cast hnat
    have h4q_pos : (0 : ℝ) < 4 * (q : ℝ) := by positivity
    calc (84 * (C_nat : ℝ)) ^ T
        = (((84 * (C_nat : ℝ)) ^ T) ^ ((4 * q : ℕ) : ℝ)) ^ ((1 : ℝ) / (4 * (q : ℝ))) := by
            rw [← Real.rpow_mul (by positivity)]
            push_cast
            rw [mul_one_div_cancel h4q_pos.ne', Real.rpow_one]
      _ = (((84 * (C_nat : ℝ)) ^ T) ^ (4 * q)) ^ ((1 : ℝ) / (4 * (q : ℝ))) := by
            rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hr (by positivity)
  have hl0_rpow : (l0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) - 16 / (q : ℝ)) := by
    have hl0_le : l0 ≤ x.2.leafSize := by
      dsimp only [l0]
      rw [formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens]
      exact (leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le
    have hr : (l0 : ℝ) ^ q ≤ (n : ℝ) ^ (3 * q - 16) := by
      exact_mod_cast (Nat.pow_le_pow_left hl0_le q).trans hguard
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    calc (l0 : ℝ) = ((l0 : ℝ) ^ q) ^ ((1 : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_one_div_cancel hqpos.ne', Real.rpow_one]
      _ ≤ ((n : ℝ) ^ (3 * q - 16)) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hr (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) - 16 / (q : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 16 ≤ 3 * q)]
          push_cast
          congr 1
          field_simp
  set γ : ℝ := (2 : ℝ) - 1 / (2 * (q : ℝ))
  have hγ_nn : 0 ≤ γ := by
    have : (1 : ℝ) / (2 * (q : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    dsimp only [γ]
    linarith
  have hγ_le2 : γ ≤ 2 := by
    have : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) := by positivity
    dsimp only [γ]
    linarith
  have hαT : α ^ T ≤ (84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ := by
    have h2e_ge : (1 / 2 : ℝ) * (2 ^ talA n : ℝ) ^ γ ≤
        (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) := by
      have hsub : talA n / (2 * q) + 1 ≤ 2 * talA n := by
        have := Nat.div_le_self (talA n) (2 * q)
        omega
      have hexp : (talA n : ℝ) * γ - 1 ≤ ((2 * talA n - (talA n / (2 * q) + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsub]
        push_cast
        have hdiv : ((talA n / (2 * q) : ℕ) : ℝ) ≤ (talA n : ℝ) / (2 * (q : ℝ)) :=
          (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self _ _)
        have hring : (talA n : ℝ) * γ = 2 * (talA n : ℝ) - (talA n : ℝ) / (2 * (q : ℝ)) := by
          dsimp only [γ]
          ring
        linarith
      calc (1 / 2 : ℝ) * (2 ^ talA n : ℝ) ^ γ
          = (2 : ℝ) ^ ((talA n : ℝ) * γ - 1) := by
              rw [← Real.rpow_natCast (2 : ℝ) (talA n), ← Real.rpow_mul (by norm_num),
                one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
              congr 1
              ring
        _ ≤ (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_natCast _ _)
    have hα_le1 : α ≤ (12 * (C_nat : ℝ)) / (2 ^ talA n : ℝ) ^ γ := by
      dsimp only [α]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h2e_ge (by positivity : (0 : ℝ) ≤ 12 * (C_nat : ℝ))]
    have hαT1 : α ^ T ≤ (12 * (C_nat : ℝ)) ^ T / ((2 ^ talA n : ℝ) ^ T) ^ γ := by
      calc α ^ T ≤ (12 * (C_nat : ℝ)) ^ T / ((2 ^ talA n : ℝ) ^ γ) ^ T :=
            (pow_le_pow_left₀ (by dsimp only [α]; positivity) hα_le1 T).trans_eq (div_pow _ _ _)
        _ = (12 * (C_nat : ℝ)) ^ T / ((2 ^ talA n : ℝ) ^ T) ^ γ := by
            congr 1
            rw [← Real.rpow_natCast ((2 ^ talA n : ℝ) ^ γ), ← Real.rpow_natCast (2 ^ talA n : ℝ),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    have hnT_pos : (0 : ℝ) < (stT.nCur : ℝ) := by exact_mod_cast (by omega : 0 < stT.nCur)
    have hratio : ((n : ℝ) / (stT.nCur : ℝ)) / ((5 / 2 : ℝ) ^ T) ≤ (2 ^ talA n : ℝ) ^ T := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ hnT_pos, div_pow]
      rw [mul_pow] at hB2
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ T)).2 (by linarith :
        (n : ℝ) * (2 : ℝ) ^ T ≤ (5 : ℝ) ^ T * (2 ^ talA n : ℝ) ^ T * (stT.nCur : ℝ))
      linarith [show (5 : ℝ) ^ T * (2 ^ talA n : ℝ) ^ T * (stT.nCur : ℝ) / (2 : ℝ) ^ T =
        (2 ^ talA n : ℝ) ^ T * ((5 : ℝ) ^ T / (2 : ℝ) ^ T) * (stT.nCur : ℝ) by ring]
    have hpow_ge : ((n : ℝ) / (stT.nCur : ℝ)) ^ γ / ((5 / 2 : ℝ) ^ T) ^ 2 ≤
        ((2 ^ talA n : ℝ) ^ T) ^ γ := by
      have h52_le : ((5 / 2 : ℝ) ^ T) ^ γ ≤ ((5 / 2 : ℝ) ^ T) ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hγ_le2).trans_eq
          (Real.rpow_natCast _ 2)
      calc ((n : ℝ) / (stT.nCur : ℝ)) ^ γ / ((5 / 2 : ℝ) ^ T) ^ 2
          ≤ (((n : ℝ) / (stT.nCur : ℝ)) / ((5 / 2 : ℝ) ^ T)) ^ γ :=
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h52_le).trans_eq
              (Real.div_rpow (by positivity) (by positivity) γ).symm
        _ ≤ ((2 ^ talA n : ℝ) ^ T) ^ γ := Real.rpow_le_rpow (by positivity) hratio hγ_nn
    have hinv_ratio : (1 : ℝ) / ((n : ℝ) / (stT.nCur : ℝ)) ^ γ =
        ((stT.nCur : ℝ) / (n : ℝ)) ^ γ := by
      rw [Real.div_rpow hn_pos.le hnT_pos.le, Real.div_rpow hnT_pos.le hn_pos.le]
      field_simp
    calc α ^ T ≤ (12 * (C_nat : ℝ)) ^ T /
          (((n : ℝ) / (stT.nCur : ℝ)) ^ γ / ((5 / 2 : ℝ) ^ T) ^ 2) :=
          hαT1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge)
      _ = (12 * (C_nat : ℝ) * (25 / 4 : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ := by
          rw [← hinv_ratio, show ((5 / 2 : ℝ) ^ T) ^ 2 = (25 / 4 : ℝ) ^ T by
            rw [← pow_mul, Nat.mul_comm T 2, pow_mul]
            congr 1
            norm_num, div_div_eq_mul_div, ← mul_one_div, ← mul_pow]
      _ ≤ (84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) T)
            (by positivity)
  have hprod_rpow : α ^ T * (l0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))) := by
    have hnT_r : (stT.nCur : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * (q : ℝ))) :=
      (by exact_mod_cast hnT_lt.le : (stT.nCur : ℝ) ≤
        ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ)).trans hp.hstop_rpow
    have hquot : (stT.nCur : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * (q : ℝ)) - 1) := by
      rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne']
      exact hnT_r.trans_eq (by congr 1; ring)
    have hquot_pow : ((stT.nCur : ℝ) / (n : ℝ)) ^ γ ≤
        (n : ℝ) ^ (((9 : ℝ) / (4 * (q : ℝ)) - 1) * γ) :=
      (Real.rpow_le_rpow (by positivity) hquot hγ_nn).trans_eq (Real.rpow_mul hn_pos.le _ _).symm
    have hexp_le : (1 : ℝ) / (4 * (q : ℝ)) + ((9 : ℝ) / (4 * (q : ℝ)) - 1) * γ +
        ((3 : ℝ) - 16 / (q : ℝ)) ≤ (1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ)) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      have hdiff : (1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ)) -
          ((1 : ℝ) / (4 * (q : ℝ)) + ((9 : ℝ) / (4 * (q : ℝ)) - 1) * γ +
            ((3 : ℝ) - 16 / (q : ℝ))) = 9 / (8 * (q : ℝ) ^ 2) := by
        dsimp only [γ]
        field_simp
        ring
      have hpos : (0 : ℝ) ≤ 9 / (8 * (q : ℝ) ^ 2) := by positivity
      linarith
    calc α ^ T * (l0 : ℝ)
        ≤ ((84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ) * (l0 : ℝ) :=
          mul_le_mul_of_nonneg_right hαT (Nat.cast_nonneg _)
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) *
            (n : ℝ) ^ (((9 : ℝ) / (4 * (q : ℝ)) - 1) * γ)) *
            (n : ℝ) ^ ((3 : ℝ) - 16 / (q : ℝ)) :=
          mul_le_mul (mul_le_mul h84T hquot_pow (by positivity) (by positivity))
            hl0_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ)) + ((9 : ℝ) / (4 * (q : ℝ)) - 1) * γ +
            ((3 : ℝ) - 16 / (q : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := hp.hn16; omega : 1 ≤ n))
            hexp_le
  have hfin : (stT.lCur : ℝ) ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ) := by
    linarith [hB3, hprod_rpow, hp.hmargin]
  exact_mod_cast hfin

/-- Full multi-round trajectory theorem for `shrinkRound q C_nat` on any subcubic formula
`x : Σ n, Formula signature n` with `TalParamsOK q C_nat x.1`. -/
theorem shrinkRound_trajectory {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) :
    let n := x.1
    let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    let l0 := leafCountToks initToks
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st : ℕ → RoundState := fun t => (shrinkRound q C_nat)^[t] (talInitState x)
    let T_max := Nat.log 2 (n + 4)
    let m := talM q n
    let bKey := (2 * (l0 + 64) + 1) * (2 * (n.size + 11) + 1) + 2
    (∀ t,
      (st t).env = ⟨n, table⟩ ∧
      talStop q n ≤ (st t).nCur ∧ (st t).nCur ≤ n ∧
      (st t).lCur ≤ l0 + 64 ∧
      (st t).bad + ((st t).good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range n) initToks ∧
      (∀ nd ∈ (st t).good, GoodNodeInv n (st t).nCur (st t).lCur nd) ∧
      (st t).good.length ≤ 2 ^ (n - (st t).nCur) ∧
      roundWork q C_nat (st t) ≤ 2 * 2 ^ (n - m)) ∧
    ((st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) ∧
      (talFinalUniq m bKey (st T_max)).length * 2 ^ m ≤ 2 ^ (n - m)) := by
  intro n initToks l0 table st T_max m bKey
  change TalParamsOK q C_nat n at hp
  obtain ⟨_, ha1, _, hm_le_stop, hstop_ge200⟩ := hp.stop_bounds
  have hpartA := fun t => shrinkRound_iterate_inv hq hC1 hC x hp t
  have hex_stop : ∃ T ≤ T_max, roundStopFlag q (roundHdr (st T)) = true := by
    by_contra hno
    push Not at hno
    have h1 : (2 * 2 ^ talA n) ^ T_max * (st T_max).nCur ≤ n :=
      (shrinkRound_active_decay hq hC1 hC x hp T_max fun s hs =>
        Bool.eq_false_iff.2 (hno s hs.le)).1
    have h2 : 1 ≤ (st T_max).nCur := by
      have : talStop q n ≤ (st T_max).nCur := (hpartA T_max).2.1
      omega
    have h4 : 4 ≤ 2 * 2 ^ talA n := by
      have : 2 ≤ 2 ^ talA n := Nat.le_self_pow (by omega) 2
      omega
    have hpow : 4 ^ T_max ≤ n :=
      ((Nat.mul_one _).symm.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) h2)).trans h1
    have hlt : n + 4 < 2 ^ (T_max + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 4)
    have h2T : 4 ≤ 2 ^ T_max :=
      Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show 2 ≤ T_max from
          Nat.le_log_of_pow_le (show 1 < 2 by decide) (Nat.le_add_left 4 n))
    have hsq : 4 ^ T_max = 2 ^ T_max * 2 ^ T_max := by rw [← Nat.mul_pow]
    rw [pow_succ] at hlt
    nlinarith only [hpow, hlt, h2T, hsq]
  classical
  let T := Nat.find hex_stop
  have hT_le : T ≤ T_max := (Nat.find_spec hex_stop).1
  have hT_stop : roundStopFlag q (roundHdr (st T)) = true := (Nat.find_spec hex_stop).2
  have hT_min : ∀ s < T, roundStopFlag q (roundHdr (st s)) = false := fun s hs =>
    Bool.eq_false_iff.2 fun ht => Nat.find_min hex_stop hs ⟨hs.le.trans hT_le, ht⟩
  have hst_frozen : ∀ k, st (T + k) = st T := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, show st (T + k + 1) = shrinkRound q C_nat (st (T + k)) from
        Function.iterate_succ_apply' .., ih, shrinkRound, ite_eq_left hT_stop]
  have hst_Tmax : st T_max = st T := by rw [← Nat.add_sub_of_le hT_le, hst_frozen]
  have hlT_le : (st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) :=
    hst_Tmax ▸ shrinkRound_halting_leaf_bound hq hC1 hC x hguard hp T hT_stop hT_min
  refine ⟨hpartA, hlT_le, ?_⟩
  obtain ⟨_, hstopT, _, hlT_64, _, hgoodT, _, _⟩ := hpartA T_max
  change talStop q n ≤ (st T_max).nCur at hstopT
  change (st T_max).lCur ≤ l0 + 64 at hlT_64
  change ∀ nd ∈ (st T_max).good, GoodNodeInv n (st T_max).nCur (st T_max).lCur nd at hgoodT
  have hbKey_gt : (2 * (st T_max).lCur + 1) * (2 * (m.size + 11) + 1) < bKey := by
    have hm_sz : m.size ≤ n.size :=
      Nat.size_le_size ((Nat.le_mul_of_pos_left m (by decide)).trans hp.hm_le_half)
    have h1 := Nat.mul_le_mul (show 2 * (st T_max).lCur + 1 ≤ 2 * (l0 + 64) + 1 by omega)
      (show 2 * (m.size + 11) + 1 ≤ 2 * (n.size + 11) + 1 by omega)
    dsimp only [bKey]
    omega
  have hcard := talFinalUniq_length_le (n := n) (nT := (st T_max).nCur) (lT := (st T_max).lCur)
    (m := m) (bKey := bKey) rfl (hm_le_stop.trans hstopT) hgoodT hbKey_gt
  calc (talFinalUniq m bKey (st T_max)).length * 2 ^ m
      ≤ (2 * m + 5) ^ (2 * (st T_max).lCur + 1) * 2 ^ m := Nat.mul_le_mul_right _ hcard
    _ ≤ (2 * m + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ 2 ^ (n - m) := hp.hdedup

private theorem satCountOnVars_init_eq (x : Σ n, Formula signature n) :
    satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) =
      #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  have h1 := two_pow_mul_satCountOnVars (List.range x.1) (nnfSimplify (nnfOfDeMorgan x.2))
    List.nodup_range (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
  simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
  rw [h1]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_nnfSimplify, eval_nnfOfDeMorgan]

/-- Exact correctness of `talSharpSAT` on all formulas satisfying `subcubicFormulaGuard`. -/
theorem talSharpSAT_eq_satCount {q C_nat N₀ : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : ∀ n ≥ N₀, TalParamsOK q C_nat n)
    (x : Σ n, Formula signature n) (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)) :
    talSharpSAT q C_nat N₀ x = #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  unfold talSharpSAT
  have hgb : talGuardBool q x = true := (talGuardBool_eq_leafSize q x).2 ⟨hq, hguard⟩
  rw [hgb]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt
  · rw [bruteForceWeighted_eq x.1 _ fun q hq' => by
      simp only [List.mem_singleton] at hq'
      subst hq'
      simp]
    simpa using satCountOnVars_init_eq x
  · have hp := hN₀ x.1 (by omega)
    obtain ⟨_, hstopT, _, _, hsumT, hgoodT, _, _⟩ :=
      (shrinkRound_trajectory hq hC1 hC x hguard hp).1 (Nat.log 2 (x.1 + 4))
    dsimp only [talInitState] at hstopT hsumT hgoodT
    rw [talFinalStage_eq rfl (hp.stop_bounds.2.2.2.1.trans hstopT) hgoodT, hsumT,
      satCountOnVars_init_eq]

/-- Upper bound `talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1` on every instance `x` (including unguarded
inputs where `talSharpSAT` returns `0`). -/
theorem talSharpSAT_le_two_pow {q C_nat N₀ : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : ∀ n ≥ N₀, TalParamsOK q C_nat n) (x : Σ n, Formula signature n) :
    talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1 := by
  by_cases hg : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)
  · rw [talSharpSAT_eq_satCount hq hC1 hC hN₀ x hg]
    calc #{a : BitString x.1 | x.2.eval interpretation a = true}
        ≤ Fintype.card (BitString x.1) := Finset.card_le_univ _
      _ = 2 ^ x.1 := by simp [BitString]
  · have hgb : talGuardBool q x = false :=
      Bool.eq_false_iff.2 fun ht => hg ((talGuardBool_eq_leafSize q x).1 ht).2
    unfold talSharpSAT; rw [hgb]; simp

private theorem length_encFormulaNode_of_good {n nCur lCur : ℕ} {nd : FormulaNode}
    (h : GoodNodeInv n nCur lCur nd) :
    (encFormulaNode nd).length ≤ 64 * (n + lCur + 2) ^ 2 := by
  obtain ⟨H, htok, hcf, hHL, hlen, hnd, hlt, _⟩ := h
  have hv_enc : (encList encNat nd.vars).length ≤ nCur * (2 * n.size + 1) := by
    refine (length_encList_le encNat nd.vars (b := n.size) fun u hu => ?_).trans
      (by rw [hlen])
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (hlt u hu).le
  have htok_len : nd.toks.length ≤ 2 * lCur + 1 := by
    rw [htok]
    rcases hcf with ⟨c, rfl⟩ | hcf'
    · cases c <;> simp [nnfToTokens]
    · have := length_nnfToTokens_of_noConst hcf'; omega
  have htok_el : ∀ t ∈ nd.toks, (encNnfTok t).length ≤ 11 + n.size := fun t ht => by
    rw [htok] at ht
    rw [length_encNnfTok]
    rcases mem_nnfToTokens_cases ht with ⟨i, _, htg, hvi⟩ | ⟨htg, hvi⟩
    · have hi : i.val.size ≤ n.size := Nat.size_le_size i.isLt.le
      rcases htg with h | h <;> simp only [h, hvi] <;> omega
    · rcases htg with h | h | h | h <;> simp only [h, hvi, Nat.size_zero] <;> omega
  have ht_enc : (encNnfToks nd.toks).length ≤ (2 * lCur + 1) * (2 * (11 + n.size) + 1) :=
    (length_encList_le encNnfTok nd.toks (b := 11 + n.size) htok_el).trans
      (Nat.mul_le_mul_right _ htok_len)
  have hnCur_le : nCur ≤ n := by
    have hsub : nd.vars.toFinset ⊆ Finset.range n := fun u hu =>
      Finset.mem_range.2 (hlt u (List.mem_toFinset.1 hu))
    rw [← hlen, ← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hns : n.size ≤ n := Nat.size_le_self n
  rw [encFormulaNode_apply, encFormulaNodeFields, length_encProd]
  nlinarith only [hv_enc, ht_enc, hnCur_le, hns]

private theorem mul_listMax_le {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, c * f a ≤ B) : c * listMax f l ≤ B := by
  induction l with
  | nil => simp [listMax]
  | cons a xs ih =>
    rcases max_choice (f a) (listMax f xs) with hmax | hmax
    · simp only [listMax, List.map_cons, List.foldr_cons] at hmax ⊢
      rw [hmax]
      exact h a (List.mem_cons_self ..)
    · simp only [listMax, List.map_cons, List.foldr_cons] at hmax ⊢
      rw [hmax]
      exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem leafCountToks_init_le_length_encDeMorganFormula (x : Σ n, Formula signature n) :
    leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤
      (encDeMorganFormula x).length := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens]
  have := (le_length_encDeMorganFormula x).2
  exact ((leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le).trans (by omega)

private theorem length_encRoundHdr_eq (st : RoundState) :
    (encRoundHdr (roundHdr st)).length =
      2 * (encRoundEnv st.env).length + 1 +
        (2 * (encUnary st.nCur).length + 1 + (encUnary st.lCur).length) := by
  simp only [encRoundHdr_apply, encRoundHdrFields, roundHdr, length_encProd]

private theorem talPoly_mul_pow_le {L C0 D0 E e X d : ℕ} (he : D0 * E + 1 ≤ e) (hd : d ≤ E)
    (hC0 : 1 ≤ C0) (hX : X ≤ 100 * C0 * (L + 1) ^ D0) :
    (L + 1) * X ^ d ≤ (100 * C0) ^ E * (L + 1) ^ e := by
  have h1 := Nat.pow_le_pow_left hX d
  rw [Nat.mul_pow, ← pow_mul] at h1
  have h2 : X ^ d ≤ (100 * C0) ^ E * (L + 1) ^ (D0 * E) :=
    h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left D0 hd)))
  calc (L + 1) * X ^ d ≤ (L + 1) * ((100 * C0) ^ E * (L + 1) ^ (D0 * E)) :=
        Nat.mul_le_mul_left _ h2
    _ = (100 * C0) ^ E * (L + 1) ^ (D0 * E + 1) := by rw [pow_succ]; ring
    _ ≤ (100 * C0) ^ E * (L + 1) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he)

/-- Per-iteration encoding-length and `talSrCost` domination bounds along
`(shrinkRound q C_nat)^[k]` starting from `talInitState x`. -/
theorem talSrCost_iterate_bounds {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hp : TalParamsOK q C_nat x.1)
    {C0 D0 E e K dSR : ℕ} (hC0 : 300000 ≤ C0) (hD0 : 3 ≤ D0) (hE : 4 ≤ E) (hdSR : dSR ≤ E)
    (he : D0 * E + 1 ≤ e) (hK : (100 * C0) ^ E ≤ K)
    (htab : (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      C0 * ((encDeMorganFormula x).length + 1) ^ D0) (k : ℕ) :
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let stk := (shrinkRound q C_nat)^[k] (talInitState x)
    (encRoundHdr (roundHdr stk)).length ≤ 5 * C0 * (L + 1) ^ D0 ∧
    listMax (fun r => (encFormulaNode r).length) stk.good ≤ C0 * (L + 1) ^ D0 ∧
    stk.good.length.size ≤ L + 1 ∧
    (encNat stk.bad).length ≤ L + 1 ∧
    (L + 1) * (encRoundState stk).length ≤ 16 * P ∧
    (L + 1) * talSrCost q C_nat dSR stk ≤ 24 * P := by
  intro L P stk
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hl0_le_L : leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤ L :=
    leafCountToks_init_le_length_encDeMorganFormula x
  set m := talM q x.1
  have hm_le_stop : m ≤ talStop q x.1 := hp.stop_bounds.2.2.2.1
  have hroot_le_m : Nat.nthRoot q x.1 ≤ m := by
    dsimp only [m]
    unfold talM
    exact (Nat.mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ hp.hm1).trans_eq (sq _).symm)
  have h2m_le : 2 ^ (x.1 - m) ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hL1_D0 : L + 1 ≤ (L + 1) ^ D0 := Nat.le_self_pow (by omega) _
  have h1_D0 : 1 ≤ (L + 1) ^ D0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2pos : 1 ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) := Nat.one_le_two_pow
  have h2pow_mul_L : ∀ {A d : ℕ}, A ≤ 100 * C0 * (L + 1) ^ D0 → d ≤ E →
      (L + 1) * ((2 ^ (x.1 - m) + 1) * A ^ d) ≤ 2 * P := fun {A d} hA' hd => by
    have h1 := talPoly_mul_pow_le he hd (by omega) hA'
    calc (L + 1) * ((2 ^ (x.1 - m) + 1) * A ^ d)
        = (2 ^ (x.1 - m) + 1) * ((L + 1) * A ^ d) := by ring
      _ ≤ (2 * 2 ^ (x.1 - Nat.nthRoot q x.1)) * ((100 * C0) ^ E * (L + 1) ^ e) :=
          Nat.mul_le_mul (by omega) h1
      _ = 2 * ((100 * C0) ^ E * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)) := by ring
      _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hK)
  have hpowP_L : ∀ {X : ℕ}, X ≤ 100 * C0 * (L + 1) ^ D0 → (L + 1) * X ≤ P := fun {X} hX => by
    have h1 := talPoly_mul_pow_le he (show 1 ≤ E by omega) (by omega) hX
    rw [pow_one] at h1
    exact h1.trans ((Nat.mul_le_mul_right _ hK).trans
      (Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ h2pos)))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shrinkRound_iterate_inv hq hC1 hC x hp k
  change stk.env = ⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩ at h1
  change talStop q x.1 ≤ stk.nCur at h2
  change stk.nCur ≤ x.1 at h3
  change stk.lCur ≤ leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64 at h4
  change stk.bad + (stk.good.map fun nd => satCountOnVars nd.vars nd.toks).sum =
    satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) at h5
  change ∀ nd ∈ stk.good, GoodNodeInv x.1 stk.nCur stk.lCur nd at h6
  change stk.good.length ≤ 2 ^ (x.1 - stk.nCur) at h7
  change roundWork q C_nat stk ≤ 2 * 2 ^ (x.1 - m) at h8
  have hstk_hdr : (encRoundHdr (roundHdr stk)).length ≤ 5 * C0 * (L + 1) ^ D0 := by
    have hp1 := length_encRoundHdr_eq stk
    have hp2 : (encRoundEnv stk.env).length =
        2 * (encUnary stk.env.n).length + 1 +
          (encList encMinNnfEntry stk.env.table).length := by
      simp only [encRoundEnv_apply, encRoundEnvFields, length_encProd]
    rw [congrArg RoundEnv.n h1, congrArg RoundEnv.table h1] at hp2
    simp only [encUnary_apply, List.length_replicate] at hp1 hp2
    have hbase : 6 * x.1 +
        2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 10 ≤
        C0 * (L + 1) ^ D0 :=
      ((show _ ≤ 200 * (L + 1) by omega).trans (Nat.mul_le_mul_left 200 hL1_D0)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have h5m : 5 * C0 * (L + 1) ^ D0 = 2 * (C0 * (L + 1) ^ D0) + 3 * (C0 * (L + 1) ^ D0) := by
      ring
    change (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      C0 * (L + 1) ^ D0 at htab
    omega
  have hstk_max : listMax (fun r => (encFormulaNode r).length) stk.good ≤ C0 * (L + 1) ^ D0 := by
    refine listMax_le fun nd hnd => (length_encFormulaNode_of_good (h6 nd hnd)).trans ?_
    have h2' : 64 * (x.1 + stk.lCur + 2) ^ 2 ≤ 278784 * (L + 1) ^ 2 := by
      calc 64 * (x.1 + stk.lCur + 2) ^ 2
          ≤ 64 * (66 * (L + 1)) ^ 2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2)
        _ = 278784 * (L + 1) ^ 2 := by ring
    exact (h2'.trans (Nat.mul_le_mul_left 278784
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans (Nat.mul_le_mul_right _ (by omega))
  have hstk_len2m : stk.good.length ≤ 2 ^ (x.1 - m) :=
    h7.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hstk_sz : stk.good.length.size ≤ L + 1 :=
    (Nat.size_le.2 (hstk_len2m.trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega : x.1 - m < x.1 + 1)))).trans (by omega)
  have hstk_bad : (encNat stk.bad).length ≤ L + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsat_le : satCountOnVars (List.range x.1)
        (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤ 2 ^ x.1 := by
      rw [satCountOnVars_init_eq]
      exact (Finset.card_le_univ _).trans_eq (by simp [BitString])
    exact (Nat.size_le.2 (((by omega : stk.bad ≤ _).trans hsat_le).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))).trans (by omega)
  have hbig_arg : (encRoundHdr (roundHdr stk)).length +
      listMax (fun r => (encFormulaNode r).length) stk.good +
      stk.good.length.size + (encNat stk.bad).length + 1 ≤ 100 * C0 * (L + 1) ^ D0 := by
    have hL_C0 : 2 * (L + 1) + 1 ≤ C0 * (L + 1) ^ D0 :=
      ((show 2 * (L + 1) + 1 ≤ 3 * (L + 1) by omega).trans
        (Nat.mul_le_mul_left 3 hL1_D0)).trans (Nat.mul_le_mul_right _ (by omega))
    have h100 : 100 * C0 * (L + 1) ^ D0 =
        5 * C0 * (L + 1) ^ D0 + 2 * (C0 * (L + 1) ^ D0) + 93 * C0 * (L + 1) ^ D0 := by ring
    omega
  have hstk_enc_L : (L + 1) * (encRoundState stk).length ≤ 16 * P := by
    have hgood_enc : (L + 1) * (encList encFormulaNode stk.good).length ≤ 2 * P := by
      have h1' := (length_encList_le encFormulaNode stk.good (b := C0 * (L + 1) ^ D0)
        fun nd hnd => (le_listMax (f := fun r => (encFormulaNode r).length) hnd).trans
          hstk_max).trans (Nat.mul_le_mul_right _ hstk_len2m)
      have h2B : 2 * (C0 * (L + 1) ^ D0) + 1 ≤ 100 * C0 * (L + 1) ^ D0 := by
        have hpos : 1 ≤ C0 * (L + 1) ^ D0 := Nat.mul_pos (by omega) h1_D0
        have : 100 * C0 * (L + 1) ^ D0 = 2 * (C0 * (L + 1) ^ D0) + 98 * (C0 * (L + 1) ^ D0) := by
          ring
        omega
      have h3' := h2pow_mul_L h2B (show 1 ≤ E by omega)
      rw [pow_one] at h3'
      exact (Nat.mul_le_mul_left (L + 1) (h1'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))).trans
        h3'
    have hp_st : (encRoundState stk).length =
        2 * (encRoundEnv stk.env).length + 1 +
          (2 * (encUnary stk.nCur).length + 1 +
            (2 * (encUnary stk.lCur).length + 1 +
              (2 * (encList encFormulaNode stk.good).length + 1 + (encNat stk.bad).length))) := by
      simp only [encRoundState_apply, encRoundStateFields, length_encProd]
    have hp_hdr := length_encRoundHdr_eq stk
    have hhdr_L : (L + 1) * (encRoundHdr (roundHdr stk)).length ≤ P :=
      hpowP_L (hstk_hdr.trans (by
        have : 100 * C0 * (L + 1) ^ D0 = 5 * C0 * (L + 1) ^ D0 + 95 * C0 * (L + 1) ^ D0 := by ring
        omega))
    have hbad_L : (L + 1) * ((encNat stk.bad).length + 4) ≤ P :=
      hpowP_L (((show (encNat stk.bad).length + 4 ≤ 5 * (L + 1) by omega).trans
        (Nat.mul_le_mul_left 5 hL1_D0)).trans (Nat.mul_le_mul_right _ (by omega)))
    have hmul := Nat.mul_le_mul_left (L + 1) (show (encRoundState stk).length ≤
        4 * (encRoundHdr (roundHdr stk)).length +
        2 * (encList encFormulaNode stk.good).length + ((encNat stk.bad).length + 4) by omega)
    rw [show ∀ a b c d : ℕ, a * (4 * b + 2 * c + d) = 4 * (a * b) + 2 * (a * c) + a * d from
      fun _ _ _ _ => by ring] at hmul
    omega
  have hsr_le : (L + 1) * talSrCost q C_nat dSR stk ≤ 24 * P := by
    dsimp only [talSrCost]
    have hpart := h2pow_mul_L hbig_arg hdSR
    have hmul : (L + 1) * ((roundWork q C_nat stk + 1) *
        ((encRoundHdr (roundHdr stk)).length +
          listMax (fun r => (encFormulaNode r).length) stk.good +
          stk.good.length.size + (encNat stk.bad).length + 1) ^ dSR) ≤ 6 * P := by
      calc _ ≤ (L + 1) * ((3 * (2 ^ (x.1 - m) + 1)) * _) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 3 * ((L + 1) * ((2 ^ (x.1 - m) + 1) * _)) := by ring
        _ ≤ 3 * (2 * P) := Nat.mul_le_mul_left 3 hpart
        _ = 6 * P := by ring
    rw [Nat.mul_add]
    omega
  exact ⟨hstk_hdr, hstk_max, hstk_sz, hstk_bad, hstk_enc_L, hsr_le⟩

/-- Final-stage work domination bound for `talFinalUniq` at round `T_max = Nat.log 2 (x.1 + 4)`. -/
theorem talFinalStage_work_bound {q C_nat : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (x : Σ n, Formula signature n) (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1)
    {C0 D0 E e K dFin : ℕ} (hC0 : 300000 ≤ C0) (hD0 : 3 ≤ D0) (hE : 4 ≤ E) (hdFin : dFin ≤ E)
    (he : D0 * E + 1 ≤ e) (hK : (100 * C0) ^ E ≤ K)
    (htab : (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      C0 * ((encDeMorganFormula x).length + 1) ^ D0) :
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
    let m := talM q x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
    (stT.good.length * 2 ^ (stT.nCur - m) + (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
      (m + bKey + stT.nCur + stT.good.length.size +
        listMax (fun r => (encFormulaNode r).length) stT.good +
        (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P := by
  intro L P stT m l0 bKey
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hl0_le_L : l0 ≤ L := leafCountToks_init_le_length_encDeMorganFormula x
  have hL1_D0 : L + 1 ≤ (L + 1) ^ D0 := Nat.le_self_pow (by omega) _
  have h1_D0 : 1 ≤ (L + 1) ^ D0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2pos : 1 ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) := Nat.one_le_two_pow
  obtain ⟨hA_raw, _, hU_le⟩ := shrinkRound_trajectory hq hC1 hC x hguard hp
  obtain ⟨_, hstopT, hnT_le, _, _, _, hlenT, _⟩ := hA_raw (Nat.log 2 (x.1 + 4))
  obtain ⟨_, hmaxT, hszT, hbadT, _, _⟩ :=
    talSrCost_iterate_bounds hq hC1 hC x hp hC0 hD0 hE (show 0 ≤ E by omega) he hK htab
      (Nat.log 2 (x.1 + 4))
  change talStop q x.1 ≤ stT.nCur at hstopT
  change stT.nCur ≤ x.1 at hnT_le
  change stT.good.length ≤ 2 ^ (x.1 - stT.nCur) at hlenT
  change (talFinalUniq m bKey stT).length * 2 ^ m ≤ 2 ^ (x.1 - m) at hU_le
  change listMax (fun r => (encFormulaNode r).length) stT.good ≤ C0 * (L + 1) ^ D0 at hmaxT
  change stT.good.length.size ≤ L + 1 at hszT
  change (encNat stT.bad).length ≤ L + 1 at hbadT
  have hm_le_nT : m ≤ stT.nCur := hp.stop_bounds.2.2.2.1.trans hstopT
  have hL_2m : stT.good.length * 2 ^ (stT.nCur - m) ≤ 2 ^ (x.1 - m) :=
    (Nat.mul_le_mul_right _ hlenT).trans_eq (by
      rw [← pow_add]
      congr 1
      omega)
  have hW_tot : stT.good.length * 2 ^ (stT.nCur - m) +
      (talFinalUniq m bKey stT).length * 2 ^ m + 1 ≤ 2 * (2 ^ (x.1 - m) + 1) := by
    have hsum := Nat.add_le_add hL_2m hU_le
    omega
  have hbKey_le : bKey ≤ 4000 * (L + 1) ^ D0 := by
    dsimp only [bKey]
    have h1 : (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) ≤ 3120 * (L + 1) ^ 2 := by
      have := Nat.size_le_self x.1
      calc _ ≤ (130 * (L + 1)) * (24 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3120 * (L + 1) ^ 2 := by ring
    have h2 : (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) ≤ 3120 * (L + 1) ^ D0 :=
      h1.trans (Nat.mul_le_mul_left 3120 (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have h3 : 2 ≤ 880 * (L + 1) ^ D0 := (by decide : 2 ≤ 880).trans
      (Nat.le_mul_of_pos_right 880 h1_D0)
    exact (Nat.add_le_add h2 h3).trans_eq (by ring)
  have harg_fin : m + bKey + stT.nCur + stT.good.length.size +
      listMax (fun r => (encFormulaNode r).length) stT.good +
      (encNat stT.bad).length + 1 ≤ 100 * C0 * (L + 1) ^ D0 := by
    have hm_le_L : m ≤ L := by
      have := hp.hm_le_half
      omega
    have hrest : m + stT.nCur + stT.good.length.size + (encNat stT.bad).length + 1 ≤
        5 * (L + 1) ^ D0 :=
      (show _ ≤ 5 * (L + 1) by omega).trans (Nat.mul_le_mul_left 5 hL1_D0)
    have hsum1 : (m + stT.nCur + stT.good.length.size + (encNat stT.bad).length + 1) + bKey ≤
        C0 * (L + 1) ^ D0 :=
      ((Nat.add_le_add hrest hbKey_le).trans_eq
        (show 5 * (L + 1) ^ D0 + 4000 * (L + 1) ^ D0 = 4005 * (L + 1) ^ D0 by ring)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hsum2 := Nat.add_le_add hsum1 hmaxT
    have h100 : 100 * C0 * (L + 1) ^ D0 =
        C0 * (L + 1) ^ D0 + C0 * (L + 1) ^ D0 + 98 * C0 * (L + 1) ^ D0 := by ring
    omega
  have h2m_le : 2 ^ (x.1 - m) ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) := by
    have hroot_le_m : Nat.nthRoot q x.1 ≤ m := by
      dsimp only [m]
      unfold talM
      exact (Nat.mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ hp.hm1).trans_eq (sq _).symm)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpart : (2 ^ (x.1 - m) + 1) * (m + bKey + stT.nCur + stT.good.length.size +
      listMax (fun r => (encFormulaNode r).length) stT.good +
      (encNat stT.bad).length + 1) ^ dFin ≤ 2 * P := by
    have hp1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans
      (talPoly_mul_pow_le he hdFin (by omega) harg_fin)
    calc _ ≤ (2 * 2 ^ (x.1 - Nat.nthRoot q x.1)) * ((100 * C0) ^ E * (L + 1) ^ e) :=
          Nat.mul_le_mul (by omega) hp1
      _ = 2 * ((100 * C0) ^ E * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)) := by ring
      _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hK)
  calc _ ≤ (2 * (2 ^ (x.1 - m) + 1)) * _ := Nat.mul_le_mul_right _ hW_tot
    _ = 2 * ((2 ^ (x.1 - m) + 1) * _) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (2 * P) := Nat.mul_le_mul_left 2 hpart
    _ ≤ 10 * P := by omega

/-- Arithmetic domination bounds for every branch of `talSharpSAT q C_nat N₀`. -/
theorem talSharpSAT_branch_bounds {q C_nat N₀ : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : ∀ n ≥ N₀, TalParamsOK q C_nat n)
    {cTab dTab cSmIn dSmOut cFP dFP_out dG dSm dSmIn dBF dTmax dSt0 dSR dFP dFin : ℕ}
    (hcTab : ∀ x : Σ n, Formula signature n,
      (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
        cTab * ((encDeMorganFormula x).length + 1) ^ dTab)
    (hcSmIn : ∀ x : Σ n, Formula signature n,
      (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤
        cSmIn * ((encDeMorganFormula x).length + 1) ^ dSmOut)
    (hcFP : ∀ x : Σ n, Formula signature n,
      (encProd encUnary encUnary
        (talM q x.1,
         (2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 1) *
           (2 * (x.1.size + 11) + 1) + 2)).length ≤
        cFP * ((encDeMorganFormula x).length + 1) ^ dFP_out)
    (x : Σ n, Formula signature n) :
    let E := dG + dSm + dSmIn + dBF + dTmax + dSt0 + dSR + dFP + dFin + 4
    let D0 := max (max dTab dSmOut) (max dFP_out 3)
    let e := D0 * E + 3
    let C0 := cTab + cSmIn + cFP + 300000
    let K := (100 * C0) ^ E * 2 ^ N₀ + 100
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let Riter := listMax
      (fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    let Biter := listMax
      (fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    (L + 1) ^ dG ≤ P ∧
    L ≤ P ∧
    (L + 1) ^ dSm ≤ P ∧
    (x.1 < N₀ →
      (L + 1) ^ dSmIn ≤ P ∧
      (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤ P ∧
      (x.1 + 1) * (1 * 2 ^ x.1 + 1) *
        (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
          [⟨List.range x.1,
            simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1) ^ dBF ≤ P ∧
      (1 * 2 ^ x.1 + 1) *
        (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
          [⟨List.range x.1,
            simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1) ^ dBF ≤ P) ∧
    (x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) → N₀ ≤ x.1 →
      let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
      let m := talM q x.1
      let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
      let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
      (L + 1) ^ dFP ≤ P ∧
      (L + 1) ^ dTmax ≤ P ∧
      (L + 1) ^ dSt0 ≤ P ∧
      (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P ∧
      Riter ≤ 30 * P ∧
      Biter ≤ 20 * P ∧
      (encNat (Nat.log 2 (x.1 + 4))).length ≤ P ∧
      (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P ∧
      (stT.good.length * 2 ^ (stT.nCur - m) +
        (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
        (m + bKey + stT.nCur + stT.good.length.size +
          listMax (fun r => (encFormulaNode r).length) stT.good +
          (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P) := by
  intro E D0 e C0 K L P Riter Biter
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hE4 : 4 ≤ E := by
    dsimp only [E]
    omega
  have hD0_3 : 3 ≤ D0 := le_trans (le_max_right dFP_out 3) (le_max_right _ _)
  have hC0 : 300000 ≤ C0 := by
    dsimp only [C0]
    omega
  have hK_ge : (100 * C0) ^ E ≤ K :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N₀)).trans (Nat.le_add_right _ _)
  have h2pos : 1 ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) := Nat.one_le_two_pow
  have hL1_D0 : L + 1 ≤ (L + 1) ^ D0 := Nat.le_self_pow (by omega) _
  have he_ge : D0 * E + 1 ≤ e := by
    dsimp only [e]
    omega
  have hpowP_L : ∀ {X d : ℕ}, d ≤ E → X ≤ 100 * C0 * (L + 1) ^ D0 → (L + 1) * X ^ d ≤ P :=
    fun {X d} hd hX =>
      (talPoly_mul_pow_le he_ge hd (by omega) hX).trans ((Nat.mul_le_mul_right _ hK_ge).trans
        (Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ h2pos)))
  have hpowP0 : ∀ {X d : ℕ}, d ≤ E → X ≤ 100 * C0 * (L + 1) ^ D0 → X ^ d ≤ P :=
    fun hd hX => (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hpowP_L hd hX)
  have hL_pow : ∀ d ≤ E, (L + 1) ^ d ≤ P := fun d hd =>
    hpowP0 hd (hL1_D0.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hL_P : L ≤ P := by
    have h1 := hL_pow 1 (by omega)
    rw [pow_one] at h1
    exact (Nat.le_succ L).trans h1
  refine ⟨hL_pow dG (by dsimp only [E]; omega), hL_P, hL_pow dSm (by dsimp only [E]; omega), ?_, ?_⟩
  · intro hlt
    have hsm_le : (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤ C0 * (L + 1) ^ D0 :=
      (hcSmIn x).trans (Nat.mul_le_mul (by dsimp only [C0]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hsm_P : (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤ P := by
      have h1 := hpowP0 (show 1 ≤ E by omega) (hsm_le.trans (Nat.mul_le_mul_right _ (by omega)))
      rwa [pow_one] at h1
    have hlm_le : listMax (fun q => (encWeightedNode q).length)
        [⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] ≤
        C0 * (L + 1) ^ D0 :=
      (listMax_le fun q hq => by
        have h1 := SizedListEncoding.length_elem_le (encA := encWeightedNode)
          (encL := encList encWeightedNode) _ q hq
        have h2 := @length_encProd _ _ encNat (encList encWeightedNode)
          (x.1, [⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])
        dsimp only at h2
        omega).trans hsm_le
    have harg : x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
        [⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1 ≤
        100 * C0 * (L + 1) ^ D0 := by
      rw [Nat.size_one]
      have h1 : x.1 + 2 ≤ C0 * (L + 1) ^ D0 :=
        ((show x.1 + 2 ≤ 2 * (L + 1) by omega).trans (Nat.mul_le_mul_left 2 hL1_D0)).trans
          (Nat.mul_le_mul_right _ (by omega))
      have h2 : 2 * (C0 * (L + 1) ^ D0) ≤ 100 * C0 * (L + 1) ^ D0 := by
        rw [Nat.mul_assoc 100]
        exact Nat.mul_le_mul_right _ (by decide)
      omega
    have hbf_t : (x.1 + 1) * (1 * 2 ^ x.1 + 1) *
        (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
          [⟨List.range x.1,
            simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1) ^ dBF ≤ P := by
      have hp1 := talPoly_mul_pow_le he_ge (by dsimp only [E]; omega : dBF ≤ E) (by omega) harg
      have h2x_tight : 1 * 2 ^ x.1 + 1 ≤ 2 ^ N₀ := by
        have h1 : 2 ^ (x.1 + 1) ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) hlt
        rw [pow_succ] at h1
        have : 1 ≤ 2 ^ x.1 := Nat.one_le_two_pow
        omega
      calc (x.1 + 1) * (1 * 2 ^ x.1 + 1) * _
          = (1 * 2 ^ x.1 + 1) * ((x.1 + 1) * _) := by ring
        _ ≤ 2 ^ N₀ * ((L + 1) * _) := Nat.mul_le_mul h2x_tight (Nat.mul_le_mul_right _ (by omega))
        _ ≤ 2 ^ N₀ * ((100 * C0) ^ E * (L + 1) ^ e) := Nat.mul_le_mul_left _ hp1
        _ = ((100 * C0) ^ E * 2 ^ N₀) * (L + 1) ^ e := by ring
        _ ≤ P := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ h2pos)
    exact ⟨hL_pow dSmIn (by dsimp only [E]; omega), hsm_P, hbf_t,
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos x.1)).trans (Nat.mul_assoc _ _ _ ▸ hbf_t)⟩
  · intro hguard hn_ge stT m l0 bKey
    have hp := hN₀ x.1 hn_ge
    have htab_le : (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
        C0 * (L + 1) ^ D0 :=
      (hcTab x).trans (Nat.mul_le_mul (by dsimp only [C0]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hstep_k := fun k => talSrCost_iterate_bounds (dSR := dSR) hq hC1 hC x hp hC0 hD0_3 hE4
      (by dsimp only [E]; omega) he_ge hK_ge htab_le k
    have hlog_le_L : Nat.log 2 (x.1 + 4) + 1 ≤ L + 1 := by
      have hind : ∀ k ≥ 16, 4 * k < 2 ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k _ ih =>
          rw [pow_succ]
          omega
      have h16 := hp.hn16
      have h4x := hind x.1 h16
      have := Nat.log_lt_of_lt_pow (by omega : x.1 + 4 ≠ 0) (by omega : x.1 + 4 < 2 ^ x.1)
      omega
    have hRiter_L : (L + 1) * Riter ≤ 24 * P :=
      mul_listMax_le (L + 1) _ _ (24 * P) fun k _ => (hstep_k k).2.2.2.2.2
    have hBiter_L : (L + 1) * Biter ≤ 16 * P :=
      mul_listMax_le (L + 1) _ _ (16 * P) fun k _ => (hstep_k k).2.2.2.2.1
    have hlog_enc : (encNat (Nat.log 2 (x.1 + 4))).length ≤ L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans (by omega)
    have hlog2_L : (L + 1) * ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2 ≤ P :=
      hpowP_L (show 2 ≤ E by omega)
        (((show (encNat (Nat.log 2 (x.1 + 4))).length + 1 ≤ L + 1 by omega).trans hL1_D0).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
    have hiter_T : (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P := by
      calc _ ≤ (L + 1) * (Riter + Biter + ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) :=
            Nat.mul_le_mul_right _ hlog_le_L
        _ = (L + 1) * Riter + (L + 1) * Biter +
            (L + 1) * ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2 := by ring
        _ ≤ 60 * P := by omega
    have hstT_enc : (encRoundState stT).length ≤ 16 * P :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hstep_k (Nat.log 2 (x.1 + 4))).2.2.2.2.1
    have hfp_P : (encProd encUnary encUnary (m, bKey)).length ≤ P := by
      have h0 : (encProd encUnary encUnary (m, bKey)).length ≤ C0 * (L + 1) ^ D0 :=
        (hcFP x).trans (Nat.mul_le_mul (by dsimp only [C0]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h1 := hpowP0 (show 1 ≤ E by omega) (h0.trans (Nat.mul_le_mul_right _ (by omega)))
      rwa [pow_one] at h1
    have hfin_in : (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P := by
      have hp1 : (encFinalIn ⟨m, bKey, stT⟩).length =
          2 * (encUnary m).length + 1 +
            (2 * (encUnary bKey).length + 1 + (encRoundState stT).length) := by
        simp only [encFinalIn_apply, encFinalInFields, length_encProd]
      have hp2 := @length_encProd _ _ encUnary encUnary (m, bKey)
      have h1P : 1 ≤ P := by
        have := hL_pow 1 (by omega)
        rw [pow_one] at this
        omega
      dsimp only at hp2
      omega
    exact ⟨hL_pow dFP (by dsimp only [E]; omega), hL_pow dTmax (by dsimp only [E]; omega),
      hL_pow dSt0 (by dsimp only [E]; omega), hiter_T,
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hRiter_L.trans (by omega)),
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hBiter_L.trans (by omega)),
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans hlog2_L)),
      hfin_in,
      talFinalStage_work_bound (dFin := dFin) hq hC1 hC x hguard hp hC0 hD0_3 hE4
        (by dsimp only [E]; omega) he_ge hK_ge htab_le⟩

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
