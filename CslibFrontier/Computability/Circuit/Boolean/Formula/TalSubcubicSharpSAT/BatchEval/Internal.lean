/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Params
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared internal helpers for Tal `#FormulaSAT` batch evaluation

Privately imported by `BatchEval.{FinalStage,ShrinkRound,Trajectory,BranchBounds}` and omitted from
the public `BatchEval` barrel.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT.BatchEval.Internal

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-- Shorthand for the Håstad shrinkage hypothesis at `p = 1 / 2 ^ talA n`. -/
abbrev HastadBound (q C_nat n : ℕ) : Prop :=
  ∀ G : DMFormula n,
    ∑ ρ : PartialAssignment (Fin n),
        rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
      ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
        (G.leafSize : ℝ) + 3

/-- Validity predicate for NNF tokens on at most `b` variables. -/
@[expose]
def ValidNnfTok (b : ℕ) (t : NnfTok) : Prop :=
  (t.tag = 0 ∧ t.varIdx < b) ∨ (t.tag = 1 ∧ t.varIdx < b) ∨
    t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩

/-- Constant-or-constant-free `DMFormula` serializes to at most `2 * H.leafSize + 1` tokens. -/
theorem length_nnfToTokens_le_two_mul_add_one {n : ℕ} {H : DMFormula n}
    (hcf : H.IsConstOrNoConst) : (nnfToTokens H).length ≤ 2 * H.leafSize + 1 := by
  rcases hcf with ⟨c, rfl⟩ | hcf'
  · cases c <;> simp [nnfToTokens]
  · have := length_nnfToTokens_of_noConst hcf'
    omega

/-- Binary-tape encoding length bound for a single `ValidNnfTok b`. -/
theorem length_encNnfTok_le_of_valid {b : ℕ} {t : NnfTok} (ht : ValidNnfTok b t) :
    (encNnfTok t).length ≤ b.size + 11 := by
  rw [length_encNnfTok]
  rcases ht with ⟨h, hv⟩ | ⟨h, hv⟩ | rfl | rfl | rfl | rfl
  · exact Nat.add_le_add_left (Nat.size_le_size hv.le) _ |>.trans (by omega)
  · exact Nat.add_le_add_left (Nat.size_le_size hv.le) _ |>.trans (by omega)
  all_goals simp [Nat.size_zero]

/-- Exact semantics of `restrictNnfToks [(v, b)]` popping `v` off `v :: vs`. -/
theorem restrictNnfToks_single_cons_spec {n : ℕ} {v : ℕ} {vs : List ℕ}
    (hvlt : v < n) (b : Bool) (H : DMFormula n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ v :: vs) :
    let vi : Fin n := ⟨v, hvlt⟩
    let Hb := nnfSimplify (nnfRestrict (fun i => if i = vi then some b else none) H)
    restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
    Hb.IsConstOrNoConst ∧
    Hb.leafSize ≤ H.leafSize ∧
    (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
    (∀ i : Fin n, Hb.occ i ≠ 0 → i.val ∈ vs) ∧
    (∀ x : BitString n, Hb.eval x = H.eval (Function.update x vi b)) := by
  let vi : Fin n := ⟨v, hvlt⟩
  let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
  have hdeg (i : Fin n) : (nnfSimplify (nnfRestrict ρ H)).occ i ≤ H.occ i :=
    (occ_nnfSimplify_le i _).trans (occ_nnfRestrict_le ρ i H)
  exact ⟨restrictNnfToks_eq ρ [(v, b)] (fun i => by
      simp only [ρ, List.find?_cons, List.find?_nil,
        show (v = i.val) ↔ (i = vi) from
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩]
      by_cases hi : i = vi <;> simp [hi]) H,
    nnfSimplify_isConstOrNoConst _,
    (leafSize_nnfSimplify_le _).trans (leafSize_nnfRestrict_le _ _), hdeg, fun i hi =>
      (List.mem_cons.1
        (hvars i fun h0 => hi (Nat.le_zero.1 ((hdeg i).trans h0.le)))).resolve_left fun h => hi <|
        Nat.le_zero.1 <| (occ_nnfSimplify_le i _).trans <| by
          rw [occ_nnfRestrict_eq_zero ρ (by simp [ρ, show i = vi from Fin.ext h])],
    fun x => (eval_nnfSimplify _ x).trans <| (eval_nnfRestrict ρ H x).trans <|
      congrArg H.eval <| funext fun j => by
        by_cases hj : j = vi <;> simp [hj, PartialAssignment.fill, ρ, vi]⟩

/-- `2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H)` equals `#SAT(H)`. -/
theorem two_pow_mul_satCountOnVars {n : ℕ} :
    ∀ (vars : List ℕ) (H : DMFormula n),
      vars.Nodup → (∀ u ∈ vars, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) →
      2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H) =
        #{x : BitString n | H.eval x = true} := by
  intro vars
  induction vars with
  | nil =>
    intro H _ _ hvars
    have hconst (x : BitString n) : H.eval x = evalNnfToks [] (nnfToTokens H) :=
      (dependsOn_nnf_of_occ_zero (S := ∅)
        (fun i _ => by_contra fun h0 => List.not_mem_nil (hvars i h0))
        (fun _ hi => by simp at hi)).trans
        (evalNnfToks_eq H (fun _ => false) [] (fun _ => rfl)).symm
    cases hc : evalNnfToks [] (nnfToTokens H) <;> simp [satCountOnVars, hconst, hc, BitString]
  | cons v vs ih =>
    intro H hnd hlt hvars
    have hvlen := List.length_le_of_nodup_lt hnd hlt
    rw [List.nodup_cons] at hnd
    let vi : Fin n := ⟨v, hlt v (List.mem_cons_self ..)⟩
    have hbranch (b : Bool) :
        2 * 2 ^ (n - (v :: vs).length) *
            satCountOnVars vs (restrictNnfToks [(v, b)] (nnfToTokens H)) =
          #{x : BitString n | H.eval (Function.update x vi b) = true} := by
      obtain ⟨htok, _, _, _, hHb_vars, hHb_ev⟩ := restrictNnfToks_single_cons_spec vi.isLt b H hvars
      rw [← pow_succ', show n - (v :: vs).length + 1 = n - vs.length by
          rw [List.length_cons] at hvlen ⊢
          omega,
        htok, ih _ hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hHb_vars]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by simp [hHb_ev, vi])
    have hadd := sum_update_false_add_update_true vi
      (fun x : BitString n => if H.eval x = true then 1 else 0)
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hadd
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
    simp only [satCountOnVars]
    linarith [hbranch false, hbranch true, hadd]

/-- Equal-length active variable lists containing all occurring variables of two semantically
equivalent formulas yield the same `satCountOnVars`. -/
theorem satCountOnVars_eq_of_eval_eq {n : ℕ} {vars₁ vars₂ : List ℕ} {H₁ H₂ : DMFormula n}
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (hlt₁ : ∀ u ∈ vars₁, u < n) (hlt₂ : ∀ u ∈ vars₂, u < n)
    (hlen : vars₁.length = vars₂.length)
    (hv₁ : ∀ i : Fin n, H₁.occ i ≠ 0 → i.val ∈ vars₁)
    (hv₂ : ∀ i : Fin n, H₂.occ i ≠ 0 → i.val ∈ vars₂)
    (hev : ∀ x : BitString n, H₁.eval x = H₂.eval x) :
    satCountOnVars vars₁ (nnfToTokens H₁) = satCountOnVars vars₂ (nnfToTokens H₂) :=
  Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n - vars₂.length)) <|
    (hlen ▸ two_pow_mul_satCountOnVars vars₁ H₁ hnd₁ hlt₁ hv₁).trans <|
      (congrArg Finset.card (Finset.filter_congr fun x _ => by simp [hev x])).trans
        (two_pow_mul_satCountOnVars vars₂ H₂ hnd₂ hlt₂ hv₂).symm

/-- Splitting an active variable list as `fv ++ J` decomposes `satCountOnVars` into a sum over all
assignments `z : BitString fv.length` to `fv`. -/
theorem satCountOnVars_append_eq_sum {n : ℕ} (fv J : List ℕ) (H : DMFormula n)
    (hnd : (fv ++ J).Nodup) (hlt : ∀ u ∈ fv ++ J, u < n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ fv ++ J) :
    ∑ z : BitString fv.length,
        satCountOnVars J (nnfToTokens (nnfRestrict (partialOfFixList n fv z) H)) =
      satCountOnVars (fv ++ J) (nnfToTokens H) := by
  have hres {l : List ℕ} {G : DMFormula n} (z : BitString l.length)
      (hG : ∀ i : Fin n, G.occ i ≠ 0 → i.val ∈ l ++ J) :
      ∀ i : Fin n, (nnfRestrict (partialOfFixList n l z) G).occ i ≠ 0 → i.val ∈ J := fun i hi =>
    (List.mem_append.1 (hG i fun h0 => hi (Nat.le_zero.1 ((occ_nnfRestrict_le _ i G).trans h0.le))))
      |>.resolve_left fun hmem =>
        hi (occ_nnfRestrict_eq_zero _ (by simp [partialOfFixList, hmem]) G)
  induction fv generalizing H with
  | nil =>
    exact (Fintype.sum_unique (ι := Fin 0 → Bool) fun z =>
      satCountOnVars J (nnfToTokens (nnfRestrict (partialOfFixList n [] z) H))).trans <|
      satCountOnVars_eq_of_eval_eq hnd hnd hlt hlt rfl (hres (l := []) default hvars) hvars
        fun x => (eval_nnfRestrict _ H x).trans <|
          congrArg H.eval <| funext fun _ => by simp [PartialAssignment.fill, partialOfFixList]
  | cons v vs ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    have hndJ := (List.nodup_append.1 hnd.2).2.1
    have hltJ (u : ℕ) (hu : u ∈ J) : u < n :=
      hlt u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))
    have hbr (b : Bool) :
        ∑ w : BitString vs.length,
            satCountOnVars J
              (nnfToTokens (nnfRestrict (partialOfFixList n (v :: vs) (Fin.cons b w)) H)) =
          satCountOnVars (vs ++ J) (restrictNnfToks [(v, b)] (nnfToTokens H)) := by
      obtain ⟨htok, _, _, _, hHb_vars, hHb_ev⟩ := restrictNnfToks_single_cons_spec hvlt b H hvars
      rw [htok, ← ih _ hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hHb_vars]
      refine Finset.sum_congr rfl fun w _ =>
        satCountOnVars_eq_of_eval_eq hndJ hndJ hltJ hltJ rfl (hres (Fin.cons b w) hvars)
          (hres w hHb_vars) fun x => (eval_nnfRestrict ..).trans <| (congrArg H.eval <|
            funext fun j => by
              by_cases hj : j = ⟨v, hvlt⟩
              · subst hj
                simp [PartialAssignment.fill, partialOfFixList]
              · have hjv : j.val ≠ v := fun h => hj (Fin.ext h)
                simp only [PartialAssignment.fill, partialOfFixList, Function.update, hj,
                  ↓reduceDIte, List.mem_cons, hjv, false_or]
                split_ifs <;> simp [List.idxOf_cons_ne _ hjv.symm, Fin.cons]).trans
            ((hHb_ev _).symm.trans (eval_nnfRestrict ..).symm)
    refine ((Fin.consEquiv fun _ : Fin (vs.length + 1) => Bool).sum_comp _).symm.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simpa only [Fin.consEquiv_apply, List.cons_append, satCountOnVars] using
      congrArg₂ (· + ·) (hbr false) (hbr true)

/-- Direct bit-string sum representation of `satCountOnVars`. -/
theorem satCountOnVars_eq_sum_bitString {n : ℕ} (vars : List ℕ) (H : DMFormula n)
    (hnd : vars.Nodup) (hlt : ∀ u ∈ vars, u < n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) :
    satCountOnVars vars (nnfToTokens H) =
      ∑ z : BitString vars.length,
        if H.eval ((partialOfFixList n vars z).fill fun _ => false) then 1 else 0 :=
  ((List.append_nil vars ▸ satCountOnVars_append_eq_sum vars [] H
    (by simpa using hnd) (by simpa using hlt) (by simpa using hvars)).symm).trans <|
    Finset.sum_congr rfl fun z _ => by
      simp only [satCountOnVars, evalNnfToks_eq _ (fun _ => false) [] (fun _ => rfl),
        eval_nnfRestrict]

/-- Initial `satCountOnVars` of a compiled De Morgan formula equals its exact `#SAT` count. -/
theorem satCountOnVars_init_eq (x : Σ n, Formula signature n) :
    satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) =
      #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  have h := two_pow_mul_satCountOnVars (List.range x.1) (nnfSimplify (nnfOfDeMorgan x.2))
    List.nodup_range (fun _ => List.mem_range.1) (fun i _ => List.mem_range.2 i.isLt)
  simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h
  exact h.trans <| congrArg Finset.card <| Finset.filter_congr fun a _ => by
    simp only [eval_nnfSimplify, eval_nnfOfDeMorgan]

/-- Exact specification of `bruteForceWeighted` as the weighted sum of `satCountOnVars`. -/
theorem bruteForceWeighted_eq (steps : ℕ) :
    ∀ L : List WeightedNode, (∀ p ∈ L, p.vars.length = steps) →
      bruteForceWeighted steps L =
        (L.map fun p => p.weight * satCountOnVars p.vars p.toks).sum := by
  induction steps with
  | zero =>
    exact fun L hL => congrArg List.sum <| List.map_congr_left fun p hp => by
      rw [List.eq_nil_of_length_eq_zero (hL p hp), satCountOnVars]
      cases evalNnfToks [] p.toks <;> simp
  | succ s ih =>
    intro L hL
    rw [bruteForceWeighted, Function.iterate_succ_apply, ← bruteForceWeighted,
      ih (branchWeightedPass L) fun q hq => by
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
        have hpl := hL p hp
        cases hvs : p.vars with
        | nil => simp [hvs] at hpl
        | cons v vs =>
          rcases (by simpa [branchWeightedStep, hvs] using hqp) with rfl | rfl <;>
            simp [hvs] at hpl ⊢ <;> omega,
      branchWeightedPass, List.sum_map_flatMap]
    refine congrArg List.sum <| List.map_congr_left fun p hp => ?_
    cases hvs : p.vars with
    | nil => exact absurd (hL p hp) (by simp [hvs])
    | cons v vs => simp [branchWeightedStep, hvs, satCountOnVars, mul_add]

/-- Stopping predicate `roundStopFlag q h = false` unpacked into its two lower bounds. -/
theorem roundStopFlag_eq_false_iff {q : ℕ} {h : RoundHdr} :
    roundStopFlag q h = false ↔
      8 * 2 ^ talA h.env.n * talStop q h.env.n ≤ h.nCur ∧ 20 ≤ h.nCur := by
  simp only [roundStopFlag, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]

/-- Real quotient is strictly below the casted natural-number quotient plus `1`. -/
theorem div_lt_cast_natDiv_succ {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 :=
  (div_lt_iff₀ (by positivity)).2 (by cast_linarith [Nat.lt_mul_div_succ a hb])

/-- Two-sided bracket relating `2 ^ (2 * a - (a / (2 * q) + 1))` to
`(2 ^ a) ^ (2 - 1 / (2 * q))`. -/
theorem two_pow_eShrink_bounds {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (1 / 2 : ℝ) * (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤
      (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ∧
    (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ≤
      (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
  have hsub : a / (2 * q) + 1 ≤ 2 * a :=
    Nat.succ_le_of_lt ((Nat.div_le_self a _).trans_lt (by omega))
  have hdiv_le : ((a / (2 * q) : ℕ) : ℝ) ≤ (a : ℝ) / (2 * q : ℝ) := by
    exact_mod_cast (Nat.cast_div_le : ((a / (2 * q) : ℕ) : ℝ) ≤ _)
  have hdiv_ge : (a : ℝ) / (2 * q : ℝ) ≤ ((a / (2 * q) : ℕ) : ℝ) + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (div_lt_cast_natDiv_succ (a := a) (by omega : 0 < 2 * q)).le
  have hlin : (a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) = 2 * (a : ℝ) - (a : ℝ) / (2 * q : ℝ) := by ring
  rw [← Real.rpow_natCast (2 : ℝ) (2 * a - (a / (2 * q) + 1)), ← Real.rpow_natCast (2 : ℝ) a,
    ← Real.rpow_mul (by norm_num), Nat.cast_sub hsub, one_div, ← Real.rpow_neg_one (2 : ℝ),
    ← Real.rpow_add (by norm_num)]
  push_cast
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

/-- Any Håstad shrinkage constant `C_nat` valid on `DMFormula n` (`n ≥ 1`) satisfies `1 ≤ C_nat`. -/
theorem one_le_of_hastad_bound {q C_nat n : ℕ} (hn : 1 ≤ n) (hC : HastadBound q C_nat n) :
    1 ≤ C_nat := by
  by_contra h0
  obtain rfl : C_nat = 0 := by omega
  set c : ℝ := (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
  obtain ⟨G, hG⟩ : ∃ G : DMFormula n, G.leafSize = k :=
    k.rec ⟨.const false, rfl⟩ fun _ ⟨G, hG⟩ => ⟨.and (.lit ⟨0, hn⟩ false) G, by simp [hG, add_comm]⟩
  have hnn : 0 ≤ ∑ ρ : PartialAssignment (Fin n),
      rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) :=
    Finset.sum_nonneg fun ρ _ => mul_nonneg (rpWeight_nonneg (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.one_le_two_pow)) ρ) (Nat.cast_nonneg _)
  have h1 := hC G
  simp only [Nat.cast_zero, zero_div, zero_sub, hG] at h1
  linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).1 hk]

/-- `1 ≤ talK n` unconditionally. -/
theorem one_le_talK (n : ℕ) : 1 ≤ talK n := le_max_left _ _

/-- `1 ≤ talA n` unconditionally. -/
theorem one_le_talA (n : ℕ) : 1 ≤ talA n := le_max_left _ _

/-- `talM q n ≤ talStop q n` unconditionally. -/
theorem talParams_hm_le_stop (q n : ℕ) : talM q n ≤ talStop q n :=
  (show talM q n ≤ 200 * talM q n by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_talK n)))

/-- `2 * talM q n ≤ n` from `TalParamsOK`. -/
theorem talParams_hm_le_half {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) : 2 * talM q n ≤ n := by
  have h2a : 2 ≤ 2 ^ talA n := Nat.le_self_pow (Nat.ne_of_gt (one_le_talA n)) 2
  nlinarith [talParams_hm_le_stop q n, hp.hstop_lt_n]

scoped grind_pattern talParams_hm_le_stop => talStop q n
scoped grind_pattern talParams_hm_le_half => TalParamsOK q C_nat n, talM q n

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT.BatchEval.Internal
