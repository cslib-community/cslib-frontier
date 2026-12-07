/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-!
# Heavy-path dyadic formula balancing and flat Boolean specification for `FormulaValue`

This module formalizes the combinatorial heavy-path dyadic balancing and non-recursive flat
Boolean specification for evaluating prefix-encoded De Morgan formulas (and monotone formulas)
directly on raw `n`-bit words, following [Buss][Buss1987Formula], [Buss][Buss1993],
[Lynch][Lynch1977], and [Spira][Spira1971]:

1. Exact arity-balance characterization of prefix De Morgan formula token streams.
2. Heavy-path dyadic embedding into a fixed complete binary tree of height
   `treeHeight n = 4 * logMaxToks n + 2` over the 4-element unary Boolean function monoid `T₂`.
3. Non-recursive flat Boolean predicates (`validSyntax`, `nodeEvalB`, `evalSpec`) deciding
   outer/inner framing, prefix-token syntax, variable bounds, monotonicity, and heavy-path
   dyadic tree evaluation directly on raw `n`-bit words `w : BitString n`, proved equivalent to
   membership in `encFormulaValue '' FormulaValue` and `encFormulaValue '' MonotoneFormulaValue`.

## Main definitions

* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.dyadicK`: dyadic interval index assigned to a
  heavy-path node.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.validSyntax`: flat Boolean predicate checking
  outer/inner framing, token validity, variable bounds, and prefix-arity balance.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.nodeEvalB`: bottom-up `T₂` evaluation over the
  fixed complete binary tree of height `treeHeight n`.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec`: full flat Boolean specification
  deciding `FormulaValue` (`monotone = false`) and `MonotoneFormulaValue` (`monotone = true`).

## Main results

* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.validSyntax_eq_true_iff`: exact syntax validity
  equivalence for encoded `FormulaValueInstance`s.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec_eq_true_iff`: exact equivalence of
  `evalSpec false` with `encFormulaValue '' FormulaValue`.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec_monotone_eq_true_iff`: exact
  equivalence of `evalSpec true` with `encFormulaValue '' MonotoneFormulaValue`.

## References

* [S. R. Buss, *The Boolean formula value problem is in ALOGTIME*][Buss1987Formula]
* [S. R. Buss, *Algorithms for Boolean formula evaluation and for tree-contraction*][Buss1993]
* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 1: Pure sizing parameters and prefix-token balance geometry -/

/-- Number of inner-frame positions scanned inside an `n`-bit input word. -/
@[expose] def innerLen (n : ℕ) : ℕ := n / 2 + 1

/-- Strict upper bound on the number of prefix tokens in any `n`-bit `encFormulaValue` word. -/
@[expose] def maxToks (n : ℕ) : ℕ := n / 10 + 1

/-- Log bound `K = Nat.size (maxToks n) - 1 = Nat.log 2 (maxToks n)`. -/
@[expose] def logMaxToks (n : ℕ) : ℕ := Nat.size (maxToks n) - 1

/-- Height `D = 4 * K + 2` of the fixed complete binary evaluation tree. -/
@[expose] def treeHeight (n : ℕ) : ℕ := 4 * logMaxToks n + 2

/-- Binary bit-width `W = K + 3` covering all token counts and `2 * a + 2^q` arithmetic. -/
@[expose] def tokBitWidth (n : ℕ) : ℕ := logMaxToks n + 3

/-- Binary bit-width `W_T = Nat.size (innerLen n) + 1` covering inner-frame token indices. -/
@[expose] def innerBitWidth (n : ℕ) : ℕ := Nat.size (innerLen n) + 1

private theorem maxToks_pos (n : ℕ) : 1 ≤ maxToks n := by
  dsimp only [maxToks]
  omega

private theorem log2_le_logMaxToks {n s : ℕ} (hs : s ≤ maxToks n) :
    Nat.log 2 s ≤ logMaxToks n := by
  have h1 : 1 ≤ maxToks n := maxToks_pos n
  have hsz_pos : 1 ≤ Nat.size (maxToks n) := Nat.size_pos.mpr h1
  have hlt : maxToks n < 2 ^ Nat.size (maxToks n) := Nat.lt_size_self _
  have hle : s < 2 ^ (logMaxToks n + 1) := by
    dsimp only [logMaxToks]
    rw [Nat.sub_add_cancel hsz_pos]
    exact lt_of_le_of_lt hs hlt
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hs_pos.ne').mpr hle)

/-! #### Pure prefix-token balance and syntax characterization -/

private def tokIsLeaf : FormulaToken → Bool
  | .input _ => true
  | .const _ => true
  | _ => false

private def tokIsBin : FormulaToken → Bool
  | .and => true
  | .or => true
  | _ => false

private def tokIsNot : FormulaToken → Bool
  | .not => true
  | _ => false

private def tokIsAnd : FormulaToken → Bool
  | .and => true
  | _ => false

private def tokIsOr : FormulaToken → Bool
  | .or => true
  | _ => false

/-- Non-negative shifted balance weight of a token: `2` for binary, `1` for `.not`, `0` for leaf. -/
private def tokBalWt (t : FormulaToken) : ℕ :=
  (tokIsBin t).toNat + (!(tokIsLeaf t)).toNat

/-- Sum of `tokBalWt` over a token list. -/
private def listBalSum (toks : List FormulaToken) : ℕ :=
  (toks.map tokBalWt).sum

private theorem listBalSum_nil : listBalSum [] = 0 := rfl

private theorem listBalSum_cons (t : FormulaToken) (ts : List FormulaToken) :
    listBalSum (t :: ts) = tokBalWt t + listBalSum ts := rfl

private theorem listBalSum_append (a b : List FormulaToken) :
    listBalSum (a ++ b) = listBalSum a + listBalSum b := by
  simp only [listBalSum, List.map_append, List.sum_append]

private theorem listBalSum_bin_cons {tok : FormulaToken} (hw : tokBalWt tok = 2)
    {t0 t1 : List FormulaToken}
    (h0 : listBalSum t0 + 1 = t0.length ∧
      ∀ u, 0 < u → u < t0.length → u ≤ listBalSum (t0.take u))
    (h1 : listBalSum t1 + 1 = t1.length ∧
      ∀ u, 0 < u → u < t1.length → u ≤ listBalSum (t1.take u)) :
    listBalSum (tok :: (t0 ++ t1)) + 1 = (tok :: (t0 ++ t1)).length ∧
      ∀ u, 0 < u → u < (tok :: (t0 ++ t1)).length →
        u ≤ listBalSum ((tok :: (t0 ++ t1)).take u) := by
  obtain ⟨hsum0, hpre0⟩ := h0
  obtain ⟨hsum1, hpre1⟩ := h1
  refine ⟨?_, ?_⟩
  · simp only [listBalSum_cons, listBalSum_append, List.length_cons, List.length_append]
    omega
  · intro u hu hlt
    cases u with
    | zero => omega
    | succ u' =>
      simp only [List.length_cons, List.length_append, List.take_succ_cons,
        listBalSum_cons] at hlt ⊢
      rcases Nat.eq_zero_or_pos u' with rfl | hu'
      · simp only [List.take_zero, listBalSum_nil, hw, add_zero]; omega
      · by_cases hle : u' < t0.length
        · rw [List.take_append_of_le_length hle.le]
          have := hpre0 u' hu' hle
          omega
        · by_cases heq : u' = t0.length
          · subst heq
            rw [List.take_append_of_le_length le_rfl, List.take_length]
            omega
          · have hu1 : 0 < u' - t0.length := by omega
            have hu1lt : u' - t0.length < t1.length := by omega
            rw [List.take_append, listBalSum_append, List.take_of_length_le (by omega)]
            have := hpre1 (u' - t0.length) hu1 hu1lt
            omega

/-- Every valid De Morgan formula's prefix tokens satisfy
`listBalSum F.tokens + 1 = F.tokens.length` and every strict nonempty prefix `take u` satisfies
`u ≤ listBalSum (take u)`. -/
private theorem formula_tokens_balance {arity : ℕ} (F : Formula Boolean.signature arity) :
    listBalSum F.tokens + 1 = F.tokens.length ∧
      ∀ u, 0 < u → u < F.tokens.length → u ≤ listBalSum (F.tokens.take u) := by
  induction F with
  | input i =>
    refine ⟨by simp [Formula.tokens, listBalSum, tokBalWt, tokIsBin, tokIsLeaf], ?_⟩
    intro u hu hlt
    simp [Formula.tokens] at hlt
    omega
  | gate op args ih =>
    cases op with
    | const b =>
      refine ⟨by simp [Formula.tokens, listBalSum, tokBalWt, tokIsBin, tokIsLeaf], ?_⟩
      intro u hu hlt
      simp [Formula.tokens] at hlt
      omega
    | not =>
      obtain ⟨hsum0, hpre0⟩ := ih 0
      refine ⟨?_, ?_⟩
      · simp only [Formula.tokens, listBalSum_cons, List.length_cons]
        have hw : tokBalWt .not = 1 := rfl
        omega
      · intro u hu hlt
        cases u with
        | zero => omega
        | succ u' =>
          simp only [Formula.tokens, List.length_cons, List.take_succ_cons,
            listBalSum_cons] at hlt ⊢
          have hw : tokBalWt .not = 1 := rfl
          rcases Nat.eq_zero_or_pos u' with rfl | hu'
          · simp [hw, listBalSum_nil]
          · have := hpre0 u' hu' (by omega)
            omega
    | and =>
      simpa only [Formula.tokens] using listBalSum_bin_cons (tok := .and) rfl (ih 0) (ih 1)
    | or =>
      simpa only [Formula.tokens] using listBalSum_bin_cons (tok := .or) rfl (ih 0) (ih 1)

private theorem exists_bal_drop {ts : List FormulaToken} {ub : ℕ}
    (hub : ub ≤ ts.length) (hlt : listBalSum (ts.take ub) < ub) :
    ∃ j, 0 < j ∧ j ≤ ub ∧ listBalSum (ts.take j) + 1 = j := by
  have hdrop : ∃ j, j ≤ ub ∧ listBalSum (ts.take j) < j := ⟨ub, le_rfl, hlt⟩
  classical
  let j := Nat.find hdrop
  have hj : j ≤ ub ∧ listBalSum (ts.take j) < j := Nat.find_spec hdrop
  have hj_pos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exfalso; have := hj.2; rw [h0] at this; omega
    · exact hpos
  have hj_prev : j - 1 ≤ listBalSum (ts.take (j - 1)) := by
    by_contra hbad; push Not at hbad
    exact Nat.find_min hdrop (show j - 1 < j by omega) ⟨by omega, hbad⟩
  have hj_step : listBalSum (ts.take j) =
      listBalSum (ts.take (j - 1)) + tokBalWt (ts[j - 1]'(by omega)) := by
    have htj : ts.take j = ts.take (j - 1) ++ [ts[j - 1]'(by omega)] := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [htj, listBalSum_append, listBalSum_cons, listBalSum_nil, add_zero]
  exact ⟨j, hj_pos, hj.1, by omega⟩

private theorem exists_bin_split {tok : FormulaToken} {ts : List FormulaToken}
    (hw : tokBalWt tok = 2)
    (hsum : listBalSum (tok :: ts) + 1 = ts.length + 1)
    (hpre : ∀ u, 0 < u → u < ts.length + 1 → u ≤ listBalSum ((tok :: ts).take u)) :
    ∃ k, 0 < k ∧ k < ts.length ∧
      listBalSum (ts.take k) + 1 = k ∧
      (∀ u, 0 < u → u < k → u ≤ listBalSum (ts.take u)) ∧
      listBalSum (ts.drop k) + 1 = (ts.drop k).length ∧
      (∀ u, 0 < u → u < (ts.drop k).length → u ≤ listBalSum ((ts.drop k).take u)) := by
  rw [listBalSum_cons, hw] at hsum
  have hex : ∃ k, 0 < k ∧ k ≤ ts.length ∧ listBalSum (ts.take k) + 1 = k :=
    exists_bal_drop le_rfl (by rw [List.take_length]; omega)
  classical
  let k := Nat.find hex
  have hk : 0 < k ∧ k ≤ ts.length ∧ listBalSum (ts.take k) + 1 = k := Nat.find_spec hex
  have hk_min : ∀ u, 0 < u → u < k → u ≤ listBalSum (ts.take u) := by
    intro u hu hult
    by_contra hbad; push Not at hbad
    obtain ⟨j, hj_pos, hj_le, hj_sum⟩ := exists_bal_drop (by omega : u ≤ ts.length) hbad
    exact Nat.find_min hex (show j < k by omega) ⟨hj_pos, by omega, hj_sum⟩
  have hts_split : ts = ts.take k ++ ts.drop k := (List.take_append_drop k ts).symm
  have hdrop_len : (ts.drop k).length = ts.length - k := List.length_drop
  have hdrop_sum : listBalSum (ts.drop k) + 1 = (ts.drop k).length := by
    have hs : listBalSum ts = listBalSum (ts.take k) + listBalSum (ts.drop k) := by
      conv_lhs => rw [hts_split, listBalSum_append]
    have := hk.2.2; omega
  have hdrop_pos : 0 < (ts.drop k).length := by
    by_contra h0
    have hnil : ts.drop k = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, listBalSum_nil, List.length_nil] at hdrop_sum
    omega
  have hdrop_pre : ∀ u, 0 < u → u < (ts.drop k).length → u ≤ listBalSum ((ts.drop k).take u) := by
    intro u hu hult
    have hfull := hpre (1 + k + u) (by omega) (by omega)
    have htk : (tok :: ts).take (1 + k + u) = tok :: (ts.take k ++ (ts.drop k).take u) := by
      rw [show 1 + k + u = (k + u) + 1 by omega, List.take_succ_cons]
      congr 1
      conv_lhs => rw [hts_split, List.take_append]
      rw [List.length_take, Nat.min_eq_left hk.2.1,
        List.take_of_length_le (by rw [List.length_take]; omega), Nat.add_sub_cancel_left]
    rw [htk, listBalSum_cons, listBalSum_append, hw] at hfull
    have := hk.2.2; omega
  exact ⟨k, hk.1, by omega, hk.2.2, hk_min, hdrop_sum, hdrop_pre⟩

/-- Converse prefix-balance characterization: any nonempty list of valid prefix tokens satisfying
the arity-balance condition is `F.tokens` for a unique De Morgan formula `F`. -/
private theorem exists_formula_of_balance {arity : ℕ} :
    ∀ (m : ℕ) (toks : List FormulaToken), toks.length = m → 0 < m →
      (∀ t ∈ toks, ∀ i, t = .input i → i < arity) →
      listBalSum toks + 1 = m →
      (∀ u, 0 < u → u < m → u ≤ listBalSum (toks.take u)) →
      ∃ F : Formula Boolean.signature arity, F.tokens = toks := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro toks hlen hm hvar hsum hpre
    cases toks with
    | nil => simp at hlen; omega
    | cons t ts =>
      have hts_len : ts.length = m - 1 := by simp only [List.length_cons] at hlen; omega
      have hleaf : tokBalWt t = 0 → ts = [] := fun hw => by
        have hlen1 : m = 1 := by
          by_contra hne
          have h1 := hpre 1 Nat.one_pos (by omega)
          simp only [List.take_succ_cons, List.take_zero, listBalSum_cons, listBalSum_nil, hw,
            add_zero] at h1
          omega
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hbin : tokBalWt t = 2 →
          ∃ F0 F1 : Formula Boolean.signature arity, F0.tokens ++ F1.tokens = ts := fun hw => by
        obtain ⟨k, hk_pos, hk_lt, hk_sum, hk_min, hdrop_sum, hdrop_pre⟩ :=
          exists_bin_split hw (by omega) (fun u hu hlt => hpre u hu (by omega))
        have hdrop_len : (ts.drop k).length = ts.length - k := List.length_drop
        obtain ⟨F0, hF0⟩ := ih k (by omega) (ts.take k) (by rw [List.length_take]; omega) hk_pos
          (fun x hx => hvar x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx))) hk_sum
          (fun u hu hult => by rw [List.take_take, Nat.min_eq_left hult.le]; exact hk_min u hu hult)
        obtain ⟨F1, hF1⟩ := ih (ts.drop k).length (by omega) (ts.drop k) rfl (by omega)
          (fun x hx => hvar x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx)))
          hdrop_sum hdrop_pre
        exact ⟨F0, F1, by rw [hF0, hF1, List.take_append_drop]⟩
      cases t with
      | input i =>
        have hi : i < arity := hvar (.input i) List.mem_cons_self i rfl
        have hts_nil : ts = [] := hleaf rfl
        subst hts_nil
        exact ⟨.input ⟨i, hi⟩, rfl⟩
      | const b =>
        have hts_nil : ts = [] := hleaf rfl
        subst hts_nil
        exact ⟨Formula.const b, rfl⟩
      | not =>
        have hw : tokBalWt .not = 1 := rfl
        rw [listBalSum_cons, hw] at hsum
        have hts_pos : 0 < ts.length := by
          by_contra h0
          have hts0 : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hts0
          simp only [listBalSum_nil, List.length_singleton] at hsum hlen
          omega
        have hts_sum : listBalSum ts + 1 = ts.length := by omega
        have hts_pre : ∀ u, 0 < u → u < ts.length → u ≤ listBalSum (ts.take u) := by
          intro u hu hult
          have h := hpre (u + 1) (by omega) (by omega)
          simp only [List.take_succ_cons, listBalSum_cons, hw] at h
          omega
        obtain ⟨F0, hF0⟩ := ih ts.length (by omega) ts rfl hts_pos
          (fun x hx => hvar x (List.mem_cons_of_mem _ hx)) hts_sum hts_pre
        exact ⟨F0.not, by simp [Formula.tokens, Formula.not, hF0]⟩
      | and =>
        obtain ⟨F0, F1, hF⟩ := hbin rfl
        exact ⟨F0.and F1, by
          simp only [Formula.tokens, Formula.and, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hF]⟩
      | or =>
        obtain ⟨F0, F1, hF⟩ := hbin rfl
        exact ⟨F0.or F1, by
          simp only [Formula.tokens, Formula.or, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hF]⟩

/-! #### Pure heavy-path dyadic embedding and complete binary tree evaluation -/

/-- The 4-element monoid `T₂ = Bool → Bool` encoded as `(f false, f true)`. -/
private def t2Id : Bool × Bool := (false, true)

/-- Associative composition `(g ∘ f)(b) = g (f b)` in `T₂`. -/
private def t2Comp (g f : Bool × Bool) : Bool × Bool :=
  (if f.1 then g.2 else g.1, if f.2 then g.2 else g.1)

private theorem t2Comp_assoc (h g f : Bool × Bool) :
    t2Comp (t2Comp h g) f = t2Comp h (t2Comp g f) := by
  rcases h with ⟨h0, h1⟩; rcases g with ⟨g0, g1⟩; rcases f with ⟨f0, f1⟩
  cases h0 <;> cases h1 <;> cases g0 <;> cases g1 <;> cases f0 <;> cases f1 <;> rfl

private theorem t2Comp_id_left (f : Bool × Bool) : t2Comp t2Id f = f := by
  rcases f with ⟨f0, f1⟩; cases f0 <;> cases f1 <;> rfl

private theorem t2Comp_id_right (f : Bool × Bool) : t2Comp f t2Id = f := by
  rcases f with ⟨f0, f1⟩; cases f0 <;> cases f1 <;> rfl

/-- Constant unary function `fun _ => c` in `T₂`. -/
private def t2Const (c : Bool) : Bool × Bool := (c, c)

private theorem t2Comp_const (g : Bool × Bool) (c : Bool) :
    t2Comp g (t2Const c) = t2Const (if c then g.2 else g.1) := by
  cases c <;> rfl

/-- Node-level heavy-path data computed purely from a prefix token list `toks` (`F.tokens`) and
variable assignment `v : BitString arity`, matching Layers 3–7 of the circuit bit-for-bit. -/
private structure FormulaTreeData {arity : ℕ} (F : Formula Boolean.signature arity)
    (v : BitString arity) where
  /-- Prefix token array `F.tokens`. -/
  toks : List FormulaToken := F.tokens

/-- Subtree token count of a De Morgan formula (`F.tokens.length`). -/
private def fTokLen {arity : ℕ} (F : Formula Boolean.signature arity) : ℕ :=
  F.tokens.length

private theorem fTokLen_pos {arity : ℕ} (F : Formula Boolean.signature arity) :
    0 < fTokLen F := by
  cases F with
  | input _ => simp [fTokLen, Formula.tokens]
  | gate op args => cases op <;> simp [fTokLen, Formula.tokens]

/-- Subtree rooted at token offset `u` inside `F.tokens` (for `u < F.tokens.length`), together with
its exact token slice `[u, endTok F u)`. -/
private def subformulaAt {arity : ℕ} :
    (F : Formula Boolean.signature arity) → (u : ℕ) → Formula Boolean.signature arity
  | .input i, _ => .input i
  | .gate (.const b) _, _ => Formula.const b
  | .gate .not args, 0 => .gate .not args
  | .gate .not args, u + 1 => subformulaAt (args 0) u
  | .gate .and args, 0 => .gate .and args
  | .gate .and args, u + 1 =>
      if u < (args 0).tokens.length then subformulaAt (args 0) u
      else subformulaAt (args 1) (u - (args 0).tokens.length)
  | .gate .or args, 0 => .gate .or args
  | .gate .or args, u + 1 =>
      if u < (args 0).tokens.length then subformulaAt (args 0) u
      else subformulaAt (args 1) (u - (args 0).tokens.length)

/-- Exclusive token end offset `endTok F u = u + (subformulaAt F u).tokens.length`. -/
private def endTok {arity : ℕ} (F : Formula Boolean.signature arity) (u : ℕ) : ℕ :=
  u + (subformulaAt F u).tokens.length

private theorem drop_bin_eq_subformulaAt_append {arity : ℕ}
    {f0 f1 : Formula Boolean.signature arity} {u : ℕ} (hu : u < f0.tokens.length + f1.tokens.length)
    (ih0 : ∀ u < f0.tokens.length, ∃ suf, f0.tokens.drop u = (subformulaAt f0 u).tokens ++ suf)
    (ih1 : ∀ u < f1.tokens.length, ∃ suf, f1.tokens.drop u = (subformulaAt f1 u).tokens ++ suf) :
    ∃ suf : List FormulaToken, (f0.tokens ++ f1.tokens).drop u =
      (if u < f0.tokens.length then subformulaAt f0 u
       else subformulaAt f1 (u - f0.tokens.length)).tokens ++ suf := by
  by_cases h0 : u < f0.tokens.length
  · simp only [h0, ↓reduceIte]
    obtain ⟨suf, hsuf⟩ := ih0 u h0
    refine ⟨suf ++ f1.tokens, ?_⟩
    rw [List.drop_append_of_le_length h0.le, hsuf, List.append_assoc]
  · simp only [h0, ↓reduceIte]
    obtain ⟨suf, hsuf⟩ := ih1 (u - f0.tokens.length) (by omega)
    refine ⟨suf, ?_⟩
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hsuf]

private theorem drop_eq_subformulaAt_append {arity : ℕ} (F : Formula Boolean.signature arity) :
    ∀ u < F.tokens.length,
      ∃ suf : List FormulaToken, F.tokens.drop u = (subformulaAt F u).tokens ++ suf := by
  induction F with
  | input i =>
    intro u hu
    simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hu
    subst hu
    exact ⟨[], by simp [subformulaAt, Formula.tokens]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      intro u hu
      simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hu
      subst hu
      exact ⟨[], by simp [subformulaAt, Formula.tokens, Formula.const]⟩
    | not =>
      intro u hu
      cases u with
      | zero => exact ⟨[], by simp [subformulaAt]⟩
      | succ u =>
        simp only [Formula.tokens, List.length_cons, List.drop_succ_cons, subformulaAt] at hu ⊢
        exact ih 0 u (by omega)
    | and =>
      intro u hu
      cases u with
      | zero => exact ⟨[], by simp [subformulaAt]⟩
      | succ u =>
        simp only [Formula.tokens, List.length_cons, List.length_append, List.drop_succ_cons,
          subformulaAt] at hu ⊢
        exact drop_bin_eq_subformulaAt_append (by omega) (ih 0) (ih 1)
    | or =>
      intro u hu
      cases u with
      | zero => exact ⟨[], by simp [subformulaAt]⟩
      | succ u =>
        simp only [Formula.tokens, List.length_cons, List.length_append, List.drop_succ_cons,
          subformulaAt] at hu ⊢
        exact drop_bin_eq_subformulaAt_append (by omega) (ih 0) (ih 1)

private theorem endTok_le_length {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) : endTok F u ≤ F.tokens.length := by
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  have hlen := congrArg List.length hsuf
  simp only [List.length_drop, List.length_append] at hlen
  dsimp only [endTok]
  omega

private theorem slice_eq_subformulaAt_tokens {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) :
    (F.tokens.drop u).take (endTok F u - u) = (subformulaAt F u).tokens := by
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  rw [hsuf, endTok, Nat.add_sub_cancel_left, List.take_left]

/-- `endTok F u` is the unique `e ∈ (u, F.tokens.length]` where the slice balance drops to `-1`
for the first time. -/
private theorem isEndTok_iff {arity : ℕ} (F : Formula Boolean.signature arity)
    {u e : ℕ} (hu : u < F.tokens.length) (hue : u < e) (he : e ≤ F.tokens.length) :
    e = endTok F u ↔
      listBalSum ((F.tokens.drop u).take (e - u)) + 1 = e - u ∧
      ∀ w, u < w → w < e → w - u ≤ listBalSum ((F.tokens.drop u).take (w - u)) := by
  obtain ⟨hbal, hpre⟩ := formula_tokens_balance (subformulaAt F u)
  have hlen_sub : (subformulaAt F u).tokens.length = endTok F u - u := by
    dsimp only [endTok]; omega
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  constructor
  · rintro rfl
    rw [slice_eq_subformulaAt_tokens F hu, ← hlen_sub]
    refine ⟨hbal, fun w huw hwe => ?_⟩
    rw [hsuf, List.take_append_of_le_length (by omega)]
    exact hpre (w - u) (by omega) (by omega)
  · rintro ⟨hebal, hepre⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hpre (e - u) (by omega) (by omega)
      rw [hsuf, List.take_append_of_le_length (by omega)] at hebal
      omega
    · have hpos_sub : u < endTok F u := by
        dsimp only [endTok]
        have := fTokLen_pos (subformulaAt F u); dsimp only [fTokLen] at this; omega
      have h1 := hepre (endTok F u) hpos_sub hgt
      rw [slice_eq_subformulaAt_tokens F hu] at h1
      omega

/-- Ancestor characterization via prefix balance: `u ≤ v < endTok F u` iff `bal` stays non-negative
on every nonempty prefix of `F.tokens.drop u` up through `v`. -/
private theorem lt_endTok_iff {arity : ℕ} (F : Formula Boolean.signature arity)
    {u v : ℕ} (hu : u < F.tokens.length) :
    v < endTok F u ↔
      ∀ w, u < w → w ≤ v → w - u ≤ listBalSum ((F.tokens.drop u).take (w - u)) := by
  have hpos : u < endTok F u := by
    dsimp only [endTok]
    have := fTokLen_pos (subformulaAt F u); dsimp only [fTokLen] at this; omega
  have hspec := (isEndTok_iff F hu hpos (endTok_le_length F hu)).mp rfl
  constructor
  · intro hlt w huw hwv
    exact hspec.2 w huw (lt_of_le_of_lt hwv hlt)
  · intro hall
    by_contra hge
    push Not at hge
    have := hall (endTok F u) hpos hge
    omega

/-- Canonical dyadic interval index `⌈2 * a / 2 ^ q⌉` for heavy-path placement. -/
@[expose] def dyadicK (a q : ℕ) : ℕ := (2 * a + 2 ^ q - 1) / 2 ^ q

private theorem dyadicK_interval {a b q : ℕ} (hlen : 2 ^ q ≤ b - a) :
    2 * a ≤ dyadicK a q * 2 ^ q ∧ (dyadicK a q + 1) * 2 ^ q ≤ 2 * b := by
  have h2q : 0 < 2 ^ q := Nat.two_pow_pos q
  have hdiv := Nat.div_add_mod (2 * a + 2 ^ q - 1) (2 ^ q)
  have hmod : (2 * a + 2 ^ q - 1) % 2 ^ q < 2 ^ q := Nat.mod_lt _ h2q
  have hmul : dyadicK a q * 2 ^ q + (2 * a + 2 ^ q - 1) % 2 ^ q = 2 * a + 2 ^ q - 1 := by
    dsimp only [dyadicK]
    linarith [Nat.mul_comm (2 ^ q) ((2 * a + 2 ^ q - 1) / 2 ^ q)]
  constructor
  · omega
  · have : (dyadicK a q + 1) * 2 ^ q = dyadicK a q * 2 ^ q + 2 ^ q := by ring
    omega

private theorem dyadicK_lt {a b q r : ℕ} (hlen : 2 ^ q ≤ b - a) (hb : b < 2 ^ (r + 1))
    (hqr : q ≤ r) : dyadicK a q < 2 ^ (r + 2 - q) := by
  have hhi := (dyadicK_interval hlen).2
  have hpow : 2 ^ (r + 2 - q) * 2 ^ q = 2 ^ (r + 2) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h2b : 2 * b < 2 ^ (r + 2) := by
    have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
    omega
  have hlt : (dyadicK a q + 1) * 2 ^ q < 2 ^ (r + 2 - q) * 2 ^ q := by
    rw [hpow]; exact lt_of_le_of_lt hhi h2b
  have h1 := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- Extract the big-endian bitstring of length `len` representing `k < 2 ^ len`. -/
private def natBitsBE (len k : ℕ) : List Bool :=
  (List.range len).map fun t => k.testBit (len - 1 - t)

private theorem length_natBitsBE (len k : ℕ) : (natBitsBE len k).length = len := by
  simp [natBitsBE]

private theorem natBitsBE_getElem (len k t : ℕ) (ht : t < len) :
    (natBitsBE len k)[t]'(by rw [length_natBitsBE]; exact ht) = k.testBit (len - 1 - t) := by
  simp [natBitsBE]

/-- Evaluate a big-endian bitstring `p` as a natural number `< 2 ^ p.length`. -/
private def bitsBEVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + bitsBEVal bs

private theorem bitsBEVal_lt (p : List Bool) : bitsBEVal p < 2 ^ p.length := by
  induction p with
  | nil => simp [bitsBEVal]
  | cons b bs ih =>
    simp only [bitsBEVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem bitsBEVal_append (p q : List Bool) :
    bitsBEVal (p ++ q) = bitsBEVal p * 2 ^ q.length + bitsBEVal q := by
  induction p with
  | nil => simp [bitsBEVal]
  | cons b bs ih =>
    simp only [List.cons_append, bitsBEVal, List.length_append, ih, pow_add]
    ring

private theorem bitsBEVal_natBitsBE (len k : ℕ) (hk : k < 2 ^ len) :
    bitsBEVal (natBitsBE len k) = k := by
  induction len generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst hk; rfl
  | succ len ih =>
    have hsplit : natBitsBE (len + 1) k = k.testBit len :: natBitsBE len (k % 2 ^ len) := by
      refine List.ext_getElem (by simp [natBitsBE]) fun i hi _ => ?_
      cases i with
      | zero => simp [natBitsBE]
      | succ i =>
        have hi' : i < len := by simp only [length_natBitsBE] at hi; omega
        simp only [natBitsBE, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        have hlt : len - 1 - i < len := by omega
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
        congr 1; omega
    rw [hsplit, bitsBEVal, length_natBitsBE, ih (k % 2 ^ len) (Nat.mod_lt _ (Nat.two_pow_pos len))]
    have hdiv : k / 2 ^ len < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos len)]
      simpa only [pow_succ'] using hk
    have hcases : k / 2 ^ len = 0 ∨ k / 2 ^ len = 1 := by
      generalize k / 2 ^ len = q at hdiv
      omega
    have hbit : k.testBit len = decide (k / 2 ^ len = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]
    have hdm := Nat.div_add_mod k (2 ^ len)
    rcases hcases with h0 | h1
    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.toNat_false, zero_mul, zero_add]
      rw [h0, mul_zero, zero_add] at hdm
      exact hdm
    · simp only [h1, decide_true, Bool.toNat_true, one_mul]
      rw [h1, mul_one] at hdm
      exact hdm

/-- Dyadic interval `[bitsBEVal p * 2^(H - p.length), (bitsBEVal p + 1) * 2^(H - p.length))`
associated to a tree node `p` inside `[0, 2 ^ H)`. -/
private theorem dyadic_disjoint_of_interval_lt {H len1 len2 k1 k2 : ℕ}
    (h1 : len1 ≤ H) (h2 : len2 ≤ H)
    (hk1 : k1 < 2 ^ len1) (hk2 : k2 < 2 ^ len2)
    (hsep : (k1 + 1) * 2 ^ (H - len1) ≤ k2 * 2 ^ (H - len2)) :
    ¬ (natBitsBE len1 k1 <+: natBitsBE len2 k2) ∧
    ¬ (natBitsBE len2 k2 <+: natBitsBE len1 k1) := by
  have hprefix_interval : ∀ {l1 l2 a1 a2 : ℕ}, l1 ≤ H → l2 ≤ H → a1 < 2 ^ l1 → a2 < 2 ^ l2 →
      natBitsBE l1 a1 <+: natBitsBE l2 a2 →
      a1 * 2 ^ (H - l1) ≤ a2 * 2 ^ (H - l2) ∧
      (a2 + 1) * 2 ^ (H - l2) ≤ (a1 + 1) * 2 ^ (H - l1) := by
    intro l1 l2 a1 a2 hl1 hl2 ha1 ha2 ⟨suf, hsuf⟩
    have hl12 : l1 ≤ l2 := by
      have := congrArg List.length hsuf
      simp only [List.length_append, length_natBitsBE] at this; omega
    have hsuf_len : suf.length = l2 - l1 := by
      have := congrArg List.length hsuf
      simp only [List.length_append, length_natBitsBE] at this; omega
    have hval := congrArg bitsBEVal hsuf
    rw [bitsBEVal_append, bitsBEVal_natBitsBE l1 a1 ha1, bitsBEVal_natBitsBE l2 a2 ha2,
      hsuf_len] at hval
    have hpow : 2 ^ (l2 - l1) * 2 ^ (H - l2) = 2 ^ (H - l1) := by
      rw [← pow_add]; congr 1; omega
    have hsuf_lt : bitsBEVal suf < 2 ^ (l2 - l1) := by
      rw [← hsuf_len]; exact bitsBEVal_lt suf
    constructor
    · calc a1 * 2 ^ (H - l1) = a1 * 2 ^ (l2 - l1) * 2 ^ (H - l2) := by rw [mul_assoc, hpow]
        _ ≤ (a1 * 2 ^ (l2 - l1) + bitsBEVal suf) * 2 ^ (H - l2) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ = a2 * 2 ^ (H - l2) := by rw [hval]
    · calc (a2 + 1) * 2 ^ (H - l2) =
            (a1 * 2 ^ (l2 - l1) + bitsBEVal suf + 1) * 2 ^ (H - l2) := by rw [hval]
        _ ≤ (a1 * 2 ^ (l2 - l1) + 2 ^ (l2 - l1)) * 2 ^ (H - l2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (a1 + 1) * (2 ^ (l2 - l1) * 2 ^ (H - l2)) := by ring
        _ = (a1 + 1) * 2 ^ (H - l1) := by rw [hpow]
  have hpos1 : 0 < 2 ^ (H - len1) := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ (H - len2) := Nat.two_pow_pos _
  constructor
  · intro hp
    have ⟨_, hhi⟩ := hprefix_interval h1 h2 hk1 hk2 hp
    have : k2 * 2 ^ (H - len2) < (k2 + 1) * 2 ^ (H - len2) := by nlinarith
    omega
  · intro hp
    have ⟨hlo, _⟩ := hprefix_interval h2 h1 hk2 hk1 hp
    have : k1 * 2 ^ (H - len1) < (k1 + 1) * 2 ^ (H - len1) := by nlinarith
    omega

/-- Heavy-path decomposition of a De Morgan formula `F`: returns the list of heavy-chain items
`(opTag, a_offset, q_exp, lightChild?)` from the head down to the heavy tail leaf. -/
private inductive ChainItem (arity : ℕ) where
  | leaf (val : Bool) (a : ℕ)
  | not (a : ℕ)
  | bin (isOr : Bool) (a : ℕ) (light : Formula Boolean.signature arity)

private def heavyChain {arity : ℕ} (v : BitString arity) :
    (F : Formula Boolean.signature arity) → ℕ → List (ChainItem arity)
  | .input i, a => [.leaf (v i) a]
  | .gate (.const b) _, a => [.leaf b a]
  | .gate .not args, a => .not a :: heavyChain v (args 0) (a + 1)
  | .gate .and args, a =>
      if (args 1).tokens.length ≤ (args 0).tokens.length then
        .bin false a (args 1) :: heavyChain v (args 0) (a + 1 + (args 1).tokens.length)
      else
        .bin false a (args 0) :: heavyChain v (args 1) (a + 1 + (args 0).tokens.length)
  | .gate .or args, a =>
      if (args 1).tokens.length ≤ (args 0).tokens.length then
        .bin true a (args 1) :: heavyChain v (args 0) (a + 1 + (args 1).tokens.length)
      else
        .bin true a (args 0) :: heavyChain v (args 1) (a + 1 + (args 0).tokens.length)

/-- Action of a single `ChainItem` in the 4-element monoid `T₂`. -/
private def chainItemT2 {arity : ℕ} (v : BitString arity) : ChainItem arity → Bool × Bool
  | .leaf b _ => t2Const b
  | .not _ => (true, false)
  | .bin false _ light => (false, light.eval Boolean.interpretation v)
  | .bin true _ light => (light.eval Boolean.interpretation v, true)

/-- Folding `t2Comp` along `heavyChain` evaluates `F` identically to `t2Const (F.eval v)`. -/
private theorem foldr_t2Comp_heavyChain {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (a : ℕ) :
    (heavyChain v F a).foldr (fun item acc => t2Comp (chainItemT2 v item) acc) t2Id =
      t2Const (F.eval Boolean.interpretation v) := by
  induction F generalizing a with
  | input i =>
    simp [heavyChain, chainItemT2, t2Comp_id_right, Formula.eval]
  | gate op args ih =>
    cases op with
    | const b =>
      simp [heavyChain, chainItemT2, t2Comp_id_right, Formula.eval, Boolean.interpretation]
    | not =>
      simp only [heavyChain, List.foldr_cons]
      rw [ih 0]
      simp only [chainItemT2, t2Comp_const, Formula.eval, Boolean.interpretation]
      cases (args 0).eval Boolean.interpretation v <;> rfl
    | and =>
      simp only [heavyChain]
      split_ifs <;>
        (simp only [List.foldr_cons]; first | rw [ih 0] | rw [ih 1];
         simp only [chainItemT2, t2Comp_const, Formula.eval, Boolean.interpretation];
         cases (args 0).eval Boolean.interpretation v <;>
           cases (args 1).eval Boolean.interpretation v <;> rfl)
    | or =>
      simp only [heavyChain]
      split_ifs <;>
        (simp only [List.foldr_cons]; first | rw [ih 0] | rw [ih 1];
         simp only [chainItemT2, t2Comp_const, Formula.eval, Boolean.interpretation];
         cases (args 0).eval Boolean.interpretation v <;>
           cases (args 1).eval Boolean.interpretation v <;> rfl)

/-- Dyadic placement descriptor of a `ChainItem` inside `[0, 2 ^ (r + 2))`. -/
private def chainItemQ {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ _ => 0
  | .not _ => 0
  | .bin _ _ light => Nat.log 2 light.tokens.length

private def chainItemA {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ a => a
  | .not a => a
  | .bin _ a _ => a

private def chainItemSpan {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ _ => 1
  | .not _ => 1
  | .bin _ _ light => 1 + light.tokens.length

private theorem chainItem_pow_le_span {arity : ℕ} (item : ChainItem arity) :
    2 ^ chainItemQ item ≤ chainItemSpan item := by
  cases item with
  | leaf _ _ => simp [chainItemQ, chainItemSpan]
  | not _ => simp [chainItemQ, chainItemSpan]
  | bin _ _ light =>
    have hpos : 0 < light.tokens.length := fTokLen_pos light
    have hle := Nat.pow_log_le_self 2 hpos.ne'
    dsimp only [chainItemQ, chainItemSpan]
    omega

private theorem heavyChain_intervals_bin_step {arity : ℕ} {isOr : Bool}
    {a totalLen : ℕ} {light heavy : Formula Boolean.signature arity}
    {rest : List (ChainItem arity)}
    (hlen : totalLen = 1 + heavy.tokens.length + light.tokens.length)
    (hle : light.tokens.length ≤ heavy.tokens.length)
    (hrest :
      (∀ i, (hi : i < rest.length) →
        a + 1 + light.tokens.length ≤ chainItemA (rest[i]'hi) ∧
        chainItemA (rest[i]'hi) + chainItemSpan (rest[i]'hi) ≤
          a + 1 + light.tokens.length + heavy.tokens.length) ∧
      (∀ i j, (hi : i < rest.length) → (hj : j < rest.length) → i < j →
        chainItemA (rest[i]'hi) + chainItemSpan (rest[i]'hi) ≤ chainItemA (rest[j]'hj)) ∧
      (∀ item ∈ rest, ∀ isOr' a' light', item = .bin isOr' a' light' →
        2 * light'.tokens.length < heavy.tokens.length)) :
    let ch := ChainItem.bin isOr a light :: rest
    (∀ i, (hi : i < ch.length) →
      a ≤ chainItemA (ch[i]'hi) ∧ chainItemA (ch[i]'hi) + chainItemSpan (ch[i]'hi) ≤ a + totalLen) ∧
    (∀ i j, (hi : i < ch.length) → (hj : j < ch.length) → i < j →
      chainItemA (ch[i]'hi) + chainItemSpan (ch[i]'hi) ≤ chainItemA (ch[j]'hj)) ∧
    (∀ item ∈ ch, ∀ isOr' a' light', item = .bin isOr' a' light' →
      2 * light'.tokens.length < totalLen) := by
  obtain ⟨hb, ho, hl⟩ := hrest
  refine ⟨fun k hk => ?_, fun k l hk hl' hkl => ?_, fun item hmem => ?_⟩
  · cases k with
    | zero => simp only [List.getElem_cons_zero, chainItemA, chainItemSpan]; omega
    | succ k =>
      simp only [List.length_cons, List.getElem_cons_succ] at hk ⊢
      have := hb k (by omega)
      omega
  · cases k with
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
          chainItemA, chainItemSpan] at hl' ⊢
        exact le_trans (by omega) (hb l (by omega)).1
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        simp only [List.length_cons, List.getElem_cons_succ] at hk hl' ⊢
        exact ho k l (by omega) (by omega) (by omega)
  · simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · intro _ _ _ h; cases h; omega
    · intro isOr' a' light' heq
      have := hl item hmem isOr' a' light' heq
      omega

private theorem heavyChain_intervals_bin {arity : ℕ} (v : BitString arity)
    {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature arity) (a : ℕ)
    (ih : ∀ j : Fin (Boolean.signature.Arity op), ∀ a' : ℕ,
      let ch := heavyChain v (args j) a'
      (∀ k, (hk : k < ch.length) →
        a' ≤ chainItemA (ch[k]'hk) ∧
        chainItemA (ch[k]'hk) + chainItemSpan (ch[k]'hk) ≤ a' + (args j).tokens.length) ∧
      (∀ k l, (hk : k < ch.length) → (hl : l < ch.length) → k < l →
        chainItemA (ch[k]'hk) + chainItemSpan (ch[k]'hk) ≤ chainItemA (ch[l]'hl)) ∧
      (∀ item ∈ ch, ∀ isOr a'' light, item = .bin isOr a'' light →
        2 * light.tokens.length < (args j).tokens.length)) :
    let ch := heavyChain v (.gate op args) a
    (∀ k, (hk : k < ch.length) →
      a ≤ chainItemA (ch[k]'hk) ∧
      chainItemA (ch[k]'hk) + chainItemSpan (ch[k]'hk) ≤ a + (Formula.gate op args).tokens.length) ∧
    (∀ k l, (hk : k < ch.length) → (hl : l < ch.length) → k < l →
      chainItemA (ch[k]'hk) + chainItemSpan (ch[k]'hk) ≤ chainItemA (ch[l]'hl)) ∧
    (∀ item ∈ ch, ∀ isOr a' light, item = .bin isOr a' light →
      2 * light.tokens.length < (Formula.gate op args).tokens.length) := by
  rcases hop with rfl | rfl <;>
    (have hlen_eq : (Formula.gate _ args).tokens.length =
        1 + (args 0).tokens.length + (args 1).tokens.length := by
       simp [Formula.tokens]
       omega
     simp only [heavyChain]
     split_ifs with hle
     · exact heavyChain_intervals_bin_step hlen_eq hle (ih 0 (a + 1 + (args 1).tokens.length))
     · exact heavyChain_intervals_bin_step (by omega) (by omega)
         (ih 1 (a + 1 + (args 0).tokens.length)))

/-- Contiguous interval invariant of `heavyChain v F a`: the items partition
`[a, a + F.tokens.length)` and every binary light child satisfies
`2 * light.tokens.length < F.tokens.length`. -/
private theorem heavyChain_intervals {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (a : ℕ) :
    (∀ i, (hi : i < (heavyChain v F a).length) →
      a ≤ chainItemA ((heavyChain v F a)[i]'hi) ∧
      chainItemA ((heavyChain v F a)[i]'hi) + chainItemSpan ((heavyChain v F a)[i]'hi) ≤
        a + F.tokens.length) ∧
    (∀ i j, (hi : i < (heavyChain v F a).length) → (hj : j < (heavyChain v F a).length) → i < j →
      chainItemA ((heavyChain v F a)[i]'hi) + chainItemSpan ((heavyChain v F a)[i]'hi) ≤
        chainItemA ((heavyChain v F a)[j]'hj)) ∧
    (∀ item ∈ heavyChain v F a, ∀ isOr a' light, item = .bin isOr a' light →
      2 * light.tokens.length < F.tokens.length) := by
  have hleaf (b : Bool) (G : Formula Boolean.signature arity) (a : ℕ)
      (hch : heavyChain v G a = [.leaf b a]) (hlen : G.tokens.length = 1) :
      (∀ i, (hi : i < (heavyChain v G a).length) →
        a ≤ chainItemA ((heavyChain v G a)[i]'hi) ∧
        chainItemA ((heavyChain v G a)[i]'hi) + chainItemSpan ((heavyChain v G a)[i]'hi) ≤
          a + G.tokens.length) ∧
      (∀ i j, (hi : i < (heavyChain v G a).length) → (hj : j < (heavyChain v G a).length) →
        i < j → chainItemA ((heavyChain v G a)[i]'hi) + chainItemSpan ((heavyChain v G a)[i]'hi) ≤
          chainItemA ((heavyChain v G a)[j]'hj)) ∧
      (∀ item ∈ heavyChain v G a, ∀ isOr a' light, item = .bin isOr a' light →
        2 * light.tokens.length < G.tokens.length) := by
    simp only [hch, hlen, List.length_singleton, List.mem_singleton]
    refine ⟨fun k hk => ?_, fun k l hk hl hkl => by omega, fun item hmem _ _ _ h => ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simp [chainItemA, chainItemSpan]
    · subst hmem
      cases h
  induction F generalizing a with
  | input i => exact hleaf (v i) (.input i) a rfl rfl
  | gate op args ih =>
    cases op with
    | const b => exact hleaf b (.gate (.const b) args) a rfl (by simp [Formula.tokens])
    | not =>
      obtain ⟨hb0, ho0, hl0⟩ := ih 0 (a + 1)
      have hlen_eq : (Formula.gate Boolean.Op.not args).tokens.length =
          1 + (args 0).tokens.length := by simp [Formula.tokens]; omega
      refine ⟨fun k hk => ?_, fun k l hk hl hkl => ?_, fun item hmem => ?_⟩
      · cases k with
        | zero => simp [heavyChain, chainItemA, chainItemSpan, hlen_eq]
        | succ k =>
          simp only [heavyChain, List.length_cons, List.getElem_cons_succ] at hk ⊢
          have := hb0 k (by omega)
          omega
      · cases k with
        | zero =>
          cases l with
          | zero => omega
          | succ l =>
            simp only [heavyChain, List.length_cons, List.getElem_cons_zero,
              List.getElem_cons_succ, chainItemA, chainItemSpan] at hl ⊢
            exact (hb0 l (by omega)).1
        | succ k =>
          cases l with
          | zero => omega
          | succ l =>
            simp only [heavyChain, List.length_cons, List.getElem_cons_succ] at hk hl ⊢
            exact ho0 k l (by omega) (by omega) (by omega)
      · simp only [heavyChain, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · intro _ _ _ h; cases h
        · intro isOr a' light heq
          have := hl0 item hmem isOr a' light heq
          omega
    | and => exact heavyChain_intervals_bin v (Or.inl rfl) args a ih
    | or => exact heavyChain_intervals_bin v (Or.inr rfl) args a ih

/-- Node tag in the fixed complete binary evaluation tree `B`. -/
private inductive TreeTag where
  | none
  | const0
  | const1
  | not
  | andLeft
  | orLeft
  deriving DecidableEq

/-- Bottom-up `T₂` evaluation on a complete binary tree of height `D`, given a tag function
`tag : List Bool → TreeTag`. At depth `D` (`p.length = D`) children are unused; at depth `< D`
untagged nodes compose left child ∘ right child, while `.andLeft`/`.orLeft` read bit 0 of the
left child `p ++ [false]`. -/
private def evalTreeB (D : ℕ) (tag : List Bool → TreeTag) :
    (rem : ℕ) → List Bool → Bool × Bool
  | 0, p =>
      match tag p with
      | .const0 => t2Const false
      | .const1 => t2Const true
      | .not => (true, false)
      | _ => t2Id
  | rem + 1, p =>
      let L := evalTreeB D tag rem (p ++ [false])
      let R := evalTreeB D tag rem (p ++ [true])
      match tag p with
      | .none => t2Comp L R
      | .const0 => t2Const false
      | .const1 => t2Const true
      | .not => (true, false)
      | .andLeft => (false, L.1)
      | .orLeft => (L.1, true)

/-- If no node in the subtree rooted at `p` (of height `rem`) carries a non-`.none` tag, then
`evalTreeB` evaluates that subtree to `t2Id`. -/
private theorem evalTreeB_eq_id_of_none (D : ℕ) (tag : List Bool → TreeTag) :
    ∀ (rem : ℕ) (p : List Bool),
      (∀ q, q.length ≤ rem → tag (p ++ q) = .none) →
      evalTreeB D tag rem p = t2Id := by
  intro rem
  induction rem with
  | zero =>
    intro p h
    have h0 := h [] (Nat.zero_le 0)
    simp only [List.append_nil] at h0
    simp [evalTreeB, h0]
  | succ rem ih =>
    intro p h
    have h0 := h [] (Nat.zero_le _)
    simp only [List.append_nil] at h0
    have hL : evalTreeB D tag rem (p ++ [false]) = t2Id :=
      ih (p ++ [false]) fun q hq => by
        rw [List.append_assoc]; exact h (false :: q) (by simp; omega)
    have hR : evalTreeB D tag rem (p ++ [true]) = t2Id :=
      ih (p ++ [true]) fun q hq => by
        rw [List.append_assoc]; exact h (true :: q) (by simp; omega)
    simp [evalTreeB, h0, hL, hR, t2Comp_id_left]

private theorem dyadic_singleton_of_root {H prefixLen prefixK : ℕ}
    {items : List (ℕ × ℕ × (Bool × Bool))} {it : ℕ × ℕ × (Bool × Bool)}
    (hit_mem : it ∈ items) (hit_len : it.1 = prefixLen)
    (hmem : ∀ x ∈ items, prefixLen ≤ x.1 ∧ x.1 ≤ H ∧ x.2.1 < 2 ^ x.1 ∧
      prefixK * 2 ^ (H - prefixLen) ≤ x.2.1 * 2 ^ (H - x.1) ∧
      (x.2.1 + 1) * 2 ^ (H - x.1) ≤ (prefixK + 1) * 2 ^ (H - prefixLen))
    (hord : ∀ i j, (hi : i < items.length) → (hj : j < items.length) → i < j →
      ((items[i]'hi).2.1 + 1) * 2 ^ (H - (items[i]'hi).1) ≤
        (items[j]'hj).2.1 * 2 ^ (H - (items[j]'hj).1)) :
    items = [it] := by
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hit_mem
  have hlen_eq : items.length = 1 := by
    by_contra hne
    have h2 : 2 ≤ items.length := by omega
    have hpos0 := Nat.two_pow_pos (H - prefixLen)
    by_cases hi0 : i₀ = 0
    · subst hi0
      have h1 := hmem (items[0]'hi₀) hit_mem
      have h2' := hmem (items[1]'(by omega)) (List.getElem_mem _)
      have hs := hord 0 1 hi₀ (by omega) (by decide)
      have hpos := Nat.two_pow_pos (H - (items[1]'(by omega)).1)
      rw [hit_len] at h1 hs
      have hk : (items[0]'hi₀).2.1 = prefixK := by nlinarith
      rw [hk] at hs
      nlinarith
    · have h1 := hmem (items[0]'(by omega)) (List.getElem_mem _)
      have h2' := hmem (items[i₀]'hi₀) hit_mem
      have hs := hord 0 i₀ (by omega) hi₀ (by omega)
      have hpos := Nat.two_pow_pos (H - (items[0]'(by omega)).1)
      rw [hit_len] at h2' hs
      have hk : (items[i₀]'hi₀).2.1 = prefixK := by nlinarith
      rw [hk] at hs
      nlinarith
  cases items with
  | nil => simp at hlen_eq
  | cons a rest =>
    simp only [List.length_cons, Nat.add_eq_right] at hlen_eq
    have hnil := List.eq_nil_of_length_eq_zero hlen_eq
    subst hnil
    simp only [List.mem_singleton] at hit_mem
    rw [hit_mem]

private theorem dyadic_item_split {H prefixLen prefixK d : ℕ}
    {it : ℕ × ℕ × (Bool × Bool)} (hd : H - prefixLen = d + 1)
    (hgt : prefixLen + 1 ≤ it.1) (hleH : it.1 ≤ H)
    (hlo : prefixK * 2 ^ (H - prefixLen) ≤ it.2.1 * 2 ^ (H - it.1))
    (hhi : (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (prefixK + 1) * 2 ^ (H - prefixLen)) :
    let mid := (2 * prefixK + 1) * 2 ^ d
    let isL := decide ((it.2.1 + 1) * 2 ^ (H - it.1) ≤ mid)
    ((isL = true ∧ (2 * prefixK) * 2 ^ d ≤ it.2.1 * 2 ^ (H - it.1) ∧
        (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (2 * prefixK + 1) * 2 ^ d) ∨
      (isL = false ∧ (2 * prefixK + 1) * 2 ^ d ≤ it.2.1 * 2 ^ (H - it.1) ∧
        (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (2 * prefixK + 2) * 2 ^ d)) ∧
    natBitsBE (it.1 - prefixLen) (it.2.1 % 2 ^ (it.1 - prefixLen)) =
      (!isL) :: natBitsBE (it.1 - (prefixLen + 1)) (it.2.1 % 2 ^ (it.1 - (prefixLen + 1))) := by
  intro mid isL
  set s := it.1 - (prefixLen + 1)
  have hs1 : it.1 - prefixLen = s + 1 := by omega
  have hpow_d : 2 ^ (H - prefixLen) = 2 * 2 ^ d := by rw [hd, pow_succ']
  have hdiv_d : 2 ^ s * 2 ^ (H - it.1) = 2 ^ d := by
    rw [← pow_add]
    congr 1
    omega
  have hlo' : (2 * prefixK) * 2 ^ d ≤ it.2.1 * 2 ^ (H - it.1) := by
    rw [hpow_d] at hlo
    nlinarith
  have hhi' : (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (2 * prefixK + 2) * 2 ^ d := by
    rw [hpow_d] at hhi
    nlinarith
  have hpos_it := Nat.two_pow_pos (H - it.1)
  have hlo_k : 2 * prefixK * 2 ^ s ≤ it.2.1 :=
    Nat.le_of_mul_le_mul_right (by rw [mul_assoc, hdiv_d]; exact hlo') hpos_it
  have hhi_k : it.2.1 < (2 * prefixK + 2) * 2 ^ s := by
    have : it.2.1 + 1 ≤ (2 * prefixK + 2) * 2 ^ s :=
      Nat.le_of_mul_le_mul_right (by rw [mul_assoc, hdiv_d]; exact hhi') hpos_it
    omega
  have hdist0 : prefixK * (2 * 2 ^ s) = 2 * prefixK * 2 ^ s := by ring
  have hdist1 : (2 * prefixK + 1) * 2 ^ s = 2 * prefixK * 2 ^ s + 2 ^ s := by ring
  have hdist2 : (2 * prefixK + 2) * 2 ^ s = 2 * prefixK * 2 ^ s + 2 * 2 ^ s := by ring
  have hmod_eq : it.2.1 % 2 ^ (it.1 - prefixLen) = it.2.1 - 2 * prefixK * 2 ^ s := by
    have hpow_s1 : 2 ^ (it.1 - prefixLen) = 2 * 2 ^ s := by rw [hs1, pow_succ']
    have hdecomp : it.2.1 = prefixK * 2 ^ (it.1 - prefixLen) + (it.2.1 - 2 * prefixK * 2 ^ s) := by
      rw [hpow_s1, hdist0]
      omega
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_comm prefixK _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow_s1]; omega)]
  have hhalf :
      (isL = true ∧ (2 * prefixK) * 2 ^ d ≤ it.2.1 * 2 ^ (H - it.1) ∧
        (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (2 * prefixK + 1) * 2 ^ d ∧
        (it.2.1 % 2 ^ (s + 1)) / 2 ^ s = 0) ∨
      (isL = false ∧ (2 * prefixK + 1) * 2 ^ d ≤ it.2.1 * 2 ^ (H - it.1) ∧
        (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (2 * prefixK + 2) * 2 ^ d ∧
        (it.2.1 % 2 ^ (s + 1)) / 2 ^ s = 1) := by
    by_cases hlt_mid : it.2.1 < (2 * prefixK + 1) * 2 ^ s
    · left
      have hle_mid : (it.2.1 + 1) * 2 ^ (H - it.1) ≤ mid := by
        calc (it.2.1 + 1) * 2 ^ (H - it.1)
            ≤ ((2 * prefixK + 1) * 2 ^ s) * 2 ^ (H - it.1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (2 * prefixK + 1) * (2 ^ s * 2 ^ (H - it.1)) := by ring
          _ = mid := by rw [hdiv_d]
      refine ⟨by simp [isL, hle_mid], hlo', hle_mid, ?_⟩
      rw [← hs1, hmod_eq]
      exact Nat.div_eq_of_lt (by omega)
    · right
      have hge_mid : mid ≤ it.2.1 * 2 ^ (H - it.1) := by
        calc mid = (2 * prefixK + 1) * (2 ^ s * 2 ^ (H - it.1)) := by rw [hdiv_d]
          _ = ((2 * prefixK + 1) * 2 ^ s) * 2 ^ (H - it.1) := by ring
          _ ≤ it.2.1 * 2 ^ (H - it.1) := Nat.mul_le_mul_right _ (by omega)
      have hnot_left : ¬ ((it.2.1 + 1) * 2 ^ (H - it.1) ≤ mid) := by nlinarith
      refine ⟨by simp [isL, hnot_left], hge_mid, hhi', ?_⟩
      rw [← hs1, hmod_eq]
      have h1 : 1 ≤ (it.2.1 - 2 * prefixK * 2 ^ s) / 2 ^ s :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr (by omega)
      have h2 : (it.2.1 - 2 * prefixK * 2 ^ s) / 2 ^ s < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr (by omega)
      omega
  refine ⟨hhalf.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩), ?_⟩
  refine List.ext_getElem (by simp [length_natBitsBE, hs1]) fun i hi _ => ?_
  cases i with
  | zero =>
    simp only [natBitsBE, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
      hs1, Nat.add_sub_cancel, Nat.sub_zero, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases hhalf with ⟨hL, _, _, hdiv⟩ | ⟨hR, _, _, hdiv⟩
    · rw [hL, hdiv]
      rfl
    · rw [hR, hdiv]
      rfl
  | succ i =>
    have hi' : i < s := by
      simp only [length_natBitsBE, hs1] at hi
      omega
    simp only [natBitsBE, List.getElem_map, List.getElem_range, List.getElem_cons_succ, hs1,
      show s + 1 - 1 - (i + 1) = s - 1 - i by omega, Nat.testBit_mod_two_pow,
      show s - 1 - i < s by omega, show s - 1 - i < s + 1 by omega, decide_true, Bool.true_and]

private theorem dyadic_items_partition_ordered {H mid : ℕ}
    (items : List (ℕ × ℕ × (Bool × Bool)))
    (hord : ∀ i j, (hi : i < items.length) → (hj : j < items.length) → i < j →
      ((items[i]'hi).2.1 + 1) * 2 ^ (H - (items[i]'hi).1) ≤
        (items[j]'hj).2.1 * 2 ^ (H - (items[j]'hj).1)) :
    let isLeft : (ℕ × ℕ × (Bool × Bool)) → Bool := fun it =>
      decide ((it.2.1 + 1) * 2 ^ (H - it.1) ≤ mid)
    items = items.filter isLeft ++ items.filter (fun it => !(isLeft it)) := by
  intro isLeft
  have hmono : ∀ i j, (hi : i < items.length) → (hj : j < items.length) → i < j →
      isLeft (items[j]'hj) = true → isLeft (items[i]'hi) = true := by
    intro i j hi hj hij hL
    have hs := hord i j hi hj hij
    have hmid_j : ((items[j]'hj).2.1 + 1) * 2 ^ (H - (items[j]'hj).1) ≤ mid := by
      simpa only [isLeft, decide_eq_true_eq] using hL
    have : (items[j]'hj).2.1 * 2 ^ (H - (items[j]'hj).1) ≤
        ((items[j]'hj).2.1 + 1) * 2 ^ (H - (items[j]'hj).1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    simpa only [isLeft, decide_eq_true_eq] using (show _ ≤ mid by omega)
  clear hord
  induction items with
  | nil => rfl
  | cons a as iha =>
    have hmono_as : ∀ i j, (hi : i < as.length) → (hj : j < as.length) → i < j →
        isLeft (as[j]'hj) = true → isLeft (as[i]'hi) = true := fun i j hi hj hij =>
      hmono (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
    by_cases ha : isLeft a = true
    · simp only [List.filter_cons, ha, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact congrArg (a :: ·) (iha hmono_as)
    · have haf : isLeft a = false := Bool.eq_false_iff.mpr ha
      have hall_f : ∀ x ∈ as, isLeft x = false := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        by_contra hne
        have := hmono 0 (j + 1) (by simp) (by simp; omega) (by omega)
          (Bool.eq_true_of_not_eq_false hne)
        simp [haf] at this
      have hfl : as.filter isLeft = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [hall_f x hx]
      have hfr : as.filter (fun x => !(isLeft x)) = as :=
        List.filter_eq_self.mpr fun x hx => by simp [hall_f x hx]
      simp [haf, hfl, hfr]

private theorem foldr_t2Comp_append (xs ys : List (ℕ × ℕ × (Bool × Bool))) :
    (xs ++ ys).foldr (fun it acc => t2Comp it.2.2 acc) t2Id =
      t2Comp (xs.foldr (fun it acc => t2Comp it.2.2 acc) t2Id)
        (ys.foldr (fun it acc => t2Comp it.2.2 acc) t2Id) := by
  induction xs with
  | nil => simp [t2Comp_id_left]
  | cons x xs ihx => simp [ihx, t2Comp_assoc]

/-- **Dyadic interval composition lemma**: if a sorted antichain of dyadic intervals
`(len_i, k_i, val_i)` inside `[0, 2 ^ H)` sits strictly below root `p₀`, with `tag` placing
`val_i` at `p₀ ++ natBitsBE len_i k_i` and `.none` at every proper prefix of those paths and every
disjoint subtree, then `evalTreeB` at `p₀` computes the left-to-right `t2Comp` product of all
`val_i`! -/
private theorem evalTreeB_dyadic_fold (D H : ℕ) (tag : List Bool → TreeTag) :
    ∀ (rem : ℕ) (p₀ : List Bool) (prefixLen prefixK : ℕ)
      (items : List (ℕ × ℕ × (Bool × Bool))),
      H - prefixLen ≤ rem →
      prefixLen ≤ H →
      prefixK < 2 ^ prefixLen →
      (∀ it ∈ items, prefixLen ≤ it.1 ∧ it.1 ≤ H ∧ it.2.1 < 2 ^ it.1 ∧
        prefixK * 2 ^ (H - prefixLen) ≤ it.2.1 * 2 ^ (H - it.1) ∧
        (it.2.1 + 1) * 2 ^ (H - it.1) ≤ (prefixK + 1) * 2 ^ (H - prefixLen)) →
      (∀ i j, (hi : i < items.length) → (hj : j < items.length) → i < j →
        ((items[i]'hi).2.1 + 1) * 2 ^ (H - (items[i]'hi).1) ≤
          (items[j]'hj).2.1 * 2 ^ (H - (items[j]'hj).1)) →
      (∀ it ∈ items,
        evalTreeB D tag (rem - (it.1 - prefixLen))
          (p₀ ++ natBitsBE (it.1 - prefixLen) (it.2.1 % 2 ^ (it.1 - prefixLen))) = it.2.2) →
      (∀ q : List Bool, q.length ≤ rem →
        (∀ it ∈ items, ¬ (natBitsBE (it.1 - prefixLen) (it.2.1 % 2 ^ (it.1 - prefixLen)) <+: q)) →
        tag (p₀ ++ q) = .none) →
      evalTreeB D tag rem p₀ = items.foldr (fun it acc => t2Comp it.2.2 acc) t2Id := by
  intro rem p₀ prefixLen prefixK items hHrem hplen hpk hmem hord heval hnone
  induction hd : H - prefixLen generalizing rem p₀ prefixLen prefixK items with
  | zero =>
    obtain rfl : prefixLen = H := by omega
    cases items with
    | nil =>
      exact evalTreeB_eq_id_of_none D tag rem p₀ fun q hq => hnone q hq (fun _ h => by cases h)
    | cons it rest =>
      have hlen1 : it.1 = prefixLen := by
        have := hmem it List.mem_cons_self
        omega
      rw [dyadic_singleton_of_root List.mem_cons_self hlen1 hmem hord] at heval ⊢
      simpa only [hlen1, Nat.sub_self, natBitsBE, List.range_zero, List.map_nil, List.append_nil,
        Nat.sub_zero, List.foldr_cons, List.foldr_nil, t2Comp_id_right] using
        heval it List.mem_cons_self
  | succ d ih =>
    have hrem_pos : 0 < rem := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hrem_pos.ne' with ⟨rem', rfl⟩
    by_cases hhere : ∃ it ∈ items, it.1 = prefixLen
    · obtain ⟨it, hit_mem, hit_len⟩ := hhere
      rw [dyadic_singleton_of_root hit_mem hit_len hmem hord] at heval ⊢
      simpa only [hit_len, Nat.sub_self, natBitsBE, List.range_zero, List.map_nil, List.append_nil,
        Nat.sub_zero, List.foldr_cons, List.foldr_nil, t2Comp_id_right] using
        heval it List.mem_cons_self
    · push Not at hhere
      have hgt (it : ℕ × ℕ × (Bool × Bool)) (hit : it ∈ items) : prefixLen + 1 ≤ it.1 :=
        Nat.lt_of_le_of_ne (hmem it hit).1 (hhere it hit).symm
      have htag0 : tag p₀ = .none := by
        have := hnone [] (Nat.zero_le _) fun it hit hp => by
          have hlen := List.IsPrefix.length_le hp
          rw [length_natBitsBE, List.length_nil] at hlen
          have := hgt it hit
          omega
        simpa only [List.append_nil] using this
      let mid := (2 * prefixK + 1) * 2 ^ d
      let isLeft : (ℕ × ℕ × (Bool × Bool)) → Bool := fun it =>
        decide ((it.2.1 + 1) * 2 ^ (H - it.1) ≤ mid)
      have hsplit (it : ℕ × ℕ × (Bool × Bool)) (hit : it ∈ items) :=
        dyadic_item_split hd (hgt it hit) (hmem it hit).2.1 (hmem it hit).2.2.2.1
          (hmem it hit).2.2.2.2
      let R (x y : ℕ × ℕ × (Bool × Bool)) : Prop :=
        (x.2.1 + 1) * 2 ^ (H - x.1) ≤ y.2.1 * 2 ^ (H - y.1)
      have hord_filter (p : (ℕ × ℕ × (Bool × Bool)) → Bool) :=
        (List.pairwise_iff_getElem (R := R)).mp
          (((List.pairwise_iff_getElem (R := R)).mpr hord).sublist (List.filter_sublist (p := p)))
      have hchild (b : Bool) :
          evalTreeB D tag rem' (p₀ ++ [b]) =
            (items.filter fun it => (!isLeft it) == b).foldr
              (fun it acc => t2Comp it.2.2 acc) t2Id := by
        refine ih rem' (p₀ ++ [b]) (prefixLen + 1) (2 * prefixK + b.toNat)
          (items.filter fun it => (!isLeft it) == b) (by omega) (by omega)
          (by rw [pow_succ']; cases b <;> simp <;> omega) ?_ (hord_filter _) ?_ ?_ (by omega)
        · intro it hit
          obtain ⟨hit_in, hit_b⟩ := List.mem_filter.mp hit
          have hm := hmem it hit_in
          have hb_eq : (!isLeft it) = b := beq_iff_eq.mp hit_b
          dsimp only [isLeft] at hb_eq
          refine ⟨hgt it hit_in, hm.2.1, hm.2.2.1, ?_⟩
          rw [show H - (prefixLen + 1) = d by omega]
          rcases (hsplit it hit_in).1 with ⟨hL, hlo, hhi⟩ | ⟨hR, hlo, hhi⟩
          · obtain rfl : b = false := by
              simpa only [mid, hL, Bool.not_true] using hb_eq.symm
            exact ⟨by simpa only [Bool.toNat_false, Nat.add_zero] using hlo,
              by simpa only [Bool.toNat_false, Nat.add_zero] using hhi⟩
          · obtain rfl : b = true := by
              simpa only [mid, hR, Bool.not_false] using hb_eq.symm
            exact ⟨by simpa only [Bool.toNat_true] using hlo,
              by simpa only [Bool.toNat_true, show 2 * prefixK + 1 + 1 = 2 * prefixK + 2 by omega]
                using hhi⟩
        · intro it hit
          obtain ⟨hit_in, hit_b⟩ := List.mem_filter.mp hit
          have h1 := hgt it hit_in
          have he := heval it hit_in
          rw [(hsplit it hit_in).2, beq_iff_eq.mp hit_b,
            show rem' + 1 - (it.1 - prefixLen) = rem' - (it.1 - (prefixLen + 1)) by omega] at he
          simpa only [List.append_assoc, List.singleton_append] using he
        · intro q hq hnp
          rw [List.append_assoc]
          refine hnone (b :: q) (by simp only [List.length_cons]; omega) fun it hit hp => ?_
          rw [(hsplit it hit).2] at hp
          obtain ⟨hhead, htail⟩ := List.cons_prefix_cons.mp hp
          exact hnp it (List.mem_filter.mpr ⟨hit, beq_iff_eq.mpr hhead⟩) htail
      have hL := hchild false
      have hR := hchild true
      simp only [beq_false, Bool.not_not, beq_true] at hL hR
      simp only [evalTreeB, htag0, hL, hR]
      conv_rhs =>
        rw [dyadic_items_partition_ordered (H := H) (mid := mid) items hord, foldr_t2Comp_append]

/-- Tag assigned to a single `ChainItem` in the complete binary evaluation tree `B`. -/
private def chainItemTag {arity : ℕ} : ChainItem arity → TreeTag
  | .leaf false _ => .const0
  | .leaf true _ => .const1
  | .not _ => .not
  | .bin false _ _ => .andLeft
  | .bin true _ _ => .orLeft

/-- Recursive heavy-path dyadic embedding of a De Morgan formula `F` below `basePath`, listing
all `(path, tag)` pairs assigned to nodes of `F`. -/
private def recEmbed {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) : List (List Bool × TreeTag) :=
  let r := Nat.log 2 F.tokens.length
  (heavyChain v F 0).attach.flatMap fun ⟨item, hmem⟩ =>
    let q := chainItemQ item
    let k := dyadicK (chainItemA item) q
    let p := basePath ++ natBitsBE (r + 2 - q) k
    match item, hmem with
    | .leaf false _, _ => [(p, .const0)]
    | .leaf true _, _ => [(p, .const1)]
    | .not _, _ => [(p, .not)]
    | .bin false a' light, hmem' =>
        have _ : light.tokens.length < F.tokens.length := by
          have hlt := (heavyChain_intervals v F 0).2.2 _ hmem' false a' light rfl
          omega
        (p, .andLeft) :: recEmbed v light (p ++ [false])
    | .bin true a' light, hmem' =>
        have _ : light.tokens.length < F.tokens.length := by
          have hlt := (heavyChain_intervals v F 0).2.2 _ hmem' true a' light rfl
          omega
        (p, .orLeft) :: recEmbed v light (p ++ [false])
termination_by F.tokens.length

private theorem mem_recEmbed_iff {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) (e : List Bool × TreeTag) :
    e ∈ recEmbed v F basePath ↔
      ∃ item ∈ heavyChain v F 0,
        let p := basePath ++ natBitsBE (Nat.log 2 F.tokens.length + 2 - chainItemQ item)
          (dyadicK (chainItemA item) (chainItemQ item))
        e = (p, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧ e ∈ recEmbed v light (p ++ [false]) := by
  conv_lhs => rw [recEmbed]
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨item, hmem, he⟩
    refine ⟨item, hmem, ?_⟩
    cases item with
    | leaf b a' =>
      cases b <;> simp only [List.mem_singleton] at he <;> exact Or.inl he
    | not a' =>
      simp only [List.mem_singleton] at he; exact Or.inl he
    | bin isOr a' light =>
      cases isOr <;> simp only [List.mem_cons] at he <;>
        (rcases he with rfl | hrec
         · exact Or.inl rfl
         · exact Or.inr ⟨_, a', light, rfl, hrec⟩)
  · rintro ⟨item, hmem, he⟩
    refine ⟨item, hmem, ?_⟩
    cases item with
    | leaf b a' =>
      rcases he with rfl | ⟨_, _, _, h, _⟩
      · cases b <;> simp [chainItemTag]
      · cases h
    | not a' =>
      rcases he with rfl | ⟨_, _, _, h, _⟩
      · simp [chainItemTag]
      · cases h
    | bin isOr a' light =>
      rcases he with rfl | ⟨isOr', a'', light', h, hrec⟩
      · cases isOr <;> simp [chainItemTag]
      · cases h
        cases isOr <;> exact List.mem_cons_of_mem _ hrec

private theorem prefix_cancel_left {α : Type*} {a b c : List α} (h : a ++ b <+: a ++ c) :
    b <+: c := by
  obtain ⟨suf, hsuf⟩ := h
  rw [List.append_assoc] at hsuf
  exact ⟨suf, List.append_cancel_left hsuf⟩

private theorem recEmbed_prefix {arity : ℕ} (v : BitString arity) :
    ∀ (m : ℕ) (F : Formula Boolean.signature arity) (basePath : List Bool),
      F.tokens.length = m →
      ∀ e ∈ recEmbed v F basePath,
        basePath <+: e.1 ∧
        basePath.length < e.1.length ∧
        e.1.length ≤ basePath.length + 4 * Nat.log 2 F.tokens.length + 2 ∧
        e.2 ≠ .none := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F basePath hm e he
    rw [mem_recEmbed_iff] at he
    obtain ⟨item, hmem, he_item⟩ := he
    set r := Nat.log 2 F.tokens.length
    set q := chainItemQ item
    set k := dyadicK (chainItemA item) q
    set p := basePath ++ natBitsBE (r + 2 - q) k
    have hq_le : q ≤ r := by
      cases item with
      | leaf _ _ => exact Nat.zero_le _
      | not _ => exact Nat.zero_le _
      | bin isOr a' light =>
        have hlt := (heavyChain_intervals v F 0).2.2 _ hmem isOr a' light rfl
        have hpos := fTokLen_pos light; dsimp only [fTokLen] at hpos
        dsimp only [q, chainItemQ, r]
        exact Nat.log_mono_right (by omega)
    have hp_len : p.length = basePath.length + (r + 2 - q) := by
      simp [p, length_natBitsBE]
    rcases he_item with rfl | ⟨isOr, a', light, hitem, he_rec⟩
    · refine ⟨List.prefix_append _ _, ?_, ?_, ?_⟩
      · simp only [hp_len]; omega
      · simp only [hp_len]; omega
      · cases item with
        | leaf b _ => cases b <;> simp [chainItemTag]
        | not _ => simp [chainItemTag]
        | bin b _ _ => cases b <;> simp [chainItemTag]
    · have hlt2 := (heavyChain_intervals v F 0).2.2 _ hmem isOr a' light hitem
      have hpos_l := fTokLen_pos light; dsimp only [fTokLen] at hpos_l
      have hq_eq : q = Nat.log 2 light.tokens.length := by
        dsimp only [q]; rw [hitem]; rfl
      have hq_lt : q < r := by
        rw [hq_eq]
        have hpow : 2 ^ Nat.log 2 light.tokens.length ≤ light.tokens.length :=
          Nat.pow_log_le_self 2 hpos_l.ne'
        have hpow2 : 2 ^ (Nat.log 2 light.tokens.length + 1) ≤ F.tokens.length := by
          rw [pow_succ']; omega
        exact Nat.lt_of_succ_le (Nat.le_log_of_pow_le (by decide) hpow2)
      obtain ⟨hpre, hgt, hle, hne⟩ :=
        ih light.tokens.length (by omega) light (p ++ [false]) rfl e he_rec
      have hpre_bp : basePath <+: p ++ [false] :=
        (List.prefix_append _ _).trans (List.prefix_append _ _)
      refine ⟨hpre_bp.trans hpre, ?_, ?_, hne⟩
      · simp only [List.length_append, List.length_singleton] at hgt; omega
      · simp only [List.length_append, List.length_singleton] at hle
        rw [hq_eq] at hp_len hq_lt
        omega

private theorem heavyChain_dyadic_spec {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) :
    let r := Nat.log 2 F.tokens.length
    let H := r + 2
    let chain := heavyChain v F 0
    (∀ item ∈ chain, chainItemQ item ≤ r ∧
      dyadicK (chainItemA item) (chainItemQ item) < 2 ^ (H - chainItemQ item) ∧
      (dyadicK (chainItemA item) (chainItemQ item) + 1) * 2 ^ chainItemQ item ≤ 2 ^ H) ∧
    (∀ i j, (hi : i < chain.length) → (hj : j < chain.length) → i < j →
      (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)) + 1) *
          2 ^ chainItemQ (chain[i]'hi) ≤
        dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)) *
          2 ^ chainItemQ (chain[j]'hj)) ∧
    (∀ i j, (hi : i < chain.length) → (hj : j < chain.length) → i ≠ j →
      let b1 := natBitsBE (H - chainItemQ (chain[i]'hi))
        (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)))
      let b2 := natBitsBE (H - chainItemQ (chain[j]'hj))
        (dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)))
      ¬ (b1 <+: b2) ∧ ¬ (b2 <+: b1)) := by
  intro r H chain
  have hF_lt : F.tokens.length < 2 ^ (r + 1) :=
    Nat.lt_pow_succ_log_self (by decide) F.tokens.length
  obtain ⟨hbounds, horder, hlights⟩ := heavyChain_intervals v F 0
  have hq_le : ∀ item ∈ chain, chainItemQ item ≤ r := by
    intro item hmem
    cases item with
    | leaf _ _ => exact Nat.zero_le _
    | not _ => exact Nat.zero_le _
    | bin isOr a' light =>
      have hlt := hlights _ hmem isOr a' light rfl
      exact Nat.log_mono_right (by omega)
  have hitem : ∀ item ∈ chain, chainItemQ item ≤ r ∧
      dyadicK (chainItemA item) (chainItemQ item) < 2 ^ (H - chainItemQ item) ∧
      (dyadicK (chainItemA item) (chainItemQ item) + 1) * 2 ^ chainItemQ item ≤ 2 ^ H := by
    intro item hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hb := hbounds i hi
    have hspan := chainItem_pow_le_span (chain[i]'hi)
    have hq := hq_le _ hmem
    have hklt := dyadicK_lt (a := chainItemA (chain[i]'hi))
      (b := chainItemA (chain[i]'hi) + chainItemSpan (chain[i]'hi))
      (q := chainItemQ (chain[i]'hi)) (by simpa only [Nat.add_sub_cancel_left] using hspan)
      (by dsimp only [chain] at *; omega) hq
    have hint := dyadicK_interval (a := chainItemA (chain[i]'hi))
      (b := chainItemA (chain[i]'hi) + chainItemSpan (chain[i]'hi))
      (q := chainItemQ (chain[i]'hi)) (by simpa only [Nat.add_sub_cancel_left] using hspan)
    have h2F : 2 * F.tokens.length ≤ 2 ^ H := by
      dsimp only [H]
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
      omega
    exact ⟨hq, hklt, by dsimp only [chain] at *; omega⟩
  have hord' : ∀ i j, (hi : i < chain.length) → (hj : j < chain.length) → i < j →
      (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)) + 1) *
          2 ^ chainItemQ (chain[i]'hi) ≤
        dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)) *
          2 ^ chainItemQ (chain[j]'hj) := by
    intro i j hi hj hij
    have ho := horder i j hi hj hij
    have hint_i := dyadicK_interval (a := chainItemA (chain[i]'hi))
      (b := chainItemA (chain[i]'hi) + chainItemSpan (chain[i]'hi))
      (q := chainItemQ (chain[i]'hi))
      (by simpa only [Nat.add_sub_cancel_left] using chainItem_pow_le_span (chain[i]'hi))
    have hint_j := dyadicK_interval (a := chainItemA (chain[j]'hj))
      (b := chainItemA (chain[j]'hj) + chainItemSpan (chain[j]'hj))
      (q := chainItemQ (chain[j]'hj))
      (by simpa only [Nat.add_sub_cancel_left] using chainItem_pow_le_span (chain[j]'hj))
    dsimp only [chain] at *
    omega
  refine ⟨hitem, hord', fun i j hi hj hne => ?_⟩
  have h1 := hitem _ (List.getElem_mem hi)
  have h2 := hitem _ (List.getElem_mem hj)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact dyadic_disjoint_of_interval_lt (Nat.sub_le _ _) (Nat.sub_le _ _) h1.2.1 h2.2.1
      (by
        have := hord' i j hi hj hlt
        rw [show H - (H - chainItemQ (chain[i]'hi)) = chainItemQ (chain[i]'hi) by omega,
          show H - (H - chainItemQ (chain[j]'hj)) = chainItemQ (chain[j]'hj) by omega]
        exact this)
  · exact (dyadic_disjoint_of_interval_lt (Nat.sub_le _ _) (Nat.sub_le _ _) h2.2.1 h1.2.1
      (by
        have := hord' j i hj hi hgt
        rw [show H - (H - chainItemQ (chain[i]'hi)) = chainItemQ (chain[i]'hi) by omega,
          show H - (H - chainItemQ (chain[j]'hj)) = chainItemQ (chain[j]'hj) by omega]
        exact this)).symm

private theorem recEmbed_item_prefix {arity : ℕ} {v : BitString arity}
    {item : ChainItem arity} {p₀ : List Bool} {e : List Bool × TreeTag}
    (he : e = (p₀, chainItemTag item) ∨
      ∃ isOr a' light, item = .bin isOr a' light ∧ e ∈ recEmbed v light (p₀ ++ [false])) :
    p₀ <+: e.1 := by
  rcases he with rfl | ⟨_, _, light, _, hrec⟩
  · exact List.prefix_refl _
  · exact (List.prefix_append _ _).trans
      (recEmbed_prefix v light.tokens.length light _ rfl e hrec).1

private theorem recEmbed_light_mem_of_path {arity : ℕ} {v : BitString arity}
    {F : Formula Boolean.signature arity} {basePath q' : List Bool}
    {isOr : Bool} {a' : ℕ} {light : Formula Boolean.signature arity}
    (hmem : ChainItem.bin isOr a' light ∈ heavyChain v F 0)
    {e : List Bool × TreeTag} (he_F : e ∈ recEmbed v F basePath)
    (he_eq : e.1 = basePath ++
      natBitsBE (Nat.log 2 F.tokens.length + 2 - chainItemQ (.bin isOr a' light))
        (dyadicK (chainItemA (.bin isOr a' light)) (chainItemQ (.bin isOr a' light))) ++
      [false] ++ q') :
    e ∈ recEmbed v light (basePath ++
      natBitsBE (Nat.log 2 F.tokens.length + 2 - chainItemQ (.bin isOr a' light))
        (dyadicK (chainItemA (.bin isOr a' light)) (chainItemQ (.bin isOr a' light))) ++
      [false]) := by
  set H := Nat.log 2 F.tokens.length + 2
  have hdisj_dyad := (heavyChain_dyadic_spec v F).2.2
  obtain ⟨item2, hmem2, he2⟩ := (mem_recEmbed_iff v F basePath e).mp he_F
  obtain ⟨i1, hi1, hitem1⟩ := List.getElem_of_mem hmem
  obtain ⟨i2, hi2, hitem2⟩ := List.getElem_of_mem hmem2
  by_cases heqi : i1 = i2
  · subst heqi
    have hsame : item2 = .bin isOr a' light := hitem2.symm.trans hitem1
    subst hsame
    rcases he2 with rfl | ⟨_, _, light', hbin, he2_rec⟩
    · have := congrArg List.length he_eq
      simp only [List.length_append, List.length_singleton, length_natBitsBE] at this
      omega
    · cases hbin
      exact he2_rec
  · exfalso
    have he2_pre := recEmbed_item_prefix he2
    rw [he_eq, List.append_assoc, List.append_assoc] at he2_pre
    have hpre_or := List.prefix_or_prefix_of_prefix (prefix_cancel_left he2_pre)
      (List.prefix_append _ _)
    have hdisj := hdisj_dyad i1 i2 hi1 hi2 heqi
    rw [hitem1, hitem2] at hdisj
    exact hpre_or.elim hdisj.2 hdisj.1

/-- **Main heavy-path dyadic tree evaluation theorem**: if `tag : List Bool → TreeTag` matches
every `(p, t) ∈ recEmbed v F basePath` and assigns `.none` to every other path under `basePath` of
relative depth `≤ rem`, then for any `rem ≥ 4 * Nat.log 2 F.tokens.length + 2`,
`evalTreeB D tag rem basePath = t2Const (F.eval Boolean.interpretation v)`. -/
private theorem evalTreeB_recEmbed_eq_eval {arity : ℕ} (D : ℕ) (v : BitString arity)
    (tag : List Bool → TreeTag) :
    ∀ (m : ℕ) (F : Formula Boolean.signature arity) (rem : ℕ) (basePath : List Bool),
      F.tokens.length = m →
      4 * Nat.log 2 F.tokens.length + 2 ≤ rem →
      (∀ e ∈ recEmbed v F basePath, tag e.1 = e.2) →
      (∀ q : List Bool, q.length ≤ rem →
        (∀ e ∈ recEmbed v F basePath, e.1 ≠ basePath ++ q) →
        tag (basePath ++ q) = .none) →
      evalTreeB D tag rem basePath = t2Const (F.eval Boolean.interpretation v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F rem basePath hm hrem hmatch hnone
    set r := Nat.log 2 F.tokens.length
    set H := r + 2
    set chain := heavyChain v F 0
    have hlights := (heavyChain_intervals v F 0).2.2
    obtain ⟨hitem_spec, hord_dyad, _⟩ := heavyChain_dyadic_spec v F
    let items : List (ℕ × ℕ × (Bool × Bool)) :=
      chain.map fun item =>
        let q := chainItemQ item
        (H - q, dyadicK (chainItemA item) q, chainItemT2 v item)
    have hdyad := evalTreeB_dyadic_fold D H tag rem basePath 0 0 items
      (by omega) (Nat.zero_le H) (by simp) ?_ ?_ ?_ ?_
    · rw [hdyad, List.foldr_map]
      exact foldr_t2Comp_heavyChain v F 0
    · intro it hit
      simp only [items, List.mem_map] at hit
      obtain ⟨item, hmem, rfl⟩ := hit
      obtain ⟨hq, hklt, hhi⟩ := hitem_spec item hmem
      refine ⟨Nat.zero_le _, Nat.sub_le _ _, hklt, by simp, ?_⟩
      simpa only [Nat.zero_add, one_mul, Nat.sub_zero,
        show H - (H - chainItemQ item) = chainItemQ item by omega] using hhi
    · intro i j hi hj hij
      simp only [items, List.length_map] at hi hj
      simp only [items, List.getElem_map]
      have hqi := (hitem_spec _ (List.getElem_mem hi)).1
      have hqj := (hitem_spec _ (List.getElem_mem hj)).1
      rw [show H - (H - chainItemQ (chain[i]'hi)) = chainItemQ (chain[i]'hi) by omega,
        show H - (H - chainItemQ (chain[j]'hj)) = chainItemQ (chain[j]'hj) by omega]
      exact hord_dyad i j hi hj hij
    · intro it hit
      simp only [items, List.mem_map] at hit
      obtain ⟨item, hmem, rfl⟩ := hit
      obtain ⟨hq, hklt, _⟩ := hitem_spec item hmem
      simp only [Nat.sub_zero]
      rw [Nat.mod_eq_of_lt hklt]
      set p := basePath ++
        natBitsBE (H - chainItemQ item) (dyadicK (chainItemA item) (chainItemQ item))
      have htag_p : tag p = chainItemTag item :=
        hmatch _ ((mem_recEmbed_iff v F basePath _).mpr ⟨item, hmem, Or.inl rfl⟩)
      cases hitem : item with
      | leaf b a' =>
        rw [hitem] at htag_p
        cases rem - (H - chainItemQ (.leaf b a')) <;>
          cases b <;> simp [evalTreeB, htag_p, chainItemTag, chainItemT2]
      | not a' =>
        rw [hitem] at htag_p
        cases rem - (H - chainItemQ (.not a')) <;>
          simp [evalTreeB, htag_p, chainItemTag, chainItemT2]
      | bin isOr a' light =>
        rw [hitem] at htag_p
        have hlt2 := hlights item hmem isOr a' light hitem
        have hpos_l := fTokLen_pos light
        dsimp only [fTokLen] at hpos_l
        have hq_lt : Nat.log 2 light.tokens.length < r := Nat.lt_of_succ_le
          (Nat.le_log_of_pow_le (by decide)
            (by rw [pow_succ']; have := Nat.pow_log_le_self 2 hpos_l.ne'; omega))
        rcases Nat.exists_eq_succ_of_ne_zero
            (show rem - (H - Nat.log 2 light.tokens.length) ≠ 0 by dsimp only [H]; omega)
          with ⟨remL, hremL⟩
        have hsub_eval : evalTreeB D tag remL (p ++ [false]) =
            t2Const (light.eval Boolean.interpretation v) := by
          refine ih light.tokens.length (by omega) light remL (p ++ [false]) rfl
            (by dsimp only [H] at hremL; omega)
            (fun e he => hmatch e ((mem_recEmbed_iff v F basePath e).mpr
              ⟨item, hmem, Or.inr ⟨isOr, a', light, hitem, he⟩⟩)) fun q' hq' hnot_l => ?_
          have hfull_eq : p ++ [false] ++ q' =
              basePath ++ (natBitsBE (H - chainItemQ item)
                (dyadicK (chainItemA item) (chainItemQ item)) ++ false :: q') := by
            simp only [p, List.append_assoc, List.singleton_append]
          rw [hfull_eq]
          refine hnone _ (by
            simp only [List.length_append, List.length_cons, length_natBitsBE, hitem, chainItemQ]
            dsimp only [H] at hremL ⊢
            omega) fun e he_F he_eq => ?_
          have he_l := recEmbed_light_mem_of_path (hitem ▸ hmem) he_F (by
            simpa only [p, hitem, List.append_assoc, List.singleton_append] using he_eq)
          exact hnot_l e (by simpa only [p, hitem] using he_l) (hfull_eq.symm ▸ he_eq)
        change evalTreeB D tag (rem - (H - Nat.log 2 light.tokens.length)) p = _
        rw [hremL]
        cases isOr <;> simp only [evalTreeB, htag_p, chainItemTag, hsub_eval, t2Const, chainItemT2]
    · intro q hq hnp
      refine hnone q hq fun e he heq => ?_
      obtain ⟨item, hmem, he_item⟩ := (mem_recEmbed_iff v F basePath e).mp he
      have hpre_e := recEmbed_item_prefix he_item
      rw [heq] at hpre_e
      have hbad := hnp _ (List.mem_map.mpr ⟨item, hmem, rfl⟩)
      simp only [Nat.sub_zero] at hbad
      rw [Nat.mod_eq_of_lt (hitem_spec item hmem).2.1] at hbad
      exact hbad (prefix_cancel_left hpre_e)

/-! ### Section 2: Outer/inner framing, 2-state `AC⁰` DFA, and `encFormulaValue` syntax -/

/-- Exact framed bit length of `encFormulaToken (.input i)`. -/
@[expose] def inputPatLen (i : ℕ) : ℕ := 5 + 2 * Nat.size i

/-- Bit `k` of `frame (encFormulaToken (.input i))` for `k < inputPatLen i`. -/
@[expose] def inputPatBit (i k : ℕ) : Bool :=
  if k = 0 then true
  else if k = 1 then false
  else if k = 2 then true
  else if k = 3 then true
  else if k < 4 + 2 * Nat.size i then
    if k % 2 = 0 then true else i.testBit ((k - 4) / 2)
  else false

private theorem frame_getElem_even (l : List Bool) {b : ℕ} (hb : b < l.length) :
    (delimit l)[2 * b]'(by rw [length_delimit]; omega) = true := by
  induction l generalizing b with
  | nil => simp at hb
  | cons x xs ih =>
    cases b with
    | zero => simp [delimit_cons]
    | succ b =>
      simp only [List.length_cons] at hb
      simpa only [delimit_cons, show 2 * (b + 1) = 2 * b + 2 by omega, List.getElem_cons_succ]
        using ih (by omega)

private theorem frame_getElem_odd (l : List Bool) {b : ℕ} (hb : b < l.length) :
    (delimit l)[2 * b + 1]'(by rw [length_delimit]; omega) = l[b]'hb := by
  induction l generalizing b with
  | nil => simp at hb
  | cons x xs ih =>
    cases b with
    | zero => simp [delimit_cons]
    | succ b =>
      simp only [List.length_cons] at hb
      simpa only [delimit_cons, show 2 * (b + 1) + 1 = (2 * b + 1) + 2 by omega,
        List.getElem_cons_succ] using ih (by omega)

private theorem frame_getElem_last (l : List Bool) :
    (delimit l)[2 * l.length]'(by rw [length_delimit]; omega) = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.length_cons, delimit_cons,
      show 2 * (xs.length + 1) = 2 * xs.length + 2 by omega,
      List.getElem_cons_succ] using ih

private theorem ofFn_inputPatBit (i : ℕ) :
    List.ofFn (fun k : Fin (inputPatLen i) => inputPatBit i k.val) =
      delimit (encFormulaToken (.input i)) := by
  have hlen_bits : i.bits.length = Nat.size i := by
    rw [Nat.size_eq_bits_len]
  have hlen : (delimit (encFormulaToken (.input i))).length = inputPatLen i := by
    simp only [encFormulaToken, Function.Embedding.coeFn_mk, encNat_apply,
      length_delimit, List.length_cons, hlen_bits, inputPatLen]
    omega
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k hk _ => ?_
  rw [List.getElem_ofFn]
  have hk_lt : k < 5 + 2 * Nat.size i := by rw [List.length_ofFn] at hk; exact hk
  simp only [encFormulaToken, Function.Embedding.coeFn_mk, encNat_apply,
    delimit_cons]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
    simp only [List.getElem_cons_succ, inputPatBit, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega,
      show k + 4 ≠ 3 by omega]
    by_cases hlt : k < 2 * Nat.size i
    · have hlt4 : k + 4 < 4 + 2 * Nat.size i := by omega
      simp only [hlt4, ↓reduceIte]
      rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
      · have hmod : (2 * b + 4) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        exact (frame_getElem_even i.bits (by rw [hlen_bits]; omega)).symm
      · have hmod : (2 * b + 1 + 4) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte, show (2 * b + 1 + 4 - 4) / 2 = b by omega]
        rw [frame_getElem_odd i.bits (by rw [hlen_bits]; omega)]
        rw [Nat.testBit_eq_inth]
        have hb : b < i.bits.length := by rw [hlen_bits]; omega
        rw [List.getI_eq_getElem i.bits hb]
    · have hkeq : k = 2 * i.bits.length := by omega
      have hge : ¬ (2 * i.bits.length + 4 < 4 + 2 * Nat.size i) := by omega
      simp only [hkeq, hge, ↓reduceIte]
      exact (frame_getElem_last i.bits).symm

/-- Fixed framed bit pattern for `.const false`. -/
@[expose] def patConst0 : List Bool := [true, false, true, false, true, false, false]
/-- Fixed framed bit pattern for `.const true`. -/
@[expose] def patConst1 : List Bool := [true, false, true, false, true, true, false]
/-- Fixed framed bit pattern for `.not`. -/
@[expose] def patNot : List Bool := [true, true, true, false, false]
/-- Fixed framed bit pattern for `.and`. -/
@[expose] def patAnd : List Bool := [true, true, true, true, true, false, false]
/-- Fixed framed bit pattern for `.or`. -/
@[expose] def patOr : List Bool := [true, true, true, true, true, true, false]

private theorem pat_eq_frame :
    patConst0 = delimit (encFormulaToken (.const false)) ∧
    patConst1 = delimit (encFormulaToken (.const true)) ∧
    patNot = delimit (encFormulaToken .not) ∧
    patAnd = delimit (encFormulaToken .and) ∧
    patOr = delimit (encFormulaToken .or) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Two-state inner-frame DFA step: `false` = expect mark bit, `true` = expect payload bit. -/
private def dfaStep : Bool → Bool → Bool
  | false, true => true
  | false, false => false
  | true, _ => false

private theorem exists_unique_trailing_true_run (T : List Bool) {j : ℕ}
    (hj : 0 < j) (hprev : T.getD (j - 1) false = true) :
    ∃ r₀ < j, (r₀ = 0 ∨ T.getD (r₀ - 1) false = false) ∧
      (∀ d < j - r₀, T.getD (r₀ + d) false = true) ∧
      ∀ r < j, (r = 0 ∨ T.getD (r - 1) false = false) →
        (∀ d < j - r, T.getD (r + d) false = true) → r = r₀ := by
  have hex0 : ∃ s < j, ∀ d < j - s, T.getD (s + d) false = true :=
    ⟨j - 1, by omega, fun d hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      simpa using hprev⟩
  classical
  let r₀ := Nat.find hex0
  have hr₀ := Nat.find_spec hex0
  have hbd : r₀ = 0 ∨ T.getD (r₀ - 1) false = false := by
    by_cases hz : r₀ = 0
    · exact Or.inl hz
    · right
      by_contra hne
      have hrt : T.getD (r₀ - 1) false = true := Bool.eq_true_of_not_eq_false hne
      refine Nat.find_min hex0 (show r₀ - 1 < r₀ by omega) ⟨by omega, fun d hd => ?_⟩
      cases d with
      | zero => simpa using hrt
      | succ d =>
        rw [show r₀ - 1 + (d + 1) = r₀ + d by omega]
        exact hr₀.2 d (by omega)
  refine ⟨r₀, hr₀.1, hbd, hr₀.2, fun r hr hrb hrall => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hbd with h0 | hf
    · omega
    · have := hrall (r₀ - 1 - r) (by omega)
      rw [show r + (r₀ - 1 - r) = r₀ - 1 by omega, hf] at this
      cases this
  · rcases hrb with rfl | hf
    · omega
    · have := hr₀.2 (r - 1 - r₀) (by omega)
      rw [show r₀ + (r - 1 - r₀) = r - 1 by omega, hf] at this
      cases this

/-- `AC⁰` parity-of-leading-ones characterization of `dfaStep` on any bit list `T`:
`foldl dfaStep false (T.take j) = true` iff the trailing run of `true`s before `j` is odd. -/
private theorem foldl_dfaStep_eq_true_iff (T : List Bool) :
    ∀ j ≤ T.length,
      (T.take j).foldl dfaStep false = true ↔
        ∃ r < j, (j - r) % 2 = 1 ∧ (r = 0 ∨ T.getD (r - 1) false = false) ∧
          ∀ d < j - r, T.getD (r + d) false = true := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < T.length := by omega
    have htk : T.take (j + 1) = T.take j ++ [T[j]'hjlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some]
    have hget : T.getD j false = T[j]'hjlt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
    rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hTj : T[j]'hjlt
    · rw [show ∀ s, dfaStep s false = false from fun s => by cases s <;> rfl]
      refine ⟨fun h => (by cases h), fun ⟨r, hr, _, _, hall⟩ => ?_⟩
      have h1 := hall (j - r) (by omega)
      rw [show r + (j - r) = j by omega, hget, hTj] at h1
      cases h1
    · rw [show ∀ s, dfaStep s true = !s from fun s => by cases s <;> rfl,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih (by omega)]
      by_cases hprev : j = 0 ∨ T.getD (j - 1) false = false
      · constructor
        · intro _
          refine ⟨j, Nat.lt_succ_self j, by omega, hprev, fun d hd => ?_⟩
          have hd0 : d = 0 := by omega
          subst hd0
          rw [Nat.add_zero, hget, hTj]
        · intro _ ⟨r, hr, _, _, hall⟩
          rcases hprev with rfl | hpf
          · omega
          · have h1 := hall (j - 1 - r) (by omega)
            rw [show r + (j - 1 - r) = j - 1 by omega, hpf] at h1
            cases h1
      · push Not at hprev
        obtain ⟨r₀, hr₀_lt, hr₀_bd, hr₀_all, hr₀_uniq⟩ :=
          exists_unique_trailing_true_run T (by omega) (Bool.eq_true_of_not_eq_false hprev.2)
        have huniq_succ : ∀ r < j + 1, (r = 0 ∨ T.getD (r - 1) false = false) →
            (∀ d < j + 1 - r, T.getD (r + d) false = true) → r = r₀ := by
          intro r hr hrb hrall
          by_cases hrj : r = j
          · subst hrj
            rcases hrb with rfl | hf
            · omega
            · exact absurd hf hprev.2
          · exact hr₀_uniq r (by omega) hrb fun d hd => hrall d (by omega)
        constructor
        · intro hnot
          have heven : (j - r₀) % 2 = 0 := by
            by_contra hodd
            exact hnot ⟨r₀, hr₀_lt, by omega, hr₀_bd, hr₀_all⟩
          refine ⟨r₀, by omega, by omega, hr₀_bd, fun d hd => ?_⟩
          by_cases hdj : d < j - r₀
          · exact hr₀_all d hdj
          · rw [show r₀ + d = j by omega, hget, hTj]
        · rintro ⟨r, hr, hodd, hrb, hrall⟩ ⟨r', hr', hodd', hrb', hrall'⟩
          have hr1 := huniq_succ r hr hrb hrall
          have hr2 := hr₀_uniq r' hr' hrb' hrall'
          omega

/-- Splitting a bit list `T` into framed chunks via `dfaStep`: `T` equals `encList id chunks` for
some nonempty `chunks : List (List Bool)` iff `T ≠ []` and the last bit of `T` ends a frame
(`foldl dfaStep false (T.take (T.length - 1)) = false ∧ T.getD (T.length - 1) false = false`). -/
private theorem foldl_dfaStep_frame (c : List Bool) :
    (delimit c).foldl dfaStep false = false ∧
    ((delimit c).take ((delimit c).length - 1)).foldl dfaStep false = false := by
  induction c with
  | nil => simp [delimit_nil, dfaStep]
  | cons b bs ih =>
    have hstep : ([true, b] : List Bool).foldl dfaStep false = false := by simp [dfaStep]
    have h1 : (delimit (b :: bs)).foldl dfaStep false = false := by
      rw [delimit_cons, show true :: b :: delimit bs = [true, b] ++ delimit bs by rfl,
        List.foldl_append, hstep, ih.1]
    have hlen : 1 ≤ (delimit bs).length := by rw [length_delimit]; omega
    have h2 :
        ((delimit (b :: bs)).take ((delimit (b :: bs)).length - 1)).foldl dfaStep false =
          false := by
      rw [delimit_cons, show true :: b :: delimit bs = [true, b] ++ delimit bs by rfl,
        List.length_append, List.take_append, List.take_of_length_le (by simp),
        show ([true, b] : List Bool).length = 2 by rfl,
        show 2 + (delimit bs).length - 1 - 2 = (delimit bs).length - 1 by omega,
        List.foldl_append, hstep, ih.2]
    exact ⟨h1, h2⟩

private theorem foldl_dfaStep_encList_chunks (chunks : List (List Bool)) :
    (encList encBits chunks).foldl dfaStep false = false := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    rw [encList_cons, List.foldl_append, encBits_apply, (foldl_dfaStep_frame c).1, ih]

private theorem exists_chunks_of_dfaEnd :
    ∀ (k : ℕ) (T : List Bool), T.length = k → 0 < k →
      (T.take (k - 1)).foldl dfaStep false = false →
      T.getD (k - 1) false = false →
      ∃ chunks : List (List Bool), chunks ≠ [] ∧ T = encList encBits chunks := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hlen hk hprev hlast
    -- Scan from `0` to the first even index `2 * p < k` where `T[2 * p] = false`.
    have hex_end : ∃ p, 2 * p < k ∧ T.getD (2 * p) false = false := by
      -- Prove by contradiction: if all even positions `< k` are `true`, then at `k - 1`
      -- either `k - 1` is even (contradicting `hlast`) or `k - 1` is odd (then `foldl` at `k - 1`
      -- is `true`, contradicting `hprev`!).
      by_contra hall
      push Not at hall
      have heven_t : ∀ p, 2 * p < k → T.getD (2 * p) false = true := fun p hp =>
        Bool.eq_true_of_not_eq_false (hall p hp)
      have hfold_even : ∀ p, 2 * p ≤ k → (T.take (2 * p)).foldl dfaStep false = false := by
        intro p hp
        induction p with
        | zero => rfl
        | succ p ihp =>
          have h2p : 2 * p < T.length := by omega
          have h2p1 : 2 * p + 1 < T.length := by omega
          have htk : T.take (2 * (p + 1)) =
              T.take (2 * p) ++ [T[2 * p]'h2p, T[2 * p + 1]'h2p1] := by
            rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, List.take_add_one, List.take_add_one,
              List.getElem?_eq_getElem h2p, List.getElem?_eq_getElem h2p1, Option.toList_some,
              Option.toList_some, List.append_assoc]
            rfl
          have ht0 : T[2 * p]'h2p = true := by
            have := heven_t p (by omega)
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2p] using this
          rw [htk, List.foldl_append, ihp (by omega), ht0]
          simp [dfaStep]
      rcases Nat.even_or_odd' (k - 1) with ⟨p, hp | hp⟩
      · have := heven_t p (by omega)
        rw [← hp, hlast] at this; cases this
      · have h2p : 2 * p < T.length := by omega
        have htk : T.take (k - 1) = T.take (2 * p) ++ [T[2 * p]'h2p] := by
          rw [hp, List.take_add_one, List.getElem?_eq_getElem h2p, Option.toList_some]
        have ht0 : T[2 * p]'h2p = true := by
          have := heven_t p (by omega)
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2p] using this
        rw [htk, List.foldl_append, hfold_even p (by omega), ht0] at hprev
        simp [dfaStep] at hprev
    classical
    let p := Nat.find hex_end
    have hp := Nat.find_spec hex_end
    have hp_min : ∀ q < p, T.getD (2 * q) false = true := fun q hq =>
      Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hex_end hq ⟨by omega, hf⟩
    let c : List Bool := List.ofFn fun q : Fin p => T.getD (2 * q.val + 1) false
    have hpre_eq : T.take (2 * p + 1) = delimit c := by
      refine List.ext_getElem (by rw [List.length_take, length_delimit, List.length_ofFn]; omega)
        fun i hi _ => ?_
      rw [List.getElem_take]
      have hilt : i < 2 * p + 1 := by
        rw [List.length_take] at hi; omega
      have hit : i < T.length := by omega
      have hget_i : T[i]'hit = T.getD i false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit]
      rw [hget_i]
      rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
      · by_cases hqp : q < p
        · rw [hp_min q hqp]
          exact (frame_getElem_even c (by rw [List.length_ofFn]; exact hqp)).symm
        · have hqe : q = p := by omega
          subst hqe
          rw [hp.2]
          have hclen : c.length = p := List.length_ofFn
          exact (by simpa only [hclen] using (frame_getElem_last c).symm)
      · have hqp : q < p := by omega
        rw [frame_getElem_odd c (by rw [List.length_ofFn]; exact hqp), List.getElem_ofFn]
    have hsplit : T = delimit c ++ T.drop (2 * p + 1) := by
      rw [← hpre_eq, List.take_append_drop]
    by_cases hrem : 2 * p + 1 = k
    · have hnil : T.drop (2 * p + 1) = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨[c], List.cons_ne_nil _ _, ?_⟩
      rw [hsplit, hnil, List.append_nil, encList_cons, encList_nil, encBits_apply, List.append_nil]
    · set T' := T.drop (2 * p + 1)
      have hT'_len : T'.length = k - (2 * p + 1) := by simp [T', hlen]
      have hT'_pos : 0 < T'.length := by omega
      have hT'_prev : (T'.take (T'.length - 1)).foldl dfaStep false = false := by
        have htk : T.take (k - 1) = delimit c ++ T'.take (T'.length - 1) := by
          conv_lhs => rw [hsplit, List.take_append]
          rw [length_delimit, List.length_ofFn,
            List.take_of_length_le (by rw [length_delimit, List.length_ofFn]; omega),
            show k - 1 - (2 * p + 1) = T'.length - 1 by omega]
        rw [htk, List.foldl_append, (foldl_dfaStep_frame c).1] at hprev
        exact hprev
      have hT'_last : T'.getD (T'.length - 1) false = false := by
        have hlt1 : T'.length - 1 < T'.length := by omega
        have hlt2 : k - 1 < T.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at hlast
        simpa only [T', List.getElem_drop, show 2 * p + 1 + (T'.length - 1) = k - 1 by omega]
          using hlast
      obtain ⟨cs, _, hcs⟩ := ih T'.length (by omega) T' rfl hT'_pos hT'_prev hT'_last
      refine ⟨c :: cs, List.cons_ne_nil _ _, ?_⟩
      rw [encList_cons, encBits_apply, ← hcs, ← hsplit]

/-! ### Section 3: Flat non-recursive Boolean specification matching Layers 0–8 -/

/-- Input bit lookup `w[k]` with default `false` out of range. -/
@[expose] def wBit {n : ℕ} (w : BitString n) (k : ℕ) : Bool :=
  (List.ofFn w).getD k false

/-- Layer 0: all outer frame mark bits `w[2 * j]` for `j < t` are `true`. -/
@[expose] def allMarks {n : ℕ} (w : BitString n) (t : ℕ) : Bool :=
  (List.range t).all fun j => decide (2 * j < n) && wBit w (2 * j)

/-- Layer 0: `t` is the exact inner-frame length `Tlen` (first `false` mark at `2 * t`). -/
@[expose] def isTlen {n : ℕ} (w : BitString n) (t : ℕ) : Bool :=
  decide (2 * t < n) && allMarks w t && !(wBit w (2 * t))

/-- Layer 0: `w` begins with a validly terminated outer `frame`. -/
@[expose] def validOuter {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).any (isTlen w)

/-- Layer 0: inner-frame position `j` lies strictly before `Tlen`. -/
@[expose] def inT {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  validOuter w && decide (2 * j + 1 < n) && allMarks w (j + 1)

/-- Layer 0: inner-frame bit `T[j]` (zeroed when `¬ inT w j`). -/
@[expose] def tBit {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && wBit w (2 * j + 1)

/-- Layer 0: variable index `i` is strictly less than the input assignment arity. -/
@[expose] def ltArity {n : ℕ} (w : BitString n) (i : ℕ) : Bool :=
  (List.range (innerLen n)).any fun t => isTlen w t && decide (2 * t + 1 + i < n)

/-- Layer 0: input assignment bit `v[i]` (zeroed when `¬ ltArity w i`). -/
@[expose] def vBit {n : ℕ} (w : BitString n) (i : ℕ) : Bool :=
  (List.range (innerLen n)).any fun t =>
    isTlen w t && decide (2 * t + 1 + i < n) && wBit w (2 * t + 1 + i)

/-- Layer 1: `AC⁰` parity-of-leading-ones inner-frame DFA state at position `j`. -/
@[expose] def dfaState {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && (List.range j).any fun r =>
    decide ((j - r) % 2 = 1) && (decide (r = 0) || !(tBit w (r - 1))) &&
      (List.range (j - r)).all fun d => tBit w (r + d)

/-- Layer 1: position `j` is a token frame terminator. -/
@[expose] def isTokEnd {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && !(dfaState w j) && !(tBit w j)

/-- Layer 1: the inner bitstring `T` is nonempty and ends cleanly on a token terminator. -/
@[expose] def validInner {n : ℕ} (w : BitString n) : Bool :=
  validOuter w && (List.range (innerLen n)).any fun t =>
    isTlen w t && decide (0 < t) && isTokEnd w (t - 1)

/-- Layer 1: position `j` is the first bit of a framed token in `T`. -/
@[expose] def isTokStart {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && (decide (j = 0) || isTokEnd w (j - 1))

/-- Layer 1: token starting at `j` matches a fixed framed pattern `pat`. -/
@[expose] def matchPatAt {n : ℕ} (w : BitString n) (j : ℕ) (pat : List Bool) : Bool :=
  isTokStart w j && decide (j + pat.length ≤ innerLen n) && inT w (j + pat.length - 1) &&
    (List.range pat.length).all fun k => tBit w (j + k) == pat.getD k false

/-- Layer 1: token starting at `j` encodes `.const false`. -/
@[expose] def isConst0At {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patConst0
/-- Layer 1: token starting at `j` encodes `.const true`. -/
@[expose] def isConst1At {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patConst1
/-- Layer 1: token starting at `j` encodes `.not`. -/
@[expose] def isNotAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patNot
/-- Layer 1: token starting at `j` encodes `.and`. -/
@[expose] def isAndAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patAnd
/-- Layer 1: token starting at `j` encodes `.or`. -/
@[expose] def isOrAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patOr

/-- Layer 1: token starting at `j` validly encodes `.input i` with `i < arity`. -/
@[expose] def isInputAt {n : ℕ} (w : BitString n) (j i : ℕ) : Bool :=
  isTokStart w j && ltArity w i && decide (j + inputPatLen i ≤ innerLen n) &&
    inT w (j + inputPatLen i - 1) &&
    (List.range (inputPatLen i)).all fun k => tBit w (j + k) == inputPatBit i k

/-- Layer 1: token starting at `j` validly encodes some in-range `.input i`. -/
@[expose] def isAnyInputAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  (List.range n).any (isInputAt w j)

/-- Layer 1: token starting at `j` encodes a leaf (`.const b` or valid `.input i`). -/
@[expose] def isLeafAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  isConst0At w j || isConst1At w j || isAnyInputAt w j

/-- Layer 1: Boolean value of a leaf token starting at `j` (reading `vBit` for `.input i`). -/
@[expose] def leafValAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  isConst1At w j || (List.range n).any fun i => isInputAt w j i && vBit w i

/-- Layer 1: every framed token in `T` is a valid `FormulaToken` with in-range variable index. -/
@[expose] def allToksValid {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).all fun j =>
    !(isTokStart w j) || isLeafAt w j || isNotAt w j || isAndAt w j || isOrAt w j

/-- Layer 1: no `.not` token appears in `T`. -/
@[expose] def noNotTok {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).all fun j => !(isNotAt w j)

/-- Layer 2: number of token starts strictly before `j`. -/
@[expose] def tokIdx {n : ℕ} (w : BitString n) (j : ℕ) : ℕ :=
  (List.range j).countP (isTokStart w)

/-- Layer 2: total number of framed tokens in `T`. -/
@[expose] def totalToks {n : ℕ} (w : BitString n) : ℕ :=
  (List.range (innerLen n)).countP (isTokStart w)

/-- Layer 2: token index `u` starts at inner-frame offset `j`. -/
@[expose] def atTok {n : ℕ} (w : BitString n) (u j : ℕ) : Bool :=
  isTokStart w j && decide (tokIdx w j = u)

/-- Layer 2: token index `u` is present in the framed token stream. -/
@[expose] def tokActive {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any (atTok w u)

/-- Layer 2: token index `u` is a leaf token. -/
@[expose] def tokLeaf {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isLeafAt w j

/-- Layer 2: Boolean value of leaf token index `u`. -/
@[expose] def tokLeafVal {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && leafValAt w j

/-- Layer 2: token index `u` is a `.not` gate. -/
@[expose] def tokNot {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isNotAt w j

/-- Layer 2: token index `u` is an `.and` gate. -/
@[expose] def tokAnd {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isAndAt w j

/-- Layer 2: token index `u` is an `.or` gate. -/
@[expose] def tokOr {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isOrAt w j

/-- Layer 2: token index `u` is a binary gate (`.and` or `.or`). -/
@[expose] def tokBin {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  tokAnd w u || tokOr w u

/-- Layer 3: non-negative shifted balance sum on token slice `[u, v)`. -/
@[expose] def balSum {n : ℕ} (w : BitString n) (u v : ℕ) : ℕ :=
  (List.range (v - u)).foldl
    (fun acc d => acc + (tokBin w (u + d)).toNat + (!(tokLeaf w (u + d))).toNat) 0

/-- Layer 3: shifted arity-balance sum on `[u, v)` is at least `v - u`. -/
@[expose] def balGe {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  decide (v - u ≤ balSum w u v)

/-- Layer 3: shifted arity-balance sum on `[u, v)` equals `(v - u) - 1` (subtree boundary). -/
@[expose] def balDropOne {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  decide (balSum w u v + 1 = v - u)

/-- Layer 3: compacted token stream is a nonempty balanced prefix formula of size `< maxToks n`. -/
@[expose] def validPrefix {n : ℕ} (w : BitString n) : Bool :=
  (List.range (maxToks n)).any fun m' =>
    let m := m' + 1
    decide (totalToks w = m) && balDropOne w 0 m &&
      (List.range m').all fun u' => balGe w 0 (u' + 1)

/-- Full syntactic validity predicate deciding `List.ofFn w ∈ Set.range encFormulaValue`. -/
@[expose] def validSyntax {n : ℕ} (w : BitString n) : Bool :=
  validOuter w && validInner w && allToksValid w && validPrefix w

/-- Layer 3: `e` is the exclusive token end offset of subformula `u`. -/
@[expose] def isEndTok {n : ℕ} (w : BitString n) (u e : ℕ) : Bool :=
  tokActive w u && decide (u < e ∧ e ≤ maxToks n) && balDropOne w u e &&
    (List.range (e - u - 1)).all fun d => balGe w u (u + 1 + d)

/-- Layer 3: token `u` is an ancestor of token `v` (`u ≤ v < endTok u`). -/
@[expose] def isAnc {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  tokActive w u && tokActive w v && decide (u ≤ v ∧ v < maxToks n) &&
    (List.range (v - u)).all fun d => balGe w u (u + 1 + d)

/-- Layer 3: `Nat.log 2 (size u) = r`. -/
@[expose] def rEq {n : ℕ} (w : BitString n) (u r : ℕ) : Bool :=
  (List.range (maxToks n + 1)).any fun e => isEndTok w u e && decide (Nat.log 2 (e - u) = r)

/-- Layer 3: binary node `u` has left child at least as large as its right child. -/
@[expose] def leftHeavier {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  tokBin w u && (List.range (maxToks n + 1)).any fun e1 =>
    isEndTok w (u + 1) e1 && (List.range (maxToks n + 1)).any fun e2 =>
      isEndTok w u e2 && decide (e1 < e2 ∧ e2 - u ≤ 2 * (e1 - (u + 1)) + 1)

/-- Layer 3: `v` is the light child of binary node `u`. -/
@[expose] def isLightChild {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  tokBin w u && decide (u < v ∧ v < maxToks n) &&
    ((leftHeavier w u && isEndTok w (u + 1) v) || (!(leftHeavier w u) && decide (v = u + 1)))

/-- Layer 3: `h` is a heavy-chain head (`h = 0` or `h` is the light child of its parent). -/
@[expose] def isHead {n : ℕ} (w : BitString n) (h : ℕ) : Bool :=
  tokActive w h && (decide (h = 0) || (List.range h).any fun u => isLightChild w u h)

/-- Layer 3: weight exponent `q(x) = Nat.log 2 (size (light x))` (`0` for unary/leaf). -/
@[expose] def qEq {n : ℕ} (w : BitString n) (x q : ℕ) : Bool :=
  (!(tokBin w x) && tokActive w x && decide (q = 0)) ||
    (tokBin w x && (List.range (maxToks n)).any fun v => isLightChild w x v && rEq w v q)

/-- Layer 4: `h` is a heavy-chain-head ancestor of `u`. -/
@[expose] def headAnc {n : ℕ} (w : BitString n) (h u : ℕ) : Bool :=
  isHead w h && isAnc w h u

/-- Layer 4: number of proper heavy-chain-head ancestors strictly above `h`. -/
@[expose] def headDepth {n : ℕ} (w : BitString n) (h : ℕ) : ℕ :=
  (List.range h).countP fun h0 => headAnc w h0 h

/-- Layer 4: `h` is the unique heavy-chain head of node `x`. -/
@[expose] def isChainHead {n : ℕ} (w : BitString n) (x h : ℕ) : Bool :=
  headAnc w h x && (List.range (x - h)).all fun d => !(headAnc w (h + 1 + d) x)

/-- Layer 4: telescoping bit-offset `off(h) = r(0) - r(h) + 3 * headDepth h` equals `o`. -/
@[expose] def offEq {n : ℕ} (w : BitString n) (h o : ℕ) : Bool :=
  isHead w h && (List.range (logMaxToks n + 1)).any fun r0 =>
    rEq w 0 r0 && (List.range (r0 + 1)).any fun rh =>
      rEq w h rh && decide (r0 - rh ≤ o ∧ (o - (r0 - rh)) % 3 = 0 ∧
        headDepth w h = (o - (r0 - rh)) / 3)

/-- Layer 4: bit-offset of `x`'s own chain-head equals `o`. -/
@[expose] def xOffEq {n : ℕ} (w : BitString n) (x o : ℕ) : Bool :=
  (List.range (x + 1)).any fun h => isChainHead w x h && offEq w h o

/-- Layer 4: relative bit `δ` inside node `x`'s own heavy-chain dyadic segment. -/
@[expose] def relBit {n : ℕ} (w : BitString n) (x δ : ℕ) : Bool :=
  (List.range (x + 1)).any fun h => isChainHead w x h &&
    (List.range (maxToks n + 1)).any fun eh => isEndTok w h eh &&
      (List.range (maxToks n + 1)).any fun ex => isEndTok w x ex &&
        (List.range (logMaxToks n + 1)).any fun q => qEq w x q &&
          decide (δ < Nat.log 2 (eh - h) + 2 - q) &&
          (dyadicK ((eh - h) - (ex - x)) q).testBit (Nat.log 2 (eh - h) + 1 - q - δ)

/-- Layer 4: bit `t` of node `x`'s shifted segment in `π`. -/
@[expose] def segBitAt {n : ℕ} (w : BitString n) (x t : ℕ) : Bool :=
  (List.range (t + 1)).any fun o =>
    xOffEq w x o && decide (t - o < logMaxToks n + 2) && relBit w x (t - o)

/-- Layer 4: total bit-length of `π(u)` equals `d`. -/
@[expose] def pathLenEq {n : ℕ} (w : BitString n) (u d : ℕ) : Bool :=
  (List.range (treeHeight n + 1)).any fun o => xOffEq w u o &&
    (List.range (u + 1)).any fun h => isChainHead w u h &&
      (List.range (logMaxToks n + 1)).any fun rh => rEq w h rh &&
        (List.range (logMaxToks n + 1)).any fun q => qEq w u q &&
          decide (o + (rh + 2 - q) = d)

/-- Layer 5: node `x` contributes a chain segment to `π(u)`. -/
@[expose] def inPathSeg {n : ℕ} (w : BitString n) (u x : ℕ) : Bool :=
  tokActive w u && decide (x ≤ u) &&
    (decide (x = u) || (tokBin w x && (List.range (u + 1)).any fun h' =>
      isLightChild w x h' && isAnc w h' u))

/-- Layer 5: bit `t` of node `u`'s path `π(u)`. -/
@[expose] def pathBit {n : ℕ} (w : BitString n) (u t : ℕ) : Bool :=
  (List.range (u + 1)).any fun x => inPathSeg w u x && segBitAt w x t

/-- Layer 6: token `u` lands at complete-binary-tree node `(d, q)` (`q < 2 ^ d`). -/
@[expose] def matchesNode {n : ℕ} (w : BitString n) (d q u : ℕ) : Bool :=
  pathLenEq w u d && (List.range d).all fun t => pathBit w u t == q.testBit (d - 1 - t)

/-- Layer 6: tree node `(d, q)` is tagged with a `false`-evaluating leaf. -/
@[expose] def tagConst0 {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokLeaf w u && !(tokLeafVal w u)

/-- Layer 6: tree node `(d, q)` is tagged with a `true`-evaluating leaf. -/
@[expose] def tagConst1 {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokLeaf w u && tokLeafVal w u

/-- Layer 6: tree node `(d, q)` is tagged with a `.not` gate. -/
@[expose] def tagNot {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokNot w u

/-- Layer 6: tree node `(d, q)` is tagged with an `.and` gate. -/
@[expose] def tagAnd {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokAnd w u

/-- Layer 6: tree node `(d, q)` is tagged with an `.or` gate. -/
@[expose] def tagOr {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokOr w u

/-- Layer 7: bottom-up `T₂` evaluation on the fixed height-`treeHeight n` complete binary tree,
matching the 6-depth De Morgan node gadget gate-for-gate. -/
@[expose] def nodeEvalB {n : ℕ} (w : BitString n) : (lvl q : ℕ) → Bool × Bool
  | 0, q =>
      let d := treeHeight n
      let c0 := tagConst0 w d q
      let c1 := tagConst1 w d q
      let nt := tagNot w d q
      (c1 || nt, c1 || (!c0 && !nt))
  | lvl + 1, q =>
      let d := treeHeight n - (lvl + 1)
      let L := nodeEvalB w lvl (2 * q)
      let R := nodeEvalB w lvl (2 * q + 1)
      let c0 := tagConst0 w d q
      let c1 := tagConst1 w d q
      let nt := tagNot w d q
      let ad := tagAnd w d q
      let or_ := tagOr w d q
      let comp0 := (!R.1 && L.1) || (R.1 && L.2)
      let comp1 := (!R.2 && L.1) || (R.2 && L.2)
      let hasTag := c0 || c1 || nt || ad || or_
      ((c1 || nt || (or_ && L.1)) || (!hasTag && comp0),
       (c1 || or_ || (ad && L.1)) || (!hasTag && comp1))

/-- Layer 8: full flat specification output (monotone when `monotone = true`). -/
@[expose] def evalSpec (monotone : Bool) {n : ℕ} (w : BitString n) : Bool :=
  validSyntax w && (!monotone || noNotTok w) && (nodeEvalB w (treeHeight n) 0).1

/-! ### Section 4: Exactness of syntax validation and flat heavy-path evaluation -/

private theorem allMarks_eq_true_iff {n : ℕ} (w : BitString n) (t : ℕ) :
    allMarks w t = true ↔ ∀ j < t, 2 * j < n ∧ wBit w (2 * j) = true := by
  simp [allMarks]

private theorem isTlen_eq_true_iff {n : ℕ} (w : BitString n) (t : ℕ) :
    isTlen w t = true ↔
      2 * t < n ∧ (∀ j < t, 2 * j < n ∧ wBit w (2 * j) = true) ∧ wBit w (2 * t) = false := by
  simp [isTlen, allMarks_eq_true_iff, and_assoc]

private theorem isTlen_unique {n : ℕ} (w : BitString n) {t1 t2 : ℕ}
    (h1 : isTlen w t1 = true) (h2 : isTlen w t2 = true) : t1 = t2 := by
  rw [isTlen_eq_true_iff] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (h2.2.1 t1 hlt).2
    rw [h1.2.2] at this
    cases this
  · have := (h1.2.1 t2 hgt).2
    rw [h2.2.2] at this
    cases this

private theorem validOuter_of_eq {n : ℕ} (w : BitString n) (T v : List Bool)
    (hw : List.ofFn w = delimit T ++ v) :
    validOuter w = true ∧
    (∀ t, isTlen w t = true ↔ t = T.length) ∧
    (∀ j, inT w j = true ↔ j < T.length) ∧
    (∀ j, tBit w j = T.getD j false) ∧
    (∀ i, ltArity w i = true ↔ i < v.length) ∧
    (∀ i, vBit w i = v.getD i false) := by
  have hlen : n = 2 * T.length + 1 + v.length := by
    have := congrArg List.length hw
    rw [List.length_ofFn, List.length_append, length_delimit] at this
    exact this
  have hget_frame : ∀ {k : ℕ} (hk : k < (delimit T).length), wBit w k = (delimit T)[k]'hk := by
    intro k hk
    rw [wBit, hw, List.getD_append _ _ _ _ hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  have hTlen : isTlen w T.length = true := by
    rw [isTlen_eq_true_iff]
    refine ⟨by omega, fun j hj => ⟨by omega, ?_⟩, ?_⟩
    · rw [hget_frame (by rw [length_delimit]; omega)]
      exact frame_getElem_even T hj
    · rw [hget_frame (by rw [length_delimit]; omega)]
      exact frame_getElem_last T
  have hTlen_lt : T.length < innerLen n := by
    dsimp only [innerLen]
    omega
  have hvo : validOuter w = true := by
    simp only [validOuter, List.any_eq_true, List.mem_range]
    exact ⟨T.length, hTlen_lt, hTlen⟩
  have hisT : ∀ t, isTlen w t = true ↔ t = T.length := fun t =>
    ⟨fun ht => isTlen_unique w ht hTlen, fun h => h ▸ hTlen⟩
  have hinT : ∀ j, inT w j = true ↔ j < T.length := by
    intro j
    simp only [inT, hvo, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, allMarks_eq_true_iff]
    constructor
    · rintro ⟨_, hall⟩
      by_contra hge
      have := (hall T.length (by omega)).2
      rw [hget_frame (by rw [length_delimit]; omega), frame_getElem_last] at this
      cases this
    · intro hj
      refine ⟨by omega, fun k hk => ⟨by omega, ?_⟩⟩
      rw [hget_frame (by rw [length_delimit]; omega)]
      exact frame_getElem_even T (by omega)
  have htBit : ∀ j, tBit w j = T.getD j false := by
    intro j
    by_cases hj : j < T.length
    · simp only [tBit, (hinT j).mpr hj, Bool.true_and]
      rw [hget_frame (by rw [length_delimit]; omega), frame_getElem_odd T hj,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    · have hnot : inT w j = false := Bool.eq_false_iff.mpr fun h => hj ((hinT j).mp h)
      simp only [tBit, hnot, Bool.false_and]
      exact (List.getD_eq_default _ _ (by omega)).symm
  have hltAr : ∀ i, ltArity w i = true ↔ i < v.length := by
    intro i
    simp only [ltArity, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hisT]
    exact ⟨fun ⟨t, _, ht, hlt⟩ => by omega, fun hi => ⟨T.length, hTlen_lt, rfl, by omega⟩⟩
  have hvBit : ∀ i, vBit w i = v.getD i false := by
    intro i
    by_cases hi : i < v.length
    · have hval : vBit w i = true ↔ v.getD i false = true := by
        simp only [vBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          hisT]
        constructor
        · rintro ⟨_, _, ⟨rfl, _⟩, hwb⟩
          rwa [wBit, hw, List.getD_append_right _ _ _ _ (by rw [length_delimit]; omega),
            length_delimit, Nat.add_sub_cancel_left] at hwb
        · intro hv
          refine ⟨T.length, hTlen_lt, ⟨rfl, by omega⟩, ?_⟩
          rwa [wBit, hw, List.getD_append_right _ _ _ _ (by rw [length_delimit]; omega),
            length_delimit, Nat.add_sub_cancel_left]
      cases h1 : vBit w i <;> cases h2 : v.getD i false <;> simp_all
    · have hf : vBit w i = false := by
        rw [Bool.eq_false_iff, ne_eq]
        simp only [vBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          hisT, not_exists, not_and]
        rintro t _ ⟨rfl, hlt⟩ _
        omega
      rw [hf, List.getD_eq_default _ _ (by omega)]
  exact ⟨hvo, hisT, hinT, htBit, hltAr, hvBit⟩

private theorem exists_delimit_of_validOuter {n : ℕ} (w : BitString n) (hvo : validOuter w = true) :
    ∃ T v : List Bool, List.ofFn w = delimit T ++ v := by
  simp only [validOuter, List.any_eq_true, List.mem_range] at hvo
  obtain ⟨t, _, ht⟩ := hvo
  rw [isTlen_eq_true_iff] at ht
  let T : List Bool := List.ofFn fun j : Fin t => wBit w (2 * j.val + 1)
  let v : List Bool := (List.ofFn w).drop (2 * t + 1)
  refine ⟨T, v, ?_⟩
  have hpre_len : ((List.ofFn w).take (2 * t + 1)).length = (delimit T).length := by
    rw [List.length_take, List.length_ofFn, length_delimit, List.length_ofFn]
    omega
  have hpre : (List.ofFn w).take (2 * t + 1) = delimit T := by
    refine List.ext_getElem hpre_len fun k hk _ => ?_
    have hklt : k < 2 * t + 1 := by
      rw [List.length_take, List.length_ofFn] at hk
      omega
    have hklen : k < (List.ofFn w).length := by
      rw [List.length_ofFn]
      omega
    rw [List.getElem_take]
    have hget : (List.ofFn w)[k]'hklen = wBit w k := by
      simp [wBit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]
    rw [hget]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · by_cases hjt : j < t
      · rw [(ht.2.1 j hjt).2]
        exact (frame_getElem_even T (by rw [List.length_ofFn]; exact hjt)).symm
      · have hje : j = t := by omega
        subst hje
        rw [ht.2.2]
        have hTlen : T.length = j := List.length_ofFn
        simpa only [hTlen] using (frame_getElem_last T).symm
    · rw [frame_getElem_odd T (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  rw [← hpre, List.take_append_drop]

/-- Outer unframing characterization: `validOuter w = true` iff `List.ofFn w = frame T ++ v`
for a unique `(T, v)`, with `isTlen w t = true ↔ t = T.length`, `inT w j = true ↔ j < T.length`,
`tBit w j = T.getD j false`, `ltArity w i = true ↔ i < v.length`, and
`vBit w i = v.getD i false`. -/
private theorem validOuter_spec {n : ℕ} (w : BitString n) :
    (validOuter w = true ↔ ∃ T v : List Bool, List.ofFn w = delimit T ++ v) ∧
    (∀ T v : List Bool, List.ofFn w = delimit T ++ v →
      validOuter w = true ∧
      (∀ t, isTlen w t = true ↔ t = T.length) ∧
      (∀ j, inT w j = true ↔ j < T.length) ∧
      (∀ j, tBit w j = T.getD j false) ∧
      (∀ i, ltArity w i = true ↔ i < v.length) ∧
      (∀ i, vBit w i = v.getD i false)) :=
  ⟨⟨exists_delimit_of_validOuter w, fun ⟨T, v, hw⟩ => (validOuter_of_eq w T v hw).1⟩,
    validOuter_of_eq w⟩

/-- Inner-frame token boundary characterization on `List.ofFn w = frame T ++ v` with
`T = encList encBits chunks`: `isTokEnd w j` marks chunk ends, `isTokStart w j` marks chunk starts,
and `tokIdx w (chunkOff chunks u) = u`. -/
private def chunkOff (chunks : List (List Bool)) (u : ℕ) : ℕ :=
  (encList encBits (chunks.take u)).length

private theorem chunkOff_zero (chunks : List (List Bool)) : chunkOff chunks 0 = 0 := rfl

private theorem chunkOff_succ (chunks : List (List Bool)) {u : ℕ} (hu : u < chunks.length) :
    chunkOff chunks (u + 1) = chunkOff chunks u + (delimit chunks[u]).length := by
  simp only [chunkOff, List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some,
    encList_append, encList_cons, encList_nil, encBits_apply, List.append_nil, List.length_append]

private theorem chunkOff_le (chunks : List (List Bool)) (u : ℕ) :
    chunkOff chunks u ≤ (encList encBits chunks).length := by
  simp only [chunkOff]
  conv_rhs => rw [← List.take_append_drop u chunks]
  rw [encList_append, List.length_append]
  omega

private theorem chunkOff_strictMono (chunks : List (List Bool)) {u1 u2 : ℕ}
    (h12 : u1 < u2) (h2 : u2 ≤ chunks.length) : chunkOff chunks u1 < chunkOff chunks u2 := by
  induction u2 with
  | zero => omega
  | succ u2 ih =>
    have hstep := chunkOff_succ chunks (by omega : u2 < chunks.length)
    have hpos : 1 ≤ (delimit chunks[u2]).length := by rw [length_delimit]; omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h12) with hlt | rfl
    · have := ih hlt (by omega); omega
    · omega

private theorem dfaState_frame_inner (c : List Bool) {k : ℕ} (hk : k < (delimit c).length) :
    ((delimit c).take k).foldl dfaStep false = decide (k % 2 = 1) := by
  induction c generalizing k with
  | nil =>
    simp only [delimit_nil, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk; rfl
  | cons b bs ih =>
    have hstep : ([true, b] : List Bool).foldl dfaStep false = false := by simp [dfaStep]
    match k with
    | 0 => rfl
    | 1 => simp [delimit_cons, dfaStep]
    | k + 2 =>
      simp only [delimit_cons, List.length_cons] at hk
      rw [delimit_cons, show true :: b :: delimit bs = [true, b] ++ delimit bs by rfl,
        List.take_append, List.take_of_length_le (by simp),
        show ([true, b] : List Bool).length = 2 by rfl, Nat.add_sub_cancel,
        List.foldl_append, hstep, ih (by omega)]
      have hmod : k % 2 = (k + 2) % 2 := by omega
      rw [hmod]

private theorem encList_chunks_split (chunks : List (List Bool)) {u : ℕ} (hu : u < chunks.length) :
    encList encBits chunks =
      encList encBits (chunks.take u) ++
        (delimit chunks[u] ++ encList encBits (chunks.drop (u + 1))) := by
  conv_lhs =>
    rw [← List.take_append_drop u chunks, List.drop_eq_getElem_cons hu, encList_append,
      encList_cons, encBits_apply]

private theorem encList_chunks_take_and_getD (chunks : List (List Bool)) {u j : ℕ}
    (hu : u < chunks.length) (hlo : chunkOff chunks u ≤ j) (hhi : j < chunkOff chunks (u + 1)) :
    let off := j - chunkOff chunks u
    have hoff : off < (delimit chunks[u]).length := by
      have := chunkOff_succ chunks hu
      omega
    (encList encBits chunks).take j =
      encList encBits (chunks.take u) ++ (delimit chunks[u]).take off ∧
    (encList encBits chunks).getD j false = (delimit chunks[u])[off]'hoff := by
  intro off hoff
  have hsplit := encList_chunks_split chunks hu
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsplit, List.take_append]
    rw [show (encList encBits (chunks.take u)).length = chunkOff chunks u from rfl,
      List.take_of_length_le hlo, List.take_append_of_le_length hoff.le]
  · have hjoff : j - (encList encBits (chunks.take u)).length = off := rfl
    rw [hsplit, List.getD_append_right _ _ _ _ (by simpa only [chunkOff] using hlo), hjoff,
      List.getD_append _ _ _ _ hoff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hoff, Option.getD_some]

private theorem dfaState_eq_foldl_of_outer {n : ℕ} (w : BitString n) (T v : List Bool)
    (hw : List.ofFn w = delimit T ++ v) {j : ℕ} (hj : j < T.length) :
    dfaState w j = (T.take j).foldl dfaStep false := by
  obtain ⟨_, _, hinT, htBit, _, _⟩ := validOuter_of_eq w T v hw
  have h1 : dfaState w j = true ↔ (T.take j).foldl dfaStep false = true := by
    rw [foldl_dfaStep_eq_true_iff T j hj.le]
    simp only [dfaState, (hinT j).mpr hj, Bool.true_and, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
      htBit, and_assoc]
  cases hA : dfaState w j <;> cases hB : (T.take j).foldl dfaStep false <;> simp_all

private theorem exists_chunk_containing (chunks : List (List Bool)) {j : ℕ}
    (hj : j < (encList encBits chunks).length) :
    ∃ u < chunks.length, chunkOff chunks u ≤ j ∧ j < chunkOff chunks (u + 1) := by
  have hge : ∃ u, u ≤ chunks.length ∧ j < chunkOff chunks u :=
    ⟨chunks.length, le_rfl, by simpa only [chunkOff, List.take_length] using hj⟩
  classical
  let u1 := Nat.find hge
  have hu1 : u1 ≤ chunks.length ∧ j < chunkOff chunks u1 := Nat.find_spec hge
  have hu1_pos : 0 < u1 := by
    rcases Nat.eq_zero_or_pos u1 with h0 | hpos
    · exfalso
      have h1 := hu1.2
      rw [h0, chunkOff_zero] at h1
      omega
    · exact hpos
  refine ⟨u1 - 1, by omega, ?_, by rw [Nat.sub_add_cancel hu1_pos]; exact hu1.2⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hge (show u1 - 1 < u1 by omega) ⟨by omega, hlt⟩

private theorem isTokEnd_chunk_iff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v) :
    ∀ j, isTokEnd w j = true ↔ ∃ u < chunks.length, j + 1 = chunkOff chunks (u + 1) := by
  set T := encList encBits chunks
  obtain ⟨_, _, hinT, htBit, _, _⟩ := validOuter_of_eq w T v hw
  intro j
  constructor
  · intro hj_end
    simp only [isTokEnd, Bool.and_eq_true, Bool.not_eq_true'] at hj_end
    have hjlt : j < T.length := (hinT j).mp hj_end.1.1
    obtain ⟨u, hu, hlo, hhi⟩ := exists_chunk_containing chunks hjlt
    have hstep_u := chunkOff_succ chunks hu
    set off := j - chunkOff chunks u
    have hoff_lt : off < (delimit chunks[u]).length := by omega
    obtain ⟨htk, hTj⟩ := encList_chunks_take_and_getD chunks hu hlo hhi
    have hdfa_j : dfaState w j = decide (off % 2 = 1) := by
      rw [dfaState_eq_foldl_of_outer w T v hw hjlt, htk, List.foldl_append,
        foldl_dfaStep_encList_chunks, dfaState_frame_inner chunks[u] hoff_lt]
    rw [hdfa_j, htBit, hTj] at hj_end
    have heven : off % 2 = 0 := by
      have : ¬ (off % 2 = 1) := by simpa using hj_end.1.2
      omega
    rcases Nat.even_or_odd' off with ⟨b, hb | hb⟩
    · by_cases hbl : b < chunks[u].length
      · have hfe : (delimit chunks[u])[off]'hoff_lt = true := by
          simpa only [hb] using frame_getElem_even chunks[u] hbl
        rw [hfe] at hj_end
        exact Bool.noConfusion hj_end.2
      · have hlen_f : (delimit chunks[u]).length = 2 * chunks[u].length + 1 := length_delimit _
        exact ⟨u, hu, by omega⟩
    · omega
  · rintro ⟨u, hu, heq⟩
    have hstep_u := chunkOff_succ chunks hu
    have hlen_f : (delimit chunks[u]).length = 2 * chunks[u].length + 1 := length_delimit _
    have hjlt : j < T.length := lt_of_lt_of_le (by omega) (chunkOff_le chunks (u + 1))
    have hlo : chunkOff chunks u ≤ j := by omega
    have hhi : j < chunkOff chunks (u + 1) := by omega
    set off := j - chunkOff chunks u
    have hoff_eq : off = 2 * chunks[u].length := by omega
    have hoff_lt : off < (delimit chunks[u]).length := by omega
    obtain ⟨htk, hTj⟩ := encList_chunks_take_and_getD chunks hu hlo hhi
    have hdfa_j : dfaState w j = false := by
      rw [dfaState_eq_foldl_of_outer w T v hw hjlt, htk, List.foldl_append,
        foldl_dfaStep_encList_chunks, dfaState_frame_inner chunks[u] hoff_lt, hoff_eq]
      simp
    have ht_j : tBit w j = false := by
      have hlast : (delimit chunks[u])[j - chunkOff chunks u]'hoff_lt =
          (delimit chunks[u])[2 * chunks[u].length]'(by rw [length_delimit]; omega) := by
        congr 1
      rw [htBit, hTj, hlast, frame_getElem_last]
    simp [isTokEnd, (hinT j).mpr hjlt, hdfa_j, ht_j]

private theorem isTokStart_chunk_iff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v) :
    ∀ j, isTokStart w j = true ↔ ∃ u < chunks.length, j = chunkOff chunks u := by
  set T := encList encBits chunks
  obtain ⟨_, _, hinT, _, _, _⟩ := (validOuter_spec w).2 T v hw
  have hend := isTokEnd_chunk_iff w chunks v hw
  intro j
  simp only [isTokStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hinT, hend]
  constructor
  · rintro ⟨hjlt, hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      cases chunks with
      | nil => simp [T] at hjlt
      | cons c cs => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · rcases hj with rfl | ⟨u, hu, heq⟩
      · exact absurd rfl hj0
      · have hjeq : j = chunkOff chunks (u + 1) := by omega
        have hne : u + 1 ≠ chunks.length := by
          intro hlen
          have hT : j = T.length := by
            simpa only [hlen, chunkOff, List.take_length] using hjeq
          omega
        exact ⟨u + 1, by omega, hjeq⟩
  · rintro ⟨u, hu, rfl⟩
    have hjlt : chunkOff chunks u < T.length := by
      have h1 := chunkOff_succ chunks hu
      have h2 : chunkOff chunks (u + 1) ≤ T.length := chunkOff_le chunks (u + 1)
      have h3 : 1 ≤ (delimit chunks[u]).length := by rw [length_delimit]; omega
      omega
    refine ⟨hjlt, ?_⟩
    cases u with
    | zero => exact Or.inl rfl
    | succ u =>
      right
      have hpos : 0 < chunkOff chunks (u + 1) := by
        have := chunkOff_strictMono chunks (Nat.zero_lt_succ u) hu.le
        simpa only [chunkOff_zero] using this
      exact ⟨u, by omega, by omega⟩

private theorem tokIdx_chunkOff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v) :
    ∀ u ≤ chunks.length, tokIdx w (chunkOff chunks u) = u := by
  have hstart := isTokStart_chunk_iff w chunks v hw
  intro u hu
  induction u with
  | zero => simp [tokIdx, chunkOff_zero]
  | succ u ih =>
    have hstep := chunkOff_succ chunks (by omega : u < chunks.length)
    have hpos : 1 ≤ (delimit chunks[u]).length := by rw [length_delimit]; omega
    -- Split `[0..chunkOff (u+1))` into `[0..chunkOff u)`, `chunkOff u`, and interior offsets.
    have hrange : List.range (chunkOff chunks (u + 1)) =
        List.range (chunkOff chunks u) ++
          (chunkOff chunks u :: (List.range ((delimit chunks[u]).length - 1)).map
            fun d => chunkOff chunks u + 1 + d) := by
      have h1 : chunkOff chunks (u + 1) =
          chunkOff chunks u + 1 + ((delimit chunks[u]).length - 1) := by
        omega
      rw [h1, List.range_add, List.range_add, List.range_one, List.map_singleton, Nat.add_zero,
        List.append_assoc, List.singleton_append]
    rw [tokIdx, hrange, List.countP_append, List.countP_cons]
    have hhere : isTokStart w (chunkOff chunks u) = true :=
      (hstart _).mpr ⟨u, by omega, rfl⟩
    have hrest : ((List.range ((delimit chunks[u]).length - 1)).map
        fun d => chunkOff chunks u + 1 + d).countP (isTokStart w) = 0 := by
      rw [List.countP_eq_zero]
      intro j hj
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨d, hd, rfl⟩ := hj
      intro hst
      obtain ⟨u', hu', heq⟩ := (hstart _).mp hst
      rcases lt_trichotomy u' u with hlt | rfl | hgt
      · have := chunkOff_strictMono chunks hlt (by omega); omega
      · omega
      · have := chunkOff_strictMono chunks (show u + 1 ≤ u' by omega) hu'.le
        rcases eq_or_lt_of_le (show u + 1 ≤ u' by omega) with rfl | hlt'
        · omega
        · have := chunkOff_strictMono chunks hlt' hu'.le; omega
    rw [hhere, hrest]
    simp only [↓reduceIte, Nat.zero_add]
    exact congrArg (· + 1) (ih (by omega))

private theorem totalToks_chunks {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v) :
    totalToks w = chunks.length := by
  have hstart := isTokStart_chunk_iff w chunks v hw
  have hTlen : (encList encBits chunks).length < innerLen n := by
    have := congrArg List.length hw
    rw [List.length_ofFn, List.length_append, length_delimit] at this
    dsimp only [innerLen]; omega
  have hsplit : List.range (innerLen n) =
      List.range (chunkOff chunks chunks.length) ++
        (List.range (innerLen n - chunkOff chunks chunks.length)).map
          (fun d => chunkOff chunks chunks.length + d) := by
    have hle : chunkOff chunks chunks.length ≤ innerLen n := by
      simpa only [chunkOff, List.take_length] using hTlen.le
    conv_lhs => rw [show innerLen n = chunkOff chunks chunks.length +
      (innerLen n - chunkOff chunks chunks.length) by omega, List.range_add]
  rw [totalToks, hsplit, List.countP_append]
  have htail : ((List.range (innerLen n - chunkOff chunks chunks.length)).map
      (fun d => chunkOff chunks chunks.length + d)).countP (isTokStart w) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj hst
    simp only [List.mem_map, List.mem_range] at hj
    obtain ⟨d, _, rfl⟩ := hj
    obtain ⟨u, hu, heq⟩ := (hstart _).mp hst
    have hlt := chunkOff_strictMono chunks hu le_rfl
    omega
  rw [htail, Nat.add_zero, ← tokIdx, tokIdx_chunkOff w chunks v hw chunks.length le_rfl]

private theorem matchFrame_chunk_iff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v)
    {u : ℕ} (hu : u < chunks.length) (s : List Bool) :
    matchPatAt w (chunkOff chunks u) (delimit s) = true ↔ chunks[u] = s := by
  set T := encList encBits chunks
  set j := chunkOff chunks u
  obtain ⟨_, _, hinT, htBit, _, _⟩ := validOuter_of_eq w T v hw
  have hstart_j : isTokStart w j = true := (isTokStart_chunk_iff w chunks v hw j).mpr ⟨u, hu, rfl⟩
  have hstep_u := chunkOff_succ chunks hu
  have hTlen : T.length < innerLen n := by
    have := congrArg List.length hw
    rw [List.length_ofFn, List.length_append, length_delimit] at this
    dsimp only [innerLen]
    omega
  have hsplit := encList_chunks_split chunks hu
  have hdrop : T.drop j = delimit chunks[u] ++ encList encBits (chunks.drop (u + 1)) := by
    rw [show T = encList encBits chunks from rfl, hsplit,
      List.drop_append_of_le_length (by simp [j, chunkOff])]
    have hj_len : j = (encList encBits (chunks.take u)).length := rfl
    rw [hj_len, List.drop_length, List.nil_append]
  have hflen : 1 ≤ (delimit s).length := by
    rw [length_delimit]
    omega
  simp only [matchPatAt, hstart_j, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hinT,
    List.all_eq_true, List.mem_range, beq_iff_eq, htBit]
  constructor
  · rintro ⟨⟨_, hjlen⟩, hall⟩
    have htake : (T.drop j).take (delimit s).length = delimit s := by
      refine List.ext_getElem (by rw [List.length_take, List.length_drop]; omega) fun k hk _ => ?_
      have hklt : k < (delimit s).length := by
        rw [List.length_take] at hk
        omega
      rw [List.getElem_take, List.getElem_drop]
      have h1 := hall k hklt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some] at h1
      exact h1
    rw [hdrop] at htake
    have hrest := List.take_append_drop (delimit s).length
      (delimit chunks[u] ++ encList encBits (chunks.drop (u + 1)))
    rw [htake] at hrest
    exact (delimit_append_inj hrest).1.symm
  · rintro rfl
    have hle : j + (delimit chunks[u]).length ≤ T.length := by
      have h1 := chunkOff_le chunks (u + 1)
      dsimp only [T, j] at *
      omega
    refine ⟨⟨by omega, by omega⟩, fun k hk => ?_⟩
    have hget := (encList_chunks_take_and_getD chunks hu (by omega : j ≤ j + k)
      (by omega : j + k < chunkOff chunks (u + 1))).2
    rw [show T = encList encBits chunks from rfl, hget, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    congr 1
    omega

private theorem isInputAt_chunk_iff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v)
    {u : ℕ} (hu : u < chunks.length) (i : ℕ) :
    isInputAt w (chunkOff chunks u) i = true ↔
      i < v.length ∧ chunks[u] = encFormulaToken (.input i) := by
  set j := chunkOff chunks u
  obtain ⟨_, _, _, _, hltAr, _⟩ := validOuter_of_eq w (encList encBits chunks) v hw
  have hstart_j : isTokStart w j = true := (isTokStart_chunk_iff w chunks v hw j).mpr ⟨u, hu, rfl⟩
  have hpat := ofFn_inputPatBit i
  have hplen : (delimit (encFormulaToken (.input i))).length = inputPatLen i := by
    rw [← hpat, List.length_ofFn]
  have hpbit : ∀ k < inputPatLen i, inputPatBit i k =
      (delimit (encFormulaToken (.input i))).getD k false := fun k hk => by
    rw [← hpat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), Option.getD_some,
      List.getElem_ofFn]
  have hmf : matchPatAt w j (delimit (encFormulaToken (.input i))) = true ↔
      chunks[u] = encFormulaToken (.input i) :=
    matchFrame_chunk_iff w chunks v hw hu (encFormulaToken (.input i))
  simp only [matchPatAt, hstart_j, hplen, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq] at hmf
  simp only [isInputAt, hstart_j, hltAr, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, ← hmf]
  constructor
  · rintro ⟨⟨⟨hi, h1⟩, h2⟩, hall⟩
    exact ⟨hi, ⟨h1, h2⟩, fun k hk => by rw [← hpbit k hk]; exact hall k hk⟩
  · rintro ⟨hi, ⟨h1, h2⟩, hall⟩
    exact ⟨⟨⟨hi, h1⟩, h2⟩, fun k hk => by rw [hpbit k hk]; exact hall k hk⟩

/-- Decoding a single valid chunk `c` at `chunkOff chunks u` into a `FormulaToken` with in-range
variable index (`< v.length`). -/
private theorem chunk_valid_token_iff {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v)
    {u : ℕ} (hu : u < chunks.length) :
    let j := chunkOff chunks u
    (isLeafAt w j || isNotAt w j || isAndAt w j || isOrAt w j) = true ↔
      ∃ t : FormulaToken, chunks[u] = encFormulaToken t ∧ (∀ i, t = .input i → i < v.length) := by
  have hv_le_n : v.length ≤ n := by
    have := congrArg List.length hw
    rw [List.length_ofFn, List.length_append] at this
    omega
  have hmp (t : FormulaToken) (pat : List Bool) (hp : pat = delimit (encFormulaToken t)) :
      matchPatAt w (chunkOff chunks u) pat = true ↔ chunks[u] = encFormulaToken t := by
    rw [hp]
    exact matchFrame_chunk_iff w chunks v hw hu (encFormulaToken t)
  simp only [isLeafAt, isConst0At, isConst1At, isNotAt, isAndAt, isOrAt, isAnyInputAt,
    Bool.or_eq_true, List.any_eq_true, List.mem_range,
    hmp (.const false) patConst0 pat_eq_frame.1,
    hmp (.const true) patConst1 pat_eq_frame.2.1,
    hmp .not patNot pat_eq_frame.2.2.1,
    hmp .and patAnd pat_eq_frame.2.2.2.1,
    hmp .or patOr pat_eq_frame.2.2.2.2, isInputAt_chunk_iff w chunks v hw hu]
  constructor
  · rintro (((((h0 | h1) | ⟨i, _, hi, hci⟩) | hnot) | hand) | hor)
    · exact ⟨.const false, h0, fun _ h => by cases h⟩
    · exact ⟨.const true, h1, fun _ h => by cases h⟩
    · exact ⟨.input i, hci, fun _ h => by cases h; exact hi⟩
    · exact ⟨.not, hnot, fun _ h => by cases h⟩
    · exact ⟨.and, hand, fun _ h => by cases h⟩
    · exact ⟨.or, hor, fun _ h => by cases h⟩
  · rintro ⟨t, ht, hvar⟩
    cases t with
    | const b => cases b <;> simp [ht]
    | input i =>
      have hi := hvar i rfl
      left
      left
      left
      right
      exact ⟨i, by omega, hi, ht⟩
    | not => simp [ht]
    | and => simp [ht]
    | or => simp [ht]

private theorem five_mul_le_length_encList_toks (toks : List FormulaToken) :
    5 * toks.length ≤ (encList encFormulaToken toks).length := by
  induction toks with
  | nil => simp
  | cons t ts ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have h5 : 5 ≤ (delimit (encFormulaToken t)).length := by
      cases t <;> simp [encFormulaToken, length_delimit]
    omega

private theorem encList_encFormulaToken_eq_chunks (toks : List FormulaToken) :
    encList encFormulaToken toks = encList encBits (toks.map fun t => encFormulaToken t) := by
  induction toks with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, encList_cons, encBits_apply, ih]

private theorem tokPred_compacted_eq {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (chunks : List (List Bool)) (hat : ∀ u j, atTok w u j = true ↔ ∃ _ : u < toks.length,
      j = chunkOff chunks u)
    (hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n)
    (predAt : ℕ → Bool) (P : FormulaToken → Bool)
    (hpred : ∀ u (hu : u < toks.length), predAt (chunkOff chunks u) = true ↔ P toks[u] = true) :
    ∀ u, ((List.range (innerLen n)).any fun j => atTok w u j && predAt j) =
      (decide (u < toks.length) && P (toks.getD u (.const false))) := by
  intro u
  have hiff : ((List.range (innerLen n)).any fun j => atTok w u j && predAt j) = true ↔
      (decide (u < toks.length) && P (toks.getD u (.const false))) = true := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, hat, decide_eq_true_eq]
    constructor
    · rintro ⟨j, _, ⟨hu, rfl⟩, hp⟩
      have hget : toks.getD u (.const false) = toks[u]'hu := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
      exact ⟨hu, by rw [hget]; exact (hpred u hu).mp hp⟩
    · rintro ⟨hu, hp⟩
      have hget : toks.getD u (.const false) = toks[u]'hu := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
      rw [hget] at hp
      exact ⟨chunkOff chunks u, hco_lt u hu, ⟨hu, rfl⟩, (hpred u hu).mpr hp⟩
  exact Bool.eq_iff_iff.mpr hiff

private theorem leafPreds_compacted_eq {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (v : List Bool) (chunks : List (List Bool))
    (hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length)
    (hv_le_n : v.length ≤ n)
    (hvBit : ∀ i, vBit w i = v.getD i false)
    (hat : ∀ u j, atTok w u j = true ↔ ∃ _ : u < toks.length, j = chunkOff chunks u)
    (hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n)
    (hpat_iff : ∀ u (_ : u < toks.length) (t : FormulaToken) (pat : List Bool),
      pat = delimit (encFormulaToken t) →
      (matchPatAt w (chunkOff chunks u) pat = true ↔ toks[u] = t))
    (hin_tok : ∀ u (_ : u < toks.length) (i : ℕ),
      isInputAt w (chunkOff chunks u) i = true ↔ toks[u] = .input i) :
    (∀ u, tokLeaf w u = (decide (u < toks.length) && tokIsLeaf (toks.getD u (.const false)))) ∧
    (∀ u, tokLeafVal w u = (decide (u < toks.length) &&
      match toks.getD u (.const false) with
      | .const true => true
      | .input i => v.getD i false
      | _ => false)) := by
  refine ⟨tokPred_compacted_eq w toks chunks hat hco_lt (isLeafAt w) tokIsLeaf fun u hu => ?_,
    tokPred_compacted_eq w toks chunks hat hco_lt (leafValAt w)
      (fun t => match t with | .const true => true | .input i => v.getD i false | _ => false)
      fun u hu => ?_⟩
  · simp only [isLeafAt, isConst0At, isConst1At, isAnyInputAt, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, hpat_iff u hu (.const false) patConst0 pat_eq_frame.1,
      hpat_iff u hu (.const true) patConst1 pat_eq_frame.2.1, hin_tok u hu]
    cases htu : toks[u]'hu with
    | const b => cases b <;> simp [tokIsLeaf]
    | input i =>
      have hi := hvar _ (List.getElem_mem hu) i htu
      simp only [tokIsLeaf, iff_true]
      right
      exact ⟨i, by omega, rfl⟩
    | not => simp [tokIsLeaf]
    | and => simp [tokIsLeaf]
    | or => simp [tokIsLeaf]
  · simp only [leafValAt, isConst1At, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, hpat_iff u hu (.const true) patConst1 pat_eq_frame.2.1,
      hin_tok u hu, hvBit]
    cases htu : toks[u]'hu with
    | const b => cases b <;> simp
    | input i =>
      have hi := hvar _ (List.getElem_mem hu) i htu
      constructor
      · rintro (h | ⟨_, _, heq, hv⟩)
        · cases h
        · cases heq
          exact hv
      · exact fun hv => Or.inr ⟨i, by omega, rfl, hv⟩
    | not => simp
    | and => simp
    | or => simp

private theorem noNotTok_of_chunks {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (chunks : List (List Bool)) (hch_len : chunks.length = toks.length)
    (hstart : ∀ j, isTokStart w j = true ↔ ∃ u < chunks.length, j = chunkOff chunks u)
    (hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n)
    (hnot_iff : ∀ u (_ : u < toks.length), isNotAt w (chunkOff chunks u) = true ↔ toks[u] = .not) :
    noNotTok w = true ↔ ∀ t ∈ toks, t ≠ .not := by
  simp only [noNotTok, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro hall t ht hnot
    subst hnot
    obtain ⟨u, hu, htu⟩ := List.getElem_of_mem ht
    have h1 := hall (chunkOff chunks u) (hco_lt u hu)
    rw [(hnot_iff u hu).mpr htu] at h1
    cases h1
  · intro hall j _
    by_cases hst : isTokStart w j = true
    · obtain ⟨u, hu, rfl⟩ := (hstart j).mp hst
      rw [Bool.eq_false_iff, ne_eq, hnot_iff u (by omega)]
      exact hall _ (List.getElem_mem (by omega))
    · rw [Bool.eq_false_iff, ne_eq]
      intro hnot
      simp only [isNotAt, matchPatAt, Bool.and_eq_true] at hnot
      exact hst hnot.1.1.1

/-- Exact compacted token extraction on `List.ofFn w = frame (encList encFormulaToken toks) ++ v`
when all `.input i` tokens satisfy `i < v.length`. -/
private theorem compacted_tokens_spec {n : ℕ} (w : BitString n)
    (toks : List FormulaToken) (v : List Bool)
    (hne : toks ≠ [])
    (hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length)
    (hw : List.ofFn w = delimit (encList encFormulaToken toks) ++ v) :
    toks.length < maxToks n ∧
    validOuter w = true ∧
    validInner w = true ∧
    allToksValid w = true ∧
    totalToks w = toks.length ∧
    (∀ u, tokActive w u = decide (u < toks.length)) ∧
    (∀ u, tokLeaf w u = (decide (u < toks.length) && tokIsLeaf (toks.getD u (.const false)))) ∧
    (∀ u, tokLeafVal w u = (decide (u < toks.length) &&
      match toks.getD u (.const false) with
      | .const true => true
      | .input i => v.getD i false
      | _ => false)) ∧
    (∀ u, tokNot w u = (decide (u < toks.length) && tokIsNot (toks.getD u (.const false)))) ∧
    (∀ u, tokAnd w u = (decide (u < toks.length) && tokIsAnd (toks.getD u (.const false)))) ∧
    (∀ u, tokOr w u = (decide (u < toks.length) && tokIsOr (toks.getD u (.const false)))) ∧
    (∀ u, tokBin w u = (decide (u < toks.length) && tokIsBin (toks.getD u (.const false)))) ∧
    (noNotTok w = true ↔ ∀ t ∈ toks, t ≠ .not) := by
  let chunks : List (List Bool) := toks.map fun t => encFormulaToken t
  have hT_eq : encList encFormulaToken toks = encList encBits chunks :=
    encList_encFormulaToken_eq_chunks toks
  have hw' : List.ofFn w = delimit (encList encBits chunks) ++ v := by rwa [← hT_eq]
  have hlen_n : n = 2 * (encList encBits chunks).length + 1 + v.length := by
    have := congrArg List.length hw'
    rw [List.length_ofFn, List.length_append, length_delimit] at this
    exact this
  have h5 := five_mul_le_length_encList_toks toks
  rw [hT_eq] at h5
  have hmlt : toks.length < maxToks n := by
    dsimp only [maxToks]
    omega
  obtain ⟨hvo, hisT, _, _, _, hvBit⟩ := validOuter_of_eq w (encList encBits chunks) v hw'
  have hend := isTokEnd_chunk_iff w chunks v hw'
  have hstart := isTokStart_chunk_iff w chunks v hw'
  have hidx := tokIdx_chunkOff w chunks v hw'
  have hch_len : chunks.length = toks.length := by simp [chunks]
  have hTpos : 0 < (encList encBits chunks).length := by
    cases toks with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [List.length_cons] at h5
      omega
  have hch_pos : 0 < chunks.length := by
    cases toks with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [chunks]
  have hvi : validInner w = true := by
    simp only [validInner, hvo, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, hisT, hend]
    refine ⟨(encList encBits chunks).length, by dsimp only [innerLen]; omega, ⟨rfl, hTpos⟩,
      chunks.length - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hTpos, Nat.sub_add_cancel hch_pos, chunkOff, List.take_length]
  have hat : ∀ u j, atTok w u j = true ↔ ∃ _ : u < toks.length, j = chunkOff chunks u := by
    intro u j
    simp only [atTok, Bool.and_eq_true, decide_eq_true_eq, hstart]
    constructor
    · rintro ⟨⟨u', hu', rfl⟩, hti⟩
      rw [hidx u' hu'.le] at hti
      subst hti
      exact ⟨by omega, rfl⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨⟨u, by omega, rfl⟩, hidx u (by omega)⟩
  have hpat_iff (u : ℕ) (hu : u < toks.length) (t : FormulaToken) (pat : List Bool)
      (hp : pat = delimit (encFormulaToken t)) :
      matchPatAt w (chunkOff chunks u) pat = true ↔ toks[u] = t := by
    rw [hp, matchFrame_chunk_iff w chunks v hw' (by omega) (encFormulaToken t)]
    simp only [chunks, List.getElem_map]
    exact ⟨fun h => encFormulaToken.injective h, congrArg encFormulaToken⟩
  have hin_tok (u : ℕ) (hu : u < toks.length) (i : ℕ) :
      isInputAt w (chunkOff chunks u) i = true ↔ toks[u] = .input i := by
    rw [isInputAt_chunk_iff w chunks v hw' (by omega) i]
    simp only [chunks, List.getElem_map]
    exact ⟨fun h => encFormulaToken.injective h.2,
      fun h => ⟨hvar _ (List.getElem_mem hu) i h, congrArg encFormulaToken h⟩⟩
  have hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n := fun u hu => by
    have := chunkOff_le chunks u
    dsimp only [innerLen]
    omega
  have hallv : allToksValid w = true := by
    simp only [allToksValid, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    intro j _
    by_cases hst : isTokStart w j = true
    · obtain ⟨u, hu, rfl⟩ := (hstart j).mp hst
      have hu' : u < toks.length := by omega
      have hch := (chunk_valid_token_iff w chunks v hw' hu).mpr
        ⟨toks[u]'hu', by simp [chunks], hvar _ (List.getElem_mem hu')⟩
      simp only [Bool.or_eq_true] at hch
      rcases hch with ((h | h) | h) | h <;> simp [h]
    · simp [Bool.eq_false_iff.mpr hst]
  have hpat_tok (t : FormulaToken) (pat : List Bool) (hp : pat = delimit (encFormulaToken t))
      (P : FormulaToken → Bool) (hP : ∀ x, P x = true ↔ x = t) :=
    tokPred_compacted_eq w toks chunks hat hco_lt (fun j => matchPatAt w j pat) P fun u hu =>
      (hpat_iff u hu t pat hp).trans (hP _).symm
  have hnot_eq := hpat_tok .not patNot pat_eq_frame.2.2.1 tokIsNot fun x => by
    cases x <;> simp [tokIsNot]
  have hand_eq := hpat_tok .and patAnd pat_eq_frame.2.2.2.1 tokIsAnd fun x => by
    cases x <;> simp [tokIsAnd]
  have hor_eq := hpat_tok .or patOr pat_eq_frame.2.2.2.2 tokIsOr fun x => by
    cases x <;> simp [tokIsOr]
  obtain ⟨hlf_eq, hlv_eq⟩ :=
    leafPreds_compacted_eq w toks v chunks hvar (by omega) hvBit hat hco_lt hpat_iff hin_tok
  refine ⟨hmlt, hvo, hvi, hallv, by rw [totalToks_chunks w chunks v hw']; exact hch_len,
    fun u => by
      simpa only [tokActive, Bool.and_true] using
        tokPred_compacted_eq w toks chunks hat hco_lt (fun _ => true) (fun _ => true)
          (fun _ _ => Iff.rfl) u,
    hlf_eq, hlv_eq, hnot_eq, hand_eq, hor_eq, fun u => by
      simp only [tokBin, tokAnd, tokOr, isAndAt, isOrAt, hand_eq, hor_eq]
      cases decide (u < toks.length) <;> cases toks.getD u (.const false) <;> rfl,
    noNotTok_of_chunks w toks chunks hch_len hstart hco_lt
      (fun u hu => hpat_iff u hu .not patNot pat_eq_frame.2.2.1)⟩

private theorem balSum_eq_listBalSum {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (hbin : ∀ u, tokBin w u = (decide (u < toks.length) && tokIsBin (toks.getD u (.const false))))
    (hleaf : ∀ u, tokLeaf w u =
      (decide (u < toks.length) && tokIsLeaf (toks.getD u (.const false))))
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ toks.length) :
    balSum w u v = listBalSum ((toks.drop u).take (v - u)) := by
  have hfold : ∀ (len : ℕ), u + len ≤ toks.length →
      (List.range len).foldl
        (fun acc d => acc + (tokBin w (u + d)).toNat + (!(tokLeaf w (u + d))).toNat) 0 =
      listBalSum ((toks.drop u).take len) := by
    intro len
    induction len with
    | zero => intro _; simp [listBalSum]
    | succ len ih =>
      intro hle
      have hlt : len < (toks.drop u).length := by rw [List.length_drop]; omega
      have hget : (toks.drop u)[len]'hlt = toks.getD (u + len) (.const false) := by
        rw [List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : u + len < toks.length), Option.getD_some]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, listBalSum_append,
        listBalSum_cons, listBalSum_nil, add_zero, hget, hbin, hleaf,
        decide_eq_true (by omega : u + len < toks.length), Bool.true_and, Bool.true_and, tokBalWt]
      omega
  exact hfold (v - u) (by omega)

private theorem formula_tokens_input_lt {a : ℕ} (G : Formula Boolean.signature a) :
    ∀ t ∈ G.tokens, ∀ i, t = .input i → i < a := by
  induction G with
  | input j =>
    intro t ht i hi
    simp only [Formula.tokens, List.mem_singleton] at ht
    rw [ht] at hi; cases hi; exact j.isLt
  | gate op args ih =>
    cases op with
    | const _ =>
      intro t ht i hi
      simp only [Formula.tokens, List.mem_singleton] at ht
      rw [ht] at hi; cases hi
    | not =>
      intro t ht i hi
      simp only [Formula.tokens, List.mem_cons] at ht
      rcases ht with rfl | ht
      · cases hi
      · exact ih 0 t ht i hi
    | and =>
      intro t ht i hi
      simp only [Formula.tokens, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · cases hi
      · exact ih 0 t ht i hi
      · exact ih 1 t ht i hi
    | or =>
      intro t ht i hi
      simp only [Formula.tokens, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · cases hi
      · exact ih 0 t ht i hi
      · exact ih 1 t ht i hi

private theorem compacted_tokens_of_encFormulaValue {n : ℕ} (w : BitString n)
    (x : FormulaValueInstance) (hx : encFormulaValue x = List.ofFn w) :
    x.formula.tokens.length < maxToks n ∧
    validOuter w = true ∧
    validInner w = true ∧
    allToksValid w = true ∧
    totalToks w = x.formula.tokens.length ∧
    (∀ u, tokActive w u = decide (u < x.formula.tokens.length)) ∧
    (∀ u, tokLeaf w u =
      (decide (u < x.formula.tokens.length) &&
        tokIsLeaf (x.formula.tokens.getD u (.const false)))) ∧
    (∀ u, tokLeafVal w u = (decide (u < x.formula.tokens.length) &&
      match x.formula.tokens.getD u (.const false) with
      | .const true => true
      | .input i => (List.ofFn x.input).getD i false
      | _ => false)) ∧
    (∀ u, tokNot w u =
      (decide (u < x.formula.tokens.length) &&
        tokIsNot (x.formula.tokens.getD u (.const false)))) ∧
    (∀ u, tokAnd w u =
      (decide (u < x.formula.tokens.length) &&
        tokIsAnd (x.formula.tokens.getD u (.const false)))) ∧
    (∀ u, tokOr w u =
      (decide (u < x.formula.tokens.length) &&
        tokIsOr (x.formula.tokens.getD u (.const false)))) ∧
    (∀ u, tokBin w u =
      (decide (u < x.formula.tokens.length) &&
        tokIsBin (x.formula.tokens.getD u (.const false)))) ∧
    (noNotTok w = true ↔ ∀ t ∈ x.formula.tokens, t ≠ .not) :=
  compacted_tokens_spec w x.formula.tokens (List.ofFn x.input)
    (fun h0 => by
      have := fTokLen_pos x.formula
      dsimp only [fTokLen] at this
      rw [h0] at this
      simp at this)
    (fun t ht i hi => by
      rw [List.length_ofFn]
      exact formula_tokens_input_lt x.formula t ht i hi)
    (by rw [← hx, encFormulaValue_apply, encFormula_apply])

private theorem exists_of_validSyntax {n : ℕ} (w : BitString n) (hvs : validSyntax w = true) :
    ∃ x : FormulaValueInstance, encFormulaValue x = List.ofFn w := by
  simp only [validSyntax, Bool.and_eq_true] at hvs
  obtain ⟨⟨⟨hvo, hvi⟩, hallv⟩, hvpre⟩ := hvs
  obtain ⟨T, v, hw⟩ := exists_delimit_of_validOuter w hvo
  obtain ⟨_, hisT, hinT, htBit, _, _⟩ := validOuter_of_eq w T v hw
  simp only [validInner, hvo, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, hisT] at hvi
  obtain ⟨t, _, ⟨rfl, htpos⟩, hend_last⟩ := hvi
  simp only [isTokEnd, Bool.and_eq_true, Bool.not_eq_true'] at hend_last
  have hprev_dfa : (T.take (T.length - 1)).foldl dfaStep false = false := by
    rw [← dfaState_eq_foldl_of_outer w T v hw (by omega)]
    exact hend_last.1.2
  have hlast_f : T.getD (T.length - 1) false = false := by
    rw [← htBit]
    exact hend_last.2
  obtain ⟨chunks, hch_ne, rfl⟩ :=
    exists_chunks_of_dfaEnd T.length T rfl htpos hprev_dfa hlast_f
  have hTlen : (encList encBits chunks).length < innerLen n := by
    have := congrArg List.length hw
    rw [List.length_ofFn, List.length_append, length_delimit] at this
    dsimp only [innerLen]
    omega
  have hstart := isTokStart_chunk_iff w chunks v hw
  have hdec : ∀ u (hu : u < chunks.length),
      ∃ tok : FormulaToken, chunks[u]'hu = encFormulaToken tok ∧
        (∀ i, tok = .input i → i < v.length) := by
    intro u hu
    have hco_lt : chunkOff chunks u < innerLen n := lt_of_le_of_lt (chunkOff_le chunks u) hTlen
    have hall_u := (List.all_eq_true.mp hallv) (chunkOff chunks u) (List.mem_range.mpr hco_lt)
    have hst_u : isTokStart w (chunkOff chunks u) = true := (hstart _).mpr ⟨u, hu, rfl⟩
    simp only [hst_u, Bool.not_true, Bool.false_or] at hall_u
    exact (chunk_valid_token_iff w chunks v hw hu).mp hall_u
  classical
  let toks : List FormulaToken :=
    List.ofFn fun u : Fin chunks.length => Classical.choose (hdec u.val u.isLt)
  have htoks_len : toks.length = chunks.length := List.length_ofFn
  have htoks_ne : toks ≠ [] := fun h0 =>
    hch_ne (List.eq_nil_of_length_eq_zero (by rw [← htoks_len, h0]; rfl))
  have htoks_var : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length := by
    intro t ht i hi
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ht
    have hu' : u < chunks.length := by omega
    have hget : toks[u]'hu = Classical.choose (hdec u hu') := by
      dsimp only [toks]
      simp [List.getElem_ofFn]
    rw [hget] at hi
    exact (Classical.choose_spec (hdec u hu')).2 i hi
  have hchunks_eq : chunks = toks.map fun t => encFormulaToken t := by
    refine List.ext_getElem (by simp [toks]) fun u hu _ => ?_
    simp only [List.getElem_map, toks, List.getElem_ofFn]
    exact (Classical.choose_spec (hdec u hu)).1
  have hw_toks : List.ofFn w = delimit (encList encFormulaToken toks) ++ v := by
    rw [encList_encFormulaToken_eq_chunks, ← hchunks_eq]
    exact hw
  obtain ⟨_, _, _, _, htot, _, hlf, _, _, _, _, hbn, _⟩ :=
    compacted_tokens_spec w toks v htoks_ne htoks_var hw_toks
  simp only [validPrefix, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    balDropOne, balGe, List.all_eq_true] at hvpre
  obtain ⟨m', _, ⟨hm_eq, hdrop1⟩, hpre_all⟩ := hvpre
  have hm : toks.length = m' + 1 := by omega
  have hbal_tot : listBalSum toks + 1 = toks.length := by
    have h1 := balSum_eq_listBalSum w toks hbn hlf (Nat.zero_le _) le_rfl
    simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
    rw [← hm] at hdrop1
    omega
  have hbal_pre : ∀ u, 0 < u → u < toks.length → u ≤ listBalSum (toks.take u) := by
    intro u hu hult
    have h1 := hpre_all (u - 1) (by omega)
    have h2 := balSum_eq_listBalSum w toks hbn hlf (Nat.zero_le u) hult.le
    simp only [List.drop_zero, Nat.sub_zero] at h2
    rw [show u - 1 + 1 = u by omega] at h1
    omega
  obtain ⟨F, hF⟩ :=
    exists_formula_of_balance toks.length toks rfl (by omega) htoks_var hbal_tot hbal_pre
  refine ⟨⟨v.length, F, fun i => v[i.val]'i.isLt⟩, ?_⟩
  rw [encFormulaValue_apply, encFormula_apply, hF, List.ofFn_getElem, hw_toks]

/-- **Exact syntax validity theorem**: `validSyntax w = true` iff `List.ofFn w` is the encoding
`encFormulaValue x` of some `x : FormulaValueInstance`. -/
theorem validSyntax_eq_true_iff {n : ℕ} (w : BitString n) :
    validSyntax w = true ↔ ∃ x : FormulaValueInstance, encFormulaValue x = List.ofFn w := by
  refine ⟨exists_of_validSyntax w, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨hmlt, hvo, hvi, hallv, htot, _, hlf, _, _, _, _, hbn, _⟩ :=
    compacted_tokens_of_encFormulaValue w x hx
  obtain ⟨hbal_tot, hbal_pre⟩ := formula_tokens_balance x.formula
  have hpos : 0 < x.formula.tokens.length := fTokLen_pos x.formula
  have hvpre : validPrefix w = true := by
    simp only [validPrefix, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      balDropOne, balGe, List.all_eq_true]
    refine ⟨x.formula.tokens.length - 1, by omega, ⟨by omega, ?_⟩, fun u' hu' => ?_⟩
    · have h1 := balSum_eq_listBalSum w x.formula.tokens hbn hlf (Nat.zero_le _) le_rfl
      simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
      rw [Nat.sub_add_cancel hpos, h1]
      exact hbal_tot
    · have h1 := balSum_eq_listBalSum w x.formula.tokens hbn hlf (Nat.zero_le (u' + 1)) (by omega)
      simp only [List.drop_zero, Nat.sub_zero] at h1
      rw [h1]
      exact hbal_pre (u' + 1) (by omega) (by omega)
  simp [validSyntax, hvo, hvi, hallv, hvpre]

/-- On any encoded `FormulaValueInstance`, `noNotTok w = true` iff `x.formula.IsMonotone`. -/
private theorem noNotTok_eq_true_iff_isMonotone {n : ℕ} (w : BitString n)
    (x : FormulaValueInstance) (hx : encFormulaValue x = List.ofFn w) :
    noNotTok w = true ↔ x.formula.IsMonotone := by
  rw [(compacted_tokens_of_encFormulaValue w x hx).2.2.2.2.2.2.2.2.2.2.2.2]
  induction x.formula with
  | input _ => simp [Formula.tokens, Formula.IsMonotone]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.tokens, Formula.IsMonotone]
    | not =>
      simp only [Formula.tokens, List.mem_cons, forall_eq_or_imp, ne_eq, not_true_eq_false,
        false_and, Formula.IsMonotone]
    | and =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.tokens, List.mem_cons, List.mem_append, forall_eq_or_imp,
        Formula.IsMonotone, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      exact ⟨fun h => ⟨h0.mp fun t ht => h t (Or.inl ht), h1.mp fun t ht => h t (Or.inr ht)⟩,
        fun ⟨ha, hb⟩ t ht => ht.elim (h0.mpr ha t) (h1.mpr hb t)⟩
    | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.tokens, List.mem_cons, List.mem_append, forall_eq_or_imp,
        Formula.IsMonotone, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      exact ⟨fun h => ⟨h0.mp fun t ht => h t (Or.inl ht), h1.mp fun t ht => h t (Or.inr ht)⟩,
        fun ⟨ha, hb⟩ t ht => ht.elim (h0.mpr ha t) (h1.mpr hb t)⟩

/-! ### Section 5: Equivalence of flat heavy-path predicates with `recEmbed` and `evalSpec` -/

private theorem subformulaAt_zero {arity : ℕ} (F : Formula Boolean.signature arity) :
    subformulaAt F 0 = F := by
  cases F with
  | input _ => rfl
  | gate op args =>
    cases op with
    | const b =>
      dsimp only [subformulaAt, Formula.const]
      congr 1; funext j; exact Fin.elim0 j
    | not => rfl
    | and => rfl
    | or => rfl

private theorem subformulaAt_head_tok {arity : ℕ} (F : Formula Boolean.signature arity) :
    ∀ u (hu : u < F.tokens.length),
      F.tokens[u]'hu = (subformulaAt F u).tokens[0]'(fTokLen_pos _) := by
  intro u hu
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  have h0 : 0 < (F.tokens.drop u).length := by rw [List.length_drop]; omega
  have hget : F.tokens[u]'hu = (F.tokens.drop u)[0]'h0 := by simp [List.getElem_drop]
  rw [hget]
  have hpos : 0 < (subformulaAt F u).tokens.length := fTokLen_pos _
  calc (F.tokens.drop u)[0]'h0
      = ((subformulaAt F u).tokens ++ suf)[0]'(by rw [← hsuf]; exact h0) := by simp only [hsuf]
    _ = (subformulaAt F u).tokens[0]'hpos := List.getElem_append_left hpos

private theorem subformulaAt_subformulaAt_bin {arity : ℕ}
    {f0 f1 : Formula Boolean.signature arity} {u v : ℕ}
    (hu : u < f0.tokens.length + f1.tokens.length) (huv : u ≤ v)
    (hlt : v < u + (if u < f0.tokens.length then subformulaAt f0 u
      else subformulaAt f1 (u - f0.tokens.length)).tokens.length)
    (ih0 : ∀ {u v : ℕ}, u < f0.tokens.length → u ≤ v → v < endTok f0 u →
      subformulaAt f0 v = subformulaAt (subformulaAt f0 u) (v - u) ∧
      endTok f0 v = u + endTok (subformulaAt f0 u) (v - u))
    (ih1 : ∀ {u v : ℕ}, u < f1.tokens.length → u ≤ v → v < endTok f1 u →
      subformulaAt f1 v = subformulaAt (subformulaAt f1 u) (v - u) ∧
      endTok f1 v = u + endTok (subformulaAt f1 u) (v - u)) :
    (if v < f0.tokens.length then subformulaAt f0 v
      else subformulaAt f1 (v - f0.tokens.length)) =
      subformulaAt (if u < f0.tokens.length then subformulaAt f0 u
        else subformulaAt f1 (u - f0.tokens.length)) (v - u) ∧
    v + 1 + (if v < f0.tokens.length then subformulaAt f0 v
      else subformulaAt f1 (v - f0.tokens.length)).tokens.length =
      u + 1 + (v - u + (subformulaAt (if u < f0.tokens.length then subformulaAt f0 u
        else subformulaAt f1 (u - f0.tokens.length)) (v - u)).tokens.length) := by
  by_cases hu0 : u < f0.tokens.length
  · simp only [hu0, ↓reduceIte] at hlt ⊢
    have hv0 : v < f0.tokens.length := by
      have := endTok_le_length f0 hu0; dsimp only [endTok] at this; omega
    simp only [hv0, ↓reduceIte]
    have ⟨h1, h2⟩ := ih0 hu0 huv (by dsimp only [endTok]; omega)
    exact ⟨h1, by dsimp only [endTok] at h2 ⊢; omega⟩
  · simp only [hu0, ↓reduceIte] at hlt ⊢
    have hv0 : ¬ (v < f0.tokens.length) := by omega
    simp only [hv0, ↓reduceIte]
    have ⟨h1, h2⟩ := ih1 (u := u - f0.tokens.length) (v := v - f0.tokens.length)
      (by omega) (by omega) (by dsimp only [endTok]; omega)
    have hsub : v - f0.tokens.length - (u - f0.tokens.length) = v - u := by omega
    rw [hsub] at h1 h2
    exact ⟨h1, by dsimp only [endTok] at h2 ⊢; omega⟩

private theorem subformulaAt_subformulaAt {arity : ℕ} (F : Formula Boolean.signature arity) :
    ∀ {u v : ℕ} (_ : u < F.tokens.length), u ≤ v → v < endTok F u →
      subformulaAt F v = subformulaAt (subformulaAt F u) (v - u) ∧
      endTok F v = u + endTok (subformulaAt F u) (v - u) := by
  induction F with
  | input i =>
    intro u v hu huv hlt
    simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hu
    subst hu
    simp only [endTok, subformulaAt, Formula.tokens, List.length_singleton, zero_add,
      Nat.lt_one_iff] at hlt
    subst hlt
    simp [subformulaAt, endTok]
  | gate op args ih =>
    cases op with
    | const b =>
      intro u v hu huv hlt
      simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hu
      subst hu
      simp only [endTok, subformulaAt, Formula.tokens, Formula.const, List.length_singleton,
        zero_add, Nat.lt_one_iff] at hlt
      subst hlt
      have heq : Formula.const b = Formula.gate (σ := Boolean.signature) (.const b) args := by
        dsimp only [Formula.const]; congr 1; funext j; exact Fin.elim0 j
      simp [subformulaAt, endTok, heq]
    | not =>
      intro u v hu huv hlt
      cases u with
      | zero =>
        simp only [subformulaAt_zero, Nat.sub_zero, zero_add, and_self]
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          simp only [Formula.tokens, List.length_cons] at hu
          simp only [subformulaAt, endTok, Nat.succ_sub_succ_eq_sub] at hlt ⊢
          have ⟨h1, h2⟩ := ih 0 (u := u) (v := v) (by omega : u < (args 0).tokens.length)
            (by omega) (by dsimp only [endTok]; omega)
          exact ⟨h1, by dsimp only [endTok] at h2 ⊢; omega⟩
    | and =>
      intro u v hu huv hlt
      cases u with
      | zero => simp only [subformulaAt_zero, Nat.sub_zero, zero_add, and_self]
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          simp only [Formula.tokens, List.length_cons, List.length_append] at hu
          simp only [subformulaAt, endTok, Nat.succ_sub_succ_eq_sub] at hlt ⊢
          exact subformulaAt_subformulaAt_bin (by omega) (by omega) (by omega) (ih 0) (ih 1)
    | or =>
      intro u v hu huv hlt
      cases u with
      | zero => simp only [subformulaAt_zero, Nat.sub_zero, zero_add, and_self]
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          simp only [Formula.tokens, List.length_cons, List.length_append] at hu
          simp only [subformulaAt, endTok, Nat.succ_sub_succ_eq_sub] at hlt ⊢
          exact subformulaAt_subformulaAt_bin (by omega) (by omega) (by omega) (ih 0) (ih 1)

private theorem subformulaAt_laminar {arity : ℕ} (F : Formula Boolean.signature arity)
    {u v : ℕ} (hu : u < F.tokens.length) (huv : u ≤ v) (hlt : v < endTok F u) :
    endTok F v ≤ endTok F u := by
  have ⟨_, h2⟩ := subformulaAt_subformulaAt F hu huv hlt
  have hle := endTok_le_length (subformulaAt F u) (u := v - u)
    (by dsimp only [endTok] at hlt; omega)
  dsimp only [endTok] at h2 hle ⊢
  omega

private theorem arity_gt_zero {op : Boolean.Op} (hop : op = .and ∨ op = .or) :
    0 < Boolean.signature.Arity op := by rcases hop with rfl | rfl <;> decide

private theorem arity_gt_one {op : Boolean.Op} (hop : op = .and ∨ op = .or) :
    1 < Boolean.signature.Arity op := by rcases hop with rfl | rfl <;> decide

private theorem subformulaAt_not_child {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length)
    {args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature arity}
    (h : subformulaAt F u = .gate .not args) :
    u + 1 < F.tokens.length ∧
    subformulaAt F (u + 1) = args 0 ∧
    endTok F (u + 1) = endTok F u := by
  have hpos0 := fTokLen_pos (args 0); dsimp only [fTokLen] at hpos0
  have hend_u : endTok F u = u + 1 + (args 0).tokens.length := by
    simp only [endTok, h, Formula.tokens, List.length_cons]; omega
  have hlt1 : u + 1 < endTok F u := by omega
  have hle_len := endTok_le_length F hu
  have ⟨hsub, hend⟩ := subformulaAt_subformulaAt F hu (by omega : u ≤ u + 1) hlt1
  have hsub1 : u + 1 - u = 1 := by omega
  rw [hsub1, h] at hsub hend
  have hsub' : subformulaAt (.gate .not args) 1 = args 0 := by
    simp only [subformulaAt, subformulaAt_zero]
  have hend' : endTok (.gate .not args) 1 = 1 + (args 0).tokens.length := by
    simp only [endTok, hsub']
  rw [hsub'] at hsub
  rw [hend'] at hend
  exact ⟨by omega, hsub, by omega⟩

private theorem subformulaAt_bin_children {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    {args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature arity}
    (h : subformulaAt F u = .gate op args) :
    let l := u + 1
    let r := u + 1 + (args ⟨0, arity_gt_zero hop⟩).tokens.length
    l < F.tokens.length ∧ r < F.tokens.length ∧
    subformulaAt F l = args ⟨0, arity_gt_zero hop⟩ ∧
    endTok F l = r ∧
    subformulaAt F r = args ⟨1, arity_gt_one hop⟩ ∧
    endTok F r = endTok F u := by
  dsimp only
  set a0 := args ⟨0, arity_gt_zero hop⟩
  set a1 := args ⟨1, arity_gt_one hop⟩
  have hpos0 := fTokLen_pos a0; dsimp only [fTokLen] at hpos0
  have hpos1 := fTokLen_pos a1; dsimp only [fTokLen] at hpos1
  have hend_u : endTok F u = u + 1 + a0.tokens.length + a1.tokens.length := by
    rcases hop with rfl | rfl <;>
      (simp only [endTok, h, Formula.tokens, List.length_cons, List.length_append, a0, a1,
        Fin.zero_eta, Fin.mk_one]; omega)
  have hsubL' : subformulaAt (.gate op args) 1 = a0 := by
    rcases hop with rfl | rfl <;>
      (have h0 : 0 < (args 0).tokens.length := hpos0;
       simp [subformulaAt, h0, subformulaAt_zero, a0, Fin.zero_eta])
  have hsubR' : subformulaAt (.gate op args) (a0.tokens.length + 1) = a1 := by
    rcases hop with rfl | rfl <;> simp [subformulaAt, subformulaAt_zero, a0, a1]
  have hle_len := endTok_le_length F hu
  have hsub1 : u + 1 - u = 1 := by omega
  have ⟨hsubL, hendL⟩ := subformulaAt_subformulaAt F hu (by omega : u ≤ u + 1) (by omega)
  rw [hsub1, h, hsubL'] at hsubL
  rw [hsub1, h] at hendL
  simp only [endTok, hsubL'] at hendL
  have ⟨hsubR, hendR⟩ := subformulaAt_subformulaAt F hu
    (by omega : u ≤ u + 1 + a0.tokens.length) (by omega)
  have hsub_idx : u + 1 + a0.tokens.length - u = a0.tokens.length + 1 := by omega
  rw [hsub_idx, h, hsubR'] at hsubR
  rw [hsub_idx, h] at hendR
  simp only [endTok, hsubR'] at hendR
  exact ⟨by omega, by omega, hsubL, by dsimp only [endTok]; omega, hsubR,
    by dsimp only [endTok] at hend_u ⊢; omega⟩

private theorem subformulaAt_bin_len {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    {args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature arity}
    (hs : subformulaAt F u = .gate op args) :
    (subformulaAt F u).tokens.length =
      1 + (args ⟨0, arity_gt_zero hop⟩).tokens.length +
        (args ⟨1, arity_gt_one hop⟩).tokens.length := by
  rw [hs]
  rcases hop with rfl | rfl <;>
    (simp only [Formula.tokens, List.length_cons, List.length_append, Fin.zero_eta, Fin.mk_one];
     omega)

/-- The `TreeTag` of token `u` inside a `FormulaValueInstance` `x`. -/
private def instTokTag (x : FormulaValueInstance) (u : ℕ) : TreeTag :=
  match x.formula.tokens.getD u (.const false) with
  | .const false => .const0
  | .const true => .const1
  | .input i => if (List.ofFn x.input).getD i false then .const1 else .const0
  | .not => .not
  | .and => .andLeft
  | .or => .orLeft

/-- Uniqueness of paths in `recEmbed`: no two entries in `recEmbed v G bp` share the same path. -/
private theorem recEmbed_uniq {arity : ℕ} (v : BitString arity) :
    ∀ (sz : ℕ) (G : Formula Boolean.signature arity) (bp : List Bool),
      G.tokens.length = sz →
      ∀ e1 ∈ recEmbed v G bp, ∀ e2 ∈ recEmbed v G bp, e1.1 = e2.1 → e1.2 = e2.2 := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ihu =>
    intro G bp hsz e1 he1 e2 he2 hpeq
    rw [mem_recEmbed_iff] at he1 he2
    obtain ⟨it1, hm1, h1⟩ := he1
    obtain ⟨it2, hm2, h2⟩ := he2
    obtain ⟨i1, hi1, hit1⟩ := List.getElem_of_mem hm1
    obtain ⟨i2, hi2, hit2⟩ := List.getElem_of_mem hm2
    set rG := Nat.log 2 G.tokens.length
    set HG := rG + 2
    obtain ⟨hbounds, horder, hlights⟩ := heavyChain_intervals v G 0
    by_cases heqi : i1 = i2
    · subst heqi
      have hsame : it2 = it1 := by rw [← hit2, hit1]
      subst hsame
      rcases h1 with rfl | ⟨_, _, l1, hb1, hr1⟩ <;> rcases h2 with rfl | ⟨_, _, l2, hb2, hr2⟩
      · rfl
      · have hpre := (recEmbed_prefix v l2.tokens.length l2 _ rfl e2 hr2).2.1
        rw [← hpeq] at hpre
        simp only [List.length_append, List.length_singleton] at hpre
        omega
      · have hpre := (recEmbed_prefix v l1.tokens.length l1 _ rfl e1 hr1).2.1
        rw [hpeq] at hpre
        simp only [List.length_append, List.length_singleton] at hpre
        omega
      · rw [hb1] at hb2; cases hb2
        have hlt := hlights _ hm1 _ _ l1 hb1
        exact ihu l1.tokens.length (by omega) l1 _ rfl e1 hr1 e2 hr2 hpeq
    · exfalso
      have hq_le : ∀ it ∈ heavyChain v G 0, chainItemQ it ≤ rG := fun it hit => by
        cases it with
        | leaf _ _ => exact Nat.zero_le _
        | not _ => exact Nat.zero_le _
        | bin b' a' l' =>
          have := hlights _ hit b' a' l' rfl
          exact Nat.log_mono_right (by omega)
      have hG_lt : G.tokens.length < 2 ^ (rG + 1) :=
        Nat.lt_pow_succ_log_self (by decide) G.tokens.length
      have hpre1 := recEmbed_item_prefix h1
      have hpre2 := recEmbed_item_prefix h2
      rw [hpeq] at hpre1
      have hp_or :=
        (List.prefix_or_prefix_of_prefix hpre1 hpre2).imp prefix_cancel_left prefix_cancel_left
      have hdisj := (heavyChain_dyadic_spec v G).2.2 i1 i2 hi1 hi2 heqi
      rw [hit1, hit2] at hdisj
      exact hp_or.elim hdisj.1 hdisj.2

/-- Bundled compacted-token and Layer-3 specifications for an encoded `FormulaValueInstance`. -/
private structure ValidCtx {n : ℕ} (w : BitString n) (x : FormulaValueInstance) where
  hmlt : x.formula.tokens.length < maxToks n
  hact : ∀ u, tokActive w u = decide (u < x.formula.tokens.length)
  hlf : ∀ u, tokLeaf w u =
    (decide (u < x.formula.tokens.length) && tokIsLeaf (x.formula.tokens.getD u (.const false)))
  hlv : ∀ u, tokLeafVal w u = (decide (u < x.formula.tokens.length) &&
    match x.formula.tokens.getD u (.const false) with
    | .const true => true
    | .input i => (List.ofFn x.input).getD i false
    | _ => false)
  hnt : ∀ u, tokNot w u =
    (decide (u < x.formula.tokens.length) && tokIsNot (x.formula.tokens.getD u (.const false)))
  had : ∀ u, tokAnd w u =
    (decide (u < x.formula.tokens.length) && tokIsAnd (x.formula.tokens.getD u (.const false)))
  hor : ∀ u, tokOr w u =
    (decide (u < x.formula.tokens.length) && tokIsOr (x.formula.tokens.getD u (.const false)))
  hbn : ∀ u, tokBin w u =
    (decide (u < x.formula.tokens.length) && tokIsBin (x.formula.tokens.getD u (.const false)))

private theorem ValidCtx.ofEnc {n : ℕ} (w : BitString n) (x : FormulaValueInstance)
    (hx : encFormulaValue x = List.ofFn w) : ValidCtx w x := by
  obtain ⟨h1, _, _, _, _, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
    compacted_tokens_of_encFormulaValue w x hx
  exact ⟨h1, h6, h7, h8, h9, h10, h11, h12⟩

private theorem ValidCtx.balSum_eq {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u e : ℕ} (hue : u ≤ e) (he : e ≤ x.formula.tokens.length) :
    balSum w u e = listBalSum ((x.formula.tokens.drop u).take (e - u)) :=
  balSum_eq_listBalSum w x.formula.tokens c.hbn c.hlf hue he

private theorem ValidCtx.isEndTok_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (u e : ℕ) :
    isEndTok w u e = true ↔ u < x.formula.tokens.length ∧ e = endTok x.formula u := by
  simp only [isEndTok, c.hact, Bool.and_eq_true, decide_eq_true_eq, balDropOne, balGe,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hu, hue, _⟩, hdrop⟩, hpre⟩
    have he_le_m : e ≤ x.formula.tokens.length := by
      by_contra hgt
      push Not at hgt
      have h1 := endTok_le_length x.formula hu
      have h2 : u < endTok x.formula u := by
        dsimp only [endTok]; have := fTokLen_pos (subformulaAt x.formula u)
        dsimp only [fTokLen] at this; omega
      have h3 := hpre (endTok x.formula u - u - 1) (by omega)
      rw [show u + 1 + (endTok x.formula u - u - 1) = endTok x.formula u by omega,
        c.balSum_eq (by omega) h1, slice_eq_subformulaAt_tokens x.formula hu] at h3
      have hb := (formula_tokens_balance (subformulaAt x.formula u)).1
      dsimp only [endTok] at h3; omega
    refine ⟨hu, (UniformNCFormulaBalance.isEndTok_iff x.formula hu hue he_le_m).mpr
      ⟨?_, fun k huk hke => ?_⟩⟩
    · rwa [← c.balSum_eq hue.le he_le_m]
    · have h1 := hpre (k - u - 1) (by omega)
      rw [show u + 1 + (k - u - 1) = k by omega, c.balSum_eq (by omega) (by omega)] at h1
      exact h1
  · rintro ⟨hu, rfl⟩
    have hpos_e : u < endTok x.formula u := by
      dsimp only [endTok]; have := fTokLen_pos (subformulaAt x.formula u)
      dsimp only [fTokLen] at this; omega
    have hle_m := endTok_le_length x.formula hu
    have hsp := (UniformNCFormulaBalance.isEndTok_iff x.formula hu hpos_e hle_m).mp rfl
    have hmlt := c.hmlt
    refine ⟨⟨⟨hu, hpos_e, by omega⟩, ?_⟩, fun d hd => ?_⟩
    · rw [c.balSum_eq hpos_e.le hle_m]; exact hsp.1
    · rw [c.balSum_eq (by omega) (by omega)]; exact hsp.2 (u + 1 + d) (by omega) (by omega)

private theorem ValidCtx.isAnc_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (u v' : ℕ) :
    isAnc w u v' = true ↔
      u < x.formula.tokens.length ∧ v' < x.formula.tokens.length ∧
        u ≤ v' ∧ v' < endTok x.formula u := by
  simp only [isAnc, c.hact, Bool.and_eq_true, decide_eq_true_eq, balGe, List.all_eq_true,
    List.mem_range]
  have hmlt := c.hmlt
  constructor
  · rintro ⟨⟨⟨hu, hv'⟩, huv, _⟩, hall⟩
    refine ⟨hu, hv', huv, (lt_endTok_iff x.formula hu).mpr fun k huk hkv => ?_⟩
    have h1 := hall (k - u - 1) (by omega)
    rw [show u + 1 + (k - u - 1) = k by omega, c.balSum_eq (by omega) (by omega)] at h1
    exact h1
  · rintro ⟨hu, hv', huv, hlt⟩
    refine ⟨⟨⟨hu, hv'⟩, huv, by omega⟩, fun d hd => ?_⟩
    rw [c.balSum_eq (by omega) (by omega)]
    exact (lt_endTok_iff x.formula hu).mp hlt (u + 1 + d) (by omega) (by omega)

private theorem ValidCtx.rEq_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (u r : ℕ) :
    rEq w u r = true ↔
      u < x.formula.tokens.length ∧ r = Nat.log 2 (subformulaAt x.formula u).tokens.length := by
  simp only [rEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, c.isEndTok_iff,
    decide_eq_true_eq]
  have hmlt := c.hmlt
  constructor
  · rintro ⟨e, _, ⟨hu, rfl⟩, rfl⟩
    exact ⟨hu, by dsimp only [endTok]; rw [Nat.add_sub_cancel_left]⟩
  · rintro ⟨hu, rfl⟩
    have hle := endTok_le_length x.formula hu
    exact ⟨endTok x.formula u, by omega, ⟨hu, rfl⟩,
      by dsimp only [endTok]; rw [Nat.add_sub_cancel_left]⟩

private theorem ValidCtx.tokBin_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (u : ℕ) :
    tokBin w u = true ↔
      ∃ (_ : u < x.formula.tokens.length) (op : Boolean.Op) (_ : op = .and ∨ op = .or)
        (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity),
        subformulaAt x.formula u = .gate op args := by
  rw [c.hbn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, htb⟩
    have hget : x.formula.tokens.getD u (.const false) = x.formula.tokens[u]'hu := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [hget, subformulaAt_head_tok x.formula u hu] at htb
    cases hs : subformulaAt x.formula u with
    | input _ => rw [hs] at htb; simp [Formula.tokens, tokIsBin] at htb
    | gate op args =>
      cases op with
      | const _ => rw [hs] at htb; simp [Formula.tokens, tokIsBin] at htb
      | not => rw [hs] at htb; simp [Formula.tokens, tokIsBin] at htb
      | and => exact ⟨hu, .and, Or.inl rfl, args, rfl⟩
      | or => exact ⟨hu, .or, Or.inr rfl, args, rfl⟩
  · rintro ⟨hu, op, hop, args, hs⟩
    refine ⟨hu, ?_⟩
    have hget : x.formula.tokens.getD u (.const false) = x.formula.tokens[u]'hu := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [hget, subformulaAt_head_tok x.formula u hu, hs]
    rcases hop with rfl | rfl <;> rfl

private theorem ValidCtx.leftHeavier_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u : ℕ} (hu : u < x.formula.tokens.length) {op : Boolean.Op}
    (hop : op = .and ∨ op = .or)
    {args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity}
    (hs : subformulaAt x.formula u = .gate op args) :
    leftHeavier w u = true ↔
      (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length := by
  obtain ⟨hl_lt, _, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
  have hlen_u : endTok x.formula u - u =
      1 + (args ⟨0, arity_gt_zero hop⟩).tokens.length +
        (args ⟨1, arity_gt_one hop⟩).tokens.length := by
    dsimp only [endTok]; rw [subformulaAt_bin_len x.formula hop hs]; omega
  have hlen_L : endTok x.formula (u + 1) - (u + 1) =
      (args ⟨0, arity_gt_zero hop⟩).tokens.length := by
    rw [hendL]; omega
  have hpos1 := fTokLen_pos (args ⟨1, arity_gt_one hop⟩)
  dsimp only [fTokLen] at hpos1
  have hlt12 : endTok x.formula (u + 1) < endTok x.formula u := by omega
  have hle_e1 := endTok_le_length x.formula hl_lt
  have hle_e2 := endTok_le_length x.formula hu
  have hmlt := c.hmlt
  have hbin_u : tokBin w u = true := (c.tokBin_iff u).mpr ⟨hu, op, hop, args, hs⟩
  simp only [leftHeavier, hbin_u, Bool.true_and, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, c.isEndTok_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨e1, _, ⟨_, rfl⟩, e2, _, ⟨_, rfl⟩, _, hle⟩; omega
  · intro hle
    exact ⟨endTok x.formula (u + 1), by omega, ⟨hl_lt, rfl⟩, endTok x.formula u, by omega,
      ⟨hu, rfl⟩, hlt12, by omega⟩

private theorem ValidCtx.isLightChild_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (u ch : ℕ) :
    isLightChild w u ch = true ↔
      ∃ (_ : u < x.formula.tokens.length) (op : Boolean.Op) (hop : op = .and ∨ op = .or)
        (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity),
        subformulaAt x.formula u = .gate op args ∧
        ch = if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
              (args ⟨0, arity_gt_zero hop⟩).tokens.length then
            endTok x.formula (u + 1) else u + 1 := by
  have hmlt := c.hmlt
  simp only [isLightChild, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, c.isEndTok_iff]
  constructor
  · rintro ⟨⟨hbin_u, _, _⟩, ⟨hlh, _, rfl⟩ | ⟨hnlh, rfl⟩⟩
    · obtain ⟨hu, op, hop, args, hs⟩ := (c.tokBin_iff u).mp hbin_u
      have hle := (c.leftHeavier_iff hu hop hs).mp hlh
      exact ⟨hu, op, hop, args, hs, by simp [hle]⟩
    · obtain ⟨hu, op, hop, args, hs⟩ := (c.tokBin_iff u).mp hbin_u
      have hgt : ¬ ((args ⟨1, arity_gt_one hop⟩).tokens.length ≤
          (args ⟨0, arity_gt_zero hop⟩).tokens.length) := fun hle => by
        rw [(c.leftHeavier_iff hu hop hs).mpr hle] at hnlh; cases hnlh
      exact ⟨hu, op, hop, args, hs, by simp [hgt]⟩
  · rintro ⟨hu, op, hop, args, hs, rfl⟩
    obtain ⟨hl_lt, hr_lt, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
    have hbin_u : tokBin w u = true := (c.tokBin_iff u).mpr ⟨hu, op, hop, args, hs⟩
    by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length
    · have hpos0 := fTokLen_pos (args ⟨0, arity_gt_zero hop⟩)
      dsimp only [fTokLen] at hpos0
      have hr_m : endTok x.formula (u + 1) < x.formula.tokens.length := by rw [hendL]; exact hr_lt
      simp only [hle, ↓reduceIte]
      exact ⟨⟨hbin_u, by omega, by omega⟩,
        Or.inl ⟨(c.leftHeavier_iff hu hop hs).mpr hle, ⟨hl_lt, trivial⟩⟩⟩
    · simp only [hle, ↓reduceIte]
      have hnlh : leftHeavier w u = false :=
        Bool.eq_false_iff.mpr fun h => hle ((c.leftHeavier_iff hu hop hs).mp h)
      exact ⟨⟨hbin_u, by omega, by omega⟩, Or.inr ⟨hnlh, trivial⟩⟩

private theorem ValidCtx.lightChild_anc_le {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u ch a : ℕ} (hlc : isLightChild w u ch = true)
    (hanc : isAnc w a ch = true) (hac : a < ch) : a ≤ u := by
  obtain ⟨hu, op, hop, args, hs, rfl⟩ := (c.isLightChild_iff u ch).mp hlc
  obtain ⟨hl_lt, _, _, _, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
  obtain ⟨_, _, _, hc_lt_end⟩ := (c.isAnc_iff a _).mp hanc
  by_contra hgt
  push Not at hgt
  by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
      (args ⟨0, arity_gt_zero hop⟩).tokens.length
  · simp only [hle, ↓reduceIte] at hac hc_lt_end
    have hlam := subformulaAt_laminar x.formula hl_lt (by omega) hac
    omega
  · simp only [hle, ↓reduceIte] at hac; omega

private theorem subformulaAt_bin_children_bounds {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    {args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature arity}
    (hs : subformulaAt F u = .gate op args) :
    u < u + 1 ∧ u + 1 < endTok F (u + 1) ∧ endTok F (u + 1) < endTok F u ∧
      endTok F u = u + 1 + (args ⟨0, arity_gt_zero hop⟩).tokens.length +
        (args ⟨1, arity_gt_one hop⟩).tokens.length := by
  obtain ⟨_, _, _, hendL, _, _⟩ := subformulaAt_bin_children F hu hop hs
  have hpos0 := fTokLen_pos (args ⟨0, arity_gt_zero hop⟩)
  have hpos1 := fTokLen_pos (args ⟨1, arity_gt_one hop⟩)
  dsimp only [fTokLen] at hpos0 hpos1
  have hend_u : endTok F u = u + 1 +
      (args ⟨0, arity_gt_zero hop⟩).tokens.length +
      (args ⟨1, arity_gt_one hop⟩).tokens.length := by
    dsimp only [endTok]
    rw [subformulaAt_bin_len F hop hs]
    omega
  omega

private theorem ValidCtx.lightChild_strict_anc {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u ch a : ℕ} (hlc : isLightChild w u ch = true) :
    (a < ch ∧ isAnc w a ch = true) ↔ (a ≤ u ∧ isAnc w a u = true) := by
  obtain ⟨hu, op, hop, args, hs, rfl⟩ := (c.isLightChild_iff u ch).mp hlc
  obtain ⟨hl_lt, hr_lt, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
  obtain ⟨_, _, _, _⟩ := subformulaAt_bin_children_bounds x.formula hu hop hs
  have hc_in_u : u < (if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length then
      endTok x.formula (u + 1) else u + 1) ∧
    (if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length then
      endTok x.formula (u + 1) else u + 1) < endTok x.formula u := by split_ifs <;> omega
  constructor
  · rintro ⟨hac, hanc⟩
    have hau := c.lightChild_anc_le hlc hanc hac
    obtain ⟨ha_lt, _, _, hc_lt_a⟩ := (c.isAnc_iff a _).mp hanc
    exact ⟨hau, (c.isAnc_iff a u).mpr ⟨ha_lt, hu, hau, by omega⟩⟩
  · rintro ⟨hau, hanc⟩
    obtain ⟨ha_lt, _, _, hu_lt_a⟩ := (c.isAnc_iff a u).mp hanc
    have hlam := subformulaAt_laminar x.formula ha_lt hau hu_lt_a
    have hc_lt_m : (if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
          (args ⟨0, arity_gt_zero hop⟩).tokens.length then
        endTok x.formula (u + 1) else u + 1) < x.formula.tokens.length := by
      have hr_m : endTok x.formula (u + 1) < x.formula.tokens.length := by rw [hendL]; exact hr_lt
      split_ifs <;> omega
    exact ⟨by omega, (c.isAnc_iff a _).mpr ⟨ha_lt, hc_lt_m, by omega, by omega⟩⟩

private theorem ValidCtx.qEq_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u q : ℕ} (hu : u < x.formula.tokens.length) :
    qEq w u q = true ↔
      q = match subformulaAt x.formula u with
        | .gate .and args =>
            Nat.log 2 (if (args 1).tokens.length ≤ (args 0).tokens.length then
              (args 1).tokens.length else (args 0).tokens.length)
        | .gate .or args =>
            Nat.log 2 (if (args 1).tokens.length ≤ (args 0).tokens.length then
              (args 1).tokens.length else (args 0).tokens.length)
        | _ => 0 := by
  have hmlt := c.hmlt
  have hget : x.formula.tokens.getD u (.const false) = x.formula.tokens[u]'hu := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  simp only [qEq, c.hact, c.hbn, decide_eq_true hu, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, List.mem_range,
    c.isLightChild_iff, c.rEq_iff]
  rw [hget, subformulaAt_head_tok x.formula u hu]
  have hbin : ∀ (op : Boolean.Op) (hop : op = .and ∨ op = .or)
      (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity),
      subformulaAt x.formula u = .gate op args →
      ((∃ ch < maxToks n,
        (∃ _ : u < x.formula.tokens.length,
          ∃ (op' : Boolean.Op) (hop' : op' = .and ∨ op' = .or)
            (args' : Fin (Boolean.signature.Arity op') → Formula Boolean.signature x.arity),
            subformulaAt x.formula u = .gate op' args' ∧
            ch = if (args' ⟨1, arity_gt_one hop'⟩).tokens.length ≤
                (args' ⟨0, arity_gt_zero hop'⟩).tokens.length then
              endTok x.formula (u + 1) else u + 1) ∧
        ch < x.formula.tokens.length ∧ q = Nat.log 2 (subformulaAt x.formula ch).tokens.length) ↔
      q = Nat.log 2 (if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
            (args ⟨0, arity_gt_zero hop⟩).tokens.length then
          (args ⟨1, arity_gt_one hop⟩).tokens.length else
          (args ⟨0, arity_gt_zero hop⟩).tokens.length)) := by
    intro op hop args hs
    obtain ⟨hl_lt, hr_lt, hsubL, hendL, hsubR, _⟩ := subformulaAt_bin_children x.formula hu hop hs
    constructor
    · rintro ⟨ch, _, ⟨_, op', hop', args', hs', rfl⟩, _, rfl⟩
      rw [hs] at hs'
      cases hs'
      split_ifs with hle <;> [rw [hendL, hsubR]; rw [hsubL]]
    · rintro rfl
      have hr_m : endTok x.formula (u + 1) < x.formula.tokens.length := by rw [hendL]; exact hr_lt
      split_ifs with hle
      · exact ⟨endTok x.formula (u + 1), by omega,
          ⟨hu, op, hop, args, hs, by simp only [hle, ↓reduceIte]⟩, hr_m, by rw [hendL, hsubR]⟩
      · exact ⟨u + 1, by omega,
          ⟨hu, op, hop, args, hs, by simp only [hle, ↓reduceIte]⟩, hl_lt, by rw [hsubL]⟩
  cases hs : subformulaAt x.formula u with
  | input _ => simp [Formula.tokens, tokIsBin]
  | gate op args =>
    cases op with
    | const _ => simp [Formula.tokens, tokIsBin]
    | not => simp [Formula.tokens, tokIsBin]
    | and =>
      simpa only [Formula.tokens, List.getElem_cons_zero, tokIsBin, Bool.true_eq_false, false_and,
        false_or, true_and, Fin.zero_eta, Fin.mk_one, hs] using hbin .and (Or.inl rfl) args hs
    | or =>
      simpa only [Formula.tokens, List.getElem_cons_zero, tokIsBin, Bool.true_eq_false, false_and,
        false_or, true_and, Fin.zero_eta, Fin.mk_one, hs] using hbin .or (Or.inr rfl) args hs

private theorem ValidCtx.not_head_heavy {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u hChild : ℕ} (hu : u < x.formula.tokens.length)
    (hcase : (∃ args, subformulaAt x.formula u = .gate .not args ∧ hChild = u + 1) ∨
      (∃ (op : Boolean.Op) (hop : op = .and ∨ op = .or)
        (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity),
        subformulaAt x.formula u = .gate op args ∧
        hChild = if (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
            (args ⟨0, arity_gt_zero hop⟩).tokens.length then
          u + 1 else endTok x.formula (u + 1))) :
    isHead w hChild = false := by
  rw [Bool.eq_false_iff, ne_eq]
  intro hh
  simp only [isHead, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hh
  rcases hh.2 with h0 | ⟨u', hu', hlc'⟩
  · rcases hcase with ⟨_, _, rfl⟩ | ⟨op, hop, args, hs, rfl⟩
    · omega
    · obtain ⟨_, _, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
      split_ifs at h0
      omega
  · obtain ⟨hu', op', hop', args', hs', hc_eq⟩ := (c.isLightChild_iff u' hChild).mp hlc'
    have hpos_hc : u < hChild ∧ hChild < endTok x.formula u := by
      rcases hcase with ⟨args, hs, rfl⟩ | ⟨op, hop, args, hs, rfl⟩
      · have hpos0 := fTokLen_pos (args 0)
        dsimp only [fTokLen] at hpos0
        have : endTok x.formula u = u + 1 + (args 0).tokens.length := by
          simp only [endTok, hs, Formula.tokens, List.length_cons]
          omega
        omega
      · obtain ⟨_, _, _, _⟩ := subformulaAt_bin_children_bounds x.formula hu hop hs
        split_ifs <;> omega
    have hc_lt_m : hChild < x.formula.tokens.length := by
      have := endTok_le_length x.formula hu
      omega
    have hanc_u : isAnc w u hChild = true :=
      (c.isAnc_iff u hChild).mpr ⟨hu, hc_lt_m, hpos_hc.1.le, hpos_hc.2⟩
    have hu_le_u' := c.lightChild_anc_le hlc' hanc_u hpos_hc.1
    rcases eq_or_lt_of_le hu_le_u' with rfl | hlt_uu'
    · rcases hcase with ⟨args, hs, rfl⟩ | ⟨op, hop, args, hs, hEq⟩
      · have hne := hs.symm.trans hs'
        cases hne
        rcases hop' with h | h <;> cases h
      · have hpos0 := fTokLen_pos (args ⟨0, arity_gt_zero hop⟩)
        dsimp only [fTokLen] at hpos0
        obtain ⟨_, _, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
        have hEq_gate := hs.symm.trans hs'
        cases hEq_gate
        rw [hEq] at hc_eq
        split_ifs at hc_eq <;> omega
    · rcases hcase with ⟨args, hs, rfl⟩ | ⟨op, hop, args, hs, hEq⟩
      · omega
      · obtain ⟨hl_lt, _, _, hendL, _, _⟩ := subformulaAt_bin_children x.formula hu hop hs
        by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
            (args ⟨0, arity_gt_zero hop⟩).tokens.length
        · simp only [hle, ↓reduceIte] at hEq
          omega
        · simp only [hle, ↓reduceIte] at hEq
          have hlam := subformulaAt_laminar x.formula hl_lt (by omega : u + 1 ≤ u') (by omega)
          have hanc_u' : isAnc w u' hChild = true :=
            ((c.lightChild_strict_anc hlc').mpr
              ⟨le_rfl, (c.isAnc_iff u' u').mpr ⟨hu', hu', le_rfl, by
                dsimp only [endTok]
                have := fTokLen_pos (subformulaAt x.formula u')
                dsimp only [fTokLen] at this
                omega⟩⟩).2
          have hc_lt_end' := ((c.isAnc_iff u' hChild).mp hanc_u').2.2.2
          omega

/-- Shared chain-depth increment step: if `h` is the light child of `u_p`, `hp` is a chain-head
ancestor of `u_p`, and no chain-head strictly between `hp` and `u_p` is an ancestor of `u_p`, then
`headDepth w h = headDepth w hp + 1`. -/
private theorem ValidCtx.headDepth_of_lightChild {n : ℕ} {w : BitString n}
    {x : FormulaValueInstance} (c : ValidCtx w x) {hp u_p h : ℕ}
    (hhp_lt_h : hp < h) (hhp_le_up : hp ≤ u_p)
    (hlc_p : isLightChild w u_p h = true)
    (hhp_head : isHead w hp = true)
    (hhp_isAnc : isAnc w hp u_p = true)
    (hno_mid : ∀ a, hp < a → a ≤ u_p → headAnc w a u_p = false) :
    headDepth w h = headDepth w hp + 1 := by
  have hrange_split : List.range h =
      List.range hp ++ (hp :: (List.range (h - hp - 1)).map fun d => hp + 1 + d) := by
    have : h = hp + 1 + (h - hp - 1) := by omega
    conv_lhs => rw [this]
    simp only [List.range_add, List.range_one, List.map_singleton, Nat.add_zero,
      List.append_assoc, List.singleton_append]
  rw [headDepth, hrange_split, List.countP_append, List.countP_cons]
  have hhp_for_h : headAnc w hp h = true := by
    have := (c.lightChild_strict_anc hlc_p).mpr ⟨hhp_le_up, hhp_isAnc⟩
    simp [headAnc, hhp_head, this.2]
  have htail0 : ((List.range (h - hp - 1)).map fun d => hp + 1 + d).countP
      (fun h0 => headAnc w h0 h) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha hha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    have hha' := (Bool.and_eq_true _ _).mp hha
    have h1 := (c.lightChild_strict_anc hlc_p).mp ⟨by omega, hha'.2⟩
    have hbad : headAnc w (hp + 1 + d) u_p = true := by simp [headAnc, hha'.1, h1.2]
    rw [hno_mid (hp + 1 + d) (by omega) h1.1] at hbad
    cases hbad
  have hpref_eq : (List.range hp).countP (fun h0 => headAnc w h0 h) =
      (List.range hp).countP (fun h0 => headAnc w h0 hp) := by
    refine List.countP_congr fun a ha => ?_
    have ha_lt : a < hp := List.mem_range.mp ha
    simp only [headAnc]
    have hanc_eq : isAnc w a h = isAnc w a hp := by
      have hiff : isAnc w a h = true ↔ isAnc w a hp = true := by
        constructor
        · intro hah
          have h1 := (c.lightChild_strict_anc hlc_p).mp ⟨by omega, hah⟩
          obtain ⟨ha_m, _, _, hup_lt⟩ := (c.isAnc_iff a u_p).mp h1.2
          obtain ⟨hhp_m, _, _, _⟩ := (c.isAnc_iff hp u_p).mp hhp_isAnc
          exact (c.isAnc_iff a hp).mpr ⟨ha_m, hhp_m, ha_lt.le, by omega⟩
        · intro hahp
          obtain ⟨ha_m, _, _, hhp_lt_a⟩ := (c.isAnc_iff a hp).mp hahp
          have hlam1 := subformulaAt_laminar x.formula ha_m ha_lt.le hhp_lt_a
          obtain ⟨_, hu_p_m, _, hup_lt_hp⟩ := (c.isAnc_iff hp u_p).mp hhp_isAnc
          have hu_anc : isAnc w a u_p = true :=
            (c.isAnc_iff a u_p).mpr ⟨ha_m, hu_p_m, by omega, by omega⟩
          exact ((c.lightChild_strict_anc hlc_p).mpr ⟨by omega, hu_anc⟩).2
      cases h1 : isAnc w a h <;> cases h2 : isAnc w a hp <;> simp_all
    rw [hanc_eq]
  rw [hpref_eq, hhp_for_h, htail0]
  simp [headDepth]

/-- Every chain-head `h < m` obeys `headDepth w h + Nat.log 2 (size h) ≤ Nat.log 2 m`. -/
private theorem ValidCtx.headDepth_add_log_le {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) :
    ∀ h < x.formula.tokens.length, isHead w h = true →
      headDepth w h + Nat.log 2 (subformulaAt x.formula h).tokens.length ≤
        Nat.log 2 x.formula.tokens.length := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ihh =>
    intro hh_lt hh_head
    by_cases h0 : h = 0
    · subst h0
      simp only [headDepth, List.range_zero, List.countP_nil, zero_add, subformulaAt_zero]
      exact le_rfl
    · simp only [isHead, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0, false_or,
        List.any_eq_true, List.mem_range] at hh_head
      obtain ⟨u_p, hu_p_lt, hlc_p⟩ := hh_head.2
      have hpos_m : 0 < x.formula.tokens.length := fTokLen_pos x.formula
      have hfin : (Finset.filter (fun a => headAnc w a u_p = true)
          (Finset.range (u_p + 1))).Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
        have h0_head : isHead w 0 = true := by simp [isHead, c.hact, hpos_m]
        have h0_anc : isAnc w 0 u_p = true := (c.isAnc_iff 0 u_p).mpr
          ⟨hpos_m, by omega, Nat.zero_le _, by simp [endTok, subformulaAt_zero]; omega⟩
        simp [headAnc, h0_head, h0_anc]
      let hp := (Finset.filter (fun a => headAnc w a u_p = true)
        (Finset.range (u_p + 1))).max' hfin
      have hhp_mem := Finset.max'_mem _ hfin
      have hhp_lt : hp < u_p + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hhp_mem).1
      have hhp_anc : headAnc w hp u_p = true := (Finset.mem_filter.mp hhp_mem).2
      have hhp_head : isHead w hp = true := ((Bool.and_eq_true _ _).mp hhp_anc).1
      have hhp_isAnc : isAnc w hp u_p = true := ((Bool.and_eq_true _ _).mp hhp_anc).2
      have hno_mid : ∀ a, hp < a → a ≤ u_p → headAnc w a u_p = false := fun a ha1 ha2 =>
        Bool.eq_false_iff.mpr fun hha => by
          have : a ≤ hp :=
            Finset.le_max' _ a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hha⟩)
          omega
      have hcount_eq : headDepth w h = headDepth w hp + 1 :=
        c.headDepth_of_lightChild (by omega) (by omega) hlc_p hhp_head hhp_isAnc hno_mid
      have hsz_drop : 2 * (subformulaAt x.formula h).tokens.length <
          (subformulaAt x.formula hp).tokens.length := by
        obtain ⟨hu_p_m, op, hop, args, hs, hc_eq⟩ := (c.isLightChild_iff u_p h).mp hlc_p
        obtain ⟨_, _, hsubL, hendL, hsubR, _⟩ := subformulaAt_bin_children x.formula hu_p_m hop hs
        have h2_u : 2 * (subformulaAt x.formula h).tokens.length <
            (subformulaAt x.formula u_p).tokens.length := by
          have hlen_up := subformulaAt_bin_len x.formula hop hs
          rw [hc_eq]
          split_ifs with hle <;> [rw [hendL, hsubR]; rw [hsubL]] <;> omega
        obtain ⟨hhp_m, _, hhp_le_up, hup_lt_hp⟩ := (c.isAnc_iff hp u_p).mp hhp_isAnc
        have hlam := subformulaAt_laminar x.formula hhp_m hhp_le_up hup_lt_hp
        dsimp only [endTok] at hlam
        omega
      have hlog_drop : Nat.log 2 (subformulaAt x.formula h).tokens.length + 1 ≤
          Nat.log 2 (subformulaAt x.formula hp).tokens.length := by
        have hpos_h := fTokLen_pos (subformulaAt x.formula h)
        dsimp only [fTokLen] at hpos_h
        have hpow := Nat.pow_log_le_self 2 hpos_h.ne'
        exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ']; omega)
      have hih := ihh hp (by omega) (by omega) hhp_head
      omega

private theorem ValidCtx.isChainHead_and_off_spec {n : ℕ} {w : BitString n}
    {x : FormulaValueInstance} (c : ValidCtx w x) {u₀ cur q_cur : ℕ} {basePath : List Bool}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hhead₀ : isHead w u₀ = true)
    (hbp_len : basePath.length =
      Nat.log 2 x.formula.tokens.length -
        Nat.log 2 (subformulaAt x.formula u₀).tokens.length + 3 * headDepth w u₀)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    (∀ h, isChainHead w cur h = true ↔ h = u₀) ∧
    (∀ o, xOffEq w cur o = true ↔ o = basePath.length) ∧
    (∀ d, pathLenEq w cur d = true ↔ d = basePath.length + (rS + 2 - q_cur)) := by
  dsimp only
  set m := x.formula.tokens.length
  set r₀ := Nat.log 2 m
  set rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
  have hpos_m : 0 < m := fTokLen_pos x.formula
  have hmlt : m < maxToks n := c.hmlt
  have hrS_le_r0 : rS ≤ r₀ := Nat.log_mono_right (by
    have := endTok_le_length x.formula hu₀
    dsimp only [endTok, fTokLen] at this
    omega)
  have hr0_le_K : r₀ ≤ logMaxToks n := log2_le_logMaxToks hmlt.le
  have hrS_le_K : rS ≤ logMaxToks n := hrS_le_r0.trans hr0_le_K
  have hj0_le : headDepth w u₀ ≤ r₀ - rS := by
    have := c.headDepth_add_log_le u₀ hu₀ hhead₀
    dsimp only [r₀, m] at *
    omega
  have hbp_le_D : basePath.length ≤ treeHeight n := by
    dsimp only [treeHeight]
    omega
  have hch_cur : ∀ h, isChainHead w cur h = true ↔ h = u₀ := by
    intro h
    simp only [isChainHead, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨hh_anc, hnone_between⟩
      obtain ⟨_, hh_isAnc⟩ := (Bool.and_eq_true _ _).mp hh_anc
      obtain ⟨_, _, hh_le_c, _⟩ := (c.isAnc_iff h cur).mp hh_isAnc
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hnone_between (u₀ - h - 1) (by omega)
        rw [show h + 1 + (u₀ - h - 1) = u₀ by omega] at h1
        have hu0_anc : headAnc w u₀ cur = true := by
          simp [headAnc, hhead₀, (c.isAnc_iff u₀ cur).mpr ⟨hu₀, hcur, hcur_ge, hcur_lt⟩]
        rw [hu0_anc] at h1
        cases h1
      · have := hno_head h hgt hh_le_c
        rw [hh_anc] at this
        cases this
    · intro h_eq
      rw [h_eq]
      refine ⟨by simp [headAnc, hhead₀, (c.isAnc_iff u₀ cur).mpr ⟨hu₀, hcur, hcur_ge, hcur_lt⟩],
        fun d hd => hno_head (u₀ + 1 + d) (by omega) (by omega)⟩
  have hoff_u0 : ∀ o, offEq w u₀ o = true ↔ o = basePath.length := by
    intro o
    simp only [offEq, hhead₀, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      c.rEq_iff, decide_eq_true_eq, subformulaAt_zero]
    constructor
    · rintro ⟨r0', _, ⟨_, rfl⟩, rh', _, ⟨_, rfl⟩, hle, hmod, hdiv⟩
      dsimp only [r₀, m, rS] at *
      omega
    · rintro rfl
      exact ⟨r₀, by omega, ⟨hpos_m, rfl⟩, rS, by omega, ⟨hu₀, rfl⟩, by omega, by omega, by omega⟩
  have hxoff_cur : ∀ o, xOffEq w cur o = true ↔ o = basePath.length := fun o => by
    simp only [xOffEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, hch_cur]
    exact ⟨fun ⟨_, _, hh_eq, ho⟩ => (hoff_u0 o).mp (hh_eq ▸ ho),
      fun ho => ⟨u₀, by omega, rfl, (hoff_u0 o).mpr ho⟩⟩
  refine ⟨hch_cur, hxoff_cur, fun d => ?_⟩
  simp only [pathLenEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, hxoff_cur, hch_cur,
    c.rEq_iff, hq_cur, decide_eq_true_eq]
  constructor
  · rintro ⟨o, _, rfl, h, _, rfl, rh, _, ⟨_, rfl⟩, q, _, rfl, hd_eq⟩
    exact hd_eq.symm
  · rintro rfl
    exact ⟨basePath.length, by omega, rfl, u₀, by omega, rfl, rS, by omega, ⟨hu₀, rfl⟩,
      q_cur, by omega, rfl, rfl⟩

private theorem ValidCtx.segBitAt_spec {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u₀ cur q_cur : ℕ} {basePath : List Bool}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur)
    (hch_cur : ∀ h, isChainHead w cur h = true ↔ h = u₀)
    (hxoff_cur : ∀ o, xOffEq w cur o = true ↔ o = basePath.length)
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    let a := (subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length
    let seg := natBitsBE (rS + 2 - q_cur) (dyadicK a q_cur)
    let p_cur := basePath ++ seg
    ∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < p_cur.length then
        seg[t - basePath.length]'(by
          rw [length_natBitsBE]
          simp [p_cur, seg, length_natBitsBE] at ht
          omega)
      else false := by
  intro rS a seg p_cur
  have hmlt := c.hmlt
  have hrS_le_K : rS ≤ logMaxToks n :=
    (Nat.log_mono_right (by
      have := endTok_le_length x.formula hu₀
      dsimp only [endTok, fTokLen] at this
      omega)).trans (log2_le_logMaxToks hmlt.le)
  have hp_len : p_cur.length = basePath.length + (rS + 2 - q_cur) := by
    simp [p_cur, seg, length_natBitsBE]
  have hsub_u0 : endTok x.formula u₀ - u₀ = (subformulaAt x.formula u₀).tokens.length := by
    dsimp only [endTok, fTokLen]
    omega
  have hsub_cur : endTok x.formula cur - cur = (subformulaAt x.formula cur).tokens.length := by
    dsimp only [endTok, fTokLen]
    omega
  have hrel : ∀ δ, relBit w cur δ =
      if δ < rS + 2 - q_cur then (dyadicK a q_cur).testBit (rS + 1 - q_cur - δ) else false := by
    intro δ
    have hiff : relBit w cur δ = true ↔
        δ < rS + 2 - q_cur ∧ (dyadicK a q_cur).testBit (rS + 1 - q_cur - δ) = true := by
      simp only [relBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, hch_cur,
        c.isEndTok_iff, hq_cur, decide_eq_true_eq]
      constructor
      · rintro ⟨h, _, rfl, eh, _, ⟨_, rfl⟩, ex, _, ⟨_, rfl⟩, q, _, ⟨rfl, hδ⟩, htb⟩
        rw [hsub_u0] at hδ htb
        rw [hsub_cur] at htb
        exact ⟨hδ, htb⟩
      · rintro ⟨hδ, htb⟩
        have hle_u0 := endTok_le_length x.formula hu₀
        have hle_cur := endTok_le_length x.formula hcur
        refine ⟨u₀, by omega, rfl, endTok x.formula u₀, by omega, ⟨hu₀, rfl⟩,
          endTok x.formula cur, by omega, ⟨hcur, rfl⟩, q_cur, by omega, ⟨rfl, ?_⟩, ?_⟩
        · rwa [hsub_u0]
        · rwa [hsub_u0, hsub_cur]
    split_ifs with hlt
    · exact Bool.eq_iff_iff.mpr (by simpa only [hlt, true_and] using hiff)
    · exact Bool.eq_false_iff.mpr fun h => hlt (hiff.mp h).1
  intro t
  have hiff : segBitAt w cur t = true ↔
      basePath.length ≤ t ∧ t < p_cur.length ∧
        (dyadicK a q_cur).testBit (rS + 1 - q_cur - (t - basePath.length)) = true := by
    simp only [segBitAt, List.any_eq_true, List.mem_range, Bool.and_eq_true, hxoff_cur,
      decide_eq_true_eq, hrel]
    constructor
    · rintro ⟨o, ho, ⟨rfl, _⟩, hrb⟩
      split_ifs at hrb with hlt
      exact ⟨by omega, by omega, hrb⟩
    · rintro ⟨hlo, hhi, htb⟩
      refine ⟨basePath.length, by omega, ⟨rfl, by omega⟩, ?_⟩
      simp only [show t - basePath.length < rS + 2 - q_cur by omega, ↓reduceIte, htb]
  split_ifs with ht
  · rw [show seg[t - basePath.length]'_ =
        (dyadicK a q_cur).testBit (rS + 1 - q_cur - (t - basePath.length)) by
      dsimp only [seg]
      rw [natBitsBE_getElem _ _ _ (by omega),
        show rS + 2 - q_cur - 1 - (t - basePath.length) =
          rS + 1 - q_cur - (t - basePath.length) by omega]]
    exact Bool.eq_iff_iff.mpr (by simpa only [ht, true_and] using hiff)
  · exact Bool.eq_false_iff.mpr fun h => ht ⟨(hiff.mp h).1, (hiff.mp h).2.1⟩

/-- Exact `pathLenEq`, `segBitAt`, and `pathBit` at a node `cur` on chain-head `u₀`'s heavy path. -/
private theorem ValidCtx.cur_path_spec {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u₀ cur q_cur : ℕ} {basePath : List Bool}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hhead₀ : isHead w u₀ = true)
    (hbp_len : basePath.length =
      Nat.log 2 x.formula.tokens.length -
        Nat.log 2 (subformulaAt x.formula u₀).tokens.length + 3 * headDepth w u₀)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hno_seg : ∀ y, u₀ ≤ y → y < cur → inPathSeg w cur y = false)
    (hbp_bits :
      (∀ y < u₀, inPathSeg w cur y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < basePath.length) →
        ((List.range u₀).any fun y => inPathSeg w cur y && segBitAt w y t) = basePath[t]'ht))
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    let a := (subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length
    let seg := natBitsBE (rS + 2 - q_cur) (dyadicK a q_cur)
    let p_cur := basePath ++ seg
    (∀ d, pathLenEq w cur d = true ↔ d = p_cur.length) ∧
    (∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < p_cur.length then
        seg[t - basePath.length]'(by
          rw [length_natBitsBE]
          simp [p_cur, seg, length_natBitsBE] at ht
          omega)
      else false) ∧
    (∀ t, (ht : t < p_cur.length) → pathBit w cur t = p_cur[t]'ht) := by
  intro rS a seg p_cur
  obtain ⟨hch_cur, hxoff_cur, hplen'⟩ :=
    c.isChainHead_and_off_spec hu₀ hcur hcur_ge hcur_lt hhead₀ hbp_len hno_head hq_cur hq_le
  have hplen : ∀ d, pathLenEq w cur d = true ↔ d = p_cur.length := fun d => by
    simpa only [p_cur, seg, List.length_append, length_natBitsBE] using hplen' d
  have hseg := c.segBitAt_spec hu₀ hcur hcur_ge hch_cur hxoff_cur hq_cur hq_le
  refine ⟨hplen, hseg, fun t ht => ?_⟩
  have hsplit_range : List.range (cur + 1) =
      List.range u₀ ++ ((List.range (cur - u₀)).map (fun d => u₀ + d) ++ [cur]) := by
    have h1 : cur = u₀ + (cur - u₀) := by omega
    conv_lhs => rw [List.range_succ, h1, List.range_add]
    rw [List.append_assoc, ← h1]
  have hcur_in : inPathSeg w cur cur = true := by
    simp [inPathSeg, c.hact, show cur < x.formula.tokens.length from hcur]
  rw [pathBit, hsplit_range, List.any_append, List.any_append, List.any_cons, List.any_nil,
    Bool.or_false, hcur_in, Bool.true_and]
  have hmid_any : ((List.range (cur - u₀)).map fun d => u₀ + d).any
      (fun y => inPathSeg w cur y && segBitAt w y t) = false := by
    rw [List.any_eq_false]
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    simp [hno_seg (u₀ + d) (by omega) (by omega)]
  rw [hmid_any, Bool.false_or]
  by_cases htb : t < basePath.length
  · have hseg_f : segBitAt w cur t = false := by
      rw [hseg t]
      simp [Nat.not_le.mpr htb]
    rw [hseg_f, Bool.or_false, hbp_bits.2 t htb]
    simp only [p_cur, List.getElem_append_left htb]
  · have hge : basePath.length ≤ t := by omega
    have hpre_f : (List.range u₀).any (fun y => inPathSeg w cur y && segBitAt w y t) = false := by
      rw [List.any_eq_false]
      intro y hy
      have hylt : y < u₀ := List.mem_range.mp hy
      by_cases hin : inPathSeg w cur y = true
      · simp [hbp_bits.1 y hylt hin t hge]
      · simp [Bool.eq_false_iff.mpr hin]
    rw [hpre_f, Bool.false_or, hseg t, dite_eq_left ⟨hge, ht⟩]
    simp only [p_cur, List.getElem_append_right hge]
    rfl

/-- Helper: if `isLightChild w y h' = true` then `y < h'` and `isHead w h' = true`. -/
private theorem ValidCtx.lightChild_head {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {y h' : ℕ} (hlc : isLightChild w y h' = true) :
    y < h' ∧ h' < x.formula.tokens.length ∧ isHead w h' = true := by
  obtain ⟨hy_m, op', hop', args', hs', hc_eq⟩ := (c.isLightChild_iff y h').mp hlc
  obtain ⟨hl_lt, hr_lt, _, hendL', _, _⟩ := subformulaAt_bin_children x.formula hy_m hop' hs'
  have hpos0 := fTokLen_pos (args' ⟨0, arity_gt_zero hop'⟩)
  dsimp only [fTokLen] at hpos0
  have hy_lt : y < h' := by rw [hc_eq]; split_ifs <;> omega
  have hh'_lt : h' < x.formula.tokens.length := by
    rw [hc_eq]
    split_ifs <;> [rw [hendL']; skip] <;> omega
  refine ⟨hy_lt, hh'_lt, ?_⟩
  simp only [isHead, c.hact, decide_eq_true hh'_lt, Bool.true_and, Bool.or_eq_true,
    List.any_eq_true, List.mem_range]
  exact Or.inr ⟨y, hy_lt, hlc⟩

/-- If no chain-head strictly between `u₀` and `v` is an ancestor of `v`, then no `y ∈ [u₀, v)`
contributes a path segment to `v`. -/
private theorem ValidCtx.noSeg_of_noHead {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u₀ v : ℕ}
    (hno_h : ∀ h', u₀ < h' → h' ≤ v → headAnc w h' v = false) :
    ∀ y, u₀ ≤ y → y < v → inPathSeg w v y = false := by
  intro y hy1 hy2
  rw [Bool.eq_false_iff, ne_eq]
  intro hin
  simp only [inPathSeg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hin
  rcases hin.2 with rfl | ⟨_, h', _, hlc', hanc'⟩
  · omega
  · have ⟨hy_lt_h', _, hhead_h'⟩ := c.lightChild_head hlc'
    have h'_le := ((c.isAnc_iff h' v).mp hanc').2.2.1
    have hha' : headAnc w h' v = true := by simp [headAnc, hhead_h', hanc']
    rw [hno_h h' (by omega) h'_le] at hha'
    cases hha'

/-- Path-segment invariant transfer from chain-head `u₀` to light child `uL` of `cur`. -/
private theorem ValidCtx.lightChild_bp_bits {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u₀ cur uL : ℕ} {basePath seg : List Bool}
    (hcur : cur < x.formula.tokens.length) (hcur_ge : u₀ ≤ cur)
    (huL_lt : uL < x.formula.tokens.length) (huL_in : cur < uL ∧ uL < endTok x.formula cur)
    (hcur_lam : endTok x.formula cur ≤ endTok x.formula u₀)
    (hbin_cur : tokBin w cur = true)
    (hlc_cur : isLightChild w cur uL = true)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hseg_cur : ∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < (basePath ++ seg).length then
        seg[t - basePath.length]'(by simp only [List.length_append] at ht; omega)
      else false)
    (hbp_bits : ∀ u, u₀ ≤ u → u < endTok x.formula u₀ →
      (∀ y < u₀, inPathSeg w u y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < basePath.length) →
        ((List.range u₀).any fun y => inPathSeg w u y && segBitAt w y t) = basePath[t]'ht)) :
    let p_cur := basePath ++ seg
    ∀ u, uL ≤ u → u < endTok x.formula uL →
      (∀ y < uL, inPathSeg w u y = true → ∀ t ≥ (p_cur ++ [false]).length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < (p_cur ++ [false]).length) →
        ((List.range uL).any fun y => inPathSeg w u y && segBitAt w y t) =
          (p_cur ++ [false])[t]'ht) := by
  intro p_cur u hu1 hu2
  have hu_lt_m : u < x.formula.tokens.length :=
    lt_of_lt_of_le hu2 (endTok_le_length x.formula huL_lt)
  have hlamL := subformulaAt_laminar x.formula hcur huL_in.1.le huL_in.2
  have hu_in_u0 : u₀ ≤ u ∧ u < endTok x.formula u₀ := ⟨by omega, by omega⟩
  have hmid_eq : ∀ y, u₀ ≤ y → y < uL → (inPathSeg w u y = true ↔ y = cur) := by
    intro y hy1 hy2
    constructor
    · intro hiny
      simp only [inPathSeg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range] at hiny
      rcases hiny.2 with rfl | ⟨_, h', _, hlc', hanc'⟩
      · omega
      · have ⟨hy_lt_h', _, hhead_h'⟩ := c.lightChild_head hlc'
        by_cases hh'L : h' = uL
        · subst hh'L
          have hanc_self (z : ℕ) (hz : z < x.formula.tokens.length) : isAnc w z z = true :=
            (c.isAnc_iff z z).mpr ⟨hz, hz, le_rfl, by
              dsimp only [endTok]
              have := fTokLen_pos (subformulaAt x.formula z)
              dsimp only [fTokLen] at this
              omega⟩
          have h1 := c.lightChild_anc_le hlc_cur
            ((c.lightChild_strict_anc hlc').mpr ⟨le_rfl, hanc_self y (by omega)⟩).2 hy2
          have h2 := c.lightChild_anc_le hlc'
            ((c.lightChild_strict_anc hlc_cur).mpr ⟨le_rfl, hanc_self cur hcur⟩).2 huL_in.1
          omega
        · have hh'_lt_uL : h' < uL := by
            by_contra hgeL
            obtain ⟨h'm, _, _, _⟩ := (c.isAnc_iff h' u).mp hanc'
            have h2 : isAnc w uL h' = true :=
              (c.isAnc_iff uL h').mpr ⟨huL_lt, h'm, by omega, by omega⟩
            have hy_ge := ((c.isAnc_iff uL y).mp ((c.lightChild_strict_anc hlc').mp
              ⟨by omega, h2⟩).2).2.2.1
            omega
          obtain ⟨h'm, _, _, hu_h'⟩ := (c.isAnc_iff h' u).mp hanc'
          have h1 := (c.lightChild_strict_anc hlc_cur).mp
            ⟨hh'_lt_uL, (c.isAnc_iff h' uL).mpr ⟨h'm, huL_lt, hh'_lt_uL.le, by omega⟩⟩
          have hbad : headAnc w h' cur = true := by simp [headAnc, hhead_h', h1.2]
          rw [hno_head h' (by omega) h1.1] at hbad
          cases hbad
    · rintro rfl
      simp only [inPathSeg, c.hact, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range]
      exact ⟨⟨hu_lt_m, by omega⟩, Or.inr ⟨hbin_cur, uL, by omega, hlc_cur,
        (c.isAnc_iff uL u).mpr ⟨huL_lt, hu_lt_m, hu1, hu2⟩⟩⟩
  constructor
  · intro y hy hin t ht
    by_cases hy0 : y < u₀
    · exact (hbp_bits u hu_in_u0.1 hu_in_u0.2).1 y hy0 hin t (by
        simp only [p_cur, List.length_append, List.length_singleton] at ht
        omega)
    · rw [(hmid_eq y (by omega) hy).mp hin, hseg_cur t]
      simp only [p_cur, List.length_append, List.length_singleton] at ht
      exact dite_eq_right (by simp only [List.length_append]; omega)
  · intro t ht
    have hsplit_r : List.range uL =
        List.range u₀ ++ (List.range (uL - u₀)).map fun d => u₀ + d := by
      conv_lhs => rw [show uL = u₀ + (uL - u₀) by omega]
      exact List.range_add
    rw [hsplit_r, List.any_append]
    have hmid_any : ((List.range (uL - u₀)).map fun d => u₀ + d).any
        (fun y => inPathSeg w u y && segBitAt w y t) = segBitAt w cur t := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.any_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true]
      exact ⟨fun ⟨_, ⟨d, _, rfl⟩, hiny, hsy⟩ => (hmid_eq (u₀ + d) (by omega) (by omega)).mp
          hiny ▸ hsy,
        fun hsc => ⟨cur, ⟨cur - u₀, by omega, by omega⟩,
          (hmid_eq cur hcur_ge huL_in.1).mpr rfl, hsc⟩⟩
    rw [hmid_any]
    by_cases htb : t < basePath.length
    · have hsc_f : segBitAt w cur t = false := by
        rw [hseg_cur t]
        simp [Nat.not_le.mpr htb]
      rw [hsc_f, Bool.or_false, (hbp_bits u hu_in_u0.1 hu_in_u0.2).2 t htb]
      simp only [List.getElem_append_left (show t < p_cur.length by simp [p_cur]; omega),
        p_cur, List.getElem_append_left htb]
    · have hge : basePath.length ≤ t := by omega
      have hpre_f : (List.range u₀).any (fun y => inPathSeg w u y && segBitAt w y t) = false := by
        rw [List.any_eq_false]
        intro y hy
        by_cases hin : inPathSeg w u y = true
        · simp [(hbp_bits u hu_in_u0.1 hu_in_u0.2).1 y (List.mem_range.mp hy) hin t hge]
        · simp [Bool.eq_false_iff.mpr hin]
      rw [hpre_f, Bool.false_or, hseg_cur t]
      by_cases htp : t < p_cur.length
      · rw [dite_eq_left ⟨hge, htp⟩]
        simp only [List.getElem_append_left htp, p_cur, List.getElem_append_right hge]
      · have hteq : t = p_cur.length := by
          simp only [List.length_append, List.length_singleton] at ht
          omega
        rw [dite_eq_right (by dsimp only [p_cur] at hteq; omega)]
        simp only [hteq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]

/-- No chain-head strictly between `u₀` and a binary node's heavy child `uH` is an ancestor of
`uH`. -/
private theorem ValidCtx.bin_noHead_heavy {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {u₀ cur : ℕ} (hcur : cur < x.formula.tokens.length)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity)
    (hSc : subformulaAt x.formula cur = .gate op args) :
    let uH := if decide ((args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length) then cur + 1 else endTok x.formula (cur + 1)
    ∀ h', u₀ < h' → h' ≤ uH → headAnc w h' uH = false := by
  intro uH h' hh1 hh2
  obtain ⟨hl_lt, _, _, _, _, _⟩ := subformulaAt_bin_children x.formula hcur hop hSc
  obtain ⟨_, _, _, _⟩ := subformulaAt_bin_children_bounds x.formula hcur hop hSc
  have hcur_lt_H : cur < uH := by
    dsimp only [uH]
    split_ifs <;> omega
  have hnot_head_uH : isHead w uH = false :=
    c.not_head_heavy hcur (Or.inr ⟨op, hop, args, hSc, by
      dsimp only [uH]
      by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
          (args ⟨0, arity_gt_zero hop⟩).tokens.length <;>
        simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]⟩)
  by_cases heq : h' = uH
  · subst heq
    simp [headAnc, hnot_head_uH]
  · rw [Bool.eq_false_iff, ne_eq]
    intro hha
    have ⟨hh_h, hh_a⟩ := (Bool.and_eq_true _ _).mp hha
    obtain ⟨hh_m, _, _, huH_lt_h⟩ := (c.isAnc_iff h' uH).mp hh_a
    by_cases hle_c : h' ≤ cur
    · have hc_anc : headAnc w h' cur = true := by
        simp [headAnc, hh_h, (c.isAnc_iff h' cur).mpr ⟨hh_m, hcur, hle_c, by omega⟩]
      rw [hno_head h' hh1 hle_c] at hc_anc
      cases hc_anc
    · have hlam := subformulaAt_laminar x.formula hl_lt (v := h') (by omega)
        (by
          dsimp only [uH] at hh2 heq
          split_ifs at hh2 heq <;> omega)
      dsimp only [uH] at hh2 heq huH_lt_h
      split_ifs at hh2 heq huH_lt_h <;> omega

/-- Geometric and heavy/light structural invariants at a binary gate `cur` on `u₀`'s heavy path. -/
private theorem ValidCtx.bin_heavy_light_props {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {sz u₀ csz cur : ℕ}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hsz : (subformulaAt x.formula u₀).tokens.length = sz)
    (hcsz : (subformulaAt x.formula cur).tokens.length = csz)
    (hhead₀ : isHead w u₀ = true)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity)
    (hSc : subformulaAt x.formula cur = .gate op args) :
    let arg0 := args ⟨0, arity_gt_zero hop⟩
    let arg1 := args ⟨1, arity_gt_one hop⟩
    let isOrB : Bool := decide (op = .or)
    let isLH := decide (arg1.tokens.length ≤ arg0.tokens.length)
    let uH := if isLH then cur + 1 else endTok x.formula (cur + 1)
    let uL := if isLH then endTok x.formula (cur + 1) else cur + 1
    let heavyF := if isLH then arg0 else arg1
    let lightF := if isLH then arg1 else arg0
    let a := (subformulaAt x.formula u₀).tokens.length - csz
    uH < x.formula.tokens.length ∧ uL < x.formula.tokens.length ∧
    subformulaAt x.formula uH = heavyF ∧ subformulaAt x.formula uL = lightF ∧
    isLightChild w cur uL = true ∧ isHead w uL = true ∧
    (∀ q, qEq w cur q = true ↔ q = Nat.log 2 lightF.tokens.length) ∧
    csz = 1 + heavyF.tokens.length + lightF.tokens.length ∧
    2 * lightF.tokens.length < csz ∧
    Nat.log 2 lightF.tokens.length < Nat.log 2 sz ∧
    instTokTag x cur = chainItemTag (.bin isOrB a lightF) ∧
    heavyChain x.input (.gate op args) a =
      .bin isOrB a lightF :: heavyChain x.input heavyF (a + 1 + lightF.tokens.length) ∧
    headDepth w uL = headDepth w u₀ + 1 ∧
    (cur < uL ∧ uL < endTok x.formula cur) ∧
    (cur < uH ∧ uH < endTok x.formula cur) ∧
    (∀ h', u₀ < h' → h' ≤ uH → headAnc w h' uH = false) ∧
    (∀ u, cur < u → u < endTok x.formula cur →
      (uH ≤ u ∧ u < endTok x.formula uH) ∨ (uL ≤ u ∧ u < endTok x.formula uL)) := by
  intro arg0 arg1 isOrB isLH uH uL heavyF lightF a
  have hcur_lam := subformulaAt_laminar x.formula hu₀ hcur_ge hcur_lt
  obtain ⟨hl_lt, hr_lt, hsubL, hendL, hsubR, hendR⟩ :=
    subformulaAt_bin_children x.formula hcur hop hSc
  obtain ⟨_, _, _, hend_cur⟩ := subformulaAt_bin_children_bounds x.formula hcur hop hSc
  have hpos_l := fTokLen_pos lightF
  dsimp only [fTokLen] at hpos_l
  have huH_lt : uH < x.formula.tokens.length := by
    dsimp only [uH]
    split_ifs
    · exact hl_lt
    · rw [hendL]
      exact hr_lt
  have huL_lt : uL < x.formula.tokens.length := by
    dsimp only [uL]
    split_ifs
    · rw [hendL]
      exact hr_lt
    · exact hl_lt
  have hsubH : subformulaAt x.formula uH = heavyF := by
    dsimp only [uH, heavyF]
    split_ifs
    · exact hsubL
    · rw [hendL]
      exact hsubR
  have hsubLi : subformulaAt x.formula uL = lightF := by
    dsimp only [uL, lightF]
    split_ifs
    · rw [hendL]
      exact hsubR
    · exact hsubL
  have hlc_cur : isLightChild w cur uL = true := (c.isLightChild_iff cur uL).mpr
    ⟨hcur, op, hop, args, hSc, by
      dsimp only [uL, isLH, arg0, arg1]
      by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
          (args ⟨0, arity_gt_zero hop⟩).tokens.length <;>
        simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]⟩
  have ⟨hcur_lt_L, _, hhead_uL⟩ := c.lightChild_head hlc_cur
  have hq_cur_val : ∀ q, qEq w cur q = true ↔ q = Nat.log 2 lightF.tokens.length := fun q => by
    rw [c.qEq_iff hcur, hSc]
    rcases hop with rfl | rfl <;>
      (dsimp only [lightF, isLH, arg0, arg1]
       simp only [Fin.zero_eta, Fin.mk_one]
       by_cases hle : (args 1).tokens.length ≤ (args 0).tokens.length <;>
         simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true])
  have hlen_Sc : csz = 1 + heavyF.tokens.length + lightF.tokens.length := by
    have hbin_len := subformulaAt_bin_len x.formula hop hSc
    rw [← hcsz, hbin_len]
    dsimp only [heavyF, lightF, isLH, arg0, arg1]
    split_ifs <;> omega
  have hlight_half : 2 * lightF.tokens.length < csz := by
    dsimp only [heavyF, lightF, isLH, arg0, arg1] at hlen_Sc ⊢
    by_cases hle : (args ⟨1, arity_gt_one hop⟩).tokens.length ≤
        (args ⟨0, arity_gt_zero hop⟩).tokens.length <;>
      simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at hlen_Sc ⊢ <;>
      omega
  have hq_lt_rS : Nat.log 2 lightF.tokens.length < Nat.log 2 sz := by
    have hSc_le_S : csz ≤ sz := by
      rw [← hcsz, ← hsz]
      dsimp only [endTok] at hcur_lam
      omega
    have hpow := Nat.pow_log_le_self 2 hpos_l.ne'
    exact Nat.lt_of_succ_le (Nat.le_log_of_pow_le (by decide) (by rw [pow_succ']; omega))
  have htag_eq : instTokTag x cur = chainItemTag (.bin isOrB a lightF) := by
    have hget : x.formula.tokens.getD cur (.const false) = x.formula.tokens[cur]'hcur := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur]
    have ht := subformulaAt_head_tok x.formula cur hcur
    dsimp only [instTokTag, isOrB, chainItemTag]
    rw [hget, ht, hSc]
    rcases hop with rfl | rfl <;> rfl
  have hchain_eq : heavyChain x.input (.gate op args) a =
      .bin isOrB a lightF :: heavyChain x.input heavyF (a + 1 + lightF.tokens.length) := by
    rcases hop with rfl | rfl <;>
      (dsimp only [heavyChain, heavyF, lightF, isLH, isOrB, arg0, arg1]
       simp only [Fin.zero_eta, Fin.mk_one, decide_true, decide_false, reduceCtorEq]
       by_cases hle : (args 1).tokens.length ≤ (args 0).tokens.length <;>
         simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true])
  refine ⟨huH_lt, huL_lt, hsubH, hsubLi, hlc_cur, hhead_uL, hq_cur_val, hlen_Sc, hlight_half,
    hq_lt_rS, htag_eq, hchain_eq,
    c.headDepth_of_lightChild (lt_of_le_of_lt hcur_ge hcur_lt_L) hcur_ge hlc_cur hhead₀
      ((c.isAnc_iff u₀ cur).mpr ⟨hu₀, hcur, hcur_ge, hcur_lt⟩) hno_head,
    by dsimp only [uL]; split_ifs <;> omega,
    by dsimp only [uH]; split_ifs <;> omega,
    c.bin_noHead_heavy hcur hno_head hop args hSc, ?_⟩
  intro u hu1 hu2
  by_cases hu_l : u < endTok x.formula (cur + 1)
  · dsimp only [uH, uL]
    split_ifs
    · exact Or.inl ⟨by omega, hu_l⟩
    · exact Or.inr ⟨by omega, hu_l⟩
  · dsimp only [uH, uL]
    split_ifs
    · exact Or.inr ⟨by omega, by rw [hendL, hendR]; omega⟩
    · exact Or.inl ⟨by omega, by rw [hendL, hendR]; omega⟩

/-- Unified binary-gate (`.and`/`.or`) heavy-chain step helper for `ValidCtx.flat_embed_iff`. -/
private theorem ValidCtx.chain_bin_step {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x)
    {sz u₀ : ℕ} (hu₀ : u₀ < x.formula.tokens.length) (basePath : List Bool)
    (hsz : (subformulaAt x.formula u₀).tokens.length = sz)
    (hhead₀ : isHead w u₀ = true)
    (hbp_len : basePath.length =
      Nat.log 2 x.formula.tokens.length - Nat.log 2 sz + 3 * headDepth w u₀)
    (hbp_bits : ∀ u, u₀ ≤ u → u < endTok x.formula u₀ →
      (∀ y < u₀, inPathSeg w u y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < basePath.length) →
        ((List.range u₀).any fun y => inPathSeg w u y && segBitAt w y t) = basePath[t]'ht))
    (ih : ∀ sz' < sz, ∀ (u' : ℕ), u' < x.formula.tokens.length → ∀ (bp' : List Bool),
      (subformulaAt x.formula u').tokens.length = sz' →
      isHead w u' = true →
      bp'.length = Nat.log 2 x.formula.tokens.length - Nat.log 2 sz' + 3 * headDepth w u' →
      (∀ u, u' ≤ u → u < endTok x.formula u' →
        (∀ y < u', inPathSeg w u y = true → ∀ t ≥ bp'.length, segBitAt w y t = false) ∧
        (∀ t, (ht : t < bp'.length) →
          ((List.range u').any fun y => inPathSeg w u y && segBitAt w y t) = bp'[t]'ht)) →
      (∀ u, u' ≤ u → u < endTok x.formula u' →
        ∃ p : List Bool, (p, instTokTag x u) ∈ recEmbed x.input (subformulaAt x.formula u') bp' ∧
          (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
          (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
      (∀ e ∈ recEmbed x.input (subformulaAt x.formula u') bp',
        ∃ u, u' ≤ u ∧ u < endTok x.formula u' ∧
          e.2 = instTokTag x u ∧
          (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
          (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)))
    {csz cur : ℕ} (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hcsz : (subformulaAt x.formula cur).tokens.length = csz)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hno_seg : ∀ y, u₀ ≤ y → y < cur → inPathSeg w cur y = false)
    (ihc : ∀ csz' < csz, ∀ (cur' : ℕ), cur' < x.formula.tokens.length →
      u₀ ≤ cur' → cur' < endTok x.formula u₀ →
      (subformulaAt x.formula cur').tokens.length = csz' →
      (∀ h', u₀ < h' → h' ≤ cur' → headAnc w h' cur' = false) →
      (∀ y, u₀ ≤ y → y < cur' → inPathSeg w cur' y = false) →
      let a' := (subformulaAt x.formula u₀).tokens.length - csz'
      (∀ u, cur' ≤ u → u < endTok x.formula cur' →
        ∃ p : List Bool,
          (∃ item ∈ heavyChain x.input (subformulaAt x.formula cur') a',
            let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
              (dyadicK (chainItemA item) (chainItemQ item))
            (p, instTokTag x u) = (p₀, chainItemTag item) ∨
              ∃ isOr a'' light, item = .bin isOr a'' light ∧
                (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
          (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
          (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
      (∀ item ∈ heavyChain x.input (subformulaAt x.formula cur') a',
        let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
          (dyadicK (chainItemA item) (chainItemQ item))
        ∀ e, (e = (p₀, chainItemTag item) ∨
            ∃ isOr a'' light, item = .bin isOr a'' light ∧
              e ∈ recEmbed x.input light (p₀ ++ [false])) →
          ∃ u, cur' ≤ u ∧ u < endTok x.formula cur' ∧
            e.2 = instTokTag x u ∧
            (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
            (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)))
    {op : Boolean.Op} (hop : op = .and ∨ op = .or)
    (args : Fin (Boolean.signature.Arity op) → Formula Boolean.signature x.arity)
    (hSc : subformulaAt x.formula cur = .gate op args) :
    let a := (subformulaAt x.formula u₀).tokens.length - csz
    (∀ u, cur ≤ u → u < endTok x.formula cur →
      ∃ p : List Bool,
        (∃ item ∈ heavyChain x.input (.gate op args) a,
          let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
            (dyadicK (chainItemA item) (chainItemQ item))
          (p, instTokTag x u) = (p₀, chainItemTag item) ∨
            ∃ isOr a' light, item = .bin isOr a' light ∧
              (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
        (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
        (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
    (∀ item ∈ heavyChain x.input (.gate op args) a,
      let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
        (dyadicK (chainItemA item) (chainItemQ item))
      ∀ e, (e = (p₀, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧
            e ∈ recEmbed x.input light (p₀ ++ [false])) →
        ∃ u, cur ≤ u ∧ u < endTok x.formula cur ∧
          e.2 = instTokTag x u ∧
          (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
          (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)) := by
  let S := subformulaAt x.formula u₀
  let rS := Nat.log 2 sz
  let a := S.tokens.length - csz
  have hcur_lam := subformulaAt_laminar x.formula hu₀ hcur_ge hcur_lt
  let arg0 := args ⟨0, arity_gt_zero hop⟩
  let arg1 := args ⟨1, arity_gt_one hop⟩
  let isOrB : Bool := decide (op = .or)
  let isLH := decide (arg1.tokens.length ≤ arg0.tokens.length)
  let uH := if isLH then cur + 1 else endTok x.formula (cur + 1)
  let uL := if isLH then endTok x.formula (cur + 1) else cur + 1
  let heavyF := if isLH then arg0 else arg1
  let lightF := if isLH then arg1 else arg0
  obtain ⟨huH_lt, huL_lt, hsubH, hsubLi, hlc_cur, hhead_uL, hq_cur_val, hlen_Sc, hlight_half,
    hq_lt_rS, htag_eq, hchain_eq, hhd_uL, huL_in_c, huH_in_c, hno_hH, hpart_u⟩ :=
    c.bin_heavy_light_props hu₀ hcur hcur_ge hcur_lt hsz hcsz hhead₀ hno_head hop args hSc
  change uH < x.formula.tokens.length at huH_lt
  change uL < x.formula.tokens.length at huL_lt
  change subformulaAt x.formula uH = heavyF at hsubH
  change subformulaAt x.formula uL = lightF at hsubLi
  change isLightChild w cur uL = true at hlc_cur
  change isHead w uL = true at hhead_uL
  change ∀ q, qEq w cur q = true ↔ q = Nat.log 2 lightF.tokens.length at hq_cur_val
  change csz = 1 + heavyF.tokens.length + lightF.tokens.length at hlen_Sc
  change 2 * lightF.tokens.length < csz at hlight_half
  change Nat.log 2 lightF.tokens.length < rS at hq_lt_rS
  change instTokTag x cur = chainItemTag (.bin isOrB a lightF) at htag_eq
  change heavyChain x.input (.gate op args) a =
    .bin isOrB a lightF :: heavyChain x.input heavyF (a + 1 + lightF.tokens.length) at hchain_eq
  change headDepth w uL = headDepth w u₀ + 1 at hhd_uL
  change cur < uL ∧ uL < endTok x.formula cur at huL_in_c
  change cur < uH ∧ uH < endTok x.formula cur at huH_in_c
  change ∀ h', u₀ < h' → h' ≤ uH → headAnc w h' uH = false at hno_hH
  change ∀ u, cur < u → u < endTok x.formula cur →
    (uH ≤ u ∧ u < endTok x.formula uH) ∨ (uL ≤ u ∧ u < endTok x.formula uL) at hpart_u
  have hpos_l := fTokLen_pos lightF
  dsimp only [fTokLen] at hpos_l
  have hrS_le_r0 : rS ≤ Nat.log 2 x.formula.tokens.length := Nat.log_mono_right (by
    rw [← hsz]
    have := endTok_le_length x.formula hu₀
    dsimp only [endTok] at this
    omega)
  have hSc_le_S : csz ≤ sz := by
    rw [← hcsz, ← hsz]
    dsimp only [endTok] at hcur_lam
    omega
  obtain ⟨hplen, hseg_cur, hpbit⟩ :=
    c.cur_path_spec hu₀ hcur hcur_ge hcur_lt hhead₀ (by rw [hsz]; exact hbp_len)
      hno_head hno_seg (hbp_bits cur hcur_ge hcur_lt) hq_cur_val (by rw [hsz]; exact hq_lt_rS.le)
  have hsz_a : (subformulaAt x.formula u₀).tokens.length -
      (subformulaAt x.formula cur).tokens.length = a := by
    dsimp only [a, S]
    rw [hcsz]
  have hrS_eq : Nat.log 2 (subformulaAt x.formula u₀).tokens.length = rS := by rw [hsz]
  simp only [hsz_a, hrS_eq] at hplen hseg_cur hpbit
  set p_cur := basePath ++
    natBitsBE (rS + 2 - Nat.log 2 lightF.tokens.length)
      (dyadicK a (Nat.log 2 lightF.tokens.length))
  have hlight_ih := ih lightF.tokens.length (by omega) uL huL_lt (p_cur ++ [false])
    (by rw [hsubLi]) hhead_uL
    (by
      simp only [p_cur, List.length_append, List.length_singleton, length_natBitsBE, hhd_uL]
      dsimp only [rS] at hrS_le_r0 hq_lt_rS ⊢
      omega)
    (c.lightChild_bp_bits hcur hcur_ge huL_lt huL_in_c hcur_lam
      ((c.tokBin_iff cur).mpr ⟨hcur, op, hop, args, hSc⟩) hlc_cur hno_head hseg_cur hbp_bits)
  rw [hsubLi] at hlight_ih
  obtain ⟨hwalk_u, hwalk_e⟩ := ihc heavyF.tokens.length (by omega) uH huH_lt (by omega) (by omega)
    (by rw [hsubH]) hno_hH (c.noSeg_of_noHead hno_hH)
  have haH : S.tokens.length - heavyF.tokens.length = a + 1 + lightF.tokens.length := by
    have : csz ≤ S.tokens.length := by dsimp only [S]; omega
    omega
  rw [hsubH, haH] at hwalk_u hwalk_e
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · by_cases hue : u = cur
    · subst hue
      exact ⟨p_cur, ⟨.bin isOrB a lightF, by rw [hchain_eq]; exact List.mem_cons_self,
        Or.inl (by simp [htag_eq, p_cur, rS, chainItemA, chainItemQ])⟩, hplen, hpbit⟩
    · rcases hpart_u u (by omega) hu2 with ⟨hH1, hH2⟩ | ⟨hL1, hL2⟩
      · obtain ⟨p, ⟨it, hit_m, hp_it⟩, hp_len, hp_bit⟩ := hwalk_u u hH1 hH2
        exact ⟨p, ⟨it, by rw [hchain_eq]; exact List.mem_cons_of_mem _ hit_m, hp_it⟩,
          hp_len, hp_bit⟩
      · obtain ⟨p, hp_mem, hp_len, hp_bit⟩ := hlight_ih.1 u hL1 hL2
        exact ⟨p, ⟨.bin isOrB a lightF, by rw [hchain_eq]; exact List.mem_cons_self,
          Or.inr ⟨isOrB, a, lightF, rfl, hp_mem⟩⟩, hp_len, hp_bit⟩
  · rw [hchain_eq, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · rcases he with rfl | ⟨_, _, light', hbin, he_rec⟩
      · exact ⟨cur, le_rfl, by omega, htag_eq.symm, hplen, hpbit⟩
      · cases hbin
        obtain ⟨u, hu1, hu2, htg, hdl, hbt⟩ := hlight_ih.2 e he_rec
        have hlamL := subformulaAt_laminar x.formula hcur huL_in_c.1.le huL_in_c.2
        exact ⟨u, by omega, by omega, htg, hdl, hbt⟩
    · obtain ⟨u, hu1, hu2, htg, hdl, hbt⟩ := hwalk_e item hmem_tail e he
      have hlamH := subformulaAt_laminar x.formula hcur huH_in_c.1.le huH_in_c.2
      exact ⟨u, by omega, by omega, htg, hdl, hbt⟩

/-- Unified leaf (`.input` / `.const`) step helper for `ValidCtx.flat_embed_iff`. -/
private theorem ValidCtx.chain_leaf_step {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {sz u₀ cur : ℕ} {basePath : List Bool} {b : Bool}
    {leafF : Formula Boolean.signature x.arity}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hsz : (subformulaAt x.formula u₀).tokens.length = sz)
    (hhead₀ : isHead w u₀ = true)
    (hbp_len : basePath.length =
      Nat.log 2 x.formula.tokens.length - Nat.log 2 sz + 3 * headDepth w u₀)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hno_seg : ∀ y, u₀ ≤ y → y < cur → inPathSeg w cur y = false)
    (hbp_bits :
      (∀ y < u₀, inPathSeg w cur y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < basePath.length) →
        ((List.range u₀).any fun y => inPathSeg w cur y && segBitAt w y t) = basePath[t]'ht))
    (hSc : subformulaAt x.formula cur = leafF)
    (hleaf_len : leafF.tokens.length = 1)
    (hq0 : ∀ q, qEq w cur q = true ↔ q = 0)
    (hchain : ∀ a, heavyChain x.input leafF a = [.leaf b a])
    (htag : instTokTag x cur = chainItemTag (arity := x.arity) (.leaf b 0)) :
    let a := (subformulaAt x.formula u₀).tokens.length - leafF.tokens.length
    (∀ u, cur ≤ u → u < endTok x.formula cur →
      ∃ p : List Bool,
        (∃ item ∈ heavyChain x.input leafF a,
          let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
            (dyadicK (chainItemA item) (chainItemQ item))
          (p, instTokTag x u) = (p₀, chainItemTag item) ∨
            ∃ isOr a' light, item = .bin isOr a' light ∧
              (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
        (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
        (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
    (∀ item ∈ heavyChain x.input leafF a,
      let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
        (dyadicK (chainItemA item) (chainItemQ item))
      ∀ e, (e = (p₀, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧
            e ∈ recEmbed x.input light (p₀ ++ [false])) →
        ∃ u, cur ≤ u ∧ u < endTok x.formula cur ∧
          e.2 = instTokTag x u ∧
          (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
          (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)) := by
  have hend_cur : endTok x.formula cur = cur + 1 := by
    dsimp only [endTok]
    rw [hSc, hleaf_len]
  obtain ⟨hplen, _, hpbit⟩ :=
    c.cur_path_spec hu₀ hcur hcur_ge hcur_lt hhead₀ (by rw [hsz]; exact hbp_len)
      hno_head hno_seg hbp_bits hq0 (Nat.zero_le _)
  simp only [hSc] at hplen hpbit
  rw [hsz] at hplen hpbit
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · have hue : u = cur := by omega
    subst hue
    refine ⟨basePath ++ natBitsBE (Nat.log 2 sz + 2 - 0) (dyadicK (sz - leafF.tokens.length) 0),
      ⟨.leaf b _, by rw [hchain]; exact List.mem_singleton.mpr rfl, Or.inl ?_⟩, hplen, hpbit⟩
    simp only [chainItemTag, chainItemA, chainItemQ, hsz, htag]
    cases b <;> rfl
  · rw [hchain, List.mem_singleton] at hmem
    subst hmem
    rcases he with rfl | ⟨_, _, _, h, _⟩
    · refine ⟨cur, le_rfl, by omega, ?_, ?_, ?_⟩
      · simp only [chainItemTag, htag]
        cases b <;> rfl
      · simpa only [chainItemQ, chainItemA, hsz] using hplen
      · simpa only [chainItemQ, chainItemA, hsz] using hpbit
    · cases h

/-- Unary-gate (`.not`) step helper for `ValidCtx.flat_embed_iff`. -/
private theorem ValidCtx.chain_not_step {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) {sz u₀ csz cur : ℕ} {basePath : List Bool}
    (hu₀ : u₀ < x.formula.tokens.length) (hcur : cur < x.formula.tokens.length)
    (hcur_ge : u₀ ≤ cur) (hcur_lt : cur < endTok x.formula u₀)
    (hsz : (subformulaAt x.formula u₀).tokens.length = sz)
    (hcsz : (subformulaAt x.formula cur).tokens.length = csz)
    (hhead₀ : isHead w u₀ = true)
    (hbp_len : basePath.length =
      Nat.log 2 x.formula.tokens.length - Nat.log 2 sz + 3 * headDepth w u₀)
    (hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false)
    (hno_seg : ∀ y, u₀ ≤ y → y < cur → inPathSeg w cur y = false)
    (hbp_bits :
      (∀ y < u₀, inPathSeg w cur y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
      (∀ t, (ht : t < basePath.length) →
        ((List.range u₀).any fun y => inPathSeg w cur y && segBitAt w y t) = basePath[t]'ht))
    (ihc : ∀ csz' < csz, ∀ (cur' : ℕ), cur' < x.formula.tokens.length →
      u₀ ≤ cur' → cur' < endTok x.formula u₀ →
      (subformulaAt x.formula cur').tokens.length = csz' →
      (∀ h', u₀ < h' → h' ≤ cur' → headAnc w h' cur' = false) →
      (∀ y, u₀ ≤ y → y < cur' → inPathSeg w cur' y = false) →
      let a' := (subformulaAt x.formula u₀).tokens.length - csz'
      (∀ u, cur' ≤ u → u < endTok x.formula cur' →
        ∃ p : List Bool,
          (∃ item ∈ heavyChain x.input (subformulaAt x.formula cur') a',
            let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
              (dyadicK (chainItemA item) (chainItemQ item))
            (p, instTokTag x u) = (p₀, chainItemTag item) ∨
              ∃ isOr a'' light, item = .bin isOr a'' light ∧
                (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
          (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
          (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
      (∀ item ∈ heavyChain x.input (subformulaAt x.formula cur') a',
        let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
          (dyadicK (chainItemA item) (chainItemQ item))
        ∀ e, (e = (p₀, chainItemTag item) ∨
            ∃ isOr a'' light, item = .bin isOr a'' light ∧
              e ∈ recEmbed x.input light (p₀ ++ [false])) →
          ∃ u, cur' ≤ u ∧ u < endTok x.formula cur' ∧
            e.2 = instTokTag x u ∧
            (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
            (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)))
    (args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature x.arity)
    (hSc : subformulaAt x.formula cur = .gate .not args) :
    let a := (subformulaAt x.formula u₀).tokens.length - csz
    (∀ u, cur ≤ u → u < endTok x.formula cur →
      ∃ p : List Bool,
        (∃ item ∈ heavyChain x.input (.gate .not args) a,
          let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
            (dyadicK (chainItemA item) (chainItemQ item))
          (p, instTokTag x u) = (p₀, chainItemTag item) ∨
            ∃ isOr a' light, item = .bin isOr a' light ∧
              (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
        (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
        (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
    (∀ item ∈ heavyChain x.input (.gate .not args) a,
      let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
        (dyadicK (chainItemA item) (chainItemQ item))
      ∀ e, (e = (p₀, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧
            e ∈ recEmbed x.input light (p₀ ++ [false])) →
        ∃ u, cur ≤ u ∧ u < endTok x.formula cur ∧
          e.2 = instTokTag x u ∧
          (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
          (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)) := by
  let a := (subformulaAt x.formula u₀).tokens.length - csz
  have hcur_lam := subformulaAt_laminar x.formula hu₀ hcur_ge hcur_lt
  obtain ⟨h1_lt, hsub1, hend1⟩ := subformulaAt_not_child x.formula hcur hSc
  have hq0 : ∀ q, qEq w cur q = true ↔ q = 0 := fun q => by rw [c.qEq_iff hcur, hSc]
  obtain ⟨hplen, _, hpbit⟩ :=
    c.cur_path_spec hu₀ hcur hcur_ge hcur_lt hhead₀ (by rw [hsz]; exact hbp_len)
      hno_head hno_seg hbp_bits hq0 (Nat.zero_le _)
  simp only [hsz, hcsz] at hplen hpbit
  have htag_eq : instTokTag x cur = .not := by
    have hget : x.formula.tokens.getD cur (.const false) = x.formula.tokens[cur]'hcur := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur]
    have ht := subformulaAt_head_tok x.formula cur hcur
    rw [hSc] at ht
    simp only [instTokTag, hget, ht, Formula.tokens, List.getElem_cons_zero]
  have hno_h1 : ∀ h', u₀ < h' → h' ≤ cur + 1 → headAnc w h' (cur + 1) = false := by
    intro h' hh1 hh2
    by_cases heq : h' = cur + 1
    · subst heq
      simp [headAnc, c.not_head_heavy hcur (Or.inl ⟨args, hSc, rfl⟩)]
    · rw [Bool.eq_false_iff, ne_eq]
      intro hha
      have ⟨hh_h, hh_a⟩ := (Bool.and_eq_true _ _).mp hha
      obtain ⟨hh_m, _, _, h1_lt_h⟩ := (c.isAnc_iff h' (cur + 1)).mp hh_a
      have hc_anc : headAnc w h' cur = true := by
        simp [headAnc, hh_h, (c.isAnc_iff h' cur).mpr ⟨hh_m, hcur, by omega, by omega⟩]
      rw [hno_head h' hh1 (by omega)] at hc_anc
      cases hc_anc
  have hcsz1 : (args 0).tokens.length < csz := by
    rw [← hcsz, hSc]
    simp [Formula.tokens]
  have hend_cur : endTok x.formula cur = cur + 1 + (args 0).tokens.length := by
    simp only [endTok, hSc, Formula.tokens, List.length_cons]
    omega
  have hpos0 := fTokLen_pos (args 0)
  dsimp only [fTokLen] at hpos0
  obtain ⟨hwalk_u, hwalk_e⟩ := ihc (args 0).tokens.length hcsz1 (cur + 1) h1_lt
    (by omega) (by omega) (by rw [hsub1]) hno_h1 (c.noSeg_of_noHead hno_h1)
  have ha1 : (subformulaAt x.formula u₀).tokens.length - (args 0).tokens.length = a + 1 := by
    have : csz = (args 0).tokens.length + 1 := by rw [← hcsz, hSc]; simp [Formula.tokens]
    have : csz ≤ (subformulaAt x.formula u₀).tokens.length := by
      rw [← hcsz]
      dsimp only [endTok] at hcur_lam
      omega
    omega
  rw [hsub1, ha1] at hwalk_u hwalk_e
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · by_cases hue : u = cur
    · subst hue
      refine ⟨basePath ++ natBitsBE (Nat.log 2 sz + 2 - 0) (dyadicK (sz - csz) 0),
        ⟨.not a, by simp [heavyChain, a], Or.inl ?_⟩, hplen, hpbit⟩
      simp only [htag_eq, chainItemTag, chainItemA, chainItemQ, a, hsz]
    · obtain ⟨p, ⟨it, hit_m, hp_it⟩, hp_len, hp_bit⟩ := hwalk_u u (by omega) (by omega)
      exact ⟨p, ⟨it, List.mem_cons_of_mem _ hit_m, hp_it⟩, hp_len, hp_bit⟩
  · simp only [heavyChain, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · rcases he with rfl | ⟨_, _, _, h, _⟩
      · refine ⟨cur, le_rfl, by omega, htag_eq.symm, ?_, ?_⟩
        · simpa only [chainItemQ, chainItemA, hsz] using hplen
        · simpa only [chainItemQ, chainItemA, hsz] using hpbit
      · cases h
    · obtain ⟨u, hu1, hu2, htg, hdl, hbt⟩ := hwalk_e item hmem_tail e he
      exact ⟨u, by omega, by omega, htg, hdl, hbt⟩

/-- Flat heavy-path embedding matches `recEmbed` on every chain-head subformula. -/
private theorem ValidCtx.flat_embed_iff {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) :
    ∀ (sz : ℕ) (u₀ : ℕ) (_ : u₀ < x.formula.tokens.length) (basePath : List Bool),
      (subformulaAt x.formula u₀).tokens.length = sz →
      isHead w u₀ = true →
      basePath.length =
        Nat.log 2 x.formula.tokens.length - Nat.log 2 sz + 3 * headDepth w u₀ →
      (∀ u, u₀ ≤ u → u < endTok x.formula u₀ →
        (∀ y < u₀, inPathSeg w u y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
        (∀ t, (ht : t < basePath.length) →
          ((List.range u₀).any fun y => inPathSeg w u y && segBitAt w y t) = basePath[t]'ht)) →
      (∀ u, u₀ ≤ u → u < endTok x.formula u₀ →
        ∃ p : List Bool,
          (p, instTokTag x u) ∈ recEmbed x.input (subformulaAt x.formula u₀) basePath ∧
          (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
          (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
      (∀ e ∈ recEmbed x.input (subformulaAt x.formula u₀) basePath,
        ∃ u, u₀ ≤ u ∧ u < endTok x.formula u₀ ∧
          e.2 = instTokTag x u ∧
          (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
          (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u₀ hu₀ basePath hsz hhead₀ hbp_len hbp_bits
    let S := subformulaAt x.formula u₀
    let rS := Nat.log 2 sz
    have hchain_walk :
        ∀ (csz : ℕ) (cur : ℕ) (_ : cur < x.formula.tokens.length) (_ : u₀ ≤ cur)
          (_ : cur < endTok x.formula u₀),
          (subformulaAt x.formula cur).tokens.length = csz →
          (∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false) →
          (∀ y, u₀ ≤ y → y < cur → inPathSeg w cur y = false) →
          let a := S.tokens.length - csz
          (∀ u, cur ≤ u → u < endTok x.formula cur →
            ∃ p : List Bool,
              (∃ item ∈ heavyChain x.input (subformulaAt x.formula cur) a,
                let p₀ := basePath ++
                  natBitsBE (rS + 2 - chainItemQ item) (dyadicK (chainItemA item) (chainItemQ item))
                (p, instTokTag x u) = (p₀, chainItemTag item) ∨
                  ∃ isOr a' light, item = .bin isOr a' light ∧
                    (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
              (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
              (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)) ∧
          (∀ item ∈ heavyChain x.input (subformulaAt x.formula cur) a,
            let p₀ := basePath ++
              natBitsBE (rS + 2 - chainItemQ item) (dyadicK (chainItemA item) (chainItemQ item))
            ∀ e, (e = (p₀, chainItemTag item) ∨
                ∃ isOr a' light, item = .bin isOr a' light ∧
                  e ∈ recEmbed x.input light (p₀ ++ [false])) →
              ∃ u, cur ≤ u ∧ u < endTok x.formula cur ∧
                e.2 = instTokTag x u ∧
                (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
                (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht)) := by
      intro csz
      induction csz using Nat.strong_induction_on with
      | ind csz ihc =>
        intro cur hcur hcur_ge hcur_lt hcsz hno_head hno_seg
        have hget_cur : x.formula.tokens.getD cur (.const false) = x.formula.tokens[cur]'hcur := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur]
        cases hSc : subformulaAt x.formula cur with
        | input idx =>
          subst hcsz
          rw [hSc]
          refine c.chain_leaf_step hu₀ hcur hcur_ge hcur_lt hsz hhead₀ hbp_len hno_head hno_seg
            (hbp_bits cur hcur_ge hcur_lt) hSc rfl
            (fun q => by rw [c.qEq_iff hcur, hSc]) (fun _ => rfl) ?_
          have ht := subformulaAt_head_tok x.formula cur hcur
          rw [hSc] at ht
          simp only [instTokTag, hget_cur, ht, Formula.tokens, List.getElem_cons_zero]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.isLt),
            Option.getD_some, List.getElem_ofFn]
          cases x.input idx <;> rfl
        | gate op args =>
          cases op with
          | const b =>
            subst hcsz
            rw [hSc]
            refine c.chain_leaf_step hu₀ hcur hcur_ge hcur_lt hsz hhead₀ hbp_len hno_head hno_seg
              (hbp_bits cur hcur_ge hcur_lt) hSc rfl
              (fun q => by rw [c.qEq_iff hcur, hSc]) (fun _ => rfl) ?_
            have ht := subformulaAt_head_tok x.formula cur hcur
            rw [hSc] at ht
            simp only [instTokTag, hget_cur, ht, Formula.tokens, List.getElem_cons_zero]
            cases b <;> rfl
          | not =>
            exact c.chain_not_step hu₀ hcur hcur_ge hcur_lt hsz hcsz hhead₀ hbp_len hno_head
              hno_seg (hbp_bits cur hcur_ge hcur_lt) ihc args hSc
          | and =>
            exact c.chain_bin_step hu₀ basePath hsz hhead₀ hbp_len hbp_bits ih
              hcur hcur_ge hcur_lt hcsz hno_head hno_seg ihc (Or.inl rfl) args hSc
          | or =>
            exact c.chain_bin_step hu₀ basePath hsz hhead₀ hbp_len hbp_bits ih
              hcur hcur_ge hcur_lt hcsz hno_head hno_seg ihc (Or.inr rfl) args hSc
    have ⟨hw1, hw2⟩ := hchain_walk sz u₀ hu₀ le_rfl
      (by
        dsimp only [endTok]
        have := fTokLen_pos S
        dsimp only [fTokLen, S] at this
        omega)
      hsz (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)
    have ha0 : S.tokens.length - sz = 0 := by rw [← hsz, Nat.sub_self]
    rw [ha0] at hw1 hw2
    refine ⟨fun u hu1 hu2 => ?_, fun e he => ?_⟩
    · obtain ⟨p, hp_ex, hp_len, hp_bit⟩ := hw1 u hu1 hu2
      refine ⟨p, (mem_recEmbed_iff x.input S basePath _).mpr ?_, hp_len, hp_bit⟩
      dsimp only [S]
      rw [hsz]
      exact hp_ex
    · rw [mem_recEmbed_iff] at he
      obtain ⟨item, hmem, he_it⟩ := he
      dsimp only [S] at he_it
      rw [hsz] at he_it
      exact hw2 item hmem e he_it

private theorem natBitsBE_succ_append (d q : ℕ) (b : Bool) :
    natBitsBE (d + 1) (2 * q + b.toNat) = natBitsBE d q ++ [b] := by
  refine List.ext_getElem (by simp [length_natBitsBE]) fun i hi _ => ?_
  have hi_lt : i < d + 1 := by
    rw [length_natBitsBE] at hi
    exact hi
  rw [natBitsBE_getElem (d + 1) (2 * q + b.toNat) i hi_lt]
  by_cases hlast : i < d
  · rw [List.getElem_append_left (by rw [length_natBitsBE]; exact hlast),
      natBitsBE_getElem d q i hlast, show d + 1 - 1 - i = (d - 1 - i) + 1 by omega]
    have hdiv : (2 * q + b.toNat) / 2 = q := by
      cases b <;> dsimp [Bool.toNat] <;> omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  · have hieq : i = d := by omega
    rw [List.getElem_append_right (by rw [length_natBitsBE]; omega), List.getElem_singleton,
      hieq, show d + 1 - 1 - d = 0 by omega]
    cases b <;> simp

private theorem ValidCtx.tags_match_flatTag {n : ℕ} {w : BitString n} {x : FormulaValueInstance}
    (c : ValidCtx w x) (flatTag : List Bool → TreeTag)
    (hflat_mem : ∀ e ∈ recEmbed x.input x.formula [], flatTag e.1 = e.2)
    (hflat_ex : ∀ p t, t ≠ .none → flatTag p = t → (p, t) ∈ recEmbed x.input x.formula [])
    (hroot_u : ∀ u, 0 ≤ u → u < x.formula.tokens.length →
      ∃ p : List Bool, (p, instTokTag x u) ∈ recEmbed x.input x.formula [] ∧
        (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
        (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht))
    (hroot_e : ∀ e ∈ recEmbed x.input x.formula [],
      ∃ u, 0 ≤ u ∧ u < x.formula.tokens.length ∧ e.2 = instTokTag x u ∧
        (∀ d, pathLenEq w u d = true ↔ d = e.1.length) ∧
        (∀ t, (ht : t < e.1.length) → pathBit w u t = e.1[t]'ht))
    (d q : ℕ) :
    tagConst0 w d q = decide (flatTag (natBitsBE d q) = .const0) ∧
    tagConst1 w d q = decide (flatTag (natBitsBE d q) = .const1) ∧
    tagNot w d q = decide (flatTag (natBitsBE d q) = .not) ∧
    tagAnd w d q = decide (flatTag (natBitsBE d q) = .andLeft) ∧
    tagOr w d q = decide (flatTag (natBitsBE d q) = .orLeft) := by
  have hmlt := c.hmlt
  have htag_of_u : ∀ u (hu : u < x.formula.tokens.length),
      ((tokLeaf w u && !(tokLeafVal w u)) = true ↔ instTokTag x u = .const0) ∧
      ((tokLeaf w u && tokLeafVal w u) = true ↔ instTokTag x u = .const1) ∧
      (tokNot w u = true ↔ instTokTag x u = .not) ∧
      (tokAnd w u = true ↔ instTokTag x u = .andLeft) ∧
      (tokOr w u = true ↔ instTokTag x u = .orLeft) := by
    intro u hu
    have hget : x.formula.tokens.getD u (.const false) = x.formula.tokens[u]'hu := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    simp only [c.hlf, c.hlv, c.hnt, c.had, c.hor, decide_eq_true hu, Bool.true_and,
      instTokTag, hget]
    cases x.formula.tokens[u]'hu with
    | const b => cases b <;> simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
    | input i =>
      dsimp only
      by_cases hi : i < x.arity
      · have hbi : (List.ofFn x.input).getD i false = x.input ⟨i, hi⟩ := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [hbi]
        cases x.input ⟨i, hi⟩ <;> simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
      · have hbi : (List.ofFn x.input).getD i false = false := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [hbi]
        simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
    | not => simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
    | and => simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
    | or => simp [tokIsLeaf, tokIsNot, tokIsAnd, tokIsOr]
  have hmatch_tag : ∀ (target : TreeTag) (pred : ℕ → Bool),
      (∀ u (hu : u < x.formula.tokens.length), pred u = true ↔ instTokTag x u = target) →
      target ≠ .none →
      ((List.range (maxToks n)).any fun u => matchesNode w d q u && pred u) =
        decide (flatTag (natBitsBE d q) = target) := by
    intro target pred hpred hne_none
    have hiff : ((List.range (maxToks n)).any fun u => matchesNode w d q u && pred u) = true ↔
        decide (flatTag (natBitsBE d q) = target) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, _, hm_u, hp_u⟩
        simp only [matchesNode, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          beq_iff_eq] at hm_u
        have hu_lt_m : u < x.formula.tokens.length := by
          simp only [pathLenEq, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hm_u
          obtain ⟨_, _, _, h, _, hch, _⟩ := hm_u.1
          simp only [isChainHead, headAnc, Bool.and_eq_true] at hch
          exact ((c.isAnc_iff h u).mp hch.1.2).2.1
        obtain ⟨p, hp_mem, hp_len, hp_bit⟩ := hroot_u u (Nat.zero_le _) hu_lt_m
        have hd_eq : d = p.length := (hp_len d).mp hm_u.1
        have hp_eq : natBitsBE d q = p := by
          refine List.ext_getElem (by rw [length_natBitsBE, hd_eq]) fun t ht _ => ?_
          have ht_d : t < d := by rw [length_natBitsBE] at ht; exact ht
          rw [natBitsBE_getElem d q t ht_d, ← hm_u.2 t ht_d, hp_bit t (by omega)]
        rw [hp_eq, hflat_mem (p, instTokTag x u) hp_mem]
        exact (hpred u hu_lt_m).mp hp_u
      · intro hft
        obtain ⟨u, _, hu_m, htg_u, hplen_u, hpbit_u⟩ :=
          hroot_e _ (hflat_ex (natBitsBE d q) target hne_none hft)
        refine ⟨u, by omega, ?_, (hpred u hu_m).mpr htg_u.symm⟩
        simp only [matchesNode, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
        refine ⟨(hplen_u d).mpr (length_natBitsBE d q).symm, fun t ht => ?_⟩
        rw [hpbit_u t (by rw [length_natBitsBE]; exact ht), natBitsBE_getElem d q t ht]
    cases h1 : (List.range (maxToks n)).any (fun u => matchesNode w d q u && pred u) <;>
      cases h2 : decide (flatTag (natBitsBE d q) = target) <;> simp_all
  refine ⟨?_, ?_,
    hmatch_tag .not (tokNot w) (fun u hu => (htag_of_u u hu).2.2.1) (by decide),
    hmatch_tag .andLeft (tokAnd w) (fun u hu => (htag_of_u u hu).2.2.2.1) (by decide),
    hmatch_tag .orLeft (tokOr w) (fun u hu => (htag_of_u u hu).2.2.2.2) (by decide)⟩
  · simpa only [tagConst0, Bool.and_assoc] using
      hmatch_tag .const0 (fun u => tokLeaf w u && !(tokLeafVal w u))
        (fun u hu => (htag_of_u u hu).1) (by decide)
  · simpa only [tagConst1, Bool.and_assoc] using
      hmatch_tag .const1 (fun u => tokLeaf w u && tokLeafVal w u)
        (fun u hu => (htag_of_u u hu).2.1) (by decide)

/-- **Root evaluation theorem**: for any encoded `FormulaValueInstance`, the flat bottom-up
`T₂` tree evaluation at root `(treeHeight n, 0)` equals `x.formula.eval interpretation x.input`. -/
private theorem nodeEvalB_root_eq_eval {n : ℕ} (w : BitString n) (x : FormulaValueInstance)
    (hx : encFormulaValue x = List.ofFn w) :
    (nodeEvalB w (treeHeight n) 0).1 = x.formula.eval Boolean.interpretation x.input := by
  let c := ValidCtx.ofEnc w x hx
  set F := x.formula
  set v := x.input
  set m := F.tokens.length
  set D := treeHeight n
  have hpos_m : 0 < m := fTokLen_pos F
  have hmlt := c.hmlt
  have hroot_head : isHead w 0 = true := by
    simp [isHead, c.hact, show 0 < x.formula.tokens.length from hpos_m]
  have ⟨hroot_u, hroot_e⟩ := c.flat_embed_iff m 0 hpos_m [] (by rw [subformulaAt_zero]) hroot_head
    (by dsimp only [m, F]; simp [headDepth])
    (fun _ _ _ => ⟨fun _ hy => by omega, fun _ ht => by simp at ht⟩)
  simp only [subformulaAt_zero, endTok, zero_add] at hroot_u hroot_e
  classical
  let flatTag : List Bool → TreeTag := fun p =>
    if h : ∃ t, (p, t) ∈ recEmbed v F [] then Classical.choose h else .none
  have hflat_mem : ∀ e ∈ recEmbed v F [], flatTag e.1 = e.2 := by
    intro e he
    have hex : ∃ t, (e.1, t) ∈ recEmbed v F [] := ⟨e.2, he⟩
    simp only [flatTag, hex, ↓reduceDIte]
    exact recEmbed_uniq v m F [] rfl (e.1, Classical.choose hex)
      (Classical.choose_spec hex) e he rfl
  have hflat_ex : ∀ p t, t ≠ .none → flatTag p = t → (p, t) ∈ recEmbed v F [] := by
    intro p t hne hft
    by_cases hex : ∃ t', (p, t') ∈ recEmbed v F []
    · simp only [flatTag, hex, ↓reduceDIte] at hft
      rw [← hft]
      exact Classical.choose_spec hex
    · simp only [flatTag, hex, ↓reduceDIte] at hft
      exact absurd hft.symm hne
  have hflat_none : ∀ p, (∀ e ∈ recEmbed v F [], e.1 ≠ p) → flatTag p = .none := by
    intro p hno
    have hnex : ¬ ∃ t, (p, t) ∈ recEmbed v F [] := fun ⟨t, ht⟩ => hno (p, t) ht rfl
    simp [flatTag, hnex]
  have htags_match := c.tags_match_flatTag flatTag hflat_mem hflat_ex hroot_u hroot_e
  have hnode_eq : ∀ lvl ≤ D, ∀ q < 2 ^ (D - lvl),
      nodeEvalB w lvl q = evalTreeB D flatTag lvl (natBitsBE (D - lvl) q) := by
    intro lvl
    induction lvl with
    | zero =>
      intro _ q _
      have ⟨hc0, hc1, hnt', _, _⟩ := htags_match D q
      dsimp only [D] at hc0 hc1 hnt'
      simp only [nodeEvalB, evalTreeB, Nat.sub_zero, hc0, hc1, hnt']
      cases flatTag (natBitsBE (treeHeight n) q) <;> rfl
    | succ lvl ihl =>
      intro hlvl q hq
      have hd_eq : D - lvl = (D - (lvl + 1)) + 1 := by omega
      have hL_eq : nodeEvalB w lvl (2 * q) =
          evalTreeB D flatTag lvl (natBitsBE (D - (lvl + 1)) q ++ [false]) := by
        rw [← natBitsBE_succ_append (D - (lvl + 1)) q false, Bool.toNat_false, Nat.add_zero,
          ← hd_eq]
        exact ihl (by omega) (2 * q) (by rw [hd_eq, pow_succ']; omega)
      have hR_eq : nodeEvalB w lvl (2 * q + 1) =
          evalTreeB D flatTag lvl (natBitsBE (D - (lvl + 1)) q ++ [true]) := by
        rw [← natBitsBE_succ_append (D - (lvl + 1)) q true, Bool.toNat_true, ← hd_eq]
        exact ihl (by omega) (2 * q + 1) (by rw [hd_eq, pow_succ']; omega)
      have ⟨hc0, hc1, hnt', had', hor'⟩ := htags_match (D - (lvl + 1)) q
      dsimp only [D] at hc0 hc1 hnt' had' hor' hL_eq hR_eq
      simp only [nodeEvalB, evalTreeB, hL_eq, hR_eq, hc0, hc1, hnt', had', hor']
      generalize evalTreeB (treeHeight n) flatTag lvl
        (natBitsBE (treeHeight n - (lvl + 1)) q ++ [false]) = L
      generalize evalTreeB (treeHeight n) flatTag lvl
        (natBitsBE (treeHeight n - (lvl + 1)) q ++ [true]) = R
      cases flatTag (natBitsBE (treeHeight n - (lvl + 1)) q) <;>
        rcases L with ⟨L0, L1⟩ <;> rcases R with ⟨R0, R1⟩ <;>
        cases L0 <;> cases L1 <;> cases R0 <;> cases R1 <;> rfl
  have hroot := hnode_eq D le_rfl 0 (by simp)
  simp only [Nat.sub_self, natBitsBE, List.range_zero, List.map_nil] at hroot
  rw [hroot, evalTreeB_recEmbed_eq_eval D v flatTag m F D [] rfl
    (by
      dsimp only [D, treeHeight]
      have : Nat.log 2 F.tokens.length ≤ logMaxToks n := log2_le_logMaxToks hmlt.le
      omega)
    hflat_mem (fun q _ hno => hflat_none q fun e he => by simpa using hno e he)]
  rfl

/-- **Exact specification equivalence for `FormulaValue`**:
`evalSpec false w = true` iff `List.ofFn w ∈ encFormulaValue '' FormulaValue`. -/
theorem evalSpec_eq_true_iff {n : ℕ} (w : BitString n) :
    evalSpec false w = true ↔ List.ofFn w ∈ encFormulaValue '' FormulaValue := by
  simp only [evalSpec, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    validSyntax_eq_true_iff, Set.mem_image, mem_FormulaValue]
  constructor
  · rintro ⟨⟨x, hx⟩, hev⟩
    rw [nodeEvalB_root_eq_eval w x hx] at hev
    exact ⟨x, hev, hx⟩
  · rintro ⟨x, hev, hx⟩
    exact ⟨⟨x, hx⟩, by rw [nodeEvalB_root_eq_eval w x hx]; exact hev⟩

/-- **Exact specification equivalence for `MonotoneFormulaValue`**:
`evalSpec true w = true` iff `List.ofFn w ∈ encFormulaValue '' MonotoneFormulaValue`. -/
theorem evalSpec_monotone_eq_true_iff {n : ℕ} (w : BitString n) :
    evalSpec true w = true ↔ List.ofFn w ∈ encFormulaValue '' MonotoneFormulaValue := by
  simp only [evalSpec, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    validSyntax_eq_true_iff, Set.mem_image, mem_MonotoneFormulaValue, mem_FormulaValue]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, hmono⟩, hev⟩
    rw [noNotTok_eq_true_iff_isMonotone w x hx] at hmono
    rw [nodeEvalB_root_eq_eval w x hx] at hev
    exact ⟨x, ⟨hev, hmono⟩, hx⟩
  · rintro ⟨x, ⟨hev, hmono⟩, hx⟩
    exact ⟨⟨⟨x, hx⟩, (noNotTok_eq_true_iff_isMonotone w x hx).mpr hmono⟩,
      by rw [nodeEvalB_root_eq_eval w x hx]; exact hev⟩

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
