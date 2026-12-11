/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Radix
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.TernaryYates
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-ternary-zeta query phase: right-half suffix expansion and row summation

Implements and verifies the per-query evaluation phase of the split-ternary-zeta `#PartialMatch`
Word-RAM solver:

1. **Suffix completion semantics (`matchPrefix`):** enumerates the duplicate-free list of at most
   `2 ^ d₂` binary masks matching a query's right-half wildcard suffix of length `d₂`, and proves
   exact equivalence with `sharpPartialMatch` (`splitMatch_countP_eq_sharpPartialMatch`).
2. **Word-RAM expansion & summation subroutines:** `addPowBody`, `dupPowBody`, `expandStep`,
   `sumBufStep`, and `pmQueryBody`, with `Realizes .exact` certificates and modular `FramedTriple`
   specifications culminating in `pmQuery_spec`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.PMQueryEnv`, `pmQueryBody`,
  `PMQueryBodySafe`: per-query Word-RAM routine packing the left `d₁` ternary query symbols,
  expanding the right `d₂` wildcard suffix into a scratch buffer, and summing the corresponding
  row entries from the ternary Yates table.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.forRangeProg_pmQueryBody_realizes`:
  exact-basis realization certificate for the full query loop.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.pmQuery_spec`: `FramedTriple` correctness
  and `4 * (d + 2 ^ d₂ + 1) * |queries|` memory-cost bound for the query loop.

## Implementation notes

* All loop safety invariants (`AddPowBodySafe`, `DupPowBodySafe`, `ExpandStepSafe`,
  `SumBufStepSafe`, `PMQueryBodySafe`) are `Prop`-valued `structure`s with named fields, avoiding
  nested `∧`-projection chains in realization proofs.
* All intermediate state transitions inside `PMQueryBodySafe` are factored into private `abbrev`s
  so `realize` unfolds them transparently while keeping each field readable.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop Turing.MultiTapeTM

/-! ## 1. Right-half wildcard suffix completions (`matchPrefix`) -/

section SuffixExpansion

private def matchPrefix (symAt : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | r + 1 =>
    let prev := matchPrefix symAt r
    if symAt r = 0 then prev
    else if symAt r = 1 then prev.map (· + 2 ^ r)
    else prev ++ prev.map (· + 2 ^ r)

private theorem length_matchPrefix_le (symAt : ℕ → ℕ) (r : ℕ) :
    (matchPrefix symAt r).length ≤ 2 ^ r := by
  induction r with
  | zero => simp [matchPrefix]
  | succ r ih =>
    unfold matchPrefix
    split_ifs <;> simp only [List.length_append, List.length_map, pow_succ'] <;> omega

private theorem lt_two_pow_of_mem_matchPrefix {symAt : ℕ → ℕ} {r beta : ℕ}
    (h : beta ∈ matchPrefix symAt r) : beta < 2 ^ r := by
  induction r generalizing beta with
  | zero =>
    simp only [matchPrefix, List.mem_singleton] at h
    omega
  | succ r ih =>
    unfold matchPrefix at h
    split_ifs at h with h0 h1
    · exact lt_of_lt_of_le (ih h) (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp h
      have := ih hb0
      rw [pow_succ']
      omega
    · rcases List.mem_append.mp h with hb0 | hmap
      · exact lt_of_lt_of_le (ih hb0) (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hmap
        have := ih hb0
        rw [pow_succ']
        omega

private theorem nodup_matchPrefix (symAt : ℕ → ℕ) (r : ℕ) : (matchPrefix symAt r).Nodup := by
  induction r with
  | zero => simp [matchPrefix]
  | succ r ih =>
    unfold matchPrefix
    have hmap : ((matchPrefix symAt r).map (· + 2 ^ r)).Nodup :=
      ih.map fun a b hab => by omega
    split_ifs with h0 h1
    · exact ih
    · exact hmap
    · refine List.nodup_append.mpr ⟨ih, hmap, fun a ha b hb h_eq => ?_⟩
      obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
      have := lt_two_pow_of_mem_matchPrefix ha
      omega

private theorem mem_matchPrefix_iff {symAt : ℕ → ℕ} {r : ℕ}
    (hsym : ∀ j < r, symAt j < 3) (beta : ℕ) :
    beta ∈ matchPrefix symAt r ↔
      beta < 2 ^ r ∧ ∀ j < r, symAt j = 2 ∨ (beta / 2 ^ j) % 2 = symAt j := by
  induction r generalizing beta with
  | zero => simp [matchPrefix]
  | succ r ih =>
    have hsym_pre : ∀ j < r, symAt j < 3 := fun j hj => hsym j (Nat.lt_succ_of_lt hj)
    have hsym_r : symAt r < 3 := hsym r (Nat.lt_succ_self r)
    -- Adding `2 ^ r` preserves all lower bits `j < r` and sets bit `r` to `1`.
    have hshift_dig (b0 j : ℕ) (hj : j < r) :
        ((b0 + 2 ^ r) / 2 ^ j) % 2 = (b0 / 2 ^ j) % 2 := by
      have hsplit : 2 ^ r = (2 ^ (r - 1 - j) * 2) * 2 ^ j := by
        calc 2 ^ r = 2 ^ ((r - 1 - j) + 1 + j) := by
              congr 1
              omega
          _ = 2 ^ (r - 1 - j) * 2 ^ 1 * 2 ^ j := by rw [pow_add, pow_add]
          _ = (2 ^ (r - 1 - j) * 2) * 2 ^ j := by rw [pow_one]
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_right]
    have hbit_r (hb : beta < 2 ^ (r + 1)) :
        (beta / 2 ^ r) % 2 = if beta < 2 ^ r then 0 else 1 := by
      split_ifs with hlt
      · rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      · have hge : 2 ^ r ≤ beta := not_lt.mp hlt
        have hlt2 : beta < 2 * 2 ^ r := by rwa [pow_succ'] at hb
        have hdiv1 : beta / 2 ^ r = 1 := Nat.le_antisymm
          (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith)))
          ((Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mpr (by linarith))
        rw [hdiv1]
    have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    have hmem_add : beta ∈ (matchPrefix symAt r).map (· + 2 ^ r) ↔
        2 ^ r ≤ beta ∧ beta < 2 ^ (r + 1) ∧
          ∀ j < r, symAt j = 2 ∨ (beta / 2 ^ j) % 2 = symAt j := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨b0, hb0, rfl⟩
        obtain ⟨hb0_lt, hall⟩ := (ih hsym_pre b0).mp hb0
        exact ⟨Nat.le_add_left _ _, by omega,
          fun j hj => (hshift_dig b0 j hj).symm ▸ hall j hj⟩
      · rintro ⟨hge, hb_lt, hall⟩
        refine ⟨beta - 2 ^ r, (ih hsym_pre _).mpr ⟨by omega, fun j hj => ?_⟩,
          Nat.sub_add_cancel hge⟩
        have hj_cond := hall j hj
        rwa [← Nat.sub_add_cancel hge, hshift_dig (beta - 2 ^ r) j hj] at hj_cond
    have hpow_le : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
    -- Case-split on `symAt r ∈ {0, 1, 2}`.
    unfold matchPrefix
    split_ifs with h0 h1
    · rw [ih hsym_pre, Nat.forall_lt_succ_right]
      exact ⟨fun ⟨hb_lt, hall⟩ => ⟨lt_of_lt_of_le hb_lt hpow_le, hall,
          Or.inr (by rw [hbit_r (lt_of_lt_of_le hb_lt hpow_le), ite_eq_left hb_lt, h0])⟩,
        fun ⟨hb_lt, hall, hr_c⟩ => ⟨by
          rw [hbit_r hb_lt, h0] at hr_c
          split_ifs at hr_c with hlt <;> simp_all, hall⟩⟩
    · rw [hmem_add, Nat.forall_lt_succ_right]
      exact ⟨fun ⟨hge, hb_lt, hall⟩ => ⟨hb_lt, hall,
          Or.inr (by rw [hbit_r hb_lt, ite_eq_right (not_lt.mpr hge), h1])⟩,
        fun ⟨hb_lt, hall, hr_c⟩ => ⟨by
          rw [hbit_r hb_lt, h1] at hr_c
          split_ifs at hr_c with hlt
          · simp at hr_c
          · exact not_lt.mp hlt, hb_lt, hall⟩⟩
    · have h2 : symAt r = 2 := by omega
      rw [List.mem_append, ih hsym_pre, hmem_add, Nat.forall_lt_succ_right]
      constructor
      · rintro (⟨hb_lt, hall⟩ | ⟨_, hb_lt, hall⟩)
        · exact ⟨lt_of_lt_of_le hb_lt hpow_le, hall, Or.inl h2⟩
        · exact ⟨hb_lt, hall, Or.inl h2⟩
      · rintro ⟨hb_lt, hall, _⟩
        rcases lt_or_ge beta (2 ^ r) with hlt | hge
        · exact Or.inl ⟨hlt, hall⟩
        · exact Or.inr ⟨hge, hb_lt, hall⟩

private theorem sum_map_countP_eq {α β : Type*} [DecidableEq β] (xs : List α)
    (P : α → Prop) [DecidablePred P] (f : α → β) {L : List β} (hnd : L.Nodup) :
    (L.map fun b => xs.countP fun x => decide (P x ∧ f x = b)).sum =
      xs.countP fun x => decide (P x ∧ f x ∈ L) := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨hb_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, ih hnd_rest]
    symm
    refine countP_disjoint_or xs _ _ _ (fun x _ => ?_) (fun x _ => ?_)
    · simp only [List.mem_cons]
      tauto
    · rintro ⟨⟨_, rfl⟩, ⟨_, hmem⟩⟩
      exact hb_not_mem hmem

private theorem sum_expand_cost_le (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 + 2 * 2 ^ r) ≤ m + 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem matchesSplitPass_full_iff (u : List WildcardSym) (d1 d2 b : ℕ)
    (hb : b < 2 ^ d2) (x : List Bool) :
    MatchesSplitPass d1 d2 d1
      (packRadix 3 d1 (fun k => symCodeNat (u.getD k .star)) * 2 ^ d2 + b) x ↔
      (∀ k < d1, symCodeNat (u.getD k .star) = 2 ∨
        (x.getD k false).toNat = symCodeNat (u.getD k .star)) ∧
      packRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) = b := by
  set ternU := packRadix 3 d1 (fun k => symCodeNat (u.getD k .star))
  have hdiv_tern : (ternU * 2 ^ d2 + b) / 2 ^ d2 = ternU := by
    rw [Nat.mul_comm ternU, Nat.mul_add_div (Nat.two_pow_pos d2), Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod_bin : (ternU * 2 ^ d2 + b) % 2 ^ d2 = b := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hb]
  have htern_dig : ∀ k < d1, (ternU / 3 ^ k) % 3 = symCodeNat (u.getD k .star) :=
    fun k hk => packRadix_field (by decide) _ (fun _ _ => symCodeNat_lt_three _) hk
  rw [packRadix_eq_iff_digits (by decide) (fun r _ => by cases x.getD (d1 + r) false <;> decide) hb]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hleft := h.leftMatches k hk
      rwa [hdiv_tern, htern_dig k hk] at hleft
    · intro r hr
      have hright := h.rightMatches r hr
      rwa [hmod_bin] at hright
  · rintro ⟨hleft, hright⟩
    refine ⟨fun _ hk1 hk2 => absurd (lt_of_le_of_lt hk1 hk2) (lt_irrefl _),
      fun k hk => ?_, fun r hr => ?_⟩
    · rw [hdiv_tern, htern_dig k hk]
      exact hleft k hk
    · rw [hmod_bin]
      exact hright r hr

private theorem splitMatch_countP_eq_sharpPartialMatch (I : PartialMatchInstance) {d1 j : ℕ}
    (hd1_le : d1 ≤ pmEffectiveDim I) (hj : j < I.queries.length) :
    (I.db.countP fun x => decide (
      (∀ k < d1, symCodeNat (I.queries[j].getD k .star) = 2 ∨
        (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ∧
      packRadix 2 (pmEffectiveDim I - d1) (fun r => (x.getD (d1 + r) false).toNat) ∈
        matchPrefix (fun r => symCodeNat (I.queries[j].getD (d1 + r) .star))
          (pmEffectiveDim I - d1))) =
      (sharpPartialMatch I).getD j 0 := by
  set d2 := pmEffectiveDim I - d1
  set symRight : ℕ → ℕ := fun r => symCodeNat (I.queries[j].getD (d1 + r) .star)
  have hj_len : j < (sharpPartialMatch I).length := by simp [sharpPartialMatch, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len]
  dsimp only [Option.getD]
  unfold sharpPartialMatch at hj_len ⊢
  rw [List.getElem_map]
  refine List.countP_congr fun x _ => ?_
  simp only [decide_eq_true_eq]
  rw [mem_matchPrefix_iff (fun _ _ => symCodeNat_lt_three _)]
  have hrc_lt : packRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) < 2 ^ d2 :=
    packRadix_lt _ fun r _ => by cases x.getD (d1 + r) false <;> decide
  have hrc_dig : ∀ r < d2,
      (packRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) / 2 ^ r) % 2 =
        (x.getD (d1 + r) false).toNat :=
    fun r hr => packRadix_field (by decide) _
      (fun _ _ => by cases x.getD (d1 + _) false <;> decide) hr
  have hu_len : I.queries[j].length ≤ pmEffectiveDim I :=
    (le_listMax (f := List.length) (List.getElem_mem hj)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hcoord (k : ℕ) : (symCodeNat (I.queries[j].getD k .star) = 2 ∨
      (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ↔
      (match I.queries[j].getD k .star with
        | .zero => x.getD k false = false
        | .one => x.getD k false = true
        | .star => True) := by
    cases I.queries[j].getD k .star <;> cases x.getD k false <;> decide
  -- Equivalence between split left/right conditions and coordinatewise `MatchesWildcard`.
  unfold MatchesWildcard
  constructor
  · rintro ⟨hleft, _, hright⟩ k hk
    rcases lt_or_ge k d1 with hlt1 | hge1
    · exact (hcoord k).mp (hleft k hlt1)
    · have hr_lt : k - d1 < d2 := by omega
      have hr_c := hright (k - d1) hr_lt
      rw [hrc_dig (k - d1) hr_lt] at hr_c
      change symCodeNat (I.queries[j].getD (d1 + (k - d1)) .star) = 2 ∨ _ at hr_c
      rw [Nat.add_sub_of_le hge1] at hr_c
      exact (hcoord k).mp hr_c
  · intro hm
    refine ⟨fun k hk => ?_, hrc_lt, fun r hr => ?_⟩
    · rcases lt_or_ge k I.queries[j].length with hk_u | hk_ge
      · exact (hcoord k).mpr (hm k hk_u)
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk_ge]
        rfl
    · rw [hrc_dig r hr]
      rcases lt_or_ge (d1 + r) I.queries[j].length with h_u | h_ge
      · exact (hcoord (d1 + r)).mpr (hm (d1 + r) h_u)
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h_ge]
        rfl

end SuffixExpansion

/-! ## 2. Word-RAM expansion, summation, and query subroutines -/

/-- In-place shift step adding `env.step` (`2 ^ r`) to buffer slot `env.baseF + m`. -/
def addPowBody (x : BaseStepEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let m := Prod.snd x
  let addr ← pure (env.baseF + m)
  let v ← Memory.read addr
  Memory.write addr (v + env.step)

/-- Word-width safety for one iteration of `addPowBody`. -/
structure AddPowBodySafe (w : ℕ) (x : BaseStepEnv × ℕ) (s : Memory.State) : Prop where
  /-- Buffer cell address fits in a word. -/
  addrFits : Fits w (x.1.baseF + x.2)
  /-- Shifted suffix mask fits in a word. -/
  sumFits : Fits w (s.mem (x.1.baseF + x.2) + x.1.step)

private theorem addPowBody_realizes :
    Realizes .exact addPowBody WordEncoding.encode WordEncoding.encode
      AddPowBodySafe (fun _ _ => 0) := by
  unfold addPowBody
  realize
  all_goals first | exact h.addrFits | exact h.sumFits

/-- Environment for suffix-buffer duplication (`dupPowBody`). -/
structure DupPowEnv where
  /-- Base address of the suffix buffer. -/
  bufBase : ℕ
  /-- Current active suffix count `prev.length`. -/
  curLen : ℕ
  /-- Bit value `2 ^ r` added to the duplicated half. -/
  pow2 : ℕ

private word_enc_structure encDupPowEnv : DupPowEnv where
  bufBase : wordWords, curLen : wordWords, pow2 : wordWords

private instance : WordEncoding DupPowEnv := ⟨3, encDupPowEnv⟩

/-- Duplicate buffer slot `bufBase + m` to `bufBase + curLen + m` shifted by `pow2`. -/
def dupPowBody (x : DupPowEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let m := Prod.snd x
  let v ← Memory.read (env.bufBase + m)
  Memory.write (env.bufBase + env.curLen + m) (v + env.pow2)

/-- Word-width safety for one iteration of `dupPowBody`. -/
structure DupPowBodySafe (w : ℕ) (x : DupPowEnv × ℕ) (s : Memory.State) : Prop where
  /-- Destination buffer slot fits in a word. -/
  dstFits : Fits w (x.1.bufBase + x.1.curLen + x.2)
  /-- Shifted suffix mask fits in a word. -/
  sumFits : Fits w (s.mem (x.1.bufBase + x.2) + x.1.pow2)

private theorem dupPowBody_realizes :
    Realizes .exact dupPowBody WordEncoding.encode WordEncoding.encode
      DupPowBodySafe (fun _ _ => 0) := by
  unfold dupPowBody
  realize
  all_goals
    first
    | exact h.dstFits
    | exact h.dstFits.of_le (by omega)
    | exact h.sumFits

/-- Environment for right-half query suffix expansion (`expandStep`). -/
structure ExpandEnv where
  /-- Base address of the query's right-half symbols. -/
  qRightBase : ℕ
  /-- Base address of the `2 ^ d2`-word suffix buffer. -/
  bufBase : ℕ

private word_enc_structure encExpandEnv : ExpandEnv where
  qRightBase : wordWords, bufBase : wordWords

private instance : WordEncoding ExpandEnv := ⟨2, encExpandEnv⟩

/-- Loop state for `expandStep`: index `idx`, active buffer length `len`, and `2 ^ idx`. -/
structure ExpandState where
  /-- Next right-half coordinate index. -/
  idx : ℕ
  /-- Number of completed suffixes currently in the buffer. -/
  len : ℕ
  /-- Current bit value `2 ^ idx`. -/
  pow2 : ℕ

private word_enc_structure encExpandState : ExpandState where
  idx : wordWords, len : wordWords, pow2 : wordWords

private instance : WordEncoding ExpandState := ⟨3, encExpandState⟩

/-- One step of suffix expansion (`0`: keep, `1`: add `pow2`, `⋆`: duplicate). -/
def expandStep (x : ExpandEnv × ExpandState) : Memory.Prog ExpandState := do
  let env := Prod.fst x
  let st := Prod.snd x
  let sym ← Memory.read (env.qRightBase + st.idx)
  let nextIdx ← pure (st.idx + 1)
  let nextPow ← pure (st.pow2 + st.pow2)
  if sym = 0 then
    pure ⟨nextIdx, st.len, nextPow⟩
  else if sym = 1 then
    forRangeProg addPowBody ⟨env.bufBase, st.pow2⟩ st.len
    pure ⟨nextIdx, st.len, nextPow⟩
  else
    forRangeProg dupPowBody ⟨env.bufBase, st.len, st.pow2⟩ st.len
    let nextLen ← pure (st.len + st.len)
    pure ⟨nextIdx, nextLen, nextPow⟩

/-- Word-width safety for one iteration of `expandStep`. -/
structure ExpandStepSafe (w : ℕ) (x : ExpandEnv × ExpandState)
    (s : Memory.State) : Prop where
  /-- The constant `1` fits in a word. -/
  fitsOne : Fits w 1
  /-- Current right-half query symbol address fits in a word. -/
  qAddrFits : Fits w (x.1.qRightBase + x.2.idx)
  /-- Incremented coordinate index fits in a word. -/
  nextIdxFits : Fits w (x.2.idx + 1)
  /-- Doubled bit value `2 ^ (idx + 1)` fits in a word. -/
  nextPowFits : Fits w (x.2.pow2 + x.2.pow2)
  /-- The active branch (`0`, `1`, or `⋆`) is word-safe. -/
  branchSafe :
    if s.mem (x.1.qRightBase + x.2.idx) = 0 then True
    else if s.mem (x.1.qRightBase + x.2.idx) = 1 then
      forRangeSafe addPowBody AddPowBodySafe w ⟨x.1.bufBase, x.2.pow2⟩ x.2.len s
    else
      forRangeSafe dupPowBody DupPowBodySafe w ⟨x.1.bufBase, x.2.len, x.2.pow2⟩ x.2.len s ∧
        Fits w (x.2.len + x.2.len)

private theorem expandStep_realizes :
    Realizes .exact expandStep (appendWords encExpandEnv encExpandState) encExpandState
      ExpandStepSafe (fun _ _ => 0) := by
  unfold expandStep
  realize [realizes_forRangeProg addPowBody_realizes (fun _ _ => by prog_cost [addPowBody]),
    realizes_forRangeProg dupPowBody_realizes (fun _ _ => by prog_cost [dupPowBody])]
  all_goals
    first
    | exact h.fitsOne
    | exact h.qAddrFits
    | exact h.nextIdxFits
    | exact h.nextPowFits
    | (have hb := h.branchSafe
       split_ifs at hb
       first | exact hb | exact hb.1 | exact hb.2)

/-- Environment for summing expanded suffix entries from a ternary table row (`sumBufStep`). -/
structure SumBufEnv where
  /-- Base address of the expanded suffix buffer. -/
  bufBase : ℕ
  /-- Base address of the selected ternary row `baseG + ternU * 2 ^ d2`. -/
  rowBase : ℕ

private word_enc_structure encSumBufEnv : SumBufEnv where
  bufBase : wordWords, rowBase : wordWords

private instance : WordEncoding SumBufEnv := ⟨2, encSumBufEnv⟩

/-- Loop state for `sumBufStep`: buffer index `idx` and running match count `acc`. -/
structure SumBufState where
  /-- Next suffix buffer index. -/
  idx : ℕ
  /-- Accumulated match count. -/
  acc : ℕ

private word_enc_structure encSumBufState : SumBufState where
  idx : wordWords, acc : wordWords

private instance : WordEncoding SumBufState := ⟨2, encSumBufState⟩

/-- One step of `sumBufStep`, adding `mem (rowBase + mem (bufBase + idx))` to `acc`. -/
def sumBufStep (x : SumBufEnv × SumBufState) : Memory.Prog SumBufState := do
  let env := Prod.fst x
  let st := Prod.snd x
  let beta ← Memory.read (env.bufBase + st.idx)
  let cnt ← Memory.read (env.rowBase + beta)
  pure ⟨st.idx + 1, st.acc + cnt⟩

/-- Word-width safety for one iteration of `sumBufStep`. -/
structure SumBufStepSafe (w : ℕ) (x : SumBufEnv × SumBufState)
    (s : Memory.State) : Prop where
  /-- Buffer lookup address fits in a word. -/
  bufAddrFits : Fits w (x.1.bufBase + x.2.idx)
  /-- Row lookup address fits in a word. -/
  rowAddrFits : Fits w (x.1.rowBase + s.mem (x.1.bufBase + x.2.idx))
  /-- Incremented buffer index fits in a word. -/
  nextIdxFits : Fits w (x.2.idx + 1)
  /-- Updated match count fits in a word. -/
  accFits : Fits w (x.2.acc + s.mem (x.1.rowBase + s.mem (x.1.bufBase + x.2.idx)))

private theorem sumBufStep_realizes :
    Realizes .exact sumBufStep (appendWords encSumBufEnv encSumBufState) encSumBufState
      SumBufStepSafe (fun _ _ => 0) := by
  unfold sumBufStep
  realize
  all_goals
    first
    | exact h.bufAddrFits
    | exact h.rowAddrFits
    | exact h.nextIdxFits
    | exact h.accFits

/-- Environment for per-query evaluation (`pmQueryBody`). -/
structure PMQueryEnv where
  /-- Effective dimension `d = d1 + d2`. -/
  d : ℕ
  /-- Number of ternary-zeta left coordinates. -/
  d1 : ℕ
  /-- Number of right-half expansion coordinates. -/
  d2 : ℕ
  /-- Base address of the flat query block. -/
  qDataBase : ℕ
  /-- Precomputed `2 ^ d2`. -/
  pow2D2 : ℕ
  /-- Base address of the `3 ^ d1 * 2 ^ d2` ternary Yates table. -/
  baseG : ℕ
  /-- Base address of the `2 ^ d2`-word suffix-expansion scratch buffer. -/
  bufBase : ℕ
  /-- Base address of the output list (`[|queries|, ans_0, ...]`). -/
  outBase : ℕ

/-- Word encoding of `PMQueryEnv`. -/
word_enc_structure encPMQueryEnv : PMQueryEnv where
  d : wordWords, d1 : wordWords, d2 : wordWords, qDataBase : wordWords,
  pow2D2 : wordWords, baseG : wordWords, bufBase : wordWords, outBase : wordWords

instance : WordEncoding PMQueryEnv := ⟨8, encPMQueryEnv⟩

/-- Evaluate query `x.2`: pack left `d1` ternary digits, expand right `d2` wildcards into
`bufBase`, sum matching row entries, and store the count at `outBase + 1 + x.2`. -/
def pmQueryBody (x : PMQueryEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← Memory.read 0
  let qVecBase ← pure (env.qDataBase + j * env.d)
  let ternU ← radixEncodeProg ⟨3, env.d1, qVecBase⟩
  let rowBase ← pure (env.baseG + ternU * env.pow2D2)
  Memory.write env.bufBase 0
  let qRightBase ← pure (qVecBase + env.d1)
  let expSt ← iterate expandStep ⟨qRightBase, env.bufBase⟩ env.d2 ⟨0, 1, 1⟩
  let sumSt ← iterate sumBufStep ⟨env.bufBase, rowBase⟩ expSt.len ⟨0, 0⟩
  Memory.write (env.outBase + 1 + j) sumSt.acc

/-- Left-half ternary query code computed by `radixEncodeProg` in `pmQueryBody`. -/
abbrev pmQueryTernU (x : PMQueryEnv × ℕ) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (radixEncodeProg ⟨3, x.1.d1, x.1.qDataBase + x.2 * x.1.d⟩)

/-- Memory state after packing the left-half ternary query code in `pmQueryBody`. -/
abbrev pmQueryS1 (x : PMQueryEnv × ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (radixEncodeProg ⟨3, x.1.d1, x.1.qDataBase + x.2 * x.1.d⟩)

/-- Memory state after initializing `bufBase[0] := 0` in `pmQueryBody`. -/
abbrev pmQueryS2 (x : PMQueryEnv × ℕ) (s : Memory.State) : Memory.State :=
  ⟨Function.update (pmQueryS1 x s).mem x.1.bufBase 0, (pmQueryS1 x s).frontier⟩

/-- Final `ExpandState` returned by suffix expansion in `pmQueryBody`. -/
abbrev pmQueryExpSt (x : PMQueryEnv × ℕ) (s : Memory.State) : ExpandState :=
  (Memory.spec 0).clientResult (pmQueryS2 x s)
    (iterate expandStep ⟨x.1.qDataBase + x.2 * x.1.d + x.1.d1, x.1.bufBase⟩ x.1.d2 ⟨0, 1, 1⟩)

/-- Memory state after right-half suffix expansion in `pmQueryBody`. -/
abbrev pmQueryS3 (x : PMQueryEnv × ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (pmQueryS2 x s)
    (iterate expandStep ⟨x.1.qDataBase + x.2 * x.1.d + x.1.d1, x.1.bufBase⟩ x.1.d2 ⟨0, 1, 1⟩)

/-- Word-width safety for one iteration of `pmQueryBody`. -/
structure PMQueryBodySafe (w : ℕ) (x : PMQueryEnv × ℕ) (s : Memory.State) : Prop where
  /-- The radix base `3` fits in a word. -/
  fitsThree : Fits w 3
  /-- Start address of the right half of query `x.2` fits in a word. -/
  qRightBaseFits : Fits w (x.1.qDataBase + x.2 * x.1.d + x.1.d1)
  /-- Packing the left `d1` ternary query symbols is word-safe. -/
  radixSafe : RadixEncodeSafe w ⟨3, x.1.d1, x.1.qDataBase + x.2 * x.1.d⟩ s
  /-- Row base address in the ternary table fits in a word. -/
  rowBaseFits : Fits w (x.1.baseG + pmQueryTernU x s * x.1.pow2D2)
  /-- Expanding the right `d2` query symbols into `bufBase` is word-safe. -/
  expandSafe : iterationSafe expandStep ExpandStepSafe w
    ⟨x.1.qDataBase + x.2 * x.1.d + x.1.d1, x.1.bufBase⟩ x.1.d2 ⟨0, 1, 1⟩ (pmQueryS2 x s)
  /-- Summing the expanded suffix counts from `rowBase` is word-safe. -/
  sumSafe : iterationSafe sumBufStep SumBufStepSafe w
    ⟨x.1.bufBase, x.1.baseG + pmQueryTernU x s * x.1.pow2D2⟩ (pmQueryExpSt x s).len ⟨0, 0⟩
    (pmQueryS3 x s)
  /-- Output write address fits in a word. -/
  outAddrFits : Fits w (x.1.outBase + 1 + x.2)

private theorem pmQueryBody_realizes :
    Realizes .exact pmQueryBody WordEncoding.encode WordEncoding.encode
      PMQueryBodySafe (fun _ _ => 0) := by
  unfold pmQueryBody
  realize [radixEncodeProg_realizes, expandStep_realizes, sumBufStep_realizes]
  all_goals
    first
    | exact h.fitsThree
    | exact h.fitsThree.of_le (by omega)
    | exact h.qRightBaseFits
    | exact h.qRightBaseFits.of_le (Nat.le_add_right _ _)
    | exact h.radixSafe
    | exact h.rowBaseFits
    | exact iterationSafe_imp h.expandSafe (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.sumSafe (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.outAddrFits

/-- Exact-basis realization certificate for `forRangeProg pmQueryBody`. -/
theorem forRangeProg_pmQueryBody_realizes :
    Realizes .exact (fun p : PMQueryEnv × ℕ => forRangeProg pmQueryBody p.1 p.2)
      (appendWords encPMQueryEnv wordWords) WordEncoding.encode
      (fun w p s => forRangeSafe pmQueryBody PMQueryBodySafe w p.1 p.2 s)
      (fun _ _ => 0) :=
  realizes_forRangeProg pmQueryBody_realizes (fun _ _ => by prog_cost [pmQueryBody])

/-! ## 3. `FramedTriple` specifications for suffix expansion, summation, and queries -/

private theorem addPow_spec (prev : List ℕ) (bufBase pow2 : ℕ) (r d2 : ℕ) (hr : r < d2)
    (hprev_len : prev.length ≤ 2 ^ r) (hprev_lt : ∀ b ∈ prev, b < 2 ^ r) (hpow : pow2 = 2 ^ r)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hbuf : ∀ m (hm : m < prev.length), t.mem (bufBase + m) = prev[m])
    (hfit_buf : Fits w (bufBase + 2 ^ d2)) :
    forRangeSafe addPowBody AddPowBodySafe w ⟨bufBase, pow2⟩ prev.length t ∧
      Memory.FramedTriple w t (forRangeProg addPowBody ⟨bufBase, pow2⟩ prev.length)
        (2 * prev.length) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ m (hm : m < prev.length), t'.mem (bufBase + m) = prev[m] + pow2 := by
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  have hr_le : 2 ^ r ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr.le
  refine forRangeProg_framed
    (fun k u => u.frontier = t.frontier ∧
      ∀ m (hm : m < prev.length), u.mem (bufBase + m) = if m < k then prev[m] + pow2 else prev[m])
    ⟨rfl, fun m hm => by simp [hbuf m hm]⟩
    (fun k hk u ⟨hu_fr, hu_buf⟩ _ => ?_)
    fun t' ⟨ht'_fr, hbuf'⟩ _ =>
      ⟨ht'_fr, fun m hm => by simpa [hm] using hbuf' m hm⟩
  have huk : u.mem (bufBase + k) = prev[k] := by simpa using hu_buf k hk
  have hv_lt : prev[k] < 2 ^ r := hprev_lt prev[k] (List.getElem_mem hk)
  have hsum_lt : u.mem (bufBase + k) + pow2 < 2 ^ d2 := by
    rw [huk, hpow]
    rw [pow_succ'] at hpow2_le
    omega
  have haddr_lt : bufBase + k < u.frontier := by omega
  have hadd_step : AddPowBodySafe w (⟨bufBase, pow2⟩, k) u := by
    constructor <;> dsimp only
    · fits
    · fits
  refine ⟨hadd_step, ?_⟩
  have hfit_wr : Fits w (u.mem (bufBase + k) + pow2) := by fits
  unfold addPowBody
  simp only [pure_bind]
  framed_triple
  refine ⟨hu_fr, fun m hm => ?_⟩
  dsimp only
  by_cases hmk : m = k
  · subst hmk
    rw [Function.update_self, huk, ite_eq_left (Nat.lt_succ_self m)]
  · rw [Function.update_of_ne (by omega), hu_buf m hm]
    by_cases hlt : m < k
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬m < k + 1 := by omega
      simp [hlt, this]

private theorem dupPow_spec (prev : List ℕ) (bufBase pow2 : ℕ) (r d2 : ℕ) (hr : r < d2)
    (hprev_len : prev.length ≤ 2 ^ r) (hprev_lt : ∀ b ∈ prev, b < 2 ^ r) (hpow : pow2 = 2 ^ r)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hbuf : ∀ m (hm : m < prev.length), t.mem (bufBase + m) = prev[m])
    (hfit_buf : Fits w (bufBase + 2 ^ d2)) :
    forRangeSafe dupPowBody DupPowBodySafe w ⟨bufBase, prev.length, pow2⟩ prev.length t ∧
      Memory.FramedTriple w t (forRangeProg dupPowBody ⟨bufBase, prev.length, pow2⟩ prev.length)
        (2 * prev.length) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ m (hm : m < (prev ++ prev.map (· + pow2)).length),
            t'.mem (bufBase + m) = (prev ++ prev.map (· + pow2))[m] := by
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  have h2len_le : 2 * prev.length ≤ 2 ^ d2 := by
    rw [pow_succ'] at hpow2_le
    omega
  refine forRangeProg_framed
    (fun k u => u.frontier = t.frontier ∧
      (∀ m (hm : m < prev.length), u.mem (bufBase + m) = prev[m]) ∧
      (∀ m, m < k → (hm : m < prev.length) →
        u.mem (bufBase + prev.length + m) = prev[m] + pow2))
    ⟨rfl, hbuf, fun _ hm _ => absurd hm (Nat.not_lt_zero _)⟩
    (fun k hk u ⟨hu_fr, hu_lo, hu_hi⟩ _ => ?_)
    fun t' ⟨ht'_fr, hlo, hhi⟩ _ =>
      ⟨ht'_fr, fun m hm => by
        rcases lt_or_ge m prev.length with hlt | hge
        · rw [List.getElem_append_left hlt]
          exact hlo m hlt
        · have hm' : m - prev.length < prev.length := by
            simp only [List.length_append, List.length_map] at hm
            omega
          rw [List.getElem_append_right hge, List.getElem_map]
          have hadd : bufBase + m = bufBase + prev.length + (m - prev.length) := by omega
          rw [hadd]
          exact hhi (m - prev.length) hm' hm'⟩
  have huk : u.mem (bufBase + k) = prev[k] := hu_lo k hk
  have hv_lt : prev[k] < 2 ^ r := hprev_lt prev[k] (List.getElem_mem hk)
  have hsum_lt : u.mem (bufBase + k) + pow2 < 2 ^ d2 := by
    rw [huk, hpow]
    rw [pow_succ'] at hpow2_le
    omega
  have hr_fr : bufBase + k < u.frontier := by omega
  have hw_fr : bufBase + prev.length + k < u.frontier := by omega
  have hfit_wr : Fits w (u.mem (bufBase + k) + pow2) := by fits
  have hdup_step : DupPowBodySafe w (⟨bufBase, prev.length, pow2⟩, k) u := by
    constructor <;> dsimp only
    · fits
    · exact hfit_wr
  refine ⟨hdup_step, ?_⟩
  unfold dupPowBody
  framed_triple
  refine ⟨hu_fr, fun m hm => ?_, fun m hlt_k hm => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega)]
    exact hu_lo m hm
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_k with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hu_hi m hlt hm
    · rw [Function.update_self, huk]

private theorem expandStep_spec (symAt : ℕ → ℕ) (qRightBase bufBase d2 r : ℕ) (hr : r < d2)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hq_lt : qRightBase + d2 ≤ bufBase) (hsym_mem : t.mem (qRightBase + r) = symAt r)
    (ht_buf : ∀ m (hm : m < (matchPrefix symAt r).length),
      t.mem (bufBase + m) = (matchPrefix symAt r)[m])
    (hfit_one : Fits w 1) (hfit_b : Fits w (bufBase + 2 ^ d2)) :
    ExpandStepSafe w (⟨qRightBase, bufBase⟩, ⟨r, (matchPrefix symAt r).length, 2 ^ r⟩) t ∧
      Memory.FramedTriple w t
        (expandStep (⟨qRightBase, bufBase⟩, ⟨r, (matchPrefix symAt r).length, 2 ^ r⟩))
        (1 + 2 * 2 ^ r) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun st' t' =>
          st'.idx = r + 1 ∧ st'.len = (matchPrefix symAt (r + 1)).length ∧
          st'.pow2 = 2 ^ (r + 1) ∧ t'.frontier = t.frontier ∧
          ∀ m (hm : m < (matchPrefix symAt (r + 1)).length),
            t'.mem (bufBase + m) = (matchPrefix symAt (r + 1))[m] := by
  set prev := matchPrefix symAt r
  have hprev_len : prev.length ≤ 2 ^ r := length_matchPrefix_le symAt r
  have hprev_lt : ∀ b ∈ prev, b < 2 ^ r := fun _ hb => lt_two_pow_of_mem_matchPrefix hb
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  have hpow2_eq : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by
    rw [pow_succ']
    ring
  have hfit_q : Fits w (qRightBase + r) := by fits
  have hfit_idx1 : Fits w (r + 1) := by fits [Nat.lt_two_pow_self (n := d2)]
  have hfit_pow2 : Fits w (2 ^ r + 2 ^ r) := by fits
  -- Branch on the current right-half query symbol `symAt r ∈ {0, 1, ⋆}`.
  by_cases h0 : symAt r = 0
  · have hmp : matchPrefix symAt (r + 1) = prev := by
      unfold matchPrefix
      rw [ite_eq_left h0]
    refine ⟨⟨hfit_one, hfit_q, hfit_idx1, hfit_pow2, by simp [hsym_mem, h0]⟩, ?_⟩
    unfold expandStep
    simp only [pure_bind]
    framed_walk [hsym_mem, h0]
    refine ⟨rfl, by simpa only [prev] using hmp.symm ▸ rfl, hpow2_eq, rfl, fun m hm => ?_⟩
    simpa only [hmp] using ht_buf m (by rwa [hmp] at hm)
  · by_cases h1 : symAt r = 1
    · have hmp : matchPrefix symAt (r + 1) = prev.map (· + 2 ^ r) := by
        unfold matchPrefix
        rw [ite_eq_right h0, ite_eq_left h1]
      obtain ⟨hadd_safe, hadd_ft⟩ := addPow_spec prev bufBase (2 ^ r) r d2 hr hprev_len
        hprev_lt rfl t ht_fr ht_buf hfit_b
      obtain ⟨_, t', -, -, hadd_eq, -, ht'_fr, ht'_buf⟩ := hadd_ft.exists_eq
      refine ⟨⟨hfit_one, hfit_q, hfit_idx1, hfit_pow2, by
        dsimp only
        rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_left (hsym_mem.trans h1)]
        exact hadd_safe⟩, ?_⟩
      unfold expandStep
      simp only [pure_bind]
      framed_walk [hsym_mem, h0, h1]
      refine ⟨rfl, ?_, hpow2_eq, ht'_fr, fun m hm => ?_⟩
      · rw [hmp, List.length_map]
      · simp only [hmp, List.length_map, List.getElem_map] at hm ⊢
        exact ht'_buf m hm
    · have hmp : matchPrefix symAt (r + 1) = prev ++ prev.map (· + 2 ^ r) := by
        unfold matchPrefix
        rw [ite_eq_right h0, ite_eq_right h1]
      obtain ⟨hdup_safe, hdup_ft⟩ := dupPow_spec prev bufBase (2 ^ r) r d2 hr hprev_len
        hprev_lt rfl t ht_fr ht_buf hfit_b
      obtain ⟨_, t', -, -, hdup_eq, -, ht'_fr, ht'_buf⟩ := hdup_ft.exists_eq
      refine ⟨⟨hfit_one, hfit_q, hfit_idx1, hfit_pow2, by
        dsimp only
        rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_right (hsym_mem ▸ h1)]
        exact ⟨hdup_safe, by fits [hprev_len]⟩⟩, ?_⟩
      unfold expandStep
      simp only [pure_bind]
      framed_walk [hsym_mem, h0, h1]
      refine ⟨rfl, ?_, hpow2_eq, ht'_fr, fun m hm => ?_⟩
      · rw [hmp, List.length_append, List.length_map]
      · simp only [hmp] at hm ⊢
        exact ht'_buf m hm

private theorem pmExpand_spec (symAt : ℕ → ℕ) (qRightBase bufBase d2 : ℕ) {w : ℕ}
    (s₂ : Memory.State)
    (hfr_buf : bufBase + 2 ^ d2 ≤ s₂.frontier)
    (hq_lt : qRightBase + d2 ≤ bufBase)
    (hs₂_buf0 : s₂.mem bufBase = 0)
    (hs₂_q : ∀ r < d2, s₂.mem (qRightBase + r) = symAt r)
    (hfit_one : Fits w 1) (hfit_buf : Fits w (bufBase + 2 ^ d2)) :
    iterationSafe expandStep ExpandStepSafe w ⟨qRightBase, bufBase⟩ d2 ⟨0, 1, 1⟩ s₂ ∧
      Memory.FramedTriple w s₂ (iterate expandStep ⟨qRightBase, bufBase⟩ d2 ⟨0, 1, 1⟩)
        (d2 + 2 * 2 ^ d2) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun st t =>
          t.frontier = s₂.frontier ∧
          st.len = (matchPrefix symAt d2).length ∧
          ∀ m (hm : m < (matchPrefix symAt d2).length),
            t.mem (bufBase + m) = (matchPrefix symAt d2)[m] := by
  have hiter := Memory.FramedTriple.iterate_sum (w := w)
    (body := expandStep) (safe := ExpandStepSafe)
    (d := (⟨qRightBase, bufBase⟩ : ExpandEnv)) (n := d2) (a₀ := (⟨0, 1, 1⟩ : ExpandState))
    (s := s₂) (S := Set.Ico bufBase (bufBase + 2 ^ d2))
    (Q := fun (st : ExpandState) (t : Memory.State) =>
      t.frontier = s₂.frontier ∧
      st.len = (matchPrefix symAt d2).length ∧
      ∀ m (hm : m < (matchPrefix symAt d2).length),
        t.mem (bufBase + m) = (matchPrefix symAt d2)[m])
    (cost := fun r => 1 + 2 * 2 ^ r)
    (fun (r : ℕ) (st : ExpandState) (t : Memory.State) =>
      st.idx = r ∧ st.len = (matchPrefix symAt r).length ∧ st.pow2 = 2 ^ r ∧
      t.frontier = s₂.frontier ∧
      ∀ m (hm : m < (matchPrefix symAt r).length), t.mem (bufBase + m) = (matchPrefix symAt r)[m])
    ⟨rfl, rfl, rfl, rfl, fun m hm => by
      have hm0 : m = 0 := by
        simp [matchPrefix] at hm
        omega
      subst hm0
      simpa [matchPrefix] using hs₂_buf0⟩
    (fun r hr st t ⟨hidx, hlen, hpow, ht_fr, ht_buf⟩ ⟨_, hframe⟩ => by
      rcases st with ⟨idx, len, pow2⟩
      dsimp only at hidx hlen hpow ⊢
      subst idx len pow2
      have hsym_mem : t.mem (qRightBase + r) = symAt r := by
        have := Nat.one_le_two_pow (n := d2)
        rw [hframe (qRightBase + r) (by omega) (by region_omega)]
        exact hs₂_q r hr
      obtain ⟨hsafe, hft⟩ := expandStep_spec symAt qRightBase bufBase d2 r hr t (by omega) hq_lt
        hsym_mem ht_buf hfit_one hfit_buf
      exact ⟨hsafe, hft.mono le_rfl fun _ _ ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, h4.trans ht_fr, h5⟩⟩)
    fun st t ⟨_, hlen, _, ht_fr, hbuf⟩ _ => ⟨ht_fr, hlen, hbuf⟩
  exact ⟨hiter.1, hiter.2.mono (sum_expand_cost_le d2) fun _ _ => id⟩

private theorem sumBuf_spec (db : List (List Bool)) (L : List ℕ) (hnd : L.Nodup)
    (P : List Bool → Prop) [DecidablePred P] (f : List Bool → ℕ)
    (bufBase rowBase boundR : ℕ) (hL_bound : ∀ b ∈ L, b < boundR) (hL_len : L.length ≤ boundR)
    {w : ℕ} (s₃ : Memory.State)
    (hfr_buf : bufBase + L.length ≤ s₃.frontier)
    (hfr_row : rowBase + boundR ≤ s₃.frontier)
    (hbuf : ∀ m (hm : m < L.length), s₃.mem (bufBase + m) = L[m])
    (hrow : ∀ b < boundR, s₃.mem (rowBase + b) = db.countP fun x => decide (P x ∧ f x = b))
    (hfit_buf : Fits w (bufBase + boundR)) (hfit_row : Fits w (rowBase + boundR))
    (hfit_db : Fits w db.length) :
    iterationSafe sumBufStep SumBufStepSafe w ⟨bufBase, rowBase⟩ L.length ⟨0, 0⟩ s₃ ∧
      Memory.FramedTriple w s₃ (iterate sumBufStep ⟨bufBase, rowBase⟩ L.length ⟨0, 0⟩)
        (2 * L.length) ∅ fun st t =>
          t = s₃ ∧ st.acc = db.countP fun x => decide (P x ∧ f x ∈ L) := by
  refine Memory.FramedTriple.iterate (w := w)
    (fun k st t => st.idx = k ∧ t = s₃ ∧
      st.acc = ((L.take k).map fun b => db.countP fun x => decide (P x ∧ f x = b)).sum)
    ⟨rfl, rfl, by simp⟩
    (fun k hk st t ⟨hidx, ht, hacc⟩ _ => ?_)
    fun st t ⟨_, ht, hacc⟩ _ =>
      ⟨ht, by rw [hacc, List.take_of_length_le le_rfl, sum_map_countP_eq db P f hnd]⟩
  subst t
  rcases st with ⟨idx, acc⟩
  dsimp only at hidx hacc ⊢
  subst idx
  have hbeta_eq : s₃.mem (bufBase + k) = L[k] := hbuf k hk
  have hbeta_lt : L[k] < boundR := hL_bound L[k] (List.getElem_mem hk)
  have hrow_eq : s₃.mem (rowBase + L[k]) =
      db.countP fun x => decide (P x ∧ f x = L[k]) := hrow L[k] hbeta_lt
  have hsum_next : acc + s₃.mem (rowBase + s₃.mem (bufBase + k)) =
      ((L.take (k + 1)).map fun b => db.countP fun x => decide (P x ∧ f x = b)).sum := by
    rw [hbeta_eq, hrow_eq, hacc, List.take_add_one, List.getElem?_eq_getElem hk,
      Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  have hsum_le : acc + s₃.mem (rowBase + s₃.mem (bufBase + k)) ≤ db.length := by
    rw [hsum_next, sum_map_countP_eq db P f hnd.take]
    exact List.countP_le_length
  have hfr_b : bufBase + k < s₃.frontier := by omega
  have hfr_r : rowBase + s₃.mem (bufBase + k) < s₃.frontier := by
    rw [hbeta_eq]
    omega
  have hsum_step : SumBufStepSafe w (⟨bufBase, rowBase⟩, ⟨k, acc⟩) s₃ := by
    constructor <;> dsimp only
    · exact hfit_buf.of_le (by omega)
    · exact hfit_row.of_le (by
        rw [hbeta_eq]
        omega)
    · exact hfit_buf.of_le (by omega)
    · exact hfit_db.of_le hsum_le
  refine ⟨hsum_step, ?_⟩
  unfold sumBufStep
  framed_triple

private theorem pmQueryStep_rowMem_eq (I : PartialMatchInstance)
    (d1 d2 baseG bufBase j : ℕ) (hj : j < I.queries.length) {t t₃ : Memory.State}
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ d2)
    (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hG_mem : ∀ idx < 3 ^ d1 * 2 ^ d2,
      t.mem (baseG + idx) = I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x))
    (hexp_frame : ∀ a < t.frontier, a ∉ Set.Ico bufBase (bufBase + 2 ^ d2) →
      t₃.mem a = Function.update t.mem bufBase 0 a) :
    ∀ b < 2 ^ d2,
      t₃.mem (baseG + packRadix 3 d1 (fun k => symCodeNat (I.queries[j].getD k .star)) * 2 ^ d2 +
        b) = I.db.countP fun x => decide (
          (∀ k < d1, symCodeNat (I.queries[j].getD k .star) = 2 ∨
            (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ∧
          packRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) = b) := by
  set ternU := packRadix 3 d1 (fun k => symCodeNat (I.queries[j].getD k .star))
  intro b hb
  have htern_lt : ternU < 3 ^ d1 := packRadix_lt _ fun k _ => symCodeNat_lt_three _
  have hidx_lt : ternU * 2 ^ d2 + b < 3 ^ d1 * 2 ^ d2 :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt htern_lt hb
  have h1 := hexp_frame (baseG + ternU * 2 ^ d2 + b) (by omega) (by region_omega)
  have h2 : Function.update t.mem bufBase 0 (baseG + ternU * 2 ^ d2 + b) =
      t.mem (baseG + (ternU * 2 ^ d2 + b)) := by
    rw [Function.update_of_ne (by omega), Nat.add_assoc]
  rw [h1, h2, hG_mem _ hidx_lt]
  exact List.countP_congr fun x _ => by
    simp only [decide_eq_true_eq]
    exact matchesSplitPass_full_iff I.queries[j] d1 d2 b hb x

private theorem pmQueryStep_spec (I : PartialMatchInstance)
    (d1 dataBase baseG bufBase outBase j : ℕ)
    (hd1_le : d1 ≤ pmEffectiveDim I) (hj : j < I.queries.length) {w : ℕ} (t : Memory.State)
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1))
    (hout_eq : outBase = bufBase + 2 ^ (pmEffectiveDim I - d1))
    (ht_fr : t.frontier = outBase + (I.queries.length + 1))
    (ht_out0 : t.mem outBase = I.queries.length)
    (ht_prev : ∀ r < j, t.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0)
    (hq_lt_G : dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I ≤ baseG)
    (hq_mem : ∀ k < pmEffectiveDim I,
      t.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hG_mem : ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1),
      t.mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x))
    (hfit_3 : Fits w 3) (hfit_out : Fits w (outBase + (I.queries.length + 1)))
    (hfit_db : Fits w I.db.length) :
    PMQueryBodySafe w
      (⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase + I.db.length * pmEffectiveDim I,
        2 ^ (pmEffectiveDim I - d1), baseG, bufBase, outBase⟩, j) t ∧
      Memory.FramedTriple w t
        (pmQueryBody (⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1,
          dataBase + I.db.length * pmEffectiveDim I, 2 ^ (pmEffectiveDim I - d1),
          baseG, bufBase, outBase⟩, j))
        (4 * (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - d1) + 1))
        (Set.Ico bufBase (bufBase + 2 ^ (pmEffectiveDim I - d1)) ∪
          Set.Ico (outBase + 1) (outBase + 1 + I.queries.length))
        fun () t' => t'.frontier = t.frontier ∧
          t'.mem outBase = I.queries.length ∧
          ∀ r < j + 1, t'.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0 := by
  set d := pmEffectiveDim I
  set d2 := d - d1
  set qDataBase := dataBase + I.db.length * d
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  have hp3_le : 3 ^ d1 ≤ 3 ^ d1 * 2 ^ d2 := Nat.le_mul_of_pos_right _ hp2_pos
  have hd_eq : d1 + d2 = d := Nat.add_sub_of_le hd1_le
  -- Phase 1: pack the left `d1` ternary query symbols to locate `rowBase`.
  let qVecBase := qDataBase + j * d
  have hq_end : qVecBase + d ≤ baseG := by
    have hmul := Nat.add_mul I.db.length I.queries.length d
    have : (j + 1) * d ≤ I.queries.length * d := Nat.mul_le_mul_right _ hj
    dsimp [qVecBase, qDataBase]
    linarith
  let ternU := packRadix 3 d1 (fun k => symCodeNat (I.queries[j].getD k .star))
  obtain ⟨hr_safe, hr_ft', hr_res, hr_st⟩ := radixEncode_from_mem (w := w) (mult := 3)
    (len := d1) (base := qVecBase) (fun k => symCodeNat (I.queries[j].getD k .star)) t (by omega)
    (by omega) (fun k hk => hq_mem k (by omega))
    (fun _ _ => symCodeNat_lt_three _) (by fits) (by fits)
  have htern_lt : ternU < 3 ^ d1 := packRadix_lt _ fun k _ => symCodeNat_lt_three _
  let rowBase := baseG + ternU * 2 ^ d2
  have hrow_end : baseG + ternU * 2 ^ d2 + 2 ^ d2 ≤ bufBase := by
    have h1 : (ternU + 1) * 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ htern_lt
    rw [Nat.succ_mul] at h1
    omega
  -- Phase 2: expand the right `d2` query symbols into the scratch buffer at `bufBase`.
  let t₂ : Memory.State := ⟨Function.update t.mem bufBase 0, t.frontier⟩
  let symRight : ℕ → ℕ := fun r => symCodeNat (I.queries[j].getD (d1 + r) .star)
  obtain ⟨hexp_safe, hexp_ft⟩ := pmExpand_spec (w := w) symRight (qVecBase + d1) bufBase d2 t₂
    (by region_omega) (by region_omega) (Function.update_self _ _ _)
    (fun r hr => by
      dsimp [t₂]
      rw [Function.update_of_ne (by region_omega), Nat.add_assoc]
      exact hq_mem (d1 + r) (by omega))
    (by fits) (by fits)
  obtain ⟨expSt, t₃, hexp_res, hexp_st, hexp_eq, hexp_mod, hfr3, hexp_len, hexp_buf⟩ :=
    hexp_ft.exists_eq
  -- Phase 3: sum the `rowBase` entries indexed by the expanded suffixes and write output cell `j`.
  have hrow_t₃ := pmQueryStep_rowMem_eq I d1 d2 baseG bufBase j hj hbuf_eq
    (by wram_omega) hG_mem hexp_mod.2
  obtain ⟨hsum_safe, hsum_ft⟩ := sumBuf_spec I.db (matchPrefix symRight d2)
    (nodup_matchPrefix symRight d2) _ _ bufBase rowBase (2 ^ d2)
    (fun _ hb => lt_two_pow_of_mem_matchPrefix hb) (length_matchPrefix_le symRight d2) t₃
    (by wram_omega [length_matchPrefix_le symRight d2]) (by wram_omega)
    hexp_buf hrow_t₃ (by fits) (by fits) hfit_db
  have hsum_safe' := hexp_len.symm ▸ hsum_safe
  have hsum_ft' := hexp_len.symm ▸ hsum_ft
  obtain ⟨sumSt, t₄, -, -, hsum_eq, -, ht₄_eq, hsum_acc⟩ := hsum_ft'.exists_eq
  subst t₄
  have hlen_le_pow : expSt.len ≤ 2 ^ d2 := hexp_len ▸ length_matchPrefix_le symRight d2
  have hcnt_le : sumSt.acc ≤ I.db.length := hsum_acc ▸ List.countP_le_length
  refine ⟨by
    constructor
    all_goals dsimp -failIfUnchanged only [pmQueryS3, pmQueryExpSt, pmQueryS2, pmQueryS1,
      pmQueryTernU]
    all_goals try rw [hr_res]
    all_goals try rw [hr_st]
    all_goals try rw [hexp_res]
    all_goals try rw [hexp_st]
    all_goals
      first
      | exact hfit_3 | exact hr_safe | exact hexp_safe | exact hsum_safe' | fits, ?_⟩
  unfold pmQueryBody
  simp only [pure_bind]
  framed_walk
  refine ⟨hfr3, ?_, fun r hr => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega),
      hexp_mod.2 outBase (by region_omega) (by region_omega)]
    exact (Function.update_of_ne (by omega) _ _).trans ht_out0
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · rw [Function.update_of_ne (by omega),
        hexp_mod.2 (outBase + 1 + r) (by region_omega) (by region_omega)]
      exact (Function.update_of_ne (by omega) _ _).trans (ht_prev r hlt)
    · rw [Function.update_self, hsum_acc,
        splitMatch_countP_eq_sharpPartialMatch I hd1_le hj]

/-- Correctness and cost specification for the full query loop `forRangeProg pmQueryBody`. -/
theorem pmQuery_spec (I : PartialMatchInstance) (d1 dataBase baseG bufBase outBase : ℕ)
    (hd1_le : d1 ≤ pmEffectiveDim I) {w : ℕ} (s₈ : Memory.State)
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1))
    (hout_eq : outBase = bufBase + 2 ^ (pmEffectiveDim I - d1))
    (hs₈_fr : s₈.frontier = outBase + (I.queries.length + 1))
    (hs₈_out0 : s₈.mem outBase = I.queries.length)
    (hq_lt_G : dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I ≤ baseG)
    (hs₈_memQ : ∀ j (hj : j < I.queries.length), ∀ k < pmEffectiveDim I,
      s₈.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hs₈_G : ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1),
      s₈.mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x))
    (hfit_3 : Fits w 3) (hfit_out : Fits w (outBase + (I.queries.length + 1)))
    (hfit_db : Fits w I.db.length) :
    forRangeSafe pmQueryBody PMQueryBodySafe w
      ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase + I.db.length * pmEffectiveDim I,
        2 ^ (pmEffectiveDim I - d1), baseG, bufBase, outBase⟩ I.queries.length s₈ ∧
      Memory.FramedTriple w s₈
        (forRangeProg pmQueryBody
          ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase + I.db.length * pmEffectiveDim I,
            2 ^ (pmEffectiveDim I - d1), baseG, bufBase, outBase⟩ I.queries.length)
        ((4 * (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - d1) + 1)) * I.queries.length)
        (Set.Ico bufBase (bufBase + 2 ^ (pmEffectiveDim I - d1)) ∪
          Set.Ico (outBase + 1) (outBase + 1 + I.queries.length))
        fun _ t =>
          t.mem outBase = I.queries.length ∧
          ∀ j < I.queries.length, t.mem (outBase + 1 + j) = (sharpPartialMatch I).getD j 0 := by
  set d := pmEffectiveDim I
  set d2 := d - d1
  set qDataBase := dataBase + I.db.length * d
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  refine forRangeProg_framed (c := 4 * (d + 2 ^ d2 + 1))
    (fun j t => t.frontier = s₈.frontier ∧ t.mem outBase = I.queries.length ∧
      ∀ r < j, t.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0)
    ⟨rfl, hs₈_out0, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    (fun j hj t ⟨ht_fr, ht_out0, ht_prev⟩ ⟨_, hframe⟩ => by
      have hmul_split : (I.db.length + I.queries.length) * d =
          I.db.length * d + I.queries.length * d := Nat.add_mul _ _ _
      have hq_mem : ∀ k < d,
          t.mem (qDataBase + j * d + k) = symCodeNat (I.queries[j].getD k .star) := fun k hk => by
        have hlt_G : qDataBase + j * d + k < baseG := by
          have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hk
          omega
        rw [hframe (qDataBase + j * d + k) (by omega) (by
          simp only [Set.mem_union, Set.mem_Ico]
          omega)]
        exact hs₈_memQ j hj k hk
      have hG_mem : ∀ idx < 3 ^ d1 * 2 ^ d2,
          t.mem (baseG + idx) = I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x) :=
        fun idx hidx => by
          rw [hframe (baseG + idx) (by omega) (by
            simp only [Set.mem_union, Set.mem_Ico]
            omega)]
          exact hs₈_G idx hidx
      obtain ⟨hs, hft⟩ := pmQueryStep_spec I d1 dataBase baseG bufBase outBase j hd1_le hj t
        hbuf_eq hout_eq (ht_fr.trans hs₈_fr) ht_out0 ht_prev hq_lt_G hq_mem hG_mem
        hfit_3 hfit_out hfit_db
      exact ⟨hs, hft.mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1.trans ht_fr, h2⟩⟩)
    fun t ⟨_, ht_out0, ht_prev⟩ _ => ⟨ht_out0, ht_prev⟩

end Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal
