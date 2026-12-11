/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeWhile

/-!
# Shirshov `ℓ`-Divided Words and Zero-Headed Prefix-Free Token Alphabet

Strictly zero-`Real`, zero-`Complex`, and completely computable definitions for Shirshov's (1957)
`ℓ`-divided words, decidability of `IsShirshovDivided`, the primitive-recursive unavoidability
bound `shirshovThreshold`, and the prefix-free zero-headed token alphabet (`ShirshovTok`) used to
promote `(ℓ' + 1)`-divided token words to `(ℓ' + 2)`-divided words over `Fin (k' + 2)`.

## Main definitions

* `Cslib.Combinatorics.Words.IsShirshovDivided`: Shirshov's `ℓ`-divided word predicate.
* `Cslib.Combinatorics.Words.instDecidableIsShirshovDivided`: computable decidability instance.
* `Cslib.Combinatorics.Words.shirshovStep`, `Cslib.Combinatorics.Words.shirshovThreshold`:
  explicit primitive-recursive Shirshov unavoidability threshold.
* `Cslib.Combinatorics.Words.ShirshovTok`, `Cslib.Combinatorics.Words.decTok`: zero-headed token
  alphabet `0^{e+1} y` (`1 ≤ e + 1 ≤ p - 1`, `1 ≤ |y| ≤ d - 1`) ordered by sentinel key
  `decTok tok ++ [0]`.

## Main results

* `Cslib.Combinatorics.Words.card_shirshovTok`: exact cardinality
  `(p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r`.
* `Cslib.Combinatorics.Words.shirshov_promote_divided`: if a token word `W` is `(ℓ' + 1)`-divided,
  then `W.flatMap decTok ++ [0]` is `(ℓ' + 2)`-divided over `Fin (k' + 2)`.
* `Cslib.Combinatorics.Words.shirshov_tokenize`: every word bounded in zero-runs (`≤ p - 1`) and
  positive-runs (`≤ d - 1`), starting with `0` and ending with a positive letter, factors into
  `Z.flatMap decTok`.

## Implementation notes

* Ordering `ShirshovTok` via the prefix-free sentinel key `tokKey tok = decTok tok ++ [0]` ensures
  that lexicographic comparisons of distinct tokens resolve strictly before the end of either key
  (`tokKey_not_prefix_of_ne`), which in turn makes block-permutation promotion
  (`shirshov_promote_divided`) split cleanly on whether the trailing `[0]` block moves.

## References

* A. I. Shirshov, *On certain nonassociative nil-rings and algebraic algebras*, *Mat. Sb.* 41(83)
  / *On rings with identity relations*, *Mat. Sb.* 43(85) (1957)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

open scoped BigOperators

universe u

section DividedWords

variable {α β : Type u}

/-- A word `w : List α` is **`ℓ`-divided** in the sense of Shirshov (1957) if it splits into `ℓ`
nonempty blocks `vs : Fin ℓ → List α` such that `w` is strictly lexicographically greater than
every nontrivial block permutation `(List.ofFn (vs ∘ σ)).flatten` (`σ ≠ 1`). -/
@[expose] def IsShirshovDivided [LinearOrder α] (ℓ : ℕ) (w : List α) : Prop :=
  ∃ vs : Fin ℓ → List α,
    (∀ i : Fin ℓ, vs i ≠ []) ∧
      w = (List.ofFn vs).flatten ∧
      ∀ σ : Equiv.Perm (Fin ℓ), σ ≠ 1 → List.Lex (· < ·) ((List.ofFn (vs ∘ σ)).flatten) w

/-- Computable decidability of `IsShirshovDivided`. -/
instance instDecidableIsShirshovDivided [LinearOrder α] (ℓ : ℕ) (w : List α) :
    Decidable (IsShirshovDivided ℓ w) := by
  match ℓ with
  | 0 =>
    exact decidable_of_iff (w = [])
      ⟨fun hw => ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hw], fun σ hσ =>
          absurd (Subsingleton.elim σ 1) hσ⟩,
       fun ⟨vs, _, hflat, _⟩ => by simpa [List.ofFn_zero] using hflat⟩
  | 1 =>
    exact decidable_of_iff (w ≠ [])
      ⟨fun hw => ⟨fun _ => w, fun _ => hw, by simp, fun σ hσ =>
          absurd (Subsingleton.elim σ 1) hσ⟩,
       fun ⟨vs, hne, hflat, _⟩ => by simpa [hflat] using hne 0⟩
  | ℓ' + 2 =>
    if hw : ℓ' + 2 ≤ w.length then
      -- Parametrize splits of `w` into `ℓ' + 2` nonempty blocks by strictly increasing cut indices.
      let cutP (c : Fin (ℓ' + 1) → Fin (w.length - 1)) (i : Fin (ℓ' + 2)) : List α :=
        let lo : ℕ := if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val
        let hi : ℕ := if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length
        (w.drop lo).take (hi - lo)
      refine decidable_of_iff
        (∃ c : Fin (ℓ' + 1) → Fin (w.length - 1),
          (∀ i j : Fin (ℓ' + 1), i < j → c i < c j) ∧
          ∀ σ : Equiv.Perm (Fin (ℓ' + 2)), σ ≠ 1 →
            List.Lex (· < ·) ((List.ofFn (cutP c ∘ σ)).flatten) w) ?_
      constructor
      · rintro ⟨c, hc, hlex⟩
        have hlo_lt_hi : ∀ i : Fin (ℓ' + 2),
            (if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val) <
            (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length) := by
          intro i
          by_cases h0 : i.val = 0
          · have h1 : 0 + 1 < ℓ' + 2 := by omega
            simp only [h0, h1, ↓reduceDIte]
            omega
          · by_cases h1 : i.val + 1 < ℓ' + 2
            · simp only [h0, h1, ↓reduceDIte]
              have hlt : (⟨i.val - 1, by omega⟩ : Fin (ℓ' + 1)) < ⟨i.val, by omega⟩ :=
                Fin.lt_def.mpr (by dsimp only; omega)
              exact Nat.add_lt_add_left (hc _ _ hlt) 1
            · simp only [h0, h1, ↓reduceDIte]
              have := (c ⟨i.val - 1, by omega⟩).isLt
              omega
        have hhi_le : ∀ i : Fin (ℓ' + 2),
            (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length) ≤
              w.length := by
          intro i
          split_ifs with h1
          · have := (c ⟨i.val, by omega⟩).isLt
            omega
          · exact le_rfl
        have hne : ∀ i : Fin (ℓ' + 2), cutP c i ≠ [] := fun i heq => by
          have hlen := congrArg List.length heq
          dsimp only [cutP] at hlen
          simp only [List.length_take, List.length_drop, List.length_nil] at hlen
          have h1 := hlo_lt_hi i
          have h2 := hhi_le i
          omega
        have hflat : (List.ofFn (cutP c)).flatten = w := by
          have hpref : ∀ m : ℕ, (hm : m ≤ ℓ' + 2) →
              ((List.ofFn (cutP c)).take m).flatten =
                w.take (if h : m = 0 then 0
                  else if h' : m < ℓ' + 2 then 1 + (c ⟨m - 1, by omega⟩).val else w.length) := by
            intro m
            induction m with
            | zero =>
              intro _
              simp
            | succ m ih =>
              intro hm
              have htake_succ : (List.ofFn (cutP c)).take (m + 1) =
                  (List.ofFn (cutP c)).take m ++ [cutP c ⟨m, by omega⟩] := by
                rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; omega),
                  List.getElem_ofFn]
              rw [htake_succ, List.flatten_append, List.flatten_singleton, ih (by omega)]
              set lo := if h : m = 0 then 0 else 1 + (c ⟨m - 1, by omega⟩).val
              set hi := if h : m + 1 < ℓ' + 2 then 1 + (c ⟨m, by omega⟩).val else w.length
              have h1 : (if h : m = 0 then 0
                  else if h' : m < ℓ' + 2 then 1 + (c ⟨m - 1, by omega⟩).val
                  else w.length) = lo := by
                dsimp only [lo]
                split_ifs with h0 h'
                · rfl
                · rfl
                · omega
              have h2 : (if h : m + 1 = 0 then 0
                  else if h' : m + 1 < ℓ' + 2 then 1 + (c ⟨m + 1 - 1, by omega⟩).val
                  else w.length) = hi := by
                dsimp only [hi]
                have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
                simp only [hne0, ↓reduceDIte]
                split_ifs with hlt
                · congr 2
                · rfl
              rw [h1, h2]
              have hlt : lo < hi := hlo_lt_hi ⟨m, by omega⟩
              have hpiece : cutP c ⟨m, by omega⟩ = (w.drop lo).take (hi - lo) := rfl
              rw [hpiece]
              have hsplit : w.take hi = w.take lo ++ (w.drop lo).take (hi - lo) := by
                have : hi = lo + (hi - lo) := by omega
                conv_lhs => rw [this, List.take_add]
              exact hsplit.symm
          have hfull := hpref (ℓ' + 2) le_rfl
          rw [List.take_of_length_le (by rw [List.length_ofFn])] at hfull
          rw [hfull]
          have hnot0 : ℓ' + 2 ≠ 0 := by omega
          simp only [hnot0, lt_irrefl, ↓reduceDIte, List.take_length]
        exact ⟨cutP c, hne, hflat.symm, hlex⟩
      · -- Conversely, recover strictly increasing cut indices from cumulative block lengths.
        rintro ⟨vs, hne, hflat, hlex⟩
        have hlen_pos : ∀ i : Fin (ℓ' + 2), 1 ≤ (vs i).length := fun i =>
          Nat.pos_of_ne_zero fun h => hne i (List.eq_nil_of_length_eq_zero h)
        let psum : ℕ → ℕ := fun m => ((List.ofFn vs).take m).flatten.length
        have hpsum_zero : psum 0 = 0 := rfl
        have hpsum_succ : ∀ m : ℕ, (hm : m < ℓ' + 2) →
            psum (m + 1) = psum m + (vs ⟨m, hm⟩).length := fun m hm => by
          dsimp only [psum]
          rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hm),
            List.getElem_ofFn, List.flatten_append, List.flatten_singleton, List.length_append]
        have hpsum_full : psum (ℓ' + 2) = w.length := by
          dsimp only [psum]
          rw [List.take_of_length_le (by rw [List.length_ofFn]), hflat]
        have hpsum_strict : ∀ b : ℕ, b ≤ ℓ' + 2 → ∀ a : ℕ, a < b → psum a < psum b := by
          intro b
          induction b with
          | zero =>
            intro _ a ha
            omega
          | succ m ih =>
            intro hm a ha
            have hs := hpsum_succ m (by omega)
            have hp := hlen_pos ⟨m, by omega⟩
            by_cases ham : a = m
            · subst ham
              omega
            · have := ih (by omega) a (by omega)
              omega
        let c : Fin (ℓ' + 1) → Fin (w.length - 1) := fun j =>
          ⟨psum (j.val + 1) - 1, by
            have h1 := hpsum_strict (j.val + 1) (by omega) 0 (by omega)
            have h2 := hpsum_strict (ℓ' + 2) le_rfl (j.val + 1) (by omega)
            rw [hpsum_zero] at h1
            rw [hpsum_full] at h2
            omega⟩
        have hc_strict : ∀ i j : Fin (ℓ' + 1), i < j → c i < c j := fun i j hij => by
          have h1 := hpsum_strict (j.val + 1) (by omega) (i.val + 1) (Nat.add_lt_add_right hij 1)
          have h0 := hpsum_strict (i.val + 1) (by omega) 0 (by omega)
          rw [hpsum_zero] at h0
          exact Fin.lt_def.mpr (by dsimp only [c]; omega)
        have hcut_eq : cutP c = vs := by
          funext i
          have hlo_eq : (if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val) =
              psum i.val := by
            split_ifs with h0
            · rw [h0, hpsum_zero]
            · have hp0 := hpsum_strict i.val (by omega) 0 (by omega)
              rw [hpsum_zero] at hp0
              dsimp only [c]
              have hsub : i.val - 1 + 1 = i.val := by omega
              rw [hsub]
              omega
          have hhi_eq : (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val
              else w.length) = psum (i.val + 1) := by
            split_ifs with h1
            · have hp0 := hpsum_strict (i.val + 1) (by omega) 0 (by omega)
              rw [hpsum_zero] at hp0
              dsimp only [c]
              omega
            · have hi_eq : i.val + 1 = ℓ' + 2 := by omega
              rw [hi_eq, hpsum_full]
          dsimp only [cutP]
          rw [hlo_eq, hhi_eq, hpsum_succ i.val i.isLt, Nat.add_sub_cancel_left]
          have hw_split : w = ((List.ofFn vs).take i.val).flatten ++ vs i ++
              ((List.ofFn vs).drop (i.val + 1)).flatten := by
            have h1 : List.ofFn vs = (List.ofFn vs).take i.val ++ [vs i] ++
                (List.ofFn vs).drop (i.val + 1) := by
              have h2 := List.take_append_drop i.val (List.ofFn vs)
              have h3 : (List.ofFn vs).drop i.val = vs i :: (List.ofFn vs).drop (i.val + 1) := by
                rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact i.isLt),
                  List.getElem_ofFn]
              conv_lhs => rw [← h2, h3]
              simp only [List.append_assoc, List.singleton_append]
            conv_lhs => rw [hflat, h1, List.flatten_append, List.flatten_append,
              List.flatten_singleton]
          conv_lhs => rw [hw_split]
          dsimp only [psum]
          rw [List.append_assoc, List.drop_left, List.take_left]
        exact ⟨c, hc_strict, hcut_eq ▸ hlex⟩
    else
      refine isFalse ?_
      rintro ⟨vs, hne, rfl, _⟩
      have hlen_ge : ∀ (n : ℕ) (f : Fin n → List α), (∀ i, f i ≠ []) →
          n ≤ ((List.ofFn f).flatten).length := by
        intro n
        induction n with
        | zero =>
          intro _ _
          exact Nat.zero_le _
        | succ n ih =>
          intro f hf
          rw [List.ofFn_succ, List.flatten_cons, List.length_append]
          have h0 : 1 ≤ (f 0).length :=
            Nat.pos_of_ne_zero fun h => hf 0 (List.eq_nil_of_length_eq_zero h)
          have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
          omega
      have := hlen_ge (ℓ' + 2) vs hne
      omega

private theorem list_flatMap_flatten (f : α → List β) (L : List (List α)) :
    L.flatten.flatMap f = (L.map (List.flatMap f)).flatten := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [List.flatten_cons, List.flatMap_append, List.map_cons, ih]

private theorem list_lex_map_strictMono [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {u v : List α} (h : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (u.map f) (v.map f) := by
  induction h with
  | nil => exact List.Lex.nil
  | rel hab => exact List.Lex.rel (hf hab)
  | cons _ ih => exact List.Lex.cons ih

/-- Strictly monotone letter maps preserve Shirshov `ℓ`-divided words. -/
theorem isShirshovDivided_map_strictMono [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {ℓ : ℕ} {v : List α} (hv : IsShirshovDivided ℓ v) :
    IsShirshovDivided ℓ (v.map f) := by
  rcases hv with ⟨vs, hne, rfl, hlex⟩
  refine ⟨fun i => (vs i).map f, fun i h => hne i (List.map_eq_nil_iff.mp h), ?_, fun σ hσ => ?_⟩
  · rw [List.map_flatten, List.map_ofFn]
    rfl
  · have h1 := list_lex_map_strictMono hf (hlex σ hσ)
    simpa only [List.map_flatten, List.map_ofFn, Function.comp_def] using h1

private theorem list_lex_append_right_of_mismatch [LinearOrder α]
    {u v : List α} (h : List.Lex (· < ·) u v) (hnp : ¬ (u <+: v)) (s t : List α) :
    List.Lex (· < ·) (u ++ s) (v ++ t) := by
  induction h with
  | nil => exact absurd List.nil_prefix hnp
  | rel hab => exact List.Lex.rel hab
  | @cons a u' v' _ ih =>
    exact List.Lex.cons (ih fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

private theorem list_lex_cancel_left [LinearOrder α] {A B C : List α}
    (h : A ++ B ≤ A ++ C) : B ≤ C := by
  induction A with
  | nil => exact h
  | cons a u ih =>
    rcases lt_or_eq_of_le h with hlt | heq
    · cases hlt with
      | rel ha => exact absurd ha (lt_irrefl a)
      | cons h' => exact ih (le_of_lt h')
    · exact ih (le_of_eq (List.cons.inj heq).right)

private theorem list_lex_left_of_append_lt [LinearOrder α] {A B C : List α}
    (hnp : ¬ (A <+: C)) (hlt : List.Lex (· < ·) (A ++ B) C) : List.Lex (· < ·) A C := by
  induction A generalizing C with
  | nil => exact absurd List.nil_prefix hnp
  | cons a u ih =>
    cases C with
    | nil => cases hlt
    | cons b w' =>
      cases hlt with
      | rel hab => exact List.Lex.rel hab
      | cons h' =>
        exact List.Lex.cons (ih (fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) h')

end DividedWords

/-! ### Shirshov Threshold Recurrence -/

/-- Primitive-recursive inner step for `shirshovThreshold`, recursing lexicographically on
`(ℓ - 1, k - 1)` via the prefix-free zero-headed token alphabet of cardinality
`K = (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k - 1) ^ r`. -/
@[expose] def shirshovStep (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | ℓ' + 1, k' =>
    let prev := shirshovStep p ℓ'
    Nat.rec p (fun k'' d =>
      let K := (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k'' + 1) ^ r
      let t := prev (K - 1)
      2 * d + (p + d) * t + p) k'

/-- Explicit computable Shirshov unavoidability threshold for alphabet size `k`, power exponent `p`,
and division order `ℓ` (equals `1` for `p ≤ 1` or `ℓ ≤ 1`, `p` for `k = 1`, `10` for `(2, 2, 2)`,
`14` for `(2, 2, 3)`, `15` for `(2, 3, 2)`, and `34` for `(3, 2, 2)`). -/
@[expose] def shirshovThreshold (k p ℓ : ℕ) : ℕ :=
  if p ≤ 1 ∨ ℓ ≤ 1 then 1 else shirshovStep p (ℓ - 1) (k - 1)

/-- Positivity of `shirshovStep` whenever `p ≥ 1`. -/
theorem shirshovStep_ge_one (p ℓ' k' : ℕ) (hp : 1 ≤ p) : 1 ≤ shirshovStep p ℓ' k' := by
  cases ℓ' with
  | zero => exact le_rfl
  | succ ℓ'' =>
    cases k' with
    | zero => exact hp
    | succ k'' =>
      change 1 ≤ 2 * _ + _ + p
      omega

/-- Lower bound `p ≤ shirshovStep p (ℓ' + 1) k'` for all `ℓ', k'`. -/
theorem shirshovStep_ge_p (p ℓ' k' : ℕ) : p ≤ shirshovStep p (ℓ' + 1) k' := by
  cases k' with
  | zero => exact le_rfl
  | succ k'' =>
    change p ≤ 2 * _ + _ + p
    omega

/-! ### Prefix-Free Zero-Headed Token Alphabet -/

private theorem map_ofFn_succ_eq_cons {r k' : ℕ} (y : Fin (r + 1) → Fin (k' + 1)) :
    (List.ofFn y).map Fin.succ =
      Fin.succ (y ⟨0, Nat.zero_lt_succ r⟩) :: ((List.ofFn y).map Fin.succ).tail := by
  rw [List.ofFn_succ, List.map_cons, List.tail_cons]
  rfl

/-- A token in Shirshov's alphabet reduction: `e + 1` leading zeros (`1 ≤ e + 1 ≤ p - 1`) followed
by `r + 1` positive letters `y` (`1 ≤ r + 1 ≤ d - 1`) over `Fin (k' + 1)`. -/
structure ShirshovTok (p d k' : ℕ) where
  /-- One less than the length of the leading run of `0`s. -/
  e : Fin (p - 1)
  /-- One less than the length of the trailing run of positive letters. -/
  r : Fin (d - 1)
  /-- Positive letters (shifted by `Fin.succ` upon decoding). -/
  y : Fin (r.val + 1) → Fin (k' + 1)
  deriving DecidableEq

/-- Equivalence packaging a `ShirshovTok` as a triple `(e, ⟨r, y⟩)`. -/
@[expose] def shirshovTokEquiv (p d k' : ℕ) :
    ShirshovTok p d k' ≃ Fin (p - 1) × Σ r : Fin (d - 1), (Fin (r.val + 1) → Fin (k' + 1)) where
  toFun tok := (tok.e, ⟨tok.r, tok.y⟩)
  invFun x := ⟨x.fst, x.snd.fst, x.snd.snd⟩
  left_inv tok := by
    cases tok
    rfl
  right_inv x := by
    rcases x with ⟨e, ⟨r, y⟩⟩
    rfl

/-- Computable `Fintype` instance on `ShirshovTok p d k'`. -/
instance instFintypeShirshovTok (p d k' : ℕ) : Fintype (ShirshovTok p d k') :=
  Fintype.ofEquiv _ (shirshovTokEquiv p d k').symm

/-- Exact cardinality of the Shirshov token alphabet `ShirshovTok p d k'`. -/
theorem card_shirshovTok (p d k' : ℕ) :
    Fintype.card (ShirshovTok p d k') = (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r := by
  rw [Fintype.card_congr (shirshovTokEquiv p d k'), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fun, Fintype.card_fin]
  refine Finset.sum_bij (fun (r : Fin (d - 1)) _ => r.val + 1) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩
  · intro r₁ _ r₂ _ h
    exact Fin.ext (by omega)
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _
    rfl

/-- Decode a Shirshov token to its word `0^{e+1} ++ y.map Fin.succ` over `Fin (k' + 2)`. -/
@[expose] def decTok {p d k' : ℕ} (tok : ShirshovTok p d k') : List (Fin (k' + 2)) :=
  List.replicate (tok.e.val + 1) 0 ++ (List.ofFn tok.y).map Fin.succ

/-- Prefix-free sentinel key `decTok tok ++ [0]` used to linearly order `ShirshovTok`. -/
@[expose] def tokKey {p d k' : ℕ} (tok : ShirshovTok p d k') : List (Fin (k' + 2)) :=
  decTok tok ++ [0]

/-- Length of a decoded Shirshov token. -/
theorem decTok_length {p d k' : ℕ} (tok : ShirshovTok p d k') :
    (decTok tok).length = tok.e.val + 1 + (tok.r.val + 1) := by
  simp [decTok]

/-- Every decoded Shirshov token begins with `0`. -/
theorem decTok_head_zero {p d k' : ℕ} (tok : ShirshovTok p d k') :
    ∃ rest, decTok tok = 0 :: rest :=
  ⟨List.replicate tok.e.val 0 ++ (List.ofFn tok.y).map Fin.succ, by
    simp [decTok, List.replicate_succ]⟩

private theorem tokKey_not_prefix_of_ne {p d k' : ℕ} {t₁ t₂ : ShirshovTok p d k'}
    (hne : t₁ ≠ t₂) : ¬ (tokKey t₁ <+: tokKey t₂) := by
  rintro ⟨suf, hsuf⟩
  have hkey_len : ∀ t : ShirshovTok p d k',
      (tokKey t).length = t.e.val + 1 + (t.r.val + 1) + 1 := fun t => by
    simp [tokKey, decTok]
    omega
  have hget : ∀ (j : ℕ), j < (tokKey t₁).length → (tokKey t₁)[j]? = (tokKey t₂)[j]? :=
    fun j hj => by rw [← hsuf, List.getElem?_append_left hj]
  have hzero_get : ∀ (t : ShirshovTok p d k') (j : ℕ), j < t.e.val + 1 →
      (tokKey t)[j]? = some 0 := fun t j hj => by
    have hlt : j < (List.replicate (t.e.val + 1) (0 : Fin (k' + 2))).length := by
      simp
      omega
    simp only [tokKey, decTok, List.append_assoc, List.getElem?_append_left hlt,
      List.getElem?_replicate, hj, ↓reduceIte]
  have hpos_get : ∀ (t : ShirshovTok p d k') (j : ℕ) (hj : j < t.r.val + 1),
      (tokKey t)[t.e.val + 1 + j]? = some (Fin.succ (t.y ⟨j, hj⟩)) := fun t j hj => by
    have hle : (List.replicate (t.e.val + 1) (0 : Fin (k' + 2))).length ≤ t.e.val + 1 + j := by
      simp
    have hlt : j < ((List.ofFn t.y).map Fin.succ).length := by
      simp
      omega
    unfold tokKey decTok
    rw [List.append_assoc, List.getElem?_append_right hle, List.length_replicate,
      Nat.add_sub_cancel_left, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
      List.getElem_map, List.getElem_ofFn]
  have hend_get : ∀ t : ShirshovTok p d k',
      (tokKey t)[t.e.val + 1 + (t.r.val + 1)]? = some 0 := fun t => by
    have hle : (decTok t).length ≤ t.e.val + 1 + (t.r.val + 1) := by rw [decTok_length]
    simp only [tokKey, List.getElem?_append_right hle, decTok_length, Nat.sub_self,
      List.getElem?_cons_zero]
  -- Match zero-run lengths, then positive-run lengths, then the positive letters pointwise.
  have he_eq : t₁.e = t₂.e := by
    apply Fin.ext
    rcases lt_trichotomy t₁.e.val t₂.e.val with hlt | heq | hgt
    · have h1 := hget (t₁.e.val + 1 + 0) (by rw [hkey_len]; omega)
      have h2 := hpos_get t₁ 0 (by omega)
      have h3 := hzero_get t₂ (t₁.e.val + 1 + 0) (by omega)
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1) (Fin.succ_ne_zero _)
    · exact heq
    · have h1 := hget (t₂.e.val + 1 + 0) (by rw [hkey_len]; omega)
      have h2 := hzero_get t₁ (t₂.e.val + 1 + 0) (by omega)
      have h3 := hpos_get t₂ 0 (by omega)
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1).symm (Fin.succ_ne_zero _)
  have hr_eq : t₁.r = t₂.r := by
    apply Fin.ext
    rcases lt_trichotomy t₁.r.val t₂.r.val with hlt | heq | hgt
    · have h1 := hget (t₁.e.val + 1 + (t₁.r.val + 1)) (by rw [hkey_len]; omega)
      have h2 := hend_get t₁
      have h3 := hpos_get t₂ (t₁.r.val + 1) (by omega)
      rw [← he_eq] at h3
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1).symm (Fin.succ_ne_zero _)
    · exact heq
    · have h1 := hget (t₂.e.val + 1 + (t₂.r.val + 1)) (by rw [hkey_len, he_eq]; omega)
      have h2 := hpos_get t₁ (t₂.r.val + 1) (by omega)
      have h3 := hend_get t₂
      rw [he_eq] at h2
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1) (Fin.succ_ne_zero _)
  apply hne
  cases t₁ with | mk e₁ r₁ y₁ =>
  cases t₂ with | mk e₂ r₂ y₂ =>
  dsimp only at he_eq hr_eq
  subst he_eq
  subst hr_eq
  congr 1
  funext j
  have h1 := hget (e₁.val + 1 + j.val) (by rw [hkey_len]; dsimp only; have := j.isLt; omega)
  have h2 := hpos_get ⟨e₁, r₁, y₁⟩ j.val j.isLt
  have h3 := hpos_get ⟨e₁, r₁, y₂⟩ j.val j.isLt
  dsimp only at h2 h3
  rw [h2, h3] at h1
  exact Fin.succ_inj.mp (Option.some.inj h1)

/-- Sentinel keys uniquely determine their Shirshov tokens. -/
theorem tokKey_injective {p d k' : ℕ} :
    Function.Injective (@tokKey p d k') := fun t₁ t₂ h => by
  by_contra hne
  exact tokKey_not_prefix_of_ne hne (h ▸ List.prefix_rfl)

/-- Linear order on `ShirshovTok p d k'` lifted from lexicographic order on sentinel keys. -/
instance instLinearOrderShirshovTok (p d k' : ℕ) : LinearOrder (ShirshovTok p d k') :=
  LinearOrder.lift' tokKey tokKey_injective

private theorem tok_e_ge_of_le {p d k' : ℕ} {t₁ t₂ : ShirshovTok p d k'} (hle : t₁ ≤ t₂) :
    t₂.e.val ≤ t₁.e.val := by
  by_contra hlt
  have h1 : t₁.e.val < t₂.e.val := by omega
  have hgt : t₂ < t₁ := by
    change List.Lex (· < ·) (tokKey t₂) (tokKey t₁)
    have hpre₁ : tokKey t₁ = List.replicate (t₁.e.val + 1) 0 ++
        (Fin.succ (t₁.y ⟨0, by omega⟩) :: ((List.ofFn t₁.y).map Fin.succ).tail ++ [0]) := by
      unfold tokKey decTok
      rw [List.append_assoc]
      congr 1
      rw [map_ofFn_succ_eq_cons t₁.y]
      rfl
    have hpre₂ : tokKey t₂ = List.replicate (t₁.e.val + 1) 0 ++
        (0 :: List.replicate (t₂.e.val - t₁.e.val - 1) 0 ++
          (List.ofFn t₂.y).map Fin.succ ++ [0]) := by
      unfold tokKey decTok
      have hrep : List.replicate (t₂.e.val + 1) (0 : Fin (k' + 2)) =
          List.replicate (t₁.e.val + 1) 0 ++ 0 :: List.replicate (t₂.e.val - t₁.e.val - 1) 0 := by
        rw [← List.replicate_succ, ← List.replicate_add]
        congr 1
        omega
      rw [hrep]
      simp [List.append_assoc]
    rw [hpre₁, hpre₂]
    exact List.Lex.append_left (· < ·) (List.Lex.rel (Fin.succ_pos _)) _
  exact not_lt_of_ge hle hgt

private theorem decTok_flatMap_append_zero_lex {p d k' : ℕ}
    {U W : List (ShirshovTok p d k')} (hlex : List.Lex (· < ·) U W)
    (hnp : ¬ (U <+: W)) (s t : List (Fin (k' + 2))) :
    List.Lex (· < ·) (U.flatMap decTok ++ 0 :: s) (W.flatMap decTok ++ 0 :: t) := by
  induction hlex with
  | nil => exact absurd List.nil_prefix hnp
  | @cons a U' W' _ ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    exact List.Lex.append_left (· < ·)
      (ih fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) (decTok a)
  | @rel a U' b W' hab =>
    have hne : a ≠ b := ne_of_lt hab
    have hkey_lt : List.Lex (· < ·) (tokKey a) (tokKey b) := hab
    have hU' : ∃ s', U'.flatMap decTok ++ 0 :: s = 0 :: s' := by
      cases U' with
      | nil => exact ⟨s, rfl⟩
      | cons c U'' =>
        obtain ⟨r, hr⟩ := decTok_head_zero c
        exact ⟨r ++ U''.flatMap decTok ++ 0 :: s, by simp [hr, List.append_assoc]⟩
    have hW' : ∃ t', W'.flatMap decTok ++ 0 :: t = 0 :: t' := by
      cases W' with
      | nil => exact ⟨t, rfl⟩
      | cons c W'' =>
        obtain ⟨r, hr⟩ := decTok_head_zero c
        exact ⟨r ++ W''.flatMap decTok ++ 0 :: t, by simp [hr, List.append_assoc]⟩
    obtain ⟨s', hs'⟩ := hU'
    obtain ⟨t', ht'⟩ := hW'
    simp only [List.flatMap_cons, List.append_assoc, hs', ht']
    have h1 : decTok a ++ 0 :: s' = tokKey a ++ s' := by simp [tokKey, List.append_assoc]
    have h2 : decTok b ++ 0 :: t' = tokKey b ++ t' := by simp [tokKey, List.append_assoc]
    rw [h1, h2]
    exact list_lex_append_right_of_mismatch hkey_lt (tokKey_not_prefix_of_ne hne) s' t'

/-- Promoting an `(ℓ' + 1)`-divided token word `W` to an `(ℓ' + 2)`-divided word
`W.flatMap decTok ++ [0]` over `Fin (k' + 2)`. -/
theorem shirshov_promote_divided {p d k' ℓ' : ℕ}
    {W : List (ShirshovTok p d k')} (hdiv : IsShirshovDivided (ℓ' + 1) W) :
    IsShirshovDivided (ℓ' + 2) (W.flatMap decTok ++ [0]) := by
  rcases hdiv with ⟨V, hVne, hWflat, hVlex⟩
  -- Append `[0]` as the final `(ℓ' + 2)`-th block after decoding the `ℓ' + 1` token blocks.
  let vs : Fin (ℓ' + 2) → List (Fin (k' + 2)) :=
    Fin.lastCases [0] fun j => (V j).flatMap decTok
  have hvs_ne : ∀ i : Fin (ℓ' + 2), vs i ≠ [] := by
    intro i
    refine Fin.lastCases (by simp [vs]) (fun j h0 => ?_) i
    cases hv : V j with
    | nil => exact hVne j hv
    | cons tok rest =>
      dsimp only [vs] at h0
      rw [Fin.lastCases_castSucc, hv, List.flatMap_cons] at h0
      obtain ⟨r, hr⟩ := decTok_head_zero tok
      rw [hr] at h0
      simp at h0
  have hvs_flat : W.flatMap decTok ++ [0] = (List.ofFn vs).flatten := by
    have hofFn : List.ofFn vs =
        List.ofFn (fun j : Fin (ℓ' + 1) => (V j).flatMap decTok) ++ [[0]] := by
      rw [List.ofFn_succ']
      simp [vs]
    rw [hofFn, List.flatten_append, List.flatten_singleton, hWflat, list_flatMap_flatten,
      List.map_ofFn]
    rfl
  refine ⟨vs, hvs_ne, hvs_flat, fun σ hσ => ?_⟩
  -- Phase 1: Isolate `posL = σ⁻¹ (Fin.last (ℓ' + 1))` of the `[0]` block and induce `σ'`.
  set L : Fin (ℓ' + 2) := Fin.last (ℓ' + 1)
  set posL := σ⁻¹ L
  have hσ_posL : σ posL = L := Equiv.apply_symm_apply σ L
  let skipPos : Fin (ℓ' + 1) → Fin (ℓ' + 2) := posL.succAbove
  have hσ_skip_ne : ∀ j : Fin (ℓ' + 1), σ (skipPos j) ≠ L := fun j h =>
    posL.succAbove_ne j (σ.injective (h.trans hσ_posL.symm))
  let σ'Fun : Fin (ℓ' + 1) → Fin (ℓ' + 1) := fun j =>
    ⟨(σ (skipPos j)).val, by
      have hlt := (σ (skipPos j)).isLt
      have hne := hσ_skip_ne j
      have : (σ (skipPos j)).val ≠ ℓ' + 1 := fun h => hne (Fin.ext h)
      omega⟩
  have hσ'_inj : Function.Injective σ'Fun := fun j₁ j₂ h => by
    have hval : σ (skipPos j₁) = σ (skipPos j₂) :=
      Fin.ext (by simpa [σ'Fun] using congrArg Fin.val h)
    exact Fin.succAbove_right_injective (σ.injective hval)
  let σ' : Equiv.Perm (Fin (ℓ' + 1)) :=
    Equiv.ofBijective σ'Fun (Finite.injective_iff_bijective.mp hσ'_inj)
  have hcast_σ' : ∀ j : Fin (ℓ' + 1), (σ' j).castSucc = σ (skipPos j) := fun j => by
    apply Fin.ext
    rfl
  let U₁ : List (ShirshovTok p d k') := ((List.ofFn (V ∘ σ')).take posL.val).flatten
  let U₂ : List (ShirshovTok p d k') := ((List.ofFn (V ∘ σ')).drop posL.val).flatten
  have hU12 : U₁ ++ U₂ = (List.ofFn (V ∘ σ')).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hU12_len : (U₁ ++ U₂).length = W.length := by
    rw [hU12, hWflat, List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp σ' (fun j => (V j).length)
  have hperm_split : (List.ofFn (vs ∘ σ)).flatten =
      U₁.flatMap decTok ++ [0] ++ U₂.flatMap decTok := by
    have hofFn_split : List.ofFn (vs ∘ σ) =
        ((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++ [[0]] ++
        ((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok) := by
      refine List.ext_getElem (by simp; have := posL.isLt; omega) fun idx h1 h2 => ?_
      rw [List.length_ofFn] at h1
      have hlen1 : (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok)).length =
          posL.val := by
        simp only [List.length_map, List.length_take, List.length_ofFn]
        have := posL.isLt
        omega
      have hopt : (List.ofFn (vs ∘ σ))[idx]? =
          (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++ [[0]] ++
            ((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok))[idx]? := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h1), List.getElem_ofFn]
        by_cases hlt : idx < posL.val
        · rw [List.append_assoc, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), List.getElem_map, List.getElem_take,
            List.getElem_ofFn]
          have hskip : skipPos ⟨idx, by have := posL.isLt; omega⟩ = ⟨idx, h1⟩ := by
            apply Fin.ext
            simp [skipPos, Fin.succAbove, Fin.lt_def, hlt]
          change some (vs (σ ⟨idx, h1⟩)) = some ((V (σ' ⟨idx, _⟩)).flatMap decTok)
          rw [← hskip, ← hcast_σ']
          simp [vs]
        · by_cases heq : idx = posL.val
          · subst heq
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
              List.getElem?_append_left (by simp), List.getElem?_cons_zero]
            have : (⟨posL.val, h1⟩ : Fin (ℓ' + 2)) = posL := Fin.ext rfl
            change some (vs (σ ⟨posL.val, h1⟩)) = some [0]
            rw [this, hσ_posL]
            simp [vs, L]
          · have hge2 : (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++
                [[0]]).length ≤ idx := by
              rw [List.length_append, hlen1]
              simp
              omega
            have hlt2 : idx - (posL.val + 1) <
                (((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok)).length := by
              simp
              omega
            rw [List.getElem?_append_right hge2, List.length_append, hlen1, List.length_singleton,
              List.getElem?_eq_getElem hlt2, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
            have hskip : skipPos ⟨idx - 1, by omega⟩ = ⟨idx, h1⟩ := by
              apply Fin.ext
              simp only [skipPos, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs with hc
              · omega
              · simp only [Fin.val_succ]
                omega
            change some (vs (σ ⟨idx, h1⟩)) =
              some ((V (σ' ⟨posL.val + (idx - (posL.val + 1)), _⟩)).flatMap decTok)
            have hidx_eq : (⟨posL.val + (idx - (posL.val + 1)), by omega⟩ : Fin (ℓ' + 1)) =
                ⟨idx - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx_eq, ← hskip, ← hcast_σ']
            simp [vs]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h1),
        List.getElem?_eq_getElem h2] at hopt
      exact Option.some.inj hopt
    rw [hofFn_split, List.flatten_append, List.flatten_append, List.flatten_singleton,
      ← list_flatMap_flatten, ← list_flatMap_flatten]
  rw [hperm_split]
  -- Phase 2: Compare lexicographically depending on whether `σ` fixes `L` or moves `[0]` earlier.
  by_cases hpos_last : posL = L
  · have hσ'_ne : σ' ≠ 1 := by
      intro h1
      apply hσ
      ext i
      by_cases hi : i = L
      · subst hi
        rw [← hpos_last, hσ_posL]
        simp [hpos_last]
      · have hlt : i.val < ℓ' + 1 := by
          have := i.isLt
          have : i.val ≠ ℓ' + 1 := fun h => hi (Fin.ext h)
          omega
        have hskip : skipPos ⟨i.val, hlt⟩ = i := by
          apply Fin.ext
          simp [skipPos, hpos_last, L]
        have h2 := hcast_σ' ⟨i.val, hlt⟩
        rw [h1, hskip] at h2
        exact congrArg Fin.val h2.symm
    have hU2_nil : U₂ = [] := by
      dsimp only [U₂]
      rw [hpos_last, List.drop_of_length_le (by rw [List.length_ofFn]; simp [L])]
      rfl
    have hU1_eq : U₁ = (List.ofFn (V ∘ σ')).flatten := by
      rw [← hU12, hU2_nil, List.append_nil]
    have hlex' : List.Lex (· < ·) U₁ W := hU1_eq ▸ hVlex σ' hσ'_ne
    have hnp : ¬ (U₁ <+: W) := fun hp => by
      have hlen : U₁.length = W.length := by
        rw [← hU12_len, hU2_nil, List.append_nil]
      exact lt_irrefl W ((List.IsPrefix.eq_of_length hp hlen) ▸ hlex')
    rw [hU2_nil, List.flatMap_nil, List.append_nil]
    exact decTok_flatMap_append_zero_lex hlex' hnp [] []
  · have hpos_lt : posL.val < ℓ' + 1 := by
      have := posL.isLt
      have : posL.val ≠ ℓ' + 1 := fun h => hpos_last (Fin.ext h)
      omega
    have hU2_ne : U₂ ≠ [] := by
      intro hnil
      have hdrop : (List.ofFn (V ∘ σ')).drop posL.val =
          V (σ' ⟨posL.val, hpos_lt⟩) :: (List.ofFn (V ∘ σ')).drop (posL.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hpos_lt), List.getElem_ofFn]
        rfl
      dsimp only [U₂] at hnil
      rw [hdrop, List.flatten_cons, List.append_eq_nil_iff] at hnil
      exact hVne _ hnil.left
    have hU12_le : U₁ ++ U₂ ≤ W := by
      rw [hU12]
      by_cases h1 : σ' = 1
      · rw [h1, Equiv.Perm.coe_one, Function.comp_id, ← hWflat]
      · exact le_of_lt (hVlex σ' h1)
    by_cases hpref : U₁ <+: W
    · rcases hpref with ⟨W₂, hW₂⟩
      have hU2_le_W2 : U₂ ≤ W₂ := list_lex_cancel_left (hW₂ ▸ hU12_le)
      cases hU2_eq : U₂ with
      | nil => exact absurd hU2_eq hU2_ne
      | cons tok₂ U₂' =>
        cases hW2_eq : W₂ with
        | nil =>
          have hlen := hU12_len
          rw [← hW₂, hU2_eq, hW2_eq] at hlen
          simp at hlen
        | cons tokW W₂' =>
          have htok_le : tok₂ ≤ tokW := by
            rw [hU2_eq, hW2_eq] at hU2_le_W2
            rcases lt_or_eq_of_le hU2_le_W2 with hlt | heq
            · cases hlt with
              | rel h => exact le_of_lt h
              | cons _ => exact le_rfl
            · exact le_of_eq (List.cons.inj heq).left
          have he_ge : tokW.e.val ≤ tok₂.e.val := tok_e_ge_of_le htok_le
          rw [← hW₂, List.flatMap_append, hW2_eq, List.append_assoc, List.append_assoc]
          refine List.Lex.append_left (· < ·) ?_ (U₁.flatMap decTok)
          rw [List.flatMap_cons, List.flatMap_cons]
          have h1 : [0] ++ (decTok tok₂ ++ U₂'.flatMap decTok) =
              List.replicate (tokW.e.val + 1) 0 ++
                (0 :: List.replicate (tok₂.e.val - tokW.e.val) 0 ++
                  (List.ofFn tok₂.y).map Fin.succ ++ U₂'.flatMap decTok) := by
            have hdec : decTok tok₂ =
                List.replicate (tok₂.e.val + 1) 0 ++ (List.ofFn tok₂.y).map Fin.succ := rfl
            rw [hdec]
            have hrep : (0 : Fin (k' + 2)) :: List.replicate (tok₂.e.val + 1) 0 =
                List.replicate (tokW.e.val + 1) 0 ++
                  0 :: List.replicate (tok₂.e.val - tokW.e.val) 0 := by
              rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
              congr 1
              omega
            calc [0] ++ (List.replicate (tok₂.e.val + 1) 0 ++ (List.ofFn tok₂.y).map Fin.succ ++
                    U₂'.flatMap decTok)
                = ((0 : Fin (k' + 2)) :: List.replicate (tok₂.e.val + 1) 0) ++
                    ((List.ofFn tok₂.y).map Fin.succ ++ U₂'.flatMap decTok) := by
                  simp only [List.cons_append, List.nil_append, List.append_assoc]
              _ = _ := by
                rw [hrep]
                simp [List.append_assoc]
          have h2 : decTok tokW ++ W₂'.flatMap decTok ++ [0] =
              List.replicate (tokW.e.val + 1) 0 ++
                (Fin.succ (tokW.y ⟨0, by omega⟩) ::
                  (((List.ofFn tokW.y).map Fin.succ).tail ++ W₂'.flatMap decTok ++ [0])) := by
            unfold decTok
            rw [map_ofFn_succ_eq_cons tokW.y]
            simp [List.append_assoc]
          rw [h1, h2]
          exact List.Lex.append_left (· < ·) (List.Lex.rel (Fin.succ_pos _)) _
    · have hlt_all : List.Lex (· < ·) (U₁ ++ U₂) W := by
        rcases lt_or_eq_of_le hU12_le with hlt | heq
        · exact hlt
        · exact absurd ⟨U₂, heq⟩ hpref
      have hU1_lt_W : List.Lex (· < ·) U₁ W := list_lex_left_of_append_lt hpref hlt_all
      rw [List.append_assoc]
      exact decTok_flatMap_append_zero_lex hU1_lt_W hpref (U₂.flatMap decTok) []

/-- Every word bounded in zero-runs (`≤ p - 1`) and positive-runs (`≤ d - 1`), starting with `0`
and ending with a positive letter, factors as a concatenation of decoded Shirshov tokens. -/
theorem shirshov_tokenize {p d k' : ℕ} :
    ∀ w : List (Fin (k' + 2)),
      (∀ s, s <:+: w → (∀ x ∈ s, x = 0) → s.length ≤ p - 1) →
      (∀ s, s <:+: w → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1) →
      (w = [] ∨ (∃ rest, w = 0 :: rest ∧ ∃ pref b, w = pref ++ [Fin.succ b])) →
      ∃ Z : List (ShirshovTok p d k'), w = Z.flatMap decTok := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro h0run hprun hshape
    rcases hshape with rfl | ⟨rest, hw0, pref, b, hwend⟩
    · exact ⟨[], rfl⟩
    · -- Peel off leading zero-run (`1 ≤ e ≤ p - 1`) and next positive-run (`1 ≤ r ≤ d - 1`).
      let zeros := w.takeWhile (· == 0)
      let afterZ := w.dropWhile (· == 0)
      have hw_sp1 : w = zeros ++ afterZ := (List.takeWhile_append_dropWhile (p := (· == 0))).symm
      have hz_all0 : ∀ x ∈ zeros, x = 0 := fun x hx => by
        have h := List.mem_takeWhile_imp hx
        exact beq_iff_eq.mp h
      have hz_pos : 1 ≤ zeros.length := by
        dsimp only [zeros]
        rw [hw0, List.takeWhile_cons]
        simp
      have hz_le : zeros.length ≤ p - 1 :=
        h0run zeros ⟨[], afterZ, by simp [hw_sp1]⟩ hz_all0
      have hafter_ne : afterZ ≠ [] := by
        intro hnil
        rw [hnil, List.append_nil] at hw_sp1
        have hmem : Fin.succ b ∈ w := by
          rw [hwend]
          simp
        rw [hw_sp1] at hmem
        exact Fin.succ_ne_zero b (hz_all0 _ hmem)
      have hafter_head_ne : afterZ.head hafter_ne ≠ 0 := by
        have h := List.head_dropWhile_not (p := (· == 0)) (l := w) hafter_ne
        simpa using h
      let posRun := afterZ.takeWhile (· != 0)
      let tail := afterZ.dropWhile (· != 0)
      have hafter_sp : afterZ = posRun ++ tail :=
        (List.takeWhile_append_dropWhile (p := (· != 0))).symm
      have hp_allne : ∀ x ∈ posRun, x ≠ 0 := fun x hx => by
        have := List.mem_takeWhile_imp hx
        simpa using this
      have hp_pos : 1 ≤ posRun.length := by
        cases h : afterZ with
        | nil => exact absurd h hafter_ne
        | cons x xs =>
          have hx0 : x ≠ 0 := by simpa [h] using hafter_head_ne
          dsimp only [posRun]
          rw [h, List.takeWhile_cons]
          simp [hx0]
      have hp_le : posRun.length ≤ d - 1 :=
        hprun posRun ⟨zeros, tail, by rw [List.append_assoc, ← hafter_sp, ← hw_sp1]⟩ hp_allne
      let eFin : Fin (p - 1) := ⟨zeros.length - 1, by omega⟩
      let rFin : Fin (d - 1) := ⟨posRun.length - 1, by omega⟩
      let yFun : Fin (rFin.val + 1) → Fin (k' + 1) := fun j =>
        (posRun[j.val]'(by dsimp only [rFin]; omega)).pred (hp_allne _ (List.getElem_mem _))
      let tok : ShirshovTok p d k' := ⟨eFin, rFin, yFun⟩
      have htok_eq : decTok tok = zeros ++ posRun := by
        unfold decTok
        congr 1
        · refine List.ext_getElem (by simp [tok, eFin]; omega) fun j hj₁ hj₂ => ?_
          rw [List.getElem_replicate]
          exact (hz_all0 _ (List.getElem_mem hj₂)).symm
        · refine List.ext_getElem (by simp [tok, rFin]; omega) fun j hj₁ hj₂ => ?_
          simp only [List.getElem_map, List.getElem_ofFn, tok, yFun, Fin.succ_pred]
      have hw_split : w = decTok tok ++ tail := by
        rw [htok_eq, List.append_assoc, ← hafter_sp, ← hw_sp1]
      have htail_lt : tail.length < n := by
        rw [← hn, hw_split, List.length_append, decTok_length]
        omega
      have htail_shape : tail = [] ∨
          (∃ r', tail = 0 :: r' ∧ ∃ pref' b', tail = pref' ++ [Fin.succ b']) := by
        cases ht : tail with
        | nil => exact Or.inl rfl
        | cons x xs =>
          have hx0 : x = 0 := by
            have h := List.head_dropWhile_not (p := (· != 0)) (l := afterZ)
              (by change tail ≠ []; rw [ht]; simp)
            simpa [tail, ht] using h
          subst hx0
          have ht_ne : (0 :: xs : List (Fin (k' + 2))) ≠ [] := List.cons_ne_nil _ _
          have hlast : (0 :: xs).getLast ht_ne = Fin.succ b := by
            have h1 := congrArg List.getLast? (hw_split.symm.trans hwend)
            rw [ht] at h1
            rw [List.getLast?_append_of_ne_nil _ ht_ne,
              List.getLast?_eq_getLast_of_ne_nil ht_ne,
              List.getLast?_concat] at h1
            exact Option.some.inj h1
          refine Or.inr ⟨xs, rfl, (0 :: xs).dropLast, b, ?_⟩
          rw [← hlast]
          exact (List.dropLast_append_getLast ht_ne).symm
      have h0run' : ∀ s, s <:+: tail → (∀ x ∈ s, x = 0) → s.length ≤ p - 1 := fun s hs =>
        h0run s (hs.trans ⟨decTok tok, [], by simp [hw_split]⟩)
      have hprun' : ∀ s, s <:+: tail → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1 := fun s hs =>
        hprun s (hs.trans ⟨decTok tok, [], by simp [hw_split]⟩)
      obtain ⟨Z', hZ'⟩ := ih tail.length htail_lt tail rfl h0run' hprun' htail_shape
      exact ⟨tok :: Z', by rw [List.flatMap_cons, ← hZ', ← hw_split]⟩

end Cslib.Combinatorics.Words
