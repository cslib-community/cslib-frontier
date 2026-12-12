/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ShirshovTokens
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shirshov's Word-Unavoidability Theorem and Sharpness Corollaries

Strictly zero-`Real`, zero-`Complex`, and completely computable proof of A. I. Shirshov's (1957)
word-unavoidability theorem together with unit-exact sharpness bounds and Thue–Morse / Thue-ternary
corollaries.

## Main results

* `Cslib.Combinatorics.Words.shirshov_unavoidability`: every word `w : List (Fin k)` of length
  `≥ shirshovThreshold k p ℓ` (`k, p, ℓ ≥ 1`) contains either a nonempty `p`-th power
  `wordPow u p` or an `ℓ`-divided contiguous factor.
* `Cslib.Combinatorics.Words.shirshov_sharpness_and_thue_corollaries`: unit sharpness at `p = 1`,
  `ℓ = 1`, and `k = 1`; weakly increasing words of length `k * (p - 1)` avoiding both `p`-th powers
  and `ℓ`-divided factors; constant words `0 ^ N` avoiding `ℓ`-divided factors; and existence of
  `ℓ`-divided factors of every order `ℓ ≥ 1` inside both `thueMorse` and `thueTernary`.

## Implementation notes

* The main induction `shirshov_unavoidability_step` recurses lexicographically on `(ℓ', k')`,
  bounding `0`-runs by `p - 1` and positive-letter runs by `d - 1`, trimming boundary runs to
  obtain a tokenizable interior `w₁ ++ [0] <:+: w`, transporting the resulting token word through
  an `OrderIso` `ShirshovTok p d k' ≃o Fin K`, and lifting either a `p`-th power or a promoted
  `(ℓ' + 2)`-divided factor back to `w`.
* Sorted words avoid every `ℓ`-divided factor (`ℓ ≥ 2`) because a sorted list is lexicographically
  `≤` every permutation of itself (`not_isShirshovDivided_of_sorted`).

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

/-- Decoding `Z : List (ShirshovTok p d k')` expands length by at most a factor of `p + d`. -/
private theorem list_length_flatMap_decTok_le {p d k' : ℕ} (Z : List (ShirshovTok p d k')) :
    (Z.flatMap decTok).length ≤ (p + d) * Z.length := by
  induction Z with
  | nil => simp
  | cons tok rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, decTok_length]
    have he := tok.e.isLt
    have hr := tok.r.isLt
    have h1 : (p + d) * (rest.length + 1) = (p + d) + (p + d) * rest.length := by ring
    omega

/-- Core lexicographic induction on `(ℓ', k')` establishing Shirshov's theorem for `p ≥ 2`. -/
private theorem shirshov_unavoidability_step (p : ℕ) (hp : 2 ≤ p) :
    ∀ (ℓ' k' : ℕ) (w : List (Fin (k' + 1))), shirshovStep p ℓ' k' ≤ w.length →
      (∃ u : List (Fin (k' + 1)), u ≠ [] ∧ wordPow u p <:+: w) ∨
        ∃ v : List (Fin (k' + 1)), v <:+: w ∧ IsShirshovDivided (ℓ' + 1) v
  | 0, k', w, hw => by
    have hlen : 1 ≤ w.length := by simpa [shirshovStep] using hw
    right
    cases w with
    | nil => simp at hlen
    | cons a w' =>
      refine ⟨[a], ⟨[], w', rfl⟩, fun _ => [a], fun _ => List.cons_ne_nil _ _, by simp,
        fun σ hσ => ?_⟩
      have hσ1 : σ = 1 := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        have hi := i.isLt
        have hσi := (σ i).isLt
        simp only [Equiv.Perm.coe_one, id_eq]
        omega
      exact absurd hσ1 hσ
  | ℓ' + 1, 0, w, hw => by
    have hlen : p ≤ w.length := by simpa [shirshovStep] using hw
    left
    refine ⟨[0], List.cons_ne_nil _ _, [], w.drop p, ?_⟩
    have htake : w.take p = wordPow [(0 : Fin (0 + 1))] p := by
      refine List.ext_getElem (by simp [wordPow_length]; omega) fun j hj₁ hj₂ => ?_
      have h1 := ((w.take p)[j]'hj₁).isLt
      have h2 := ((wordPow [(0 : Fin (0 + 1))] p)[j]'hj₂).isLt
      exact Fin.ext (by omega)
    rw [List.nil_append, ← htake, List.take_append_drop]
  | ℓ' + 1, k' + 1, w, hw => by
    by_contra hno
    push Not at hno
    rcases hno with ⟨hnopow, hnodiv⟩
    -- Phase 1: Set `d`, `K`, `t` and bound `0`-runs (`≤ p - 1`) and positive runs (`≤ d - 1`).
    set d := shirshovStep p (ℓ' + 1) k'
    set K := (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r
    set t := shirshovStep p ℓ' (K - 1)
    have hd_ge : 2 ≤ d := le_trans hp (shirshovStep_ge_p p ℓ' k')
    have hK_pos : 1 ≤ K := by
      have hsum_pos : 1 ≤ ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r := by
        have hmem : 1 ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hle := Finset.single_le_sum (f := fun r => (k' + 1) ^ r)
          (fun _ _ => Nat.zero_le _) hmem
        simp at hle
        omega
      exact Nat.mul_pos (by omega) hsum_pos
    have ht_pos : 1 ≤ t := shirshovStep_ge_one p ℓ' (K - 1) (by omega)
    have hw_len : 2 * d + (p + d) * t + p ≤ w.length := hw
    have h0run : ∀ s : List (Fin (k' + 2)), s <:+: w → (∀ x ∈ s, x = 0) → s.length ≤ p - 1 := by
      intro s hs hall0
      by_contra hgt
      have hge : p ≤ s.length := by omega
      have hpow_in : wordPow [0] p <:+: s := by
        refine ⟨[], s.drop p, ?_⟩
        have htake : s.take p = wordPow [0] p := by
          refine List.ext_getElem (by simp [wordPow_length]; omega) fun j hj₁ hj₂ => ?_
          have hjp : j < p := by
            rw [wordPow_length] at hj₂
            simp at hj₂
            omega
          have hjs : j < s.length := by omega
          have h1 : (s.take p)[j] = s[j]'hjs := List.getElem_take
          have h2 : (wordPow [0] p)[j] = (0 : Fin (k' + 2)) := by
            simp [wordPow_singleton]
          rw [h1, h2]
          exact hall0 _ (List.getElem_mem hjs)
        rw [List.nil_append, ← htake, List.take_append_drop]
      exact hnopow [0] (List.cons_ne_nil _ _) (hpow_in.trans hs)
    have hprun : ∀ s : List (Fin (k' + 2)), s <:+: w → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1 := by
      intro s hs hallne
      by_contra hgt
      have hge : d ≤ s.length := by omega
      let s' : List (Fin (k' + 1)) := s.attach.map fun x => x.val.pred (hallne x.val x.property)
      have hs'_len : s'.length = s.length := by simp [s']
      have hs'_map : s'.map Fin.succ = s := by
        dsimp only [s']
        rw [List.map_map, Function.comp_def]
        have : (fun x : {x // x ∈ s} => (x.val.pred (hallne x.val x.property)).succ) =
            Subtype.val := funext fun x => Fin.succ_pred _ _
        rw [this]
        exact List.attach_map_subtype_val s
      rcases shirshov_unavoidability_step p hp (ℓ' + 1) k' s' (by rw [hs'_len]; exact hge) with
        ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · have h1 : wordPow (u.map Fin.succ) p <:+: s := by
          rw [← hs'_map, ← wordPow_map]
          exact hupow.map Fin.succ
        exact hnopow (u.map Fin.succ) (by simpa using hune) (h1.trans hs)
      · have h1 : v.map Fin.succ <:+: s := hs'_map ▸ hvinf.map Fin.succ
        exact hnodiv (v.map Fin.succ) (h1.trans hs)
          (isShirshovDivided_map_strictMono (fun _ _ h => Fin.succ_lt_succ_iff.mpr h) hvdiv)
    -- Phase 2: Strip boundary positive and zero runs to leave a tokenizable `w₁ ++ [0] <:+: w`.
    let leadPos := w.takeWhile (· != 0)
    let afterLead := w.dropWhile (· != 0)
    have hlead_le : leadPos.length ≤ d - 1 :=
      hprun leadPos ⟨[], afterLead, by simp [leadPos, afterLead]⟩
        (fun x hx => by have := List.mem_takeWhile_imp hx; simpa using this)
    have hafterLead_len : d + 1 + (p + d) * t + p ≤ afterLead.length := by
      have : w.length = leadPos.length + afterLead.length := by
        rw [← List.length_append, List.takeWhile_append_dropWhile]
      omega
    let trailPosRev := afterLead.reverse.takeWhile (· != 0)
    let midRev := afterLead.reverse.dropWhile (· != 0)
    have hafter_split : midRev.reverse ++ trailPosRev.reverse = afterLead := by
      have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· != 0))
        (l := afterLead.reverse))
      rw [List.reverse_append] at h
      conv_rhs at h => rw [List.reverse_reverse]
      exact h
    have htrail_le : trailPosRev.length ≤ d - 1 := by
      have h1 : trailPosRev.reverse <:+: afterLead :=
        ⟨midRev.reverse, [], by simpa using hafter_split⟩
      have hinf : trailPosRev.reverse <:+: w := h1.trans ⟨leadPos, [], by simp [leadPos, afterLead]⟩
      rw [← List.length_reverse]
      exact hprun trailPosRev.reverse hinf fun x hx => by
        have := List.mem_takeWhile_imp (List.mem_reverse.mp hx)
        simpa using this
    let mid := midRev.reverse
    have hmid_inf : mid <:+: w := by
      refine ⟨leadPos, trailPosRev.reverse, ?_⟩
      have h2 := List.takeWhile_append_dropWhile (p := (· != 0)) (l := w)
      rw [List.append_assoc]
      dsimp only [mid]
      rw [hafter_split]
      exact h2
    have hmid_len : (p + d) * t + p + 2 ≤ mid.length := by
      have h1 : afterLead.length = trailPosRev.length + mid.length := by
        dsimp only [mid]
        rw [← List.length_reverse (as := afterLead), List.length_reverse (as := midRev),
          ← List.length_append, List.takeWhile_append_dropWhile]
      omega
    let trailZRev := mid.reverse.takeWhile (· == 0)
    let w1Rev := mid.reverse.dropWhile (· == 0)
    have hmid_split : w1Rev.reverse ++ trailZRev.reverse = mid := by
      have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· == 0))
        (l := mid.reverse))
      rw [List.reverse_append] at h
      conv_rhs at h => rw [List.reverse_reverse]
      exact h
    have htz_pos : 1 ≤ trailZRev.length := by
      have hmidRev_ne : midRev ≠ [] := fun h => by
        have : mid.length = 0 := by simp [mid, h]
        omega
      have hmidRev_head : midRev.head hmidRev_ne = 0 := by
        have := List.head_dropWhile_not (p := (· != 0)) (l := afterLead.reverse) hmidRev_ne
        simpa [midRev] using this
      dsimp only [trailZRev, mid]
      rw [List.reverse_reverse]
      cases hm : midRev with
      | nil => exact absurd hm hmidRev_ne
      | cons x xs =>
        have hx0 : x = 0 := by simpa [hm] using hmidRev_head
        subst hx0
        simp
    have htz_le : trailZRev.length ≤ p - 1 := by
      have h1 : trailZRev.reverse <:+: mid := ⟨w1Rev.reverse, [], by simpa using hmid_split⟩
      have hinf : trailZRev.reverse <:+: w := h1.trans hmid_inf
      rw [← List.length_reverse]
      exact h0run trailZRev.reverse hinf fun x hx => by
        have h := List.mem_takeWhile_imp (List.mem_reverse.mp hx)
        exact beq_iff_eq.mp h
    let w₁ := w1Rev.reverse
    have hw1_len : (p + d) * t + 3 ≤ w₁.length := by
      have h1 : mid.length = trailZRev.length + w₁.length := by
        dsimp only [w₁]
        rw [← List.length_reverse (as := mid), List.length_reverse (as := w1Rev),
          ← List.length_append, List.takeWhile_append_dropWhile]
      omega
    have hw1_zero_inf : w₁ ++ [0] <:+: w := by
      have htz_head : ∃ rest, trailZRev.reverse = 0 :: rest := by
        have hne : trailZRev.reverse ≠ [] := fun h => by
          have := congrArg List.length h
          rw [List.length_reverse, List.length_nil] at this
          omega
        cases hr : trailZRev.reverse with
        | nil => exact absurd hr hne
        | cons x xs =>
          have hx_mem : x ∈ trailZRev := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
          have hx_eq := List.mem_takeWhile_imp hx_mem
          have hx0 : x = 0 := beq_iff_eq.mp hx_eq
          exact ⟨xs, by rw [hx0]⟩
      obtain ⟨tzRest, htzRest⟩ := htz_head
      have h1 : w₁ ++ [0] <:+: mid := by
        refine ⟨[], tzRest, ?_⟩
        rw [List.nil_append, List.append_assoc, List.singleton_append, ← htzRest]
        exact hmid_split
      exact h1.trans hmid_inf
    have hw1_inf : w₁ <:+: w := (List.prefix_append w₁ [0]).isInfix.trans hw1_zero_inf
    have hw1_shape : w₁ = [] ∨ (∃ rest, w₁ = 0 :: rest ∧ ∃ pref b, w₁ = pref ++ [Fin.succ b]) := by
      right
      have hw1_ne : w₁ ≠ [] := fun h => by simp [h] at hw1_len
      have hw1_head : w₁.head hw1_ne = 0 := by
        have hafter_ne : afterLead ≠ [] := fun h => by simp [h] at hafterLead_len
        have hafter_head : afterLead.head hafter_ne = 0 := by
          have := List.head_dropWhile_not (p := (· != 0)) (l := w) hafter_ne
          simpa [afterLead] using this
        have hpref1 : w₁ <+: mid := ⟨trailZRev.reverse, hmid_split⟩
        have hpref2 : mid <+: afterLead := ⟨trailPosRev.reverse, hafter_split⟩
        rcases hpref1.trans hpref2 with ⟨s, hs⟩
        have hhead_eq : (w₁ ++ s).head (by rw [hs]; exact hafter_ne) = w₁.head hw1_ne :=
          List.head_append_of_ne_nil hw1_ne
        rw [← hhead_eq]
        simpa [hs] using hafter_head
      have hw1_last_ne : w₁.getLast hw1_ne ≠ 0 := by
        have hw1Rev_ne : w1Rev ≠ [] := fun h => hw1_ne (by simp [w₁, h])
        have h := List.head_dropWhile_not (p := (· == 0)) (l := mid.reverse) hw1Rev_ne
        have h1 : w₁.getLast hw1_ne = w1Rev.head hw1Rev_ne := by
          dsimp only [w₁]
          rw [List.getLast_reverse]
        rw [h1]
        simpa [w1Rev] using h
      refine ⟨w₁.tail, ?_, w₁.dropLast, (w₁.getLast hw1_ne).pred hw1_last_ne, ?_⟩
      · rw [← hw1_head, List.cons_head_tail]
      · rw [Fin.succ_pred]
        exact (List.dropLast_append_getLast hw1_ne).symm
    -- Phase 3: Tokenize `w₁`, transport via `ShirshovTok ≃o Fin K`, and apply the outer IH.
    obtain ⟨Z, hZ⟩ := shirshov_tokenize (p := p) (d := d) (k' := k') w₁
      (fun s hs => h0run s (hs.trans hw1_inf))
      (fun s hs => hprun s (hs.trans hw1_inf))
      hw1_shape
    have hZ_len_ge : t ≤ Z.length := by
      have hbound : w₁.length ≤ (p + d) * Z.length := hZ ▸ list_length_flatMap_decTok_le Z
      nlinarith
    have hcard_eq : (Finset.univ : Finset (ShirshovTok p d k')).card = K - 1 + 1 := by
      rw [Finset.card_univ, card_shirshovTok p d k', Nat.sub_add_cancel hK_pos]
    let emb : Fin (K - 1 + 1) ↪o ShirshovTok p d k' := Finset.univ.orderEmbOfFin hcard_eq
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr
        ⟨emb.injective, by rw [Fintype.card_fin, ← Finset.card_univ, hcard_eq]⟩
    let eB : ShirshovTok p d k' ≃o Fin (K - 1 + 1) :=
      ({ toEquiv := Equiv.ofBijective emb hemb_bij, map_rel_iff' := emb.map_rel_iff } :
        Fin (K - 1 + 1) ≃o ShirshovTok p d k').symm
    let Z' : List (Fin (K - 1 + 1)) := Z.map eB
    have hZ'_len : t ≤ Z'.length := by simpa [Z'] using hZ_len_ge
    have hZ_eq : Z'.map eB.symm = Z := by
      simp [Z', List.map_map, Function.comp_def]
    rcases shirshov_unavoidability_step p hp ℓ' (K - 1) Z' hZ'_len with
      ⟨U', hU'ne, hU'pow⟩ | ⟨V', hV'inf, hV'div⟩
    · let U := U'.map eB.symm
      have hUpow : wordPow U p <:+: Z := by
        have h1 := hU'pow.map eB.symm
        rw [wordPow_map] at h1
        rwa [hZ_eq] at h1
      have hUdec_ne : U.flatMap decTok ≠ [] := by
        cases hU' : U' with
        | nil => exact absurd hU' hU'ne
        | cons a rest =>
          dsimp only [U]
          rw [hU', List.map_cons, List.flatMap_cons]
          obtain ⟨r, hr⟩ := decTok_head_zero (eB.symm a)
          rw [hr]
          simp
      have hpow_w1 : wordPow (U.flatMap decTok) p <:+: w₁ := by
        rw [hZ, ← wordPow_flatMap]
        exact hUpow.flatMap decTok
      exact hnopow (U.flatMap decTok) hUdec_ne (hpow_w1.trans hw1_inf)
    · let W := V'.map eB.symm
      have hW_inf : W <:+: Z := by
        have h1 := hV'inf.map eB.symm
        rwa [hZ_eq] at h1
      have hW_div : IsShirshovDivided (ℓ' + 1) W :=
        isShirshovDivided_map_strictMono eB.symm.strictMono hV'div
      have hW0_inf : W.flatMap decTok ++ [0] <:+: w₁ ++ [0] := by
        rcases hW_inf with ⟨s, u, hsu⟩
        rw [hZ, ← hsu, List.flatMap_append, List.flatMap_append, List.append_assoc,
          List.append_assoc]
        cases u with
        | nil => exact ⟨s.flatMap decTok, [], by simp⟩
        | cons tok rest =>
          obtain ⟨r, hr⟩ := decTok_head_zero tok
          refine ⟨s.flatMap decTok, r ++ rest.flatMap decTok ++ [0], ?_⟩
          simp [hr, List.append_assoc]
      exact hnodiv (W.flatMap decTok ++ [0]) (hW0_inf.trans hw1_zero_inf)
        (shirshov_promote_divided hW_div)
termination_by ℓ' k' _ _ => (ℓ', k')

/-- **Shirshov's word-unavoidability theorem (Shirshov 1957):** for every `k ≥ 1`, `p ≥ 1`,
`ℓ ≥ 1`, and every word `w : List (Fin k)` with `shirshovThreshold k p ℓ ≤ w.length`, `w` contains
a contiguous factor that is a nonempty `p`-th power `wordPow u p` (`u ≠ []`) or `ℓ`-divided. -/
theorem shirshov_unavoidability {k p ℓ : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (hℓ : 1 ≤ ℓ)
    (w : List (Fin k)) (hw : shirshovThreshold k p ℓ ≤ w.length) :
    (∃ u : List (Fin k), u ≠ [] ∧ wordPow u p <:+: w) ∨
      ∃ v : List (Fin k), v <:+: w ∧ IsShirshovDivided ℓ v := by
  by_cases hp1 : p = 1
  · subst hp1
    have hlen : 1 ≤ w.length := by simpa [shirshovThreshold] using hw
    cases w with
    | nil => simp at hlen
    | cons a w' =>
      left
      exact ⟨[a], List.cons_ne_nil _ _, [], w', by simp [wordPow]⟩
  · by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      have hlen : 1 ≤ w.length := by simpa [shirshovThreshold] using hw
      cases w with
      | nil => simp at hlen
      | cons a w' =>
        right
        exact ⟨[a], ⟨[], w', rfl⟩, fun _ => [a], fun _ => List.cons_ne_nil _ _, by simp,
          fun σ hσ => absurd (Subsingleton.elim σ 1) hσ⟩
    · have hp2 : 2 ≤ p := by omega
      have hℓ2 : 2 ≤ ℓ := by omega
      have hthresh : shirshovThreshold k p ℓ = shirshovStep p (ℓ - 1) (k - 1) := by
        unfold shirshovThreshold
        split_ifs with hc <;> omega
      rw [hthresh] at hw
      cases k with
      | zero => omega
      | succ k' =>
        cases ℓ with
        | zero => omega
        | succ ℓ' =>
          exact shirshov_unavoidability_step p hp2 ℓ' k' w hw

/-! ### Sharpness Constructions and Thue Corollaries -/

section SortedAvoidance

variable {α : Type u}

/-- Any sorted list is lexicographically `≤` every permutation of itself. -/
private theorem list_le_of_pairwise_perm [LinearOrder α] :
    ∀ {a b : List α}, a.Pairwise (· ≤ ·) → a.Perm b → a ≤ b
  | [], b, _, hperm => by rw [(List.Perm.nil_eq hperm).symm]
  | x :: xs, [], _, hperm =>
    absurd (List.Perm.nil_eq hperm.symm).symm (List.cons_ne_nil _ _)
  | x :: xs, y :: ys, hsort', hperm => by
    have hx_le_y : x ≤ y := by
      rcases List.mem_cons.mp (hperm.symm.subset List.mem_cons_self) with rfl | hy_xs
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsort').left y hy_xs
    rcases lt_or_eq_of_le hx_le_y with hlt | rfl
    · exact le_of_lt (List.Lex.rel hlt)
    · have hle_tail := list_le_of_pairwise_perm (List.pairwise_cons.mp hsort').right
        ((List.perm_cons x).mp hperm)
      rcases lt_or_eq_of_le hle_tail with hlt | heq
      · exact le_of_lt (List.Lex.cons hlt)
      · rw [heq]

/-- Permuting the blocks of `List.ofFn vs` preserves the multiset of letters in its flattening. -/
private theorem list_ofFn_flatten_perm_comp {ℓ : ℕ} (vs : Fin ℓ → List α)
    (σ : Equiv.Perm (Fin ℓ)) :
    (List.ofFn vs).flatten.Perm (List.ofFn (vs ∘ σ)).flatten := by
  have hfin : (List.finRange ℓ).Perm ((List.finRange ℓ).map σ) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange ℓ)
      ((List.nodup_finRange ℓ).map σ.injective)]
    intro j
    simp only [List.mem_finRange, List.mem_map, true_iff, true_and]
    exact ⟨σ⁻¹ j, Equiv.apply_symm_apply σ j⟩
  exact (by simpa [List.ofFn_eq_map, List.map_map] using hfin.map vs :
    (List.ofFn vs).Perm (List.ofFn (vs ∘ σ))).flatten

private theorem not_isShirshovDivided_of_sorted [LinearOrder α] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {v : List α} (hsort : v.Pairwise (· ≤ ·)) : ¬ IsShirshovDivided ℓ v := by
  rintro ⟨vs, _, rfl, hlex⟩
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i1 : Fin ℓ := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin ℓ) := Equiv.swap i0 i1
  have hσ_ne : σ ≠ 1 := fun h => by
    have h0 := congrArg (fun f : Equiv.Perm (Fin ℓ) => f i0) h
    have hne : i0 ≠ i1 := fun heq => by
      have := congrArg Fin.val heq
      simp [i0, i1] at this
    simp only [σ, Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact hne h0.symm
  exact not_lt_of_ge (list_le_of_pairwise_perm hsort (list_ofFn_flatten_perm_comp vs σ))
    (hlex σ hσ_ne)

private theorem list_pairwise_sublist_of_infix {R : α → α → Prop} {u w : List α}
    (h : w.Pairwise R) (hinf : u <:+: w) : u.Pairwise R :=
  h.sublist hinf.sublist

end SortedAvoidance

/-- **Shirshov sharpness and disjunct-necessity pincer:** exact unit sharpness at `p = 1`, `ℓ = 1`,
and `k = 1`; weakly increasing words of length `k * (p - 1)` avoiding both `p`-th powers and
`ℓ`-divided factors (`p, ℓ ≥ 2`); constant words `0 ^ N` avoiding `ℓ`-divided factors for all `N`;
and `thueMorse` (resp. `thueTernary`) showing `p = 3` on `Fin 2` (resp. `p = 2` on `Fin 3`) cannot
stand alone, hence forcing `ℓ`-divided factors of every order `ℓ ≥ 1` inside both infinite words. -/
theorem shirshov_sharpness_and_thue_corollaries :
    (∀ k p ℓ : ℕ, (p = 1 ∨ ℓ = 1) → shirshovThreshold k p ℓ = 1) ∧
      (∀ p ℓ : ℕ, 2 ≤ p → 2 ≤ ℓ →
        shirshovThreshold 1 p ℓ = p ∧
          ¬ (∃ u : List (Fin 1), u ≠ [] ∧ wordPow u p <:+: List.replicate (p - 1) 0) ∧
          ¬ (∃ v : List (Fin 1), v <:+: List.replicate (p - 1) 0 ∧ IsShirshovDivided ℓ v)) ∧
      (∀ k p ℓ : ℕ, 1 ≤ k → 2 ≤ p → 2 ≤ ℓ →
        ∃ w : List (Fin k), w.length = k * (p - 1) ∧
          ¬ (∃ u : List (Fin k), u ≠ [] ∧ wordPow u p <:+: w) ∧
          ¬ (∃ v : List (Fin k), v <:+: w ∧ IsShirshovDivided ℓ v)) ∧
      (∀ N ℓ : ℕ, 2 ≤ ℓ →
        ¬ ∃ v : List (Fin 2), v <:+: List.replicate N 0 ∧ IsShirshovDivided ℓ v) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        (∃ v : List Bool, IsInfWordFactor thueMorse v ∧ IsShirshovDivided ℓ v) ∧
          ∃ v : List (Fin 3), IsInfWordFactor thueTernary v ∧ IsShirshovDivided ℓ v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Unit threshold when `p = 1` or `ℓ = 1`.
    intro k p ℓ h
    unfold shirshovThreshold
    split_ifs with hc <;> omega
  · -- Unary sharpness at `k = 1`.
    intro p ℓ hp hℓ
    have hth : shirshovThreshold 1 p ℓ = p := by
      unfold shirshovThreshold
      have hc : ¬ (p ≤ 1 ∨ ℓ ≤ 1) := by omega
      simp only [hc, ↓reduceIte, Nat.sub_self]
      cases ℓ with
      | zero => omega
      | succ ℓ' =>
        cases ℓ' with
        | zero => omega
        | succ ℓ'' => rfl
    refine ⟨hth, ?_, ?_⟩
    · rintro ⟨u, hune, hinf⟩
      have hlen := hinf.length_le
      rw [wordPow_length, List.length_replicate] at hlen
      have hu1 : 1 ≤ u.length := Nat.pos_of_ne_zero fun h => hune (List.eq_nil_of_length_eq_zero h)
      have : p * 1 ≤ p * u.length := Nat.mul_le_mul_left p hu1
      omega
    · rintro ⟨v, hvinf, hvdiv⟩
      exact not_isShirshovDivided_of_sorted hℓ
        (list_pairwise_sublist_of_infix (List.pairwise_replicate.mpr (Or.inr le_rfl)) hvinf) hvdiv
  · -- Weakly increasing word `0^{p-1} 1^{p-1} ⋯ (k-1)^{p-1}` of length `k * (p - 1)`.
    intro k p ℓ hk hp hℓ
    let w : List (Fin k) := (List.ofFn fun i : Fin k => List.replicate (p - 1) i).flatten
    have hw_len : w.length = k * (p - 1) := by
      simp [w, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hw_sorted : w.Pairwise (· ≤ ·) := by
      dsimp only [w]
      rw [List.pairwise_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [List.mem_ofFn] at hl
        rcases hl with ⟨i, rfl⟩
        exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · rw [List.pairwise_ofFn]
        intro i j hij x hx y hy
        rw [List.mem_replicate] at hx hy
        rw [hx.right, hy.right]
        exact le_of_lt hij
    have hw_count : ∀ a : Fin k, w.count a = p - 1 := by
      intro a
      dsimp only [w]
      rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia
        dsimp only [Function.comp_def]
        rw [List.count_replicate, beq_eq_false_iff_ne.mpr hia]
        rfl
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    refine ⟨w, hw_len, ?_, ?_⟩
    · rintro ⟨u, hune, hinf⟩
      cases u with
      | nil => exact hune rfl
      | cons a u' =>
        have hcnt_le : (wordPow (a :: u') p).count a ≤ w.count a := hinf.sublist.count_le a
        have hcnt_pow : ∀ m : ℕ, m ≤ (wordPow (a :: u') m).count a := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [wordPow, List.replicate_succ, List.flatten_cons, List.count_append]
            have h1 : 1 ≤ (a :: u').count a := by
              rw [List.count_cons_self]
              omega
            change m + 1 ≤ (a :: u').count a + (wordPow (a :: u') m).count a
            omega
        have := hcnt_pow p
        rw [hw_count a] at hcnt_le
        omega
    · rintro ⟨v, hvinf, hvdiv⟩
      exact not_isShirshovDivided_of_sorted hℓ
        (list_pairwise_sublist_of_infix hw_sorted hvinf) hvdiv
  · -- Constant binary words avoid all `ℓ`-divided factors for `ℓ ≥ 2`.
    intro N ℓ hℓ
    rintro ⟨v, hvinf, hvdiv⟩
    exact not_isShirshovDivided_of_sorted hℓ
      (list_pairwise_sublist_of_infix (List.pairwise_replicate.mpr (Or.inr le_rfl)) hvinf) hvdiv
  · -- Thue–Morse (cube-free) and Thue-ternary (square-free) have `ℓ`-divided factors of all orders.
    intro ℓ hℓ
    constructor
    · let fBool : Bool → Fin 2 := fun b => if b then 1 else 0
      let gFin2 : Fin 2 → Bool := fun x => decide (x = 1)
      have hg_strict : StrictMono gFin2 := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all [gFin2]
      have hgf : ∀ b : Bool, gFin2 (fBool b) = b := fun b => by cases b <;> rfl
      set N := shirshovThreshold 2 3 ℓ
      let w : List (Fin 2) := (wordSlice thueMorse 0 N).map fBool
      have hw_len : N ≤ w.length := by simp [w, wordSlice_length]
      have hw_back : w.map gFin2 = wordSlice thueMorse 0 N := by
        simp [w, List.map_map, Function.comp_def, hgf]
      rcases shirshov_unavoidability (k := 2) (p := 3) (ℓ := ℓ) (by decide) (by decide) hℓ w
          hw_len with ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · exfalso
        have h1 : (wordPow u 3).map gFin2 <:+: wordSlice thueMorse 0 N :=
          hw_back ▸ hupow.map gFin2
        rw [wordPow_map] at h1
        set u' := u.map gFin2
        have hcube : wordPow u' 3 = u' ++ u' ++ u' := by simp [wordPow, List.append_assoc]
        rw [hcube] at h1
        exact thueMorse_overlapFree_and_cubeFree.right u' (by simpa [u'] using hune)
          (isInfWordFactor_of_infix_wordSlice h1)
      · exact ⟨v.map gFin2, isInfWordFactor_of_infix_wordSlice (hw_back ▸ hvinf.map gFin2),
          isShirshovDivided_map_strictMono hg_strict hvdiv⟩
    · set N := shirshovThreshold 3 2 ℓ
      let w : List (Fin 3) := wordSlice thueTernary 0 N
      have hw_len : N ≤ w.length := by simp [w, wordSlice_length]
      rcases shirshov_unavoidability (k := 3) (p := 2) (ℓ := ℓ) (by decide) (by decide) hℓ w
          hw_len with ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · exfalso
        have hsq : wordPow u 2 = u ++ u := by simp [wordPow]
        rw [hsq] at hupow
        exact thueTernary_surjective_and_squareFree.right u hune
          (isInfWordFactor_of_infix_wordSlice hupow)
      · exact ⟨v, isInfWordFactor_of_infix_wordSlice hvinf, hvdiv⟩

end Cslib.Combinatorics.Words
