/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher
public import Mathlib.Computability.Partrec
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List

/-!
# Canonical Computable Halving Expanders and Online Layered Matching on `List ℕ`

This module makes the existential halving expanders (`exists_isHalvingExpander_fin`) and layered
online bipartite matchers (`LayeredMatcher`, `onlineLayeredMatch`) from `BipartiteMatcher`
explicitly computable:

1. **Flat table representation (`ValidLayerTable`):** A `(2 ^ (j + 1), 2 ^ j)`-halving expander
   from `Fin (2 ^ n)` to `Fin (4 * 2 ^ (j + 1))` of degree `n + 5` is encoded as a `List ℕ` of
   length `2 ^ n * (n + 5)`. Its validity predicate is expressed via primitive recursive bitmask
   folds (`countBits`, `trappedCount`) and proved to be a `ComputablePred`.
2. **Canonical computable search (`canonicalLayerTable`, `canonicalLayeredMatcher`):** Combining
   `exists_isHalvingExpander_fin` with `Nat.rfind`, we obtain a total `Computable₂` function
   `canonicalLayerTable n j` returning the canonical valid table for `(n, j)`, and assemble these
   into `canonicalLayeredMatcher n k : LayeredMatcher n k`.
3. **Computable online layered matching (`onlineLayeredMatchCanonical`):** We implement the
   top-down greedy online layered matcher directly on `List ℕ` tables, prove `Computable` for it,
   and establish exact agreement (`onlineLayeredMatchCanonical_eq`) with
   `onlineLayeredMatch (canonicalLayeredMatcher n k)` under `encodeMatchedLabel`.

## Main definitions

* `Cslib.Kolmogorov.canonicalLayerTable`: total computable canonical halving expander table.
* `Cslib.Kolmogorov.canonicalLayeredMatcher`: canonical `LayeredMatcher n k`.
* `Cslib.Kolmogorov.onlineLayeredMatchCanonical`: computable online layered matcher on `List ℕ`.

## Main results

* `Cslib.Kolmogorov.canonicalLayerTable_length`, `Cslib.Kolmogorov.canonicalLayerTable_getD_lt`,
  `Cslib.Kolmogorov.computable₂_canonicalLayerTable`: size, entry bound, and total computability
  of `canonicalLayerTable`.
* `Cslib.Kolmogorov.canonicalLayeredMatcher_layer_val`: lookup formula for
  `(canonicalLayeredMatcher n k).layer`.
* `Cslib.Kolmogorov.computable_onlineLayeredMatchCanonical`: computability of
  `onlineLayeredMatchCanonical`.
* `Cslib.Kolmogorov.onlineLayeredMatchCanonical_eq`: exact agreement between
  `onlineLayeredMatchCanonical` and `onlineLayeredMatch` under `encodeMatchedLabel`.

## References

* [A. A. Muchnik, *Conditional complexity and codes*][Muchnik2002]
* [D. Musatov, A. Romashchenko, and A. Shen, *Variations on Muchnik's Conditional Complexity
  Theorem*][MusatovRomashchenkoShen2011]
-/

public section

namespace Cslib.Kolmogorov

open Encodable

/-! ### Bitmask encoding of finite subsets -/

private def maskOfPred (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | M + 1 => maskOfPred f M + if f M then 2 ^ M else 0

private theorem maskOfPred_lt (f : ℕ → Bool) : ∀ M : ℕ, maskOfPred f M < 2 ^ M
  | 0 => by simp [maskOfPred]
  | M + 1 => by
    have ih := maskOfPred_lt f M
    simp only [maskOfPred]
    have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ]; omega
    split_ifs <;> omega

private theorem div_two_pow_mod_two_maskOfPred (f : ℕ → Bool) :
    ∀ (M w : ℕ), w < M → (maskOfPred f M / 2 ^ w) % 2 = if f w then 1 else 0
  | 0, _, hw => by omega
  | M + 1, w, hw => by
    simp only [maskOfPred]
    have hlt := maskOfPred_lt f M
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with hltM | hweq
    · have hpow_split : 2 ^ M = 2 ^ w * (2 * 2 ^ (M - 1 - w)) := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]
        congr 1
        omega
      cases hfM : f M
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact div_two_pow_mod_two_maskOfPred f M w hltM
      · simp only [↓reduceIte]
        rw [hpow_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.add_mul_mod_self_left]
        exact div_two_pow_mod_two_maskOfPred f M w hltM
    · subst w
      cases hfM : f M
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hlt,
          Nat.zero_mod]
      · simp only [↓reduceIte]
        rw [show maskOfPred f M + 2 ^ M = maskOfPred f M + 2 ^ M * 1 by ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt hlt]

private def countBits (mask M : ℕ) : ℕ :=
  (List.range M).foldl (fun acc w => acc + (mask / 2 ^ w) % 2) 0

private theorem countBits_eq_card_filter (mask M : ℕ) :
    countBits mask M =
      ((Finset.univ : Finset (Fin M)).filter fun w => (mask / 2 ^ w.val) % 2 = 1).card := by
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl (fun acc w => acc + (mask / 2 ^ w) % 2) 0 =
        ((Finset.range m).filter fun w => (mask / 2 ^ w) % 2 = 1).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hmod : (mask / 2 ^ m) % 2 = 0 ∨ (mask / 2 ^ m) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]
      · have hnot : m ∉ (Finset.range m).filter fun w => (mask / 2 ^ w) % 2 = 1 := by simp
        simp only [h1, ↓reduceIte, Finset.card_insert_of_notMem hnot]
  rw [countBits, hgen]
  refine Finset.card_bij (fun i _ => ⟨i, by simp_all⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.isLt, hw⟩, Fin.ext rfl⟩

private def allNeighborsInMask (g : List ℕ) (n mask x : ℕ) : Bool :=
  (List.range (n + 5)).foldl
    (fun ok s => ok && decide ((mask / 2 ^ g.getD (x * (n + 5) + s) 0) % 2 = 1)) true

private theorem allNeighborsInMask_eq_true_iff (g : List ℕ) (n mask x : ℕ) :
    allNeighborsInMask g n mask x = true ↔
      ∀ s < n + 5, (mask / 2 ^ g.getD (x * (n + 5) + s) 0) % 2 = 1 := by
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl
        (fun ok s => ok && decide ((mask / 2 ^ g.getD (x * (n + 5) + s) 0) % 2 = 1)) true = true ↔
      ∀ s < m, (mask / 2 ^ g.getD (x * (n + 5) + s) 0) % 2 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Bool.and_eq_true, decide_eq_true_eq, ih]
      exact ⟨fun ⟨h1, h2⟩ s hs => (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (h1 s) (· ▸ h2),
        fun h => ⟨fun s hs => h s (Nat.lt_succ_of_lt hs), h m (Nat.lt_succ_self m)⟩⟩
  exact hgen (n + 5)

private def trappedCount (g : List ℕ) (n mask : ℕ) : ℕ :=
  (List.range (2 ^ n)).foldl
    (fun acc x => if allNeighborsInMask g n mask x then acc + 1 else acc) 0

private theorem trappedCount_eq_card_filter (g : List ℕ) (n mask : ℕ) :
    trappedCount g n mask =
      ((Finset.univ : Finset (Fin (2 ^ n))).filter
        fun x => allNeighborsInMask g n mask x.val = true).card := by
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl
        (fun acc x => if allNeighborsInMask g n mask x then acc + 1 else acc) 0 =
        ((Finset.range m).filter fun x => allNeighborsInMask g n mask x = true).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      cases hm : allNeighborsInMask g n mask m
      · simp
      · have hnot : m ∉ (Finset.range m).filter fun x => allNeighborsInMask g n mask x = true := by
          simp
        simp only [↓reduceIte, Finset.card_insert_of_notMem hnot]
  rw [trappedCount, hgen]
  refine Finset.card_bij (fun i _ => ⟨i, by simp_all⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, hx⟩, Fin.ext rfl⟩

/-! ### Flat table validity and correspondence with `IsHalvingExpander` -/

private def ValidLayerMask (n j : ℕ) (g : List ℕ) (mask : ℕ) : Prop :=
  countBits mask (4 * 2 ^ (j + 1)) ≤ 2 ^ (j + 1) → trappedCount g n mask ≤ 2 ^ j

private def ValidLayerTable (n j : ℕ) (g : List ℕ) : Prop :=
  g.length = 2 ^ n * (n + 5) ∧
  (∀ i < g.length, g.getD i 0 < 4 * 2 ^ (j + 1)) ∧
  (∀ mask < 2 ^ (4 * 2 ^ (j + 1)), ValidLayerMask n j g mask)

private def layerOfTable (n j : ℕ) (g : List ℕ) (hg : ValidLayerTable n j g) :
    Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j + 1)) :=
  fun s x => ⟨g.getD (x.val * (n + 5) + s.val) 0, by
    refine hg.2.1 _ ?_
    rw [hg.1]
    have hx : x.val + 1 ≤ 2 ^ n := x.isLt
    have hs : s.val < n + 5 := s.isLt
    nlinarith⟩

private theorem isHalvingExpander_layerOfTable {n j : ℕ} {g : List ℕ}
    (hg : ValidLayerTable n j g) :
    IsHalvingExpander (layerOfTable n j g hg) (2 ^ (j + 1)) (2 ^ j) := by
  classical
  intro B hB
  let M : ℕ := 4 * 2 ^ (j + 1)
  let f : ℕ → Bool := fun w => if hw : w < M then decide (⟨w, hw⟩ ∈ B) else false
  let mask := maskOfPred f M
  have hmask_lt : mask < 2 ^ M := maskOfPred_lt f M
  have hbit : ∀ w : Fin M, (mask / 2 ^ w.val) % 2 = 1 ↔ w ∈ B := by
    intro w
    have h1 := div_two_pow_mod_two_maskOfPred f M w.val w.isLt
    simp only [f, w.isLt, ↓reduceDIte] at h1
    change (maskOfPred f M / 2 ^ w.val) % 2 = 1 ↔ w ∈ B
    rw [h1]
    by_cases hw : w ∈ B
    · simp [hw]
    · simp [hw]
  have hcnt : countBits mask M = B.card := by
    rw [countBits_eq_card_filter]
    have heq : (Finset.univ.filter fun w : Fin M => (mask / 2 ^ w.val) % 2 = 1) = B := by
      ext w
      simp [hbit w]
    rw [heq]
  have htrap : trappedCount g n mask =
      (Finset.univ.filter fun x : Fin (2 ^ n) => ∀ s : Fin (n + 5),
        layerOfTable n j g hg s x ∈ B).card := by
    rw [trappedCount_eq_card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, allNeighborsInMask_eq_true_iff]
    constructor
    · intro hx s
      exact (hbit (layerOfTable n j g hg s x)).mp (hx s.val s.isLt)
    · intro hx s hs
      exact (hbit (layerOfTable n j g hg ⟨s, hs⟩ x)).mpr (hx ⟨s, hs⟩)
  have hbound : trappedCount g n mask ≤ 2 ^ j := hg.2.2 mask hmask_lt (hcnt ▸ hB)
  rw [htrap] at hbound
  convert hbound

private theorem exists_validLayerTable (n j : ℕ) : ∃ g : List ℕ, ValidLayerTable n j g := by
  obtain ⟨h, hh⟩ := exists_isHalvingExpander_fin n (j + 1) (Nat.succ_pos j)
  let D : ℕ := n + 5
  let N : ℕ := 2 ^ n
  let g : List ℕ := (List.range (N * D)).map fun idx =>
    if hidx : idx < N * D then
      (h ⟨idx % D, Nat.mod_lt _ (by positivity)⟩
        ⟨idx / D, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩).val
    else 0
  have hg_len : g.length = N * D := by simp [g]
  have hg_get : ∀ (x : Fin N) (s : Fin D), g.getD (x.val * (n + 5) + s.val) 0 = (h s x).val := by
    intro x s
    have hidx : x.val * D + s.val < N * D := by
      have hx : x.val + 1 ≤ N := x.isLt
      have hs : s.val < D := s.isLt
      nlinarith
    have hlen : x.val * D + s.val < g.length := hg_len ▸ hidx
    change g.getD (x.val * D + s.val) 0 = (h s x).val
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      g, List.getElem_map, List.getElem_range, hidx, ↓reduceDIte]
    have hmod : (x.val * D + s.val) % D = s.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    have hdiv : (x.val * D + s.val) / D = x.val := by
      rw [Nat.mul_comm x.val D, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt s.isLt,
        Nat.add_zero]
    congr 1
    exact congrArg₂ h (Fin.ext hmod) (Fin.ext hdiv)
  refine ⟨g, hg_len, ?_, ?_⟩
  · intro i hi
    have hi' : i < N * D := hg_len ▸ hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      g, List.getElem_map, List.getElem_range, hi', ↓reduceDIte]
    exact (h _ _).isLt
  · intro mask _ hcnt
    let M : ℕ := 4 * 2 ^ (j + 1)
    let B : Finset (Fin M) := Finset.univ.filter fun w => (mask / 2 ^ w.val) % 2 = 1
    have hBcard : B.card ≤ 2 ^ (j + 1) := by
      rwa [← countBits_eq_card_filter]
    rw [trappedCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun x : Fin N => allNeighborsInMask g n mask x.val = true) =
        Finset.univ.filter fun x : Fin N => ∀ s : Fin D, h s x ∈ B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, allNeighborsInMask_eq_true_iff, B]
      constructor
      · intro hx s
        simpa only [hg_get x s] using hx s.val s.isLt
      · intro hx s hs
        simpa only [hg_get x ⟨s, hs⟩] using hx ⟨s, hs⟩
    rw [hfilt]
    have hres : (Finset.univ.filter fun x : Fin N => ∀ s : Fin D, h s x ∈ B).card ≤
        2 ^ (j + 1 - 1) := by
      convert hh B hBcard
    simpa only [Nat.add_sub_cancel] using hres

/-! ### Computability of `ValidLayerTable` and `canonicalLayerTable` -/

private theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec₂_countBits : Primrec₂ countBits := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (aw : ℕ × ℕ) =>
      aw.1 + (p.1 / 2 ^ aw.2) % 2 :=
    Primrec₂.mk <| Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst)
          (primrec₂_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 2))
  exact Primrec₂.mk <| (Primrec.list_foldl
    (Primrec.list_range.comp Primrec.snd) (Primrec.const 0) hstep).of_eq fun _ => rfl

private theorem primrec_allNeighborsInMask :
    Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ) => allNeighborsInMask p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (p : (List ℕ × ℕ) × (ℕ × ℕ)) (os : Bool × ℕ) =>
      os.1 && decide ((p.2.1 / 2 ^ p.1.1.getD (p.2.2 * (p.1.2 + 5) + os.2) 0) % 2 = 1) := by
    have hidx : Primrec fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        q.1.2.2 * (q.1.1.2 + 5) + q.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const 5)))
        (Primrec.snd.comp Primrec.snd)
    have hval : Primrec fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        q.1.1.1.getD (q.1.2.2 * (q.1.1.2 + 5) + q.2.2) 0 :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hidx
    have hbit : Primrec fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        decide ((q.1.2.1 / 2 ^ q.1.1.1.getD (q.1.2.2 * (q.1.1.2 + 5) + q.2.2) 0) % 2 = 1) :=
      Primrec.eq.decide.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (primrec₂_pow.comp (Primrec.const 2) hval))
          (Primrec.const 2))
        (Primrec.const 1)
    exact Primrec₂.mk <| Primrec.and.comp (Primrec.fst.comp Primrec.snd) hbit
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.const 5)))
    (Primrec.const true) hstep).of_eq fun _ => rfl

private theorem primrec_trappedCount :
    Primrec fun p : (List ℕ × ℕ) × ℕ => trappedCount p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (p : (List ℕ × ℕ) × ℕ) (ax : ℕ × ℕ) =>
      if allNeighborsInMask p.1.1 p.1.2 p.2 ax.2 then ax.1 + 1 else ax.1 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp
        (primrec_allNeighborsInMask.comp
          (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
        (Primrec.const true))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp
      (primrec₂_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
    (Primrec.const 0) hstep).of_eq fun _ => rfl

private theorem computablePred_validLayerMask :
    ComputablePred fun q : ((ℕ × ℕ) × List ℕ) × ℕ =>
      ValidLayerMask q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec₂_pow.to_comp
  have hn : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hj : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hg : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2 :=
    Computable.snd.comp Computable.fst
  have hmask : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.2 := Computable.snd
  have hM : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ => 4 * 2 ^ (q.1.1.2 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (hpow.comp (Computable.const 2) (Computable.succ.comp hj))
  have hcnt := ComputablePred.nat_le (primrec₂_countBits.to_comp.comp hmask hM)
    (hpow.comp (Computable.const 2) (Computable.succ.comp hj))
  have htrap := ComputablePred.nat_le
    (primrec_trappedCount.to_comp.comp (Computable.pair (Computable.pair hg hn) hmask))
    (hpow.comp (Computable.const 2) hj)
  exact ComputablePred.imp hcnt htrap

private theorem computablePred_validLayerTable :
    ComputablePred fun p : (ℕ × ℕ) × List ℕ => ValidLayerTable p.1.1 p.1.2 p.2 := by
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec₂_pow.to_comp
  have hn : Computable fun p : (ℕ × ℕ) × List ℕ => p.1.1 :=
    Computable.fst.comp Computable.fst
  have hj : Computable fun p : (ℕ × ℕ) × List ℕ => p.1.2 :=
    Computable.snd.comp Computable.fst
  have hg : Computable fun p : (ℕ × ℕ) × List ℕ => p.2 := Computable.snd
  have hM : Computable fun p : (ℕ × ℕ) × List ℕ => 4 * 2 ^ (p.1.2 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (hpow.comp (Computable.const 2) (Computable.succ.comp hj))
  have h1 : ComputablePred fun p : (ℕ × ℕ) × List ℕ =>
      p.2.length = 2 ^ p.1.1 * (p.1.1 + 5) :=
    (Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp hg)
      (Primrec.nat_mul.to_comp.comp (hpow.comp (Computable.const 2) hn)
        (Primrec.nat_add.to_comp.comp hn (Computable.const 5)))).computablePred
  have h2 : ComputablePred fun p : (ℕ × ℕ) × List ℕ =>
      ∀ i < p.2.length, p.2.getD i 0 < 4 * 2 ^ (p.1.2 + 1) :=
    ComputablePred.forall_lt
      (p := fun (p : (ℕ × ℕ) × List ℕ) (i : ℕ) => p.2.getD i 0 < 4 * 2 ^ (p.1.2 + 1))
      (ComputablePred.nat_lt
        ((Primrec.list_getD 0).to_comp.comp (hg.comp Computable.fst) Computable.snd)
        (hM.comp Computable.fst))
      (Computable.list_length.comp hg)
  have h3 : ComputablePred fun p : (ℕ × ℕ) × List ℕ =>
      ∀ mask < 2 ^ (4 * 2 ^ (p.1.2 + 1)), ValidLayerMask p.1.1 p.1.2 p.2 mask :=
    ComputablePred.forall_lt
      (p := fun (p : (ℕ × ℕ) × List ℕ) (mask : ℕ) => ValidLayerMask p.1.1 p.1.2 p.2 mask)
      computablePred_validLayerMask
      (hpow.comp (Computable.const 2) hM)
  exact ForMathlib.ComputablePred.and h1 (ForMathlib.ComputablePred.and h2 h3)

private theorem computablePred_validLayerCode :
    ComputablePred fun p : (ℕ × ℕ) × ℕ =>
      ∃ g : List ℕ, Encodable.decode (α := List ℕ) p.2 = some g ∧
        ValidLayerTable p.1.1 p.1.2 g := by
  obtain ⟨b, hb, hbp⟩ := ComputablePred.computable_iff.mp computablePred_validLayerTable
  let ind : (ℕ × ℕ) × ℕ → Bool := fun p =>
    match Encodable.decode (α := List ℕ) p.2 with
    | Option.none => false
    | some g => b (p.1, g)
  have hind : Computable ind :=
    (Computable.option_casesOn (Computable.decode.comp Computable.snd)
      (Computable.const false)
      (hb.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂).of_eq
      fun p => by
        dsimp only [ind]
        cases Encodable.decode (α := List ℕ) p.2 <;> rfl
  refine ComputablePred.computable_iff.mpr ⟨ind, hind, funext fun ⟨⟨n, j⟩, code⟩ => propext ?_⟩
  simp only [ind]
  cases hdec : Encodable.decode (α := List ℕ) code with
  | none => simp
  | some g =>
    have hspec : ValidLayerTable n j g = (b ((n, j), g) = true) := congrFun hbp ((n, j), g)
    simp [hspec]

private noncomputable def validLayerCodeIndicator : (ℕ × ℕ) × ℕ → Bool :=
  (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose

private theorem computable_validLayerCodeIndicator : Computable validLayerCodeIndicator :=
  (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose_spec.1

private theorem validLayerCodeIndicator_eq_true_iff (n j code : ℕ) :
    validLayerCodeIndicator ((n, j), code) = true ↔
      ∃ g : List ℕ, Encodable.decode (α := List ℕ) code = some g ∧ ValidLayerTable n j g := by
  have h := congrFun
    (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose_spec.2 ((n, j), code)
  exact eq_iff_iff.mp h.symm

private theorem exists_validLayerCodeIndicator_true (n j : ℕ) :
    ∃ code : ℕ, validLayerCodeIndicator ((n, j), code) = true := by
  obtain ⟨g, hg⟩ := exists_validLayerTable n j
  refine ⟨Encodable.encode g, (validLayerCodeIndicator_eq_true_iff n j _).mpr ⟨g, ?_, hg⟩⟩
  exact Encodable.encodek g

private noncomputable def canonicalLayerCodePart (nj : ℕ × ℕ) : Part ℕ :=
  Nat.rfind fun code => Part.some (validLayerCodeIndicator (nj, code))

private theorem dom_canonicalLayerCodePart (nj : ℕ × ℕ) : (canonicalLayerCodePart nj).Dom := by
  obtain ⟨code, hcode⟩ := exists_validLayerCodeIndicator_true nj.1 nj.2
  exact Nat.rfind_dom.mpr ⟨code, Part.mem_some_iff.mpr hcode.symm, fun _ => trivial⟩

/-- The canonical computable halving expander table for `(n, j)`, obtained by searching for the
first valid table code under `validLayerCodeIndicator`. -/
noncomputable def canonicalLayerTable (n j : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ)
    ((canonicalLayerCodePart (n, j)).get (dom_canonicalLayerCodePart (n, j)))).getD []

private theorem validLayerTable_canonical (n j : ℕ) :
    ValidLayerTable n j (canonicalLayerTable n j) := by
  have hmem : (canonicalLayerCodePart (n, j)).get (dom_canonicalLayerCodePart (n, j)) ∈
      canonicalLayerCodePart (n, j) := Part.get_mem _
  have hspec := Nat.rfind_spec hmem
  have htrue : validLayerCodeIndicator
      ((n, j), (canonicalLayerCodePart (n, j)).get (dom_canonicalLayerCodePart (n, j))) = true :=
    (Part.mem_some_iff.mp hspec).symm
  obtain ⟨g, hdec, hg⟩ := (validLayerCodeIndicator_eq_true_iff n j _).mp htrue
  unfold canonicalLayerTable
  rw [hdec]
  exact hg

/-- The canonical table for `(n, j)` has length `2 ^ n * (n + 5)`. -/
@[simp]
theorem canonicalLayerTable_length (n j : ℕ) :
    (canonicalLayerTable n j).length = 2 ^ n * (n + 5) :=
  (validLayerTable_canonical n j).1

/-- Every entry of `canonicalLayerTable n j` lies strictly below `4 * 2 ^ (j + 1)`. -/
theorem canonicalLayerTable_getD_lt {n j i : ℕ} (hi : i < 2 ^ n * (n + 5)) :
    (canonicalLayerTable n j).getD i 0 < 4 * 2 ^ (j + 1) :=
  (validLayerTable_canonical n j).2.1 i ((canonicalLayerTable_length n j).symm ▸ hi)

/-- `canonicalLayerTable` is a total computable function of `(n, j)`. -/
theorem computable₂_canonicalLayerTable : Computable₂ canonicalLayerTable := by
  have hr : Partrec canonicalLayerCodePart :=
    Partrec.rfind (Computable₂.partrec₂
      (f := fun (nj : ℕ × ℕ) (code : ℕ) => validLayerCodeIndicator (nj, code))
      computable_validLayerCodeIndicator.to₂)
  have hcode : Computable fun nj : ℕ × ℕ =>
      (canonicalLayerCodePart nj).get (dom_canonicalLayerCodePart nj) := by
    change Partrec fun nj : ℕ × ℕ =>
      Part.some ((canonicalLayerCodePart nj).get (dom_canonicalLayerCodePart nj))
    have heq : (fun nj : ℕ × ℕ =>
        Part.some ((canonicalLayerCodePart nj).get (dom_canonicalLayerCodePart nj))) =
        canonicalLayerCodePart := by
      funext nj
      exact Part.ext' (by simp [dom_canonicalLayerCodePart]) fun _ _ => rfl
    rwa [heq]
  have hdec : Computable fun nj : ℕ × ℕ =>
      (Encodable.decode (α := List ℕ)
        ((canonicalLayerCodePart nj).get (dom_canonicalLayerCodePart nj))).getD [] :=
    Computable.option_getD (Computable.decode.comp hcode) (Computable.const [])
  exact hdec.to₂

/-- The canonical computable `k`-layer online bipartite matcher on `Fin (2 ^ n)` (realizing the
layered online matching of [Muchnik][Muchnik2002] and
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] with computable halving tables). -/
noncomputable def canonicalLayeredMatcher (n k : ℕ) : LayeredMatcher n k where
  layer j := layerOfTable n j.val (canonicalLayerTable n j.val) (validLayerTable_canonical n j.val)
  isHalving j := isHalvingExpander_layerOfTable (validLayerTable_canonical n j.val)

/-- Lookup formula for the layers of `canonicalLayeredMatcher`. -/
theorem canonicalLayeredMatcher_layer_val (n k : ℕ) (j : Fin k) (s : Fin (n + 5))
    (x : Fin (2 ^ n)) :
    ((canonicalLayeredMatcher n k).layer j s x).val =
      (canonicalLayerTable n j.val).getD (x.val * (n + 5) + s.val) 0 := by
  dsimp only [canonicalLayeredMatcher, layerOfTable]

/-! ### Computable online layered matching on `List ℕ` -/

private def listMemNat (l : List ℕ) (v : ℕ) : Bool :=
  l.foldl (fun acc u => acc || decide (u = v)) false

private theorem listMemNat_eq_true_iff (l : List ℕ) (v : ℕ) :
    listMemNat l v = true ↔ v ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [listMemNat]
  | append_singleton l u ih =>
    simp only [listMemNat, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_append, List.mem_singleton] at ih ⊢
    rw [ih, eq_comm]

private theorem primrec₂_listMemNat : Primrec₂ listMemNat := by
  have hstep : Primrec₂ fun (p : List ℕ × ℕ) (au : Bool × ℕ) =>
      au.1 || decide (au.2 = p.2) :=
    Primrec₂.mk <| Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact Primrec₂.mk <| (Primrec.list_foldl Primrec.fst (Primrec.const false) hstep).of_eq
    fun _ => rfl

private def firstUnusedNeighbor (g : List ℕ) (D : ℕ) (used : List ℕ) (x : ℕ) : Option ℕ :=
  (List.range D).foldl (fun acc s =>
    match acc with
    | some v => some v
    | none =>
      let v := g.getD (x * D + s) 0
      if listMemNat used v then none else some v) none

private theorem firstUnusedNeighbor_eq_find (g : List ℕ) (D : ℕ) (used : List ℕ) (x : ℕ) :
    firstUnusedNeighbor g D used x =
      ((List.finRange D).find? fun s => decide (g.getD (x * D + s.val) 0 ∉ used)).map
        fun s => g.getD (x * D + s.val) 0 := by
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl (fun acc s =>
        match acc with
        | some v => some v
        | none =>
          let v := g.getD (x * D + s) 0
          if listMemNat used v then none else some v) none =
        ((List.range m).find? fun s => decide (g.getD (x * D + s) 0 ∉ used)).map
          fun s => g.getD (x * D + s) 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        List.find?_append]
      cases hprev : (List.range m).find? fun s => decide (g.getD (x * D + s) 0 ∉ used) with
      | some s₀ => simp
      | none =>
        simp only [Option.map_none, List.find?_cons, List.find?_nil, Option.none_or]
        by_cases hmem : g.getD (x * D + m) 0 ∈ used
        · have hmT : listMemNat used (g.getD (x * D + m) 0) = true :=
            (listMemNat_eq_true_iff _ _).mpr hmem
          simp only [hmT, ↓reduceIte, hmem, not_true_eq_false, decide_false, Option.map_none]
        · have hmF : listMemNat used (g.getD (x * D + m) 0) = false :=
            Bool.eq_false_iff.mpr fun ht => hmem ((listMemNat_eq_true_iff _ _).mp ht)
          simp only [hmF, Bool.false_eq_true, ↓reduceIte, hmem, not_false_eq_true, decide_true,
            Option.map_some]
  rw [firstUnusedNeighbor, hgen D]
  have hfr : List.range D = (List.finRange D).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  rw [hfr, List.find?_map, Option.map_map]
  rfl

private def greedyLayerMatchNatStep (g : List ℕ) (D : ℕ)
    (st : List (ℕ × ℕ) × List ℕ × List ℕ) (x : ℕ) :
    List (ℕ × ℕ) × List ℕ × List ℕ :=
  match firstUnusedNeighbor g D st.2.2 x with
  | some v => (st.1 ++ [(x, v)], st.2.1, st.2.2 ++ [v])
  | none => (st.1, st.2.1 ++ [x], st.2.2)

private theorem greedyLayerMatchNat_eq {n j : ℕ} {g : List ℕ} (hg : ValidLayerTable n j g)
    (xs : List (Fin (2 ^ n))) :
    let stNat := (xs.map Fin.val).foldl (greedyLayerMatchNatStep g (n + 5)) ([], [], [])
    let stFin := xs.foldl (greedyLayerMatchStep (layerOfTable n j g hg)) ([], [], [])
    stNat.1 = (stFin.1.map fun t => (t.1.val, t.2.2.val)) ∧
      stNat.2.1 = stFin.2.1.map Fin.val ∧
      stNat.2.2 = stFin.2.2.map Fin.val := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rcases ih with ⟨ih1, ih2, ih3⟩
    set stNat := (xs.map Fin.val).foldl (greedyLayerMatchNatStep g (n + 5)) ([], [], [])
    set stFin := xs.foldl (greedyLayerMatchStep (layerOfTable n j g hg)) ([], [], [])
    simp only [greedyLayerMatchNatStep, greedyLayerMatchStep, firstUnusedNeighbor_eq_find]
    have hpred : (fun s : Fin (n + 5) =>
        decide (g.getD (x.val * (n + 5) + s.val) 0 ∉ stNat.2.2)) =
        (fun s : Fin (n + 5) => decide (layerOfTable n j g hg s x ∉ stFin.2.2)) := by
      funext s
      rw [ih3]
      have hmem : g.getD (x.val * (n + 5) + s.val) 0 ∈ stFin.2.2.map Fin.val ↔
          layerOfTable n j g hg s x ∈ stFin.2.2 := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨w, hw, hweq⟩
          have : w = layerOfTable n j g hg s x := Fin.ext hweq
          rwa [← this]
        · intro hx
          exact ⟨layerOfTable n j g hg s x, hx, rfl⟩
      exact decide_eq_decide.mpr (not_iff_not.mpr hmem)
    rw [hpred]
    cases (List.finRange (n + 5)).find?
        (fun s : Fin (n + 5) => decide (layerOfTable n j g hg s x ∉ stFin.2.2)) with
    | none => simp [ih1, ih2, ih3]
    | some s => simp [ih1, ih2, ih3, layerOfTable]

private noncomputable def onlineLayeredMatchStep (n k step : ℕ)
    (prev : List (ℕ × ℕ) × List ℕ) : List (ℕ × ℕ) × List ℕ :=
  let j := k - 1 - step
  let g := canonicalLayerTable n j
  let st := prev.2.foldl (greedyLayerMatchNatStep g (n + 5)) ([], [], [])
  let top := st.1.map fun p => (p.1, 8 * 2 ^ j - 7 + p.2)
  (prev.1 ++ top, st.2.1)

private noncomputable def onlineLayeredMatchLoop (n k : ℕ) (xs : List ℕ) :
    ℕ → List (ℕ × ℕ) × List ℕ
  | 0 => ([], xs)
  | step + 1 => onlineLayeredMatchStep n k step (onlineLayeredMatchLoop n k xs step)

/-- Computable online layered matching on `List ℕ` using `canonicalLayerTable`, outputting
`(x, encodedLabel)` pairs. -/
noncomputable def onlineLayeredMatchCanonical (n k : ℕ) (xs : List ℕ) : List (ℕ × ℕ) :=
  let final := onlineLayeredMatchLoop n k xs k
  match final.2 with
  | [] => final.1
  | x :: _ => final.1 ++ [(x, 0)]

private theorem onlineLayeredMatchLoop_add (n k : ℕ) (xs : List ℕ) :
    ∀ (step : ℕ),
      (onlineLayeredMatchLoop n (k + 1) xs (step + 1)).1 =
        ((xs.foldl (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5)) ([], [], [])).1.map
          fun p => (p.1, 8 * 2 ^ k - 7 + p.2)) ++
        (onlineLayeredMatchLoop n k
          (xs.foldl (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5))
            ([], [], [])).2.1 step).1 ∧
      (onlineLayeredMatchLoop n (k + 1) xs (step + 1)).2 =
        (onlineLayeredMatchLoop n k
          (xs.foldl (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5))
            ([], [], [])).2.1 step).2
  | 0 => by
    simp [onlineLayeredMatchLoop, onlineLayeredMatchStep]
  | step + 1 => by
    obtain ⟨ih1, ih2⟩ := onlineLayeredMatchLoop_add n k xs step
    have hL : onlineLayeredMatchLoop n (k + 1) xs (step + 2) =
        onlineLayeredMatchStep n (k + 1) (step + 1)
          (onlineLayeredMatchLoop n (k + 1) xs (step + 1)) := rfl
    have hR : onlineLayeredMatchLoop n k
          (xs.foldl (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5))
            ([], [], [])).2.1 (step + 1) =
        onlineLayeredMatchStep n k step
          (onlineLayeredMatchLoop n k
            (xs.foldl (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5))
              ([], [], [])).2.1 step) := rfl
    rw [hL, hR]
    simp only [onlineLayeredMatchStep, ih1, ih2]
    have hj : k + 1 - 1 - (step + 1) = k - 1 - step := by omega
    rw [hj, List.append_assoc]
    exact ⟨rfl, rfl⟩

/-- Exact agreement between the computable `List ℕ` matcher `onlineLayeredMatchCanonical` and the
typed matcher `onlineLayeredMatch (canonicalLayeredMatcher n k)` under `encodeMatchedLabel`. -/
theorem onlineLayeredMatchCanonical_eq (n : ℕ) :
    ∀ (k : ℕ) (xs : List (Fin (2 ^ n))),
      onlineLayeredMatchCanonical n k (xs.map Fin.val) =
        (onlineLayeredMatch (canonicalLayeredMatcher n k) xs).map
          fun (x, _, lbl) => (x.val, encodeMatchedLabel lbl)
  | 0, xs => by
    cases xs with
    | nil => simp [onlineLayeredMatchCanonical, onlineLayeredMatchLoop, onlineLayeredMatch]
    | cons x xs' =>
      simp [onlineLayeredMatchCanonical, onlineLayeredMatchLoop, onlineLayeredMatch,
        encodeMatchedLabel]
  | k + 1, xs => by
    have hsplit := onlineLayeredMatchLoop_add n k (xs.map Fin.val) k
    have hstep := greedyLayerMatchNat_eq (validLayerTable_canonical n k) xs
    set stNat := (xs.map Fin.val).foldl
      (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5)) ([], [], [])
    set stFin := xs.foldl
      (greedyLayerMatchStep ((canonicalLayeredMatcher n (k + 1)).layer (Fin.last k))) ([], [], [])
    have hst1 : stNat.1 = stFin.1.map fun t => (t.1.val, t.2.2.val) := hstep.1
    have hst2 : stNat.2.1 = stFin.2.1.map Fin.val := hstep.2.1
    have htail : (canonicalLayeredMatcher n (k + 1)).tail = canonicalLayeredMatcher n k := by
      cases k <;> rfl
    have hih := onlineLayeredMatchCanonical_eq n k stFin.2.1
    have htop_eq : onlineLayeredMatchCanonical n (k + 1) (xs.map Fin.val) =
        (stNat.1.map fun p => (p.1, 8 * 2 ^ k - 7 + p.2)) ++
          onlineLayeredMatchCanonical n k stNat.2.1 := by
      dsimp only [onlineLayeredMatchCanonical]
      rw [hsplit.1, hsplit.2]
      cases (onlineLayeredMatchLoop n k stNat.2.1 k).2 with
      | nil => rfl
      | cons x _ => simp [List.append_assoc]
    rw [htop_eq, hst2, hih, hst1, ← htail]
    simp only [onlineLayeredMatch, greedyLayerMatch, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · simp only [Function.comp_def, encodeMatchedLabel, Fin.val_last]
      rfl
    · refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def]
      cases t.2.2 <;> simp [MatchedLabel.castSucc, encodeMatchedLabel]

private theorem primrec_firstUnusedNeighbor :
    Primrec fun p : (List ℕ × ℕ) × (List ℕ × ℕ) =>
      firstUnusedNeighbor p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (p : (List ℕ × ℕ) × (List ℕ × ℕ)) (as : Option ℕ × ℕ) =>
      match as.1 with
      | some v => some v
      | none =>
        let v := p.1.1.getD (p.2.2 * p.1.2 + as.2) 0
        if listMemNat p.2.1 v then none else some v := by
    have hidx : Primrec fun q : ((List ℕ × ℕ) × (List ℕ × ℕ)) × (Option ℕ × ℕ) =>
        q.1.2.2 * q.1.1.2 + q.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)
    have hv : Primrec fun q : ((List ℕ × ℕ) × (List ℕ × ℕ)) × (Option ℕ × ℕ) =>
        q.1.1.1.getD (q.1.2.2 * q.1.1.2 + q.2.2) 0 :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hidx
    have hnone : Primrec fun q : ((List ℕ × ℕ) × (List ℕ × ℕ)) × (Option ℕ × ℕ) =>
        if listMemNat q.1.2.1 (q.1.1.1.getD (q.1.2.2 * q.1.1.2 + q.2.2) 0) then none
        else some (q.1.1.1.getD (q.1.2.2 * q.1.1.2 + q.2.2) 0) :=
      Primrec.ite
        (Primrec.eq.comp
          (primrec₂_listMemNat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) hv)
          (Primrec.const true))
        (Primrec.const none)
        (Primrec.option_some.comp hv)
    exact Primrec₂.mk <| (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) hnone
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun ⟨p, ⟨acc, s⟩⟩ => by
        cases acc <;> rfl
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.const none) hstep).of_eq fun _ => rfl

private theorem primrec_greedyLayerMatchNatStep :
    Primrec fun p : (List ℕ × ℕ) × ((List (ℕ × ℕ) × List ℕ × List ℕ) × ℕ) =>
      greedyLayerMatchNatStep p.1.1 p.1.2 p.2.1 p.2.2 := by
  let S := List (ℕ × ℕ) × List ℕ × List ℕ
  let P := (List ℕ × ℕ) × (S × ℕ)
  have hfun : Primrec fun p : P => firstUnusedNeighbor p.1.1 p.1.2 p.2.1.2.2 p.2.2 :=
    primrec_firstUnusedNeighbor.comp
      (Primrec.pair (Primrec.fst (α := List ℕ × ℕ) (β := S × ℕ))
        (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)))
  have hnone : Primrec fun p : P => (p.2.1.1, p.2.1.2.1 ++ [p.2.2], p.2.1.2.2) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair
        (Primrec.list_append.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hsome : Primrec₂ fun (p : P) (v : ℕ) =>
      (p.2.1.1 ++ [(p.2.2, v)], p.2.1.2.1, p.2.1.2.2 ++ [v]) :=
    Primrec₂.mk <| Primrec.pair
      (Primrec.list_append.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
          (Primrec.const [])))
      (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.list_append.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  exact (Primrec.option_casesOn hfun hnone hsome).of_eq fun p => by
    unfold greedyLayerMatchNatStep
    cases firstUnusedNeighbor p.1.1 p.1.2 p.2.1.2.2 p.2.2 <;> rfl

private theorem primrec_greedyLayerMatchNat :
    Primrec fun p : (List ℕ × ℕ) × List ℕ =>
      p.2.foldl (greedyLayerMatchNatStep p.1.1 p.1.2) ([], [], []) := by
  let S := List (ℕ × ℕ) × List ℕ × List ℕ
  have hstep : Primrec₂ fun (p : (List ℕ × ℕ) × List ℕ) (sx : S × ℕ) =>
      greedyLayerMatchNatStep p.1.1 p.1.2 sx.1 sx.2 :=
    Primrec₂.mk <| primrec_greedyLayerMatchNatStep.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_foldl Primrec.snd (Primrec.const ([], [], [])) hstep).of_eq fun _ => rfl

private theorem primrec_shiftLayerLabels :
    Primrec fun jl : ℕ × List (ℕ × ℕ) =>
      jl.2.map fun p => (p.1, 8 * 2 ^ jl.1 - 7 + p.2) := by
  have hf : Primrec₂ fun (jl : ℕ × List (ℕ × ℕ)) (p : ℕ × ℕ) =>
      (p.1, 8 * 2 ^ jl.1 - 7 + p.2) :=
    Primrec₂.mk <| Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp
        (Primrec.nat_sub.comp
          (Primrec.nat_mul.comp (Primrec.const 8)
            (primrec₂_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
          (Primrec.const 7))
        (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_map Primrec.snd hf).of_eq fun _ => rfl

private theorem computable_onlineLayeredMatchStep :
    Computable fun s : ((ℕ × ℕ) × List ℕ) × (ℕ × (List (ℕ × ℕ) × List ℕ)) =>
      onlineLayeredMatchStep s.1.1.1 s.1.1.2 s.2.1 s.2.2 := by
  let A := ((ℕ × ℕ) × List ℕ) × (ℕ × (List (ℕ × ℕ) × List ℕ))
  have hn : Computable fun s : A => s.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hk : Computable fun s : A => s.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hst_idx : Computable fun s : A => s.2.1 :=
    Computable.fst.comp Computable.snd
  have hprev : Computable fun s : A => s.2.2 :=
    Computable.snd.comp Computable.snd
  have hj : Computable fun s : A => s.1.1.2 - 1 - s.2.1 :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp hk (Computable.const 1)) hst_idx
  have hg : Computable fun s : A => canonicalLayerTable s.1.1.1 (s.1.1.2 - 1 - s.2.1) :=
    computable₂_canonicalLayerTable.comp hn hj
  have hD : Computable fun s : A => s.1.1.1 + 5 :=
    Primrec.nat_add.to_comp.comp hn (Computable.const 5)
  have hst := primrec_greedyLayerMatchNat.to_comp.comp
    (Computable.pair (Computable.pair hg hD) (Computable.snd.comp hprev))
  have htop := primrec_shiftLayerLabels.to_comp.comp
    (Computable.pair hj (Computable.fst.comp hst))
  exact (Computable.pair
    (Computable.list_append.comp (Computable.fst.comp hprev) htop)
    (Computable.fst.comp (Computable.snd.comp hst))).of_eq fun _ => rfl

/-- `onlineLayeredMatchCanonical` is computable in `(n, k, xs)`. -/
theorem computable_onlineLayeredMatchCanonical :
    Computable fun (((n, k), xs) : (ℕ × ℕ) × List ℕ) => onlineLayeredMatchCanonical n k xs := by
  have hloop : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ =>
      onlineLayeredMatchLoop q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    have hrec := Computable.nat_rec
      (f := fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.2)
      (g := fun q : ((ℕ × ℕ) × List ℕ) × ℕ => (([] : List (ℕ × ℕ)), q.1.2))
      (h := fun q sn => onlineLayeredMatchStep q.1.1.1 q.1.1.2 sn.1 sn.2)
      Computable.snd
      (Computable.pair (Computable.const []) (Computable.snd.comp Computable.fst))
      (computable_onlineLayeredMatchStep.comp
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    exact hrec.of_eq fun ⟨⟨⟨n, k⟩, xs⟩, step⟩ => by
      induction step with
      | zero => rfl
      | succ step ih =>
        change onlineLayeredMatchStep n k step
          (Nat.rec ([], xs) (fun s prev => onlineLayeredMatchStep n k s prev) step) =
          onlineLayeredMatchStep n k step (onlineLayeredMatchLoop n k xs step)
        rw [ih]
  have hfin := hloop.comp (Computable.pair Computable.id (Computable.snd.comp Computable.fst))
  have hcase : Primrec fun fl : List (ℕ × ℕ) × List ℕ =>
      match fl.2 with
      | [] => fl.1
      | x :: _ => fl.1 ++ [(x, 0)] :=
    (Primrec.list_casesOn Primrec.snd Primrec.fst
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
          (Primrec.const []))).to₂).of_eq fun ⟨a, b⟩ => by cases b <;> rfl
  exact (hcase.to_comp.comp hfin).of_eq fun _ => rfl

end Cslib.Kolmogorov
