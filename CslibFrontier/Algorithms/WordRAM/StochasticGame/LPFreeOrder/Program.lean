/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# LP-Free Simple Stochastic Games: CSR Encoding, Word-RAM Layout, and Early-Phase Subroutines

`runNestedAttrBFS_amortized_spec` pays for each popped vertex and incoming arc once
across *all* attractor levels. Its memory cost bound is `11 n + 9 m + 5 (r + 1)`.

This module builds the verified Word-RAM solver infrastructure for the LP-free permutation-order
Simple Stochastic Game (SSG) algorithm on top of `LPFreeOrder.Theory`:

1. **CSR word encoding**: `SSGInstance`, `ssgOffset`, `SSGInstance.encode`, and
   `SSGInstance.encode_injective`.
2. **Pure algorithmic kernels**: sign-magnitude Bareiss cell update (`decodeSM`,
   `signedBareissCell`), reverse adjacency (`revAdj`), and pure lexicographic next-permutation
   enumeration (`nextPermList`, `nextPermList_reaches_all`).
3. **Static Word-RAM scratch layout and verified subroutines**: `SSGParams`, `initRandAndRevCSR`,
   `runNestedAttrBFS`, `nextPermProg`, their exact `WordRAM` realization certificates
   (`realizes_initRandAndRevCSR`, `realizes_runNestedAttrBFS`, `realizes_nextPermProg`), and
   their functional and time specifications (`initRandAndRevCSR_spec`, `runNestedAttrBFS_spec`,
   `nextPermProg_spec`).
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

/-! ## CSR Word Encoding, Pure Bareiss/Permutation Kernels, and Verified Word-RAM Subroutines

CSR word encoding (`SSGInstance`, `ssgOffset`, `SSGInstance.encode`), pure sign-magnitude Bareiss
cell kernel (`signedBareissCell`), and the `Basis.exact` Word-RAM subroutines `initRandAndRevCSR`,
`runNestedAttrBFS`, and `nextPermProg`. -/

/-- A Simple Stochastic Game decision instance `(game, start)`. -/
structure SSGInstance where
  /-- Underlying Simple Stochastic Game. -/
  game : SimpleStochasticGame
  /-- Starting vertex queried for `v*(start) ≥ 1 / 2`. -/
  start : Fin game.n

/-- Unweighted CSR offset of vertex `u` in `G`, reusing `Cslib.Algorithms.WordRAM.CSR.offset`. -/
@[expose] def ssgOffset (G : SimpleStochasticGame) (u : ℕ) : ℕ :=
  Cslib.Algorithms.WordRAM.CSR.offset G.n (fun x => (G.adj x).map fun w => (w, ())) u

theorem ssgOffset_succ (G : SimpleStochasticGame) {u : ℕ} (hu : u < G.n) :
    ssgOffset G (u + 1) = ssgOffset G u + (G.adj ⟨u, hu⟩).length := by
  simpa [ssgOffset] using
    Cslib.Algorithms.WordRAM.CSR.offset_succ G.n (fun x => (G.adj x).map fun w => (w, ())) hu

theorem ssgOffset_n (G : SimpleStochasticGame) : ssgOffset G G.n = G.m := by
  simpa [ssgOffset, SimpleStochasticGame.m, Cslib.Algorithms.WordRAM.CSR.m] using
    Cslib.Algorithms.WordRAM.CSR.offset_n G.n (fun x => (G.adj x).map fun w => (w, ()))

theorem ssgOffset_zero (G : SimpleStochasticGame) : ssgOffset G 0 = 0 := by
  simp [ssgOffset, Cslib.Algorithms.WordRAM.CSR.offset]

/-- CSR word-list encoding of an `SSGInstance`:
`[n, m, start, r] ++ vtypeTags[0..n-1] ++ offsets[0..n] ++ edgeTargets[0..m-1] ++
 avgLeft[0..n-1] ++ avgRight[0..n-1]`. -/
@[expose] def SSGInstance.encode (inst : SSGInstance) : List ℕ :=
  let G := inst.game
  [G.n, G.m, inst.start.val, G.r] ++
    (List.finRange G.n).map (fun u => (G.vtype u).tag) ++
    (List.range (G.n + 1)).map (ssgOffset G) ++
    (List.finRange G.n).flatMap (fun u => (G.adj u).map Fin.val) ++
    (List.finRange G.n).map (fun u => (G.avgLeft u).val) ++
    (List.finRange G.n).map (fun u => (G.avgRight u).val)

theorem SSGInstance.encode_length (inst : SSGInstance) :
    inst.encode.length = 4 * inst.game.n + inst.game.m + 5 := by
  have hedge : ((List.finRange inst.game.n).flatMap
      (fun u => (inst.game.adj u).map Fin.val)).length = inst.game.m := by
    simp [SimpleStochasticGame.m, List.length_flatMap, ← Fin.sum_univ_def]
  simp [SSGInstance.encode, hedge]
  omega

private theorem flatMap_adj_eq_of_eq {n : ℕ} {f g : Fin n → List (Fin n)}
    (hoff : ∀ u : Fin n, (f u).length = (g u).length)
    (hflat : (List.finRange n).flatMap (fun u => (f u).map Fin.val) =
      (List.finRange n).flatMap (fun u => (g u).map Fin.val)) :
    f = g := by
  have haux : ∀ (l : List (Fin n)),
      (∀ u ∈ l, (f u).length = (g u).length) →
      l.flatMap (fun u => (f u).map Fin.val) = l.flatMap (fun u => (g u).map Fin.val) →
      ∀ u ∈ l, f u = g u := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro hlen hfl u hu
      simp only [List.flatMap_cons] at hfl
      have hxl : ((f x).map Fin.val).length = ((g x).map Fin.val).length := by
        simpa using hlen x List.mem_cons_self
      have ⟨hhead, htail⟩ := List.append_inj hfl hxl
      rcases List.mem_cons.mp hu with rfl | hxs
      · exact List.map_injective_iff.mpr Fin.val_injective hhead
      · exact ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)) htail u hxs
  funext u
  exact haux (List.finRange n) (fun x _ => hoff x) hflat u (List.mem_finRange u)

theorem SSGInstance.encode_injective : Function.Injective SSGInstance.encode := by
  intro a b hab
  have hlen := congrArg List.length hab
  have hget : ∀ k, a.encode.getD k 0 = b.encode.getD k 0 := fun k => congrArg (·.getD k 0) hab
  have hn : a.game.n = b.game.n := by simpa [SSGInstance.encode] using hget 0
  cases a with
  | mk Ga sa =>
    cases b with
    | mk Gb sb =>
      cases Ga with
      | mk na vta adja la ra hnea havga =>
        cases Gb with
        | mk nb vtb adjb lb rb hneb havgb =>
          dsimp only at hn
          subst hn
          let Ga' : SimpleStochasticGame := ⟨na, vta, adja, la, ra, hnea, havga⟩
          let Gb' : SimpleStochasticGame := ⟨na, vtb, adjb, lb, rb, hneb, havgb⟩
          have hm : Ga'.m = Gb'.m := by simpa [SSGInstance.encode, Ga', Gb'] using hget 1
          have hs : sa = sb := Fin.ext (by simpa [SSGInstance.encode] using hget 2)
          -- Peel off the 4-element header, then match each fixed-length block.
          simp only [SSGInstance.encode, List.append_assoc] at hab
          have hrest := (List.append_inj hab (by simp)).2
          obtain ⟨hvt_l, hrest1⟩ := List.append_inj hrest (by simp)
          obtain ⟨hoff_l, hrest2⟩ := List.append_inj hrest1 (by simp)
          have hadj_len : ((List.finRange na).flatMap (fun u => (adja u).map Fin.val)).length =
              ((List.finRange na).flatMap (fun u => (adjb u).map Fin.val)).length := by
            have h1 : ((List.finRange na).flatMap (fun u => (adja u).map Fin.val)).length =
                Ga'.m := by
              simp [Ga', SimpleStochasticGame.m, List.length_flatMap, ← Fin.sum_univ_def]
            have h2 : ((List.finRange na).flatMap (fun u => (adjb u).map Fin.val)).length =
                Gb'.m := by
              simp [Gb', SimpleStochasticGame.m, List.length_flatMap, ← Fin.sum_univ_def]
            omega
          obtain ⟨hflat_l, hrest3⟩ := List.append_inj hrest2 hadj_len
          obtain ⟨hl_l, hr_l⟩ := List.append_inj hrest3 (by simp)
          have hget_finRange : ∀ (u : Fin na), (List.finRange na)[u.val]? = some u := fun u => by
            rw [List.getElem?_eq_getElem (by simp [u.isLt]), List.getElem_finRange]; rfl
          have hmap_eq : ∀ {α : Type} {f g : Fin na → α},
              (List.finRange na).map f = (List.finRange na).map g → ∀ u, f u = g u :=
            fun h u => by
              have hu := congrArg (fun l => l[u.val]?) h
              simpa only [List.getElem?_map, hget_finRange u, Option.map_some,
                Option.some.injEq] using hu
          have hvt : vta = vtb := funext fun u => by
            simpa [SSGVertexType.ofTag_tag] using congrArg SSGVertexType.ofTag (hmap_eq hvt_l u)
          have hoff_eq : ∀ u : Fin na, (adja u).length = (adjb u).length := fun u => by
            have h1 := congrArg (fun l => l[u.val]?) hoff_l
            have h2 := congrArg (fun l => l[u.val + 1]?) hoff_l
            simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_lt u.isLt),
              List.getElem?_range (Nat.succ_lt_succ u.isLt), Option.map_some,
              Option.some.injEq] at h1 h2
            have hs1 := ssgOffset_succ Ga' u.isLt
            have hs2 := ssgOffset_succ Gb' u.isLt
            have h1' : ssgOffset Ga' u.val = ssgOffset Gb' u.val := h1
            have h2' : ssgOffset Ga' (u.val + 1) = ssgOffset Gb' (u.val + 1) := h2
            change ssgOffset Ga' (u.val + 1) = ssgOffset Ga' u.val + (adja u).length at hs1
            change ssgOffset Gb' (u.val + 1) = ssgOffset Gb' u.val + (adjb u).length at hs2
            omega
          have hadj : adja = adjb := flatMap_adj_eq_of_eq hoff_eq hflat_l
          have hl : la = lb := funext fun u => Fin.ext (hmap_eq hl_l u)
          have hr : ra = rb := funext fun u => Fin.ext (hmap_eq hr_l u)
          subst hvt hadj hl hr hs
          rfl

/-! ### Pure sign-magnitude Bareiss cell, reverse adjacency, and lexicographic permutation step -/

/-- Decode a sign-magnitude pair `(s, m)` (`s = 0` nonnegative, `s ≠ 0` negative) into `ℤ`. -/
@[expose] def decodeSM (s m : ℕ) : ℤ :=
  if s = 0 then (m : ℤ) else -(m : ℤ)

/-- Single sign-magnitude Bareiss cell update returning `(sign, magnitude)` for
`(piv * a - b * c) / det`. -/
@[expose] def signedBareissCell (piv det sa ma sb mb sc mc : ℕ) : ℕ × ℕ :=
  let p1 := piv * ma
  let p2 := mb * mc
  let s2 := if sb = sc then 1 else 0
  if sa = s2 then
    let q := (p1 + p2) / det
    (if q = 0 then 0 else sa, q)
  else if p2 ≤ p1 then
    let q := (p1 - p2) / det
    (if q = 0 then 0 else sa, q)
  else
    let q := (p2 - p1) / det
    (if q = 0 then 0 else s2, q)

theorem decodeSM_signedBareissCell {piv det sa ma sb mb sc mc : ℕ}
    (hdet : 0 < det) (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) (hsc : sc = 0 ∨ sc = 1)
    (hdvd : (det : ℤ) ∣ ((piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc)) :
    let res := signedBareissCell piv det sa ma sb mb sc mc
    decodeSM res.1 res.2 =
      ((piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc) / (det : ℤ) ∧
    (res.1 = 0 ∨ res.1 = 1) ∧ (res.2 = 0 → res.1 = 0) := by
  have _ := hdet
  have hdiv_nat : ∀ x : ℕ, (det : ℤ) ∣ (x : ℤ) → ((x / det : ℕ) : ℤ) = (x : ℤ) / (det : ℤ) :=
    fun x _ => Int.natCast_ediv x det
  have hdiv_neg : ∀ x : ℕ, (det : ℤ) ∣ -(x : ℤ) →
      -((x / det : ℕ) : ℤ) = (-(x : ℤ)) / (det : ℤ) := fun x hx => by
    rw [Int.natCast_ediv, Int.neg_ediv_of_dvd (Int.dvd_neg.mp hx)]
  -- Express `piv * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc` as a signed sum.
  set p1 := piv * ma
  set p2 := mb * mc
  set s2 := if sb = sc then 1 else 0
  have hs2 : s2 = 0 ∨ s2 = 1 := by dsimp [s2]; split_ifs <;> simp
  have hval : (piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc =
      decodeSM sa p1 + decodeSM s2 p2 := by
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;> rcases hsc with rfl | rfl <;>
      simp [decodeSM, p1, p2, s2] <;> ring
  rw [hval] at hdvd ⊢
  have hmk : ∀ (s x : ℕ), (s = 0 ∨ s = 1) → (det : ℤ) ∣ decodeSM s x →
      decodeSM (if x / det = 0 then 0 else s) (x / det) = decodeSM s x / (det : ℤ) ∧
      ((if x / det = 0 then 0 else s) = 0 ∨ (if x / det = 0 then 0 else s) = 1) ∧
      (x / det = 0 → (if x / det = 0 then 0 else s) = 0) := by
    intro s x hs hdx
    rcases hs with rfl | rfl
    · refine ⟨?_, Or.inl (by simp), fun _ => by simp⟩
      simp only [ite_self, decodeSM, ↓reduceIte] at hdx ⊢
      exact hdiv_nat x hdx
    · refine ⟨?_, by split_ifs <;> simp, fun hq => by simp [hq]⟩
      simp only [decodeSM, one_ne_zero, ↓reduceIte] at hdx ⊢
      by_cases hq : x / det = 0
      · rw [ite_eq_left hq, ite_eq_left rfl, hq, ← hdiv_neg x hdx, hq]; simp
      · rw [ite_eq_right hq, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]; exact hdiv_neg x hdx
  dsimp only [signedBareissCell]
  change let res :=
      if sa = s2 then (if (p1 + p2) / det = 0 then 0 else sa, (p1 + p2) / det)
      else if p2 ≤ p1 then (if (p1 - p2) / det = 0 then 0 else sa, (p1 - p2) / det)
      else (if (p2 - p1) / det = 0 then 0 else s2, (p2 - p1) / det)
    decodeSM res.1 res.2 = (decodeSM sa p1 + decodeSM s2 p2) / (det : ℤ) ∧
      (res.1 = 0 ∨ res.1 = 1) ∧ (res.2 = 0 → res.1 = 0)
  by_cases hss : sa = s2
  · rw [ite_eq_left hss]
    have hsum : decodeSM sa p1 + decodeSM s2 p2 = decodeSM sa (p1 + p2) := by
      rw [← hss]; rcases hsa with rfl | rfl <;> simp [decodeSM]
      ring
    rw [hsum] at hdvd ⊢
    exact hmk sa (p1 + p2) hsa hdvd
  · rw [ite_eq_right hss]
    by_cases hle : p2 ≤ p1
    · rw [ite_eq_left hle]
      have hsub : decodeSM sa p1 + decodeSM s2 p2 = decodeSM sa (p1 - p2) := by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss
        · simp [decodeSM, h2, Nat.cast_sub hle]; ring
        · simp [decodeSM, h2, Nat.cast_sub hle]; ring
      rw [hsub] at hdvd ⊢
      exact hmk sa (p1 - p2) hsa hdvd
    · rw [ite_eq_right hle]
      have hle' : p1 ≤ p2 := by omega
      have hsub : decodeSM sa p1 + decodeSM s2 p2 = decodeSM s2 (p2 - p1) := by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss
        · simp [decodeSM, h2, Nat.cast_sub hle']; ring
        · simp [decodeSM, h2, Nat.cast_sub hle']; ring
      rw [hsub] at hdvd ⊢
      exact hmk s2 (p2 - p1) hs2 hdvd

/-- Reverse adjacency list of `v` in `G` (preserving exact edge multiplicities). -/
@[expose] def revAdj (G : SimpleStochasticGame) (v : Fin G.n) : List (Fin G.n) :=
  (List.finRange G.n).flatMap fun u => (G.adj u).filterMap fun w => if w = v then some u else none

private theorem revAdj_count (G : SimpleStochasticGame) (u v : Fin G.n) :
    (revAdj G v).count u = (G.adj u).count v := by
  have haux : ∀ (l : List (Fin G.n)), l.Nodup →
      (l.flatMap fun x => (G.adj x).filterMap fun w => if w = v then some x else none).count u =
        if u ∈ l then (G.adj u).count v else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      have hfm : ((G.adj x).filterMap fun w => if w = v then some x else none).count u =
          if x = u then (G.adj x).count v else 0 := by
        induction G.adj x with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.filterMap_cons]
          by_cases hyv : y = v
          · subst hyv
            rw [ite_eq_left rfl, List.count_cons, List.count_cons, ihy]
            by_cases hxu : x = u
            · subst hxu; simp
            · have hux : (x == u) = false := beq_false_of_ne hxu
              simp [hxu, hux]
          · rw [ite_eq_right hyv, List.count_cons, ihy]
            have hvy : (y == v) = false := beq_false_of_ne hyv
            simp [hvy]
      rw [hfm]
      by_cases hux : u = x
      · subst hux; simp [hnd.1]
      · have hxu : x ≠ u := Ne.symm hux
        simp [hux, hxu]
  simpa [revAdj, List.mem_finRange] using haux (List.finRange G.n) (List.nodup_finRange G.n)

private theorem sum_count_fin_eq_length {n : ℕ} (l : List (Fin n)) :
    ∑ x : Fin n, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih, beq_iff_eq]
    have h1 : ∑ x : Fin n, (if y = x then 1 else 0) = 1 := by
      have hsum : ∑ x : Fin n, (if y = x then 1 else 0) =
          ∑ x : Fin n, (if x = y then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by simp [eq_comm]
      rw [hsum]; simp
    omega

theorem sum_revAdj_length (G : SimpleStochasticGame) :
    ∑ v : Fin G.n, (revAdj G v).length = G.m := by
  have hlen : ∀ v : Fin G.n, (revAdj G v).length = ∑ u : Fin G.n, (G.adj u).count v := fun v => by
    rw [← sum_count_fin_eq_length (revAdj G v)]
    exact Finset.sum_congr rfl fun u _ => revAdj_count G u v
  simp_rw [hlen]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => sum_count_fin_eq_length (G.adj u)

/-! ### Pure lexicographic next-permutation on `List ℕ` -/

/-- Rightmost ascent index `i` of `l` with `l[i] < l[i + 1]`, or `none` if nonincreasing. -/
private def findLastAsc (l : List ℕ) : Option ℕ :=
  ((List.range (l.length - 1)).reverse).find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)

/-- Rightmost index `j` of `l` with `l[piv] < l[j]` (defaulting to `piv`). -/
private def findLastGt (l : List ℕ) (piv : ℕ) : ℕ :=
  (((List.range l.length).reverse).find? fun j => decide (l.getD piv 0 < l.getD j 0)).getD piv

/-- Swap the entries of `l` at indices `i` and `j`. -/
private def swapList (l : List ℕ) (i j : ℕ) : List ℕ :=
  let vi := l.getD i 0
  let vj := l.getD j 0
  (l.set i vj).set j vi

/-- Reverse the suffix of `l` starting at index `start`. -/
private def reverseSuffix (l : List ℕ) (start : ℕ) : List ℕ :=
  l.take start ++ (l.drop start).reverse

/-- Next lexicographic permutation of `l`, or `none` if `l` is nonincreasing. -/
@[expose] def nextPermList (l : List ℕ) : Option (List ℕ) :=
  match ((List.range (l.length - 1)).reverse).find? fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0) with
  | none => none
  | some i =>
    let j :=
      (((List.range l.length).reverse).find? fun j => decide (l.getD i 0 < l.getD j 0)).getD i
    let vi := l.getD i 0
    let vj := l.getD j 0
    let sw := (l.set i vj).set j vi
    some (sw.take (i + 1) ++ (sw.drop (i + 1)).reverse)

private theorem nextPermList_eq (l : List ℕ) :
    nextPermList l =
      match findLastAsc l with
      | none => none
      | some i => some (reverseSuffix (swapList l i (findLastGt l i)) (i + 1)) :=
  rfl

private theorem lex_irrefl : ∀ l : List ℕ, ¬List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: _, .rel hlt => lt_irrefl _ hlt
  | _ :: xs, .cons h => lex_irrefl xs h

private theorem lex_trans : ∀ {a b c : List ℕ},
    List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h1, .rel h2 => .rel (lt_trans h1 h2)
  | _, _, _, .rel h1, .cons _ => .rel h1
  | _, _, _, .cons _, .rel h2 => .rel h2
  | _, _, _, .cons h1, .cons h2 => .cons (lex_trans h1 h2)

private theorem lex_of_diff (a b : List ℕ) (k : ℕ) (hka : k < a.length) (hkb : k < b.length)
    (hpre : ∀ t (ht : t < k), a[t]'(Nat.lt_trans ht hka) = b[t]'(Nat.lt_trans ht hkb))
    (hlt : a[k]'hka < b[k]'hkb) :
    List.Lex (· < ·) a b := by
  induction k generalizing a b with
  | zero =>
    cases a with
    | nil => simp at hka
    | cons x xs =>
      cases b with
      | nil => simp at hkb
      | cons y ys => exact .rel hlt
  | succ k ih =>
    cases a with
    | nil => simp at hka
    | cons x xs =>
      cases b with
      | nil => simp at hkb
      | cons y ys =>
        have hxy : x = y := hpre 0 (Nat.succ_pos k)
        subst hxy
        exact .cons (ih xs ys (by simpa using hka) (by simpa using hkb)
          (fun t ht => hpre (t + 1) (Nat.succ_lt_succ ht)) (by simpa using hlt))

private theorem exists_diff_of_lex {a b : List ℕ} (hlen : a.length = b.length)
    (hlex : List.Lex (· < ·) a b) :
    ∃ k, ∃ (hka : k < a.length) (hkb : k < b.length),
      (∀ t (ht : t < k), a[t]'(Nat.lt_trans ht hka) = b[t]'(Nat.lt_trans ht hkb)) ∧
      a[k]'hka < b[k]'hkb := by
  induction hlex with
  | nil => simp at hlen
  | rel hxy => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, fun _ ht => by omega, hxy⟩
  | cons _ ih =>
    obtain ⟨k, hka, hkb, hpre, hlt⟩ := ih (by simpa using hlen)
    refine ⟨k + 1, Nat.succ_lt_succ hka, Nat.succ_lt_succ hkb, fun t ht => ?_, hlt⟩
    cases t with
    | zero => rfl
    | succ t => exact hpre t (Nat.lt_of_succ_lt_succ ht)

private theorem pairwise_gt_reverse_range (n : ℕ) : (List.range n).reverse.Pairwise (· > ·) :=
  List.pairwise_reverse.mpr
    (by simpa [gt_iff_lt] using (List.pairwise_lt_range : (List.range n).Pairwise (· < ·)))

private theorem swapList_perm {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    (swapList l i j).Perm l := by
  rw [List.perm_iff_count]
  intro x
  have hcount_eq : ∀ (xs : List ℕ), xs.count x =
      ∑ k : Fin xs.length, if xs[k.val] = x then 1 else 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.count_cons, ih]
      change (∑ k : Fin ys.length, if ys[k.val] = x then 1 else 0) + (if y == x then 1 else 0) =
        ∑ k : Fin (ys.length + 1), if (y :: ys)[k.val] = x then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        beq_iff_eq]
      by_cases hxy : y = x <;> simp [hxy, Nat.add_comm]
  have hlen : (swapList l i j).length = l.length := by simp [swapList]
  rw [hcount_eq (swapList l i j), hcount_eq l]
  let sw : Equiv.Perm (Fin l.length) := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
  have hsum_sw : ∑ k : Fin l.length, (if l[(sw k).val] = x then 1 else 0) =
      ∑ k : Fin l.length, (if l[k.val] = x then 1 else 0) :=
    Equiv.sum_comp sw fun k : Fin l.length => if l[k.val] = x then 1 else 0
  rw [← hsum_sw]
  refine Finset.sum_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ => ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun k _ => ?_)
  have hget_eq : (swapList l i j)[k.val] = l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] := by
    by_cases hkj : k.val = j
    · have hsw_j : sw ⟨k.val, hlen ▸ k.isLt⟩ = ⟨i, hi⟩ := by
        have : (⟨k.val, hlen ▸ k.isLt⟩ : Fin l.length) = ⟨j, hj⟩ := Fin.ext hkj
        rw [this]; simp [sw]
      have hrhs : l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] = l[i]'hi := by simp [hsw_j]
      rw [hrhs]
      simp [swapList, hkj, List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
    · by_cases hki : k.val = i
      · have hsw_i : sw ⟨k.val, hlen ▸ k.isLt⟩ = ⟨j, hj⟩ := by
          have : (⟨k.val, hlen ▸ k.isLt⟩ : Fin l.length) = ⟨i, hi⟩ := Fin.ext hki
          rw [this]; simp [sw]
        have hrhs : l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] = l[j]'hj := by simp [hsw_i]
        have hji : j ≠ i := by omega
        rw [hrhs]
        simp [swapList, hki, List.getElem_set_of_ne hji, List.getElem_set_self,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      · have hne_i : (⟨k.val, hlen ▸ k.isLt⟩ : Fin l.length) ≠ ⟨i, hi⟩ :=
          fun h => hki (congrArg Fin.val h)
        have hne_j : (⟨k.val, hlen ▸ k.isLt⟩ : Fin l.length) ≠ ⟨j, hj⟩ :=
          fun h => hkj (congrArg Fin.val h)
        have hsw_k : sw ⟨k.val, hlen ▸ k.isLt⟩ = ⟨k.val, hlen ▸ k.isLt⟩ :=
          Equiv.swap_apply_of_ne_of_ne hne_i hne_j
        have hrhs : l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] = l[k.val]'(hlen ▸ k.isLt) := by simp [hsw_k]
        rw [hrhs]
        simp [swapList, List.getElem_set_of_ne (Ne.symm hkj), List.getElem_set_of_ne (Ne.symm hki)]
  simp only [hget_eq]

theorem nextPermList_perm {l l' : List ℕ} (h : nextPermList l = some l') :
    l'.Perm l := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    subst h
    have hi : i < l.length - 1 :=
      List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    have hj : findLastGt l i < l.length := by
      dsimp only [findLastGt]
      cases hg : ((List.range l.length).reverse).find?
          (fun j => decide (l.getD i 0 < l.getD j 0)) with
      | none => simp only [Option.getD_none]; omega
      | some j =>
        simp only [Option.getD_some]
        exact List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hg))
    have hsw := swapList_perm (l := l) (i := i) (j := findLastGt l i) (by omega) hj
    refine (List.Perm.trans ?_ hsw)
    unfold reverseSuffix
    refine (List.Perm.append_left _ (List.reverse_perm _)).trans ?_
    rw [List.take_append_drop]

private theorem findLastGt_spec_of_findLastAsc {l : List ℕ} {i : ℕ}
    (hf : findLastAsc l = some i) :
    ∃ j, (List.range l.length).reverse.find? (fun k => decide (l.getD i 0 < l.getD k 0)) = some j ∧
      findLastGt l i = j ∧ j < l.length ∧ i < j ∧ l.getD i 0 < l.getD j 0 := by
  have hi_lt : i < l.length - 1 :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
  have hli : l.getD i 0 < l.getD (i + 1) 0 :=
    of_decide_eq_true (by simpa using List.find?_some hf)
  have hex_j : ∃ j ∈ (List.range l.length).reverse, decide (l.getD i 0 < l.getD j 0) = true :=
    ⟨i + 1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), decide_eq_true hli⟩
  obtain ⟨j, hfj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_j)
  have hj_eq : findLastGt l i = j := by dsimp only [findLastGt]; rw [hfj]; rfl
  have hj_lt : j < l.length :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hfj))
  have hlj : l.getD i 0 < l.getD j 0 := of_decide_eq_true (by simpa using List.find?_some hfj)
  have hij : i < j := by
    by_contra hle; push Not at hle
    have happ := List.find?_eq_some_iff_append.mp hfj
    obtain ⟨_, pre, suf, hrev, hpre⟩ := happ
    have hp1_in : i + 1 ∈ pre ++ j :: suf :=
      hrev ▸ List.mem_reverse.mpr (List.mem_range.mpr (by omega))
    rcases List.mem_append.mp hp1_in with hp | hjs
    · exact absurd (decide_eq_true hli) (by simpa using hpre (i + 1) hp)
    · have hpw : (pre ++ j :: suf).Pairwise (· > ·) := hrev ▸ pairwise_gt_reverse_range l.length
      rcases List.mem_cons.mp hjs with heq | hsuf
      · omega
      · have hgt := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 (i + 1) hsuf
        omega
  exact ⟨j, hfj, hj_eq, hj_lt, hij, hlj⟩

private theorem exists_drop_index_of_perm_prefix {l q : List ℕ} {k : ℕ}
    (hq : q.Perm l) (hkq : k < q.length) (hkl : k < l.length)
    (hpre_k : ∀ t (ht : t < k), l[t]'(Nat.lt_trans ht hkl) = q[t]'(Nat.lt_trans ht hkq)) :
    ∃ (t : ℕ) (ht : t < l.length - k), l[k + t]'(by omega) = q[k]'hkq := by
  have htake : l.take k = q.take k := List.ext_getElem (by simp; omega) fun t ht1 _ => by
    simp only [List.getElem_take]; exact hpre_k t (by simp at ht1; omega)
  have hdrop_perm : (q.drop k).Perm (l.drop k) := by
    have h1 : (l.take k ++ q.drop k).Perm (l.take k ++ l.drop k) := by
      rw [List.take_append_drop, htake, List.take_append_drop]; exact hq
    exact (List.perm_append_left_iff _).mp h1
  have hqk_mem : q[k]'hkq ∈ l.drop k :=
    hdrop_perm.subset (by
      have : (q.drop k)[0]'(by simp; omega) = q[k]'hkq := by simp
      rw [← this]; exact List.getElem_mem _)
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hqk_mem
  simp only [List.length_drop, List.getElem_drop] at ht hget
  exact ⟨t, ht, hget⟩

private theorem eq_or_lex_of_pairwise_lt_perm :
    ∀ {xs ys : List ℕ}, xs.Pairwise (· < ·) → xs.Perm ys →
      xs = ys ∨ List.Lex (· < ·) xs ys
  | [], ys, _, hp => Or.inl (List.Perm.nil_eq hp)
  | x :: xs, [], _, hp => absurd hp.symm (by simp)
  | x :: xs, y :: ys, hpw, hp => by
    have hy_in : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp hy_in with rfl | hmem
    · rcases eq_or_lex_of_pairwise_lt_perm (List.pairwise_cons.mp hpw).2
          (List.Perm.cons_inv hp) with rfl | hlt'
      · exact Or.inl rfl
      · exact Or.inr (.cons hlt')
    · exact Or.inr (.rel ((List.pairwise_cons.mp hpw).1 y hmem))

theorem nextPermList_lex_lt {l l' : List ℕ} (h : nextPermList l = some l') :
    List.Lex (· < ·) l l' := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    subst h
    have hi_lt : i < l.length - 1 :=
      List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    obtain ⟨j, _, hj_eq, hj_lt, hij, hlj⟩ := findLastGt_spec_of_findLastAsc hf
    rw [hj_eq]
    set l₂ := reverseSuffix (swapList l i j) (i + 1)
    have hlen₂ : l₂.length = l.length := by simp [l₂, reverseSuffix, swapList]; omega
    have hpref : ∀ t (ht : t < i), l[t]'(by omega) = l₂[t]'(by omega) := by
      intro t ht
      have ht_sw : t < (swapList l i j).length := by simp [swapList]; omega
      have h1 : l₂[t]'(by omega) = (swapList l i j)[t]'ht_sw := by
        simp only [l₂, reverseSuffix, List.getElem_append_left
          (show t < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
          List.getElem_take]
      rw [h1]
      simp [swapList, List.getElem_set_of_ne (show j ≠ t by omega),
        List.getElem_set_of_ne (show i ≠ t by omega)]
    have hat_i : l[i]'(by omega) < l₂[i]'(by omega) := by
      have hi_sw : i < (swapList l i j).length := by simp [swapList]; omega
      have h1 : l₂[i]'(by omega) = (swapList l i j)[i]'hi_sw := by
        simp only [l₂, reverseSuffix, List.getElem_append_left
          (show i < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
          List.getElem_take]
      rw [h1]
      simp only [swapList, List.getElem_set_of_ne (show j ≠ i by omega), List.getElem_set_self]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
        List.getElem?_eq_getElem hj_lt] using hlj
    exact lex_of_diff l l₂ i (by omega) (by omega) hpref hat_i

private theorem find?_revRange_false {n idx t : ℕ} {P : ℕ → Bool}
    (hf : (List.range n).reverse.find? P = some idx) (hgt : idx < t) (ht : t < n) :
    P t = false := by
  obtain ⟨_, pre, suf, hrev, hpre⟩ := List.find?_eq_some_iff_append.mp hf
  have hmem : t ∈ pre ++ idx :: suf := hrev ▸ List.mem_reverse.mpr (List.mem_range.mpr ht)
  rcases List.mem_append.mp hmem with hp | hs
  · simpa using hpre t hp
  · have hpw : (pre ++ idx :: suf).Pairwise (· > ·) := hrev ▸ pairwise_gt_reverse_range n
    rcases List.mem_cons.mp hs with rfl | hsuf
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 t hsuf; omega

private theorem nextPermList_minimal {l l' q : List ℕ} (h : nextPermList l = some l')
    (hnd : l.Nodup) (hq : q.Perm l) (hlt : List.Lex (· < ·) l q) :
    l' = q ∨ List.Lex (· < ·) l' q := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    subst h
    have hi_lt : i < l.length - 1 :=
      List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    have hli : l.getD i 0 < l.getD (i + 1) 0 :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    have hq_len : q.length = l.length := hq.length_eq
    obtain ⟨k, hkl, hkq, hpre_k, hlt_k⟩ := exists_diff_of_lex hq_len.symm hlt
    have hsuf_dec : ∀ a b (ha : i + 1 ≤ a) (hab : a < b) (hb : b < l.length),
        l[b]'hb < l[a]'(Nat.lt_trans hab hb) := by
      have hadj : ∀ t (ht1 : i + 1 ≤ t) (ht2 : t + 1 < l.length),
          l[t + 1]'ht2 < l[t]'(Nat.lt_trans (Nat.lt_succ_self t) ht2) := fun t ht1 ht2 => by
        have hnotlt : ¬(l.getD t 0 < l.getD (t + 1) 0) := by
          simpa using find?_revRange_false hf (by omega) (by omega)
        have hne : l[t]'(by omega) ≠ l[t + 1]'ht2 := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show t < l.length by omega),
          List.getElem?_eq_getElem ht2, Option.getD_some] at hnotlt
        omega
      intro a b ha hab hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      induction d with
      | zero => exact hadj a ha hb
      | succ d ih => exact lt_trans (hadj (a + d + 1) (by omega) hb) (ih (by omega) (by omega))
    have hki : k ≤ i := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hq hkq hkl hpre_k
      by_cases ht0 : t = 0
      · subst ht0; simp at hget; omega
      · have := hsuf_dec k (k + t) (by omega) (by omega) (by omega); omega
    obtain ⟨j, hfj, hj_eq, hj_lt, hij, hlj_d⟩ := findLastGt_spec_of_findLastAsc hf
    have hlj : l[i]'(by omega) < l[j]'hj_lt := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
        List.getElem?_eq_getElem hj_lt] using hlj_d
    rw [hj_eq]
    set l₂ := reverseSuffix (swapList l i j) (i + 1)
    have hlen₂ : l₂.length = l.length := by simp [l₂, reverseSuffix, swapList]; omega
    have hl₂_pre : ∀ t (ht : t < i), l₂[t]'(by omega) = l[t]'(by omega) := fun t ht => by
      have ht_sw : t < (swapList l i j).length := by simp [swapList]; omega
      have h1 : l₂[t]'(by omega) = (swapList l i j)[t]'ht_sw := by
        simp only [l₂, reverseSuffix, List.getElem_append_left
          (show t < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
          List.getElem_take]
      rw [h1]
      simp [swapList, List.getElem_set_of_ne (show j ≠ t by omega),
        List.getElem_set_of_ne (show i ≠ t by omega)]
    have hl₂_i : l₂[i]'(by omega) = l[j]'hj_lt := by
      have hi_sw : i < (swapList l i j).length := by simp [swapList]; omega
      have h1 : l₂[i]'(by omega) = (swapList l i j)[i]'hi_sw := by
        simp only [l₂, reverseSuffix, List.getElem_append_left
          (show i < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
          List.getElem_take]
      rw [h1]
      simp [swapList, List.getElem_set_of_ne (show j ≠ i by omega), List.getElem_set_self,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    by_cases hki_lt : k < i
    · right
      exact lex_of_diff l₂ q k (by omega) hkq
        (fun t ht => (hl₂_pre t (by omega)).trans (hpre_k t ht))
        (by rw [hl₂_pre k hki_lt]; exact hlt_k)
    · have hkeq : k = i := by omega
      subst hkeq
      obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hq hkq hkl hpre_k
      have hkt_gt : k < k + t := by
        by_contra h0; have : t = 0 := by omega
        subst this; simp at hget; omega
      have hle_j : k + t ≤ j := by
        by_contra hgt_j; push Not at hgt_j
        have hf0 : ¬(l.getD k 0 < l.getD (k + t) 0) := by
          simpa using find?_revRange_false hfj hgt_j (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
          List.getElem?_eq_getElem (show k + t < l.length by omega), Option.getD_some] at hf0
        omega
      have hl₂_le_qk : l₂[k]'(by omega) ≤ q[k]'hkq := by
        rw [hl₂_i, ← hget]
        by_cases heq : k + t = j
        · simp [heq]
        · exact le_of_lt (hsuf_dec (k + t) j (by omega) (by omega) hj_lt)
      by_cases hlt_qk : l₂[k]'(by omega) < q[k]'hkq
      · right
        exact lex_of_diff l₂ q k (by omega) hkq
          (fun t ht => (hl₂_pre t ht).trans (hpre_k t ht)) hlt_qk
      · have heq_qk : l₂[k]'(by omega) = q[k]'hkq := le_antisymm hl₂_le_qk (by omega)
        have htake1 : l₂.take (k + 1) = q.take (k + 1) :=
          List.ext_getElem (by simp; omega) fun t ht1 _ => by
            simp only [List.getElem_take]
            by_cases htk : t < k
            · exact (hl₂_pre t htk).trans (hpre_k t htk)
            · have : t = k := by simp at ht1; omega
              subst this; exact heq_qk
        have hl₂_perm_q : l₂.Perm q := (nextPermList_perm (by
          rw [nextPermList_eq]; simp [hf, hj_eq]; rfl)).trans hq.symm
        have hdrop1_perm : (l₂.drop (k + 1)).Perm (q.drop (k + 1)) := by
          have h1 : (l₂.take (k + 1) ++ l₂.drop (k + 1)).Perm
              (l₂.take (k + 1) ++ q.drop (k + 1)) := by
            rw [List.take_append_drop, htake1, List.take_append_drop]; exact hl₂_perm_q
          exact (List.perm_append_left_iff _).mp h1
        have hsw_len : (swapList l k j).length = l.length := by simp [swapList]
        have hsw_dec : ∀ a b (_ha : k + 1 ≤ a) (hab : a < b) (hb : b < l.length),
            (swapList l k j)[b]'(by rw [hsw_len]; exact hb) <
              (swapList l k j)[a]'(by rw [hsw_len]; omega) := by
          intro a b ha hab hb
          have hsw_at : ∀ x (hx : x < l.length), k + 1 ≤ x →
              (swapList l k j)[x]'(by rw [hsw_len]; exact hx) =
                if x = j then l[k]'hkl else l[x]'hx := fun x hx hxk => by
            by_cases hxj : x = j
            · subst hxj
              simp [swapList, List.getElem_set_self, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hkl]
            · simp [swapList, hxj, List.getElem_set_of_ne (Ne.symm hxj),
                List.getElem_set_of_ne (show k ≠ x by omega)]
          rw [hsw_at a (by omega) ha, hsw_at b hb (by omega)]
          by_cases haj : a = j
          · subst haj
            rw [ite_eq_left rfl, ite_eq_right (by omega : b ≠ a)]
            have hf0 : ¬(l.getD k 0 < l.getD b 0) := by
              simpa using find?_revRange_false hfj hab hb
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
              List.getElem?_eq_getElem hb, Option.getD_some] at hf0
            have hne : l[b]'hb ≠ l[k]'hkl := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
            omega
          · by_cases hbj : b = j
            · subst hbj
              rw [ite_eq_right haj, ite_eq_left rfl]
              have hlt1 : l[b]'hb < l[a]'(by omega) := hsuf_dec a b ha hab hb
              omega
            · rw [ite_eq_right haj, ite_eq_right hbj]
              exact hsuf_dec a b ha hab hb
        have hl₂_asc : (l₂.drop (k + 1)).Pairwise (· < ·) := by
          have htake_len : ((swapList l k j).take (k + 1)).length = k + 1 := by
            simp [swapList]; omega
          have hdrop_eq : l₂.drop (k + 1) = ((swapList l k j).drop (k + 1)).reverse := by
            dsimp only [l₂, reverseSuffix]
            rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append]
          rw [hdrop_eq, List.pairwise_reverse, List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_drop, List.getElem_drop] at ha hb ⊢
          exact hsw_dec (k + 1 + a) (k + 1 + b) (by omega) (by omega) (by omega)
        rcases eq_or_lex_of_pairwise_lt_perm hl₂_asc hdrop1_perm with hdeq | hdlt
        · left
          rw [← List.take_append_drop (k + 1) l₂, ← List.take_append_drop (k + 1) q, htake1, hdeq]
        · right
          have hlex_app : ∀ (p xs ys : List ℕ), List.Lex (· < ·) xs ys →
              List.Lex (· < ·) (p ++ xs) (p ++ ys) := by
            intro p xs ys hxy
            induction p with
            | nil => exact hxy
            | cons a as ihp => exact .cons ihp
          rw [← List.take_append_drop (k + 1) l₂, ← List.take_append_drop (k + 1) q, htake1]
          exact hlex_app _ _ _ hdlt

/-- Enumerating `nextPermList` starting from `List.range r` reaches every permutation of
`List.range r` in strictly increasing lexicographic order, in at most `r!` steps! -/
theorem nextPermList_reaches_all (r : ℕ) :
    ∀ l : List ℕ, l.Perm (List.range r) →
      ∃ step < r.factorial,
        (fun opt => opt.bind nextPermList)^[step] (some (List.range r)) = some l := by
  classical
  let allPerms : Finset (List ℕ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun π =>
      (List.finRange r).map fun i => (π i).val
  have hmem_all : ∀ l, l ∈ allPerms ↔ l.Perm (List.range r) := by
    intro l
    simp only [allPerms, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, rfl⟩
      have h1 : (List.finRange r).map (fun i => (π i).val) =
          ((List.finRange r).map π).map Fin.val := by rw [List.map_map]; rfl
      rw [h1]
      have hperm : ((List.finRange r).map π).Perm (List.finRange r) := by
        rw [List.perm_iff_count]
        intro a
        have hcnt : ∀ (xs : List (Fin r)), (xs.map π).count a = xs.count (π.symm a) := by
          intro xs
          induction xs with
          | nil => simp
          | cons y ys ih =>
            simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
            congr 1; simp [Equiv.eq_symm_apply]
        rw [hcnt, List.Nodup.count (List.nodup_finRange r),
          List.Nodup.count (List.nodup_finRange r)]
        simp [List.mem_finRange]
      have hfr : (List.finRange r).map Fin.val = List.range r :=
        List.ext_getElem (by simp) fun k hk1 _ => by simp
      rw [← hfr]
      exact hperm.map Fin.val
    · intro hp
      have hlen : l.length = r := by simpa using hp.length_eq
      have hnd : l.Nodup := hp.nodup_iff.mpr List.nodup_range
      have hlt : ∀ i : Fin r, l[i.val]'(by omega) < r := fun i =>
        List.mem_range.mp (hp.subset (List.getElem_mem _))
      let f : Fin r → Fin r := fun i => ⟨l[i.val]'(by omega), hlt i⟩
      have hfinj : Function.Injective f := fun a b hab => by
        have hval : l[a.val]'(by omega) = l[b.val]'(by omega) := congrArg Fin.val hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
      let π : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨π, List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_⟩
      simp [π, f]
  have hcard_all : allPerms.card ≤ r.factorial := by
    calc allPerms.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
      _ = Fintype.card (Equiv.Perm (Fin r)) := Finset.card_univ
      _ = r.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  let below : List ℕ → Finset (List ℕ) := fun l =>
    allPerms.filter fun x => List.Lex (· < ·) x l
  have hbelow_lt : ∀ l, l.Perm (List.range r) → (below l).card < r.factorial := by
    intro l hl
    have hss : below l ⊂ allPerms := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : l ∈ below l := heq ▸ (hmem_all l).mpr hl
      exact lex_irrefl l (Finset.mem_filter.mp hmem).2
    exact lt_of_lt_of_le (Finset.card_lt_card hss) hcard_all
  suffices ∀ m, ∀ l, l.Perm (List.range r) → (below l).card = m →
      (fun opt => opt.bind nextPermList)^[m] (some (List.range r)) = some l by
    intro l hl
    exact ⟨(below l).card, hbelow_lt l hl, this _ l hl rfl⟩
  intro m
  induction m with
  | zero =>
    intro l hl hcard0
    have hzero : ∀ x, x.Perm (List.range r) → ¬List.Lex (· < ·) x l := by
      intro x hx hlex
      have hmem : x ∈ below l := Finset.mem_filter.mpr ⟨(hmem_all x).mpr hx, hlex⟩
      have hpos : 0 < (below l).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    rcases eq_or_lex_of_pairwise_lt_perm List.pairwise_lt_range hl.symm with heq | hlt
    · simp [heq]
    · exact absurd hlt (hzero _ (List.Perm.refl _))
  | succ m ih =>
    intro l hl hcard
    have hne : (below l).Nonempty := Finset.card_pos.mp (by omega)
    have hlex_total : ∀ (a b : List ℕ), a.length = b.length →
        a = b ∨ List.Lex (· < ·) a b ∨ List.Lex (· < ·) b a := by
      intro a
      induction a with
      | nil => intro b hlen; cases b with | nil => exact Or.inl rfl | cons _ _ => simp at hlen
      | cons x xs iha =>
        intro b hlen
        cases b with
        | nil => simp at hlen
        | cons y ys =>
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · exact Or.inr (Or.inl (.rel hxy))
          · rcases iha ys (by simpa using hlen) with rfl | h1 | h2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (.cons h1))
            · exact Or.inr (Or.inr (.cons h2))
          · exact Or.inr (Or.inr (.rel hyx))
    have hex_max : ∃ p ∈ below l, ∀ x ∈ below l, x = p ∨ List.Lex (· < ·) x p := by
      have haux : ∀ S : Finset (List ℕ), S.Nonempty → (∀ x ∈ S, x.length = r) →
          ∃ p ∈ S, ∀ x ∈ S, x = p ∨ List.Lex (· < ·) x p := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert a s ha ihs =>
          intro _ hlenS
          by_cases hs : s.Nonempty
          · obtain ⟨p, hp, hmax⟩ := ihs hs (fun x hx => hlenS x (Finset.mem_insert_of_mem hx))
            rcases hlex_total a p (by rw [hlenS a (Finset.mem_insert_self _ _),
                hlenS p (Finset.mem_insert_of_mem hp)]) with heq | hap | hpa
            · subst heq
              exact ⟨a, Finset.mem_insert_self _ _, fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hxs
                · exact Or.inl rfl
                · exact hmax x hxs⟩
            · exact ⟨p, Finset.mem_insert_of_mem hp, fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hxs
                · exact Or.inr hap
                · exact hmax x hxs⟩
            · exact ⟨a, Finset.mem_insert_self _ _, fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hxs
                · exact Or.inl rfl
                · rcases hmax x hxs with rfl | hxp
                  · exact Or.inr hpa
                  · exact Or.inr (lex_trans hxp hpa)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
            exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
      exact haux (below l) hne fun x hx => by
        have := ((hmem_all x).mp (Finset.mem_filter.mp hx).1).length_eq; simpa using this
    obtain ⟨p, hp_in, hp_max⟩ := hex_max
    have hp_perm : p.Perm (List.range r) := (hmem_all p).mp (Finset.mem_filter.mp hp_in).1
    have hp_lt_l : List.Lex (· < ·) p l := (Finset.mem_filter.mp hp_in).2
    have hbelow_p : below p = (below l).erase p := by
      ext x
      simp only [below, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx_all, hx_p⟩
        exact ⟨fun heq => lex_irrefl p (heq ▸ hx_p), hx_all, lex_trans hx_p hp_lt_l⟩
      · rintro ⟨hxp, hx_all, hx_l⟩
        refine ⟨hx_all, ?_⟩
        rcases hp_max x (Finset.mem_filter.mpr ⟨hx_all, hx_l⟩) with rfl | hlt'
        · exact absurd rfl hxp
        · exact hlt'
    have hcard_p : (below p).card = m := by
      rw [hbelow_p, Finset.card_erase_of_mem hp_in, hcard]; rfl
    have hih := ih p hp_perm hcard_p
    have hnext_p : nextPermList p = some l := by
      cases hnp : nextPermList p with
      | none =>
        exfalso
        rw [nextPermList_eq] at hnp
        cases hf : findLastAsc p with
        | some i => simp [hf] at hnp
        | none =>
          have hp_nd : p.Nodup := hp_perm.nodup_iff.mpr List.nodup_range
          have hdec : ∀ a b (hab : a < b) (hb : b < p.length),
              p[b]'hb < p[a]'(Nat.lt_trans hab hb) := by
            have hadj : ∀ t (ht : t + 1 < p.length),
                p[t + 1]'ht < p[t]'(Nat.lt_trans (Nat.lt_succ_self t) ht) := by
              intro t ht
              have hnone := List.find?_eq_none.mp hf t
                (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
              have hnotlt : ¬(p.getD t 0 < p.getD (t + 1) 0) := by simpa using hnone
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show t < p.length by omega),
                List.getElem?_eq_getElem ht, Option.getD_some] at hnotlt
              have hne : p[t]'(by omega) ≠ p[t + 1]'ht := fun h => by
                have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
              omega
            intro a b hab hb
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
            induction d with
            | zero => exact hadj a hb
            | succ d ihd => exact lt_trans (hadj (a + d + 1) hb) (ihd (by omega) (by omega))
          have hpl_len : p.length = l.length := by rw [hp_perm.length_eq, hl.length_eq]
          obtain ⟨k, hkp, hkl, hpre_k, hlt_k⟩ := exists_diff_of_lex hpl_len hp_lt_l
          obtain ⟨t, ht, hget⟩ :=
            exists_drop_index_of_perm_prefix (hl.trans hp_perm.symm) hkl hkp hpre_k
          by_cases ht0 : t = 0
          · subst ht0; simp at hget; omega
          · have := hdec k (k + t) (by omega) (by omega); omega
      | some p' =>
        have hp'_perm : p'.Perm (List.range r) := (nextPermList_perm hnp).trans hp_perm
        have hp_lt_p' : List.Lex (· < ·) p p' := nextPermList_lex_lt hnp
        have hmin := nextPermList_minimal hnp (hp_perm.nodup_iff.mpr List.nodup_range)
          (hl.trans hp_perm.symm) hp_lt_l
        rcases hmin with rfl | hp'_lt_l
        · rfl
        · exfalso
          have hp'_in : p' ∈ below l := Finset.mem_filter.mpr ⟨(hmem_all p').mpr hp'_perm, hp'_lt_l⟩
          rcases hp_max p' hp'_in with rfl | hp'_lt_p
          · exact lex_irrefl p' hp_lt_p'
          · exact lex_irrefl p (lex_trans hp_lt_p' hp'_lt_p)
    rw [Function.iterate_succ_apply', hih]
    exact hnext_p

/-! ### Static WordRAM scratch layout and `Memory.Prog` realization of the LP-free SSG solver -/

section WordRAMSolver

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Header parameters `(n, m, start, r)` of a CSR-encoded `SSGInstance`. -/
structure SSGParams where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of directed CSR edges `m`. -/
  m : ℕ
  /-- Index of the designated starting vertex `start`. -/
  start : ℕ
  /-- Number of random vertices `r`. -/
  r : ℕ

/-- 4-word `WordEncoding` packing `(n, m, start, r)` of `SSGParams`. -/
word_enc_structure ssgParamsWords : SSGParams where
  n : wordWords,
  m : wordWords,
  start : wordWords,
  r : wordWords

instance : WordEncoding SSGParams := ⟨4, ssgParamsWords⟩

/-- Input memory address of vertex type tag `vtype[u]`. -/
abbrev vtypeAddr (u : ℕ) : ℕ := 5 + u
/-- Input memory address of CSR offset `off[u]`. -/
abbrev offAddr (p : SSGParams) (u : ℕ) : ℕ := 5 + p.n + u
/-- Input memory address of CSR edge endpoint `edge[e]`. -/
abbrev edgeAddr (p : SSGParams) (e : ℕ) : ℕ := 6 + 2 * p.n + e
/-- Input memory address of random-vertex left successor `avgL[u]`. -/
abbrev avgLAddr (p : SSGParams) (u : ℕ) : ℕ := 6 + 2 * p.n + p.m + u
/-- Input memory address of random-vertex right successor `avgR[u]`. -/
abbrev avgRAddr (p : SSGParams) (u : ℕ) : ℕ := 6 + 3 * p.n + p.m + u
/-- End address (exclusive) of the input region. -/
abbrev inEnd (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m

/-- Scratch base address of the random-vertex table `rand[0..r)`. -/
abbrev randBase (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m
/-- Scratch base address of the reverse-CSR offset array `revOff[0..n]`. -/
abbrev revOffBase (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m + p.r
/-- Scratch base address of the reverse-CSR cursor array `revCur[0..n)`. -/
abbrev revCurBase (p : SSGParams) : ℕ := 7 + 5 * p.n + p.m + p.r
/-- Scratch base address of the reverse-CSR edge array `revEdge[0..m)`. -/
abbrev revEdgeBase (p : SSGParams) : ℕ := 7 + 6 * p.n + p.m + p.r
/-- Scratch base address of the current permutation array `perm[0..r)`. -/
abbrev permBase (p : SSGParams) : ℕ := 7 + 6 * p.n + 2 * p.m + p.r
/-- Scratch base address of the vertex rank array `rank[0..n)`. -/
abbrev rankBase (p : SSGParams) : ℕ := 7 + 6 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the attractor strategy array `strat[0..n)`. -/
abbrev stratBase (p : SSGParams) : ℕ := 7 + 7 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the remaining-outdegree array `deg[0..n)`. -/
abbrev degBase (p : SSGParams) : ℕ := 7 + 8 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the BFS queue array `queue[0..n)`. -/
abbrev queueBase (p : SSGParams) : ℕ := 7 + 9 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the active-reachability array `reach[0..r)`. -/
abbrev reachBase (p : SSGParams) : ℕ := 7 + 10 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the zero-trap escape array `esc[0..n)`. -/
abbrev escBase (p : SSGParams) : ℕ := 7 + 10 * p.n + 2 * p.m + 3 * p.r
/-- Scratch base address of the Bareiss current sign matrix `matSign[0..r*(r+1))`. -/
abbrev matSignBase (p : SSGParams) : ℕ := 7 + 11 * p.n + 2 * p.m + 3 * p.r
/-- Scratch base address of the Bareiss current magnitude matrix `matMag[0..r*(r+1))`. -/
abbrev matMagBase (p : SSGParams) : ℕ := 7 + 11 * p.n + 2 * p.m + 3 * p.r + p.r * (p.r + 1)
/-- Scratch base address of the Bareiss next sign matrix `nextSign[0..r*(r+1))`. -/
abbrev nextSignBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 2 * (p.r * (p.r + 1))
/-- Scratch base address of the Bareiss next magnitude matrix `nextMag[0..r*(r+1))`. -/
abbrev nextMagBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 3 * (p.r * (p.r + 1))
/-- Scratch base address of the 4-word metadata block (`meta[0..4)`). -/
abbrev metaBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 4 * (p.r * (p.r + 1))
/-- End address (exclusive) of the entire SSG memory footprint. -/
abbrev memEnd (p : SSGParams) : ℕ :=
  11 + 11 * p.n + 2 * p.m + 3 * p.r + 4 * (p.r * (p.r + 1))
/-- Number of scratch words beyond the input region (`memEnd - inEnd`). -/
abbrev ssgScratch (p : SSGParams) : ℕ :=
  5 + 7 * p.n + p.m + 3 * p.r + 4 * (p.r * (p.r + 1))

/-- Admissible word widths for the LP-free SSG Word-RAM subroutines: wide enough to hold
`2 ^ (2 * r + 3)` (matching the sharp `2 ^ r` no-pivot M-matrix Bareiss bound) and all
`O(n + m + r ^ 2)` scratch addresses. -/
@[expose] def ssgAllowed (inst : SSGInstance) (w : ℕ) : Prop :=
  max (2 * inst.game.r + 5) (Cslib.WordRAM.logWidth 5 (inst.game.n + inst.game.m + 4)) ≤ w

/-- Functional memory update writing `v` at address `a` in `Memory.State`. -/
private abbrev writeMem (s : Memory.State) (a v : ℕ) : Memory.State :=
  { s with mem := Function.update s.mem a v }

/-- Final memory state after executing `p : Memory.Prog α` from state `s`. -/
private abbrev runState {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-- Return value of executing `p : Memory.Prog α` from state `s`. -/
private abbrev runRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

/-- Extract the 4-word `SSGParams` tuple `(n, m, start, r)` from an `SSGInstance`. -/
abbrev pInst (inst : SSGInstance) : SSGParams :=
  ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr] at *
  omega))

private theorem mem_eq_of_modifies_Ico_lt {p : SSGParams} {s t : Memory.State} {lo hi a : ℕ}
    (hfr : memEnd p ≤ s.frontier) (hm : Memory.Modifies (Set.Ico lo hi) s t)
    (ha : a < memEnd p) (hlo : a < lo) : t.mem a = s.mem a :=
  hm.2 a (lt_of_lt_of_le ha hfr) fun h => Nat.not_le_of_lt hlo (Set.mem_Ico.mp h).1

private theorem mem_eq_of_modifies_Ico_ge {p : SSGParams} {s t : Memory.State} {lo hi a : ℕ}
    (hfr : memEnd p ≤ s.frontier) (hm : Memory.Modifies (Set.Ico lo hi) s t)
    (ha : a < memEnd p) (hhi : hi ≤ a) : t.mem a = s.mem a :=
  hm.2 a (lt_of_lt_of_le ha hfr) fun h => Nat.not_lt_of_ge hhi (Set.mem_Ico.mp h).2

private theorem ssg_read0_ft {w : ℕ} {p : SSGParams} {s : Memory.State} {S : Set ℕ}
    (hfr : memEnd p ≤ s.frontier) :
    Memory.FramedTriple w s (Memory.read 0) 1 S fun _ t => t = s :=
  Memory.FramedTriple.read (lt_of_lt_of_le (by dsimp only [memEnd]; omega) hfr) rfl

private theorem ssg_read_ft {w : ℕ} {p : SSGParams} {s : Memory.State} {S : Set ℕ} {a v : ℕ}
    (hfr : memEnd p ≤ s.frontier) (ha : a < memEnd p) (hv : s.mem a = v) :
    Memory.FramedTriple w s (Memory.read a) 1 S fun r t => r = v ∧ t = s :=
  Memory.FramedTriple.read (lt_of_lt_of_le ha hfr) ⟨hv, rfl⟩

private theorem ssg_write_ft {w : ℕ} {p : SSGParams} {s : Memory.State} {S : Set ℕ} {a v : ℕ}
    (hw : Fits w (memEnd p + 8)) (hfr : memEnd p ≤ s.frontier) (ha : a < memEnd p)
    (hv : v ≤ memEnd p + 8) (hS : a ∈ S) :
    Memory.FramedTriple w s (Memory.write a v) 1 S fun _ t => t = writeMem s a v :=
  Memory.FramedTriple.write (lt_of_lt_of_le ha hfr) (hw.of_le hv) hS rfl

private theorem rank_ne_strat {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ stratBase p + v := by ssg_omega
private theorem rank_ne_deg {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ degBase p + v := by ssg_omega
private theorem rank_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ queueBase p + v := by ssg_omega
private theorem strat_ne_deg {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    stratBase p + u ≠ degBase p + v := by ssg_omega
private theorem strat_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    stratBase p + u ≠ queueBase p + v := by ssg_omega
private theorem deg_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    degBase p + u ≠ queueBase p + v := by ssg_omega

/-- Global safety envelope for every `Memory.Prog` step after scratch allocation. -/
@[expose] def ssgBaseSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  Fits w (memEnd p + 8) ∧ Fits w (2 ^ (2 * p.r + 3)) ∧
    p.r ≤ p.n ∧ p.start < p.n ∧ memEnd p ≤ s.frontier

/-! #### Phase 1: Collect random vertices and build reverse CSR (`O(n + m)`) -/

private def collectRandStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let cnt := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 4 then
    Memory.write (randBase p + cnt) u
    pure (u + 1, cnt + 1)
  else
    pure (u + 1, cnt)

private def countInDegStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let c ← Memory.read (revOffBase p + v + 1)
  Memory.write (revOffBase p + v + 1) (c + 1)
  pure (e + 1)

private def prefixRevStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let cur ← Memory.read (revOffBase p + u)
  let nxt ← Memory.read (revOffBase p + u + 1)
  Memory.write (revCurBase p + u) cur
  Memory.write (revOffBase p + u + 1) (cur + nxt)
  pure (u + 1)

private def scatterRevInner (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let u := d.1.2
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let pos ← Memory.read (revCurBase p + v)
  Memory.write (revEdgeBase p + pos) u
  Memory.write (revCurBase p + v) (pos + 1)
  pure (e + 1)

private def scatterRevOuter (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  let _ ← iterate scatterRevInner (p, u) (s1 - s0) s0
  pure (u + 1)

private def initPermStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  Memory.write (permBase p + i) i
  pure (i + 1)

/-- Phase 1 memory program: collect random vertices into `rand`, initialize the identity permutation
`perm`, and build the reverse CSR `(revOff, revEdge)` in `O(n + m)` operations. -/
def initRandAndRevCSR (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate collectRandStep p p.n (0, 0)
  let _ ← iterate countInDegStep p p.m 0
  let _ ← iterate prefixRevStep p p.n 0
  let _ ← iterate scatterRevOuter p p.n 0
  let _ ← iterate initPermStep p p.r 0
  pure ()

/-! #### Phase 2: Monotonic nested MAX-attractor BFS (`O((r + 1) * (n + m + 1))`) -/

private def attrResetStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  Memory.write (rankBase p + u) 0
  Memory.write (stratBase p + u) 0
  Memory.write (degBase p + u) (s1 - s0)
  pure (u + 1)

private def seedSink1Step (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let qTail := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 1 then
    Memory.write (rankBase p + u) (p.r + 1)
    Memory.write (queueBase p + qTail) u
    pure (u + 1, qTail + 1)
  else
    pure (u + 1, qTail)

private def attrEdgeStep (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let cur := d.1.2.1
  let lvl := d.1.2.2
  let e := d.2.1
  let qTail := d.2.2
  let pred ← Memory.read (revEdgeBase p + e)
  let rk ← Memory.read (rankBase p + pred)
  if rk = 0 then
    let vt ← Memory.read (vtypeAddr pred)
    if vt = 2 then
      Memory.write (rankBase p + pred) lvl
      Memory.write (stratBase p + pred) cur
      Memory.write (queueBase p + qTail) pred
      pure (e + 1, qTail + 1)
    else if vt = 3 then
      let dg ← Memory.read (degBase p + pred)
      let dg' := dg - 1
      Memory.write (degBase p + pred) dg'
      if dg' = 0 then
        Memory.write (rankBase p + pred) lvl
        Memory.write (queueBase p + qTail) pred
        pure (e + 1, qTail + 1)
      else
        pure (e + 1, qTail)
    else
      pure (e + 1, qTail)
  else
    pure (e + 1, qTail)

private def attrPopBody (d : (SSGParams × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let lvl := d.1.2
  let qHead := d.2.1
  let qTail := d.2.2
  let cur ← Memory.read (queueBase p + qHead)
  let e0 ← Memory.read (revOffBase p + cur)
  let e1 ← Memory.read (revOffBase p + cur + 1)
  let res ← iterate attrEdgeStep (p, cur, lvl) (e1 - e0) (e0, qTail)
  pure (qHead + 1, res.2)

private def attrLevelStep (d : SSGParams × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let p := d.1
  let t := d.2.1
  let qHead := d.2.2.1
  let qTail := d.2.2.2
  let _ ← Memory.read 0
  let lvl := p.r + 1 - t
  if t = 0 then
    let seeded ← iterate seedSink1Step p p.n (0, qTail)
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, seeded.2)
    pure (t + 1, drained.1, drained.2)
  else
    let pi ← Memory.read (permBase p + (p.r - t))
    let a ← Memory.read (randBase p + pi)
    Memory.write (rankBase p + a) lvl
    Memory.write (queueBase p + qTail) a
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, qTail + 1)
    pure (t + 1, drained.1, drained.2)

/-- Phase 2 memory program: monotonic nested MAX-attractor BFS computing `rank[0..n)` and
`strat[0..n)` for the current permutation in `O(n + m + r + 1)` memory accesses. -/
def runNestedAttrBFS (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate attrResetStep p p.n 0
  let _ ← iterate attrLevelStep p (p.r + 1) (0, 0, 0)
  pure ()

/-! #### Phase 5: In-place lexicographic `nextPermProg` (`O(r)`) -/

private def findAscStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let i := d.2.1
  let best := d.2.2
  let a ← Memory.read (permBase p + i)
  let b ← Memory.read (permBase p + i + 1)
  if a < b then pure (i + 1, i) else pure (i + 1, best)

private def findGtStep (d : (SSGParams × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let pivVal := d.1.2
  let j := d.2.1
  let best := d.2.2
  let v ← Memory.read (permBase p + j)
  if pivVal < v then pure (j + 1, j) else pure (j + 1, best)

private def revSufStep (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let lo := d.1.2
  let k := d.2
  let a ← Memory.read (permBase p + (lo + k))
  let b ← Memory.read (permBase p + (p.r - 1 - k))
  Memory.write (permBase p + (lo + k)) b
  Memory.write (permBase p + (p.r - 1 - k)) a
  pure (k + 1)

/-- Phase 5 memory program: advance `perm[0..r)` in place to the next lexicographic permutation in
`O(r)` operations, returning `1` if advanced and `0` if already maximal. -/
def nextPermProg (p : SSGParams) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  if p.r < 2 then
    pure 0
  else
    let asc ← iterate findAscStep p (p.r - 1) (0, p.r)
    let piv := asc.2
    if piv = p.r then
      pure 0
    else
      let pivVal ← Memory.read (permBase p + piv)
      let gt ← iterate findGtStep (p, pivVal) p.r (0, piv)
      let swp := gt.2
      let swpVal ← Memory.read (permBase p + swp)
      Memory.write (permBase p + piv) swpVal
      Memory.write (permBase p + swp) pivVal
      let lo := piv + 1
      let _ ← iterate revSufStep (p, lo) ((p.r - lo) / 2) 0
      pure 1

private abbrev CollectRandSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r

private abbrev CountInDegSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
    s.mem (edgeAddr d.1 d.2) < d.1.n ∧
    s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m

private abbrev PrefixRevSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m

private abbrev ScatterRevInnerSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
    s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
    s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m

private abbrev ScatterRevOuterSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
    s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
    iterationSafe scatterRevInner ScatterRevInnerSafe w (d.1, d.2)
      (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2)) (s.mem (offAddr d.1 d.2)) s

private abbrev InitPermSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r

/-- Word-width and address safety precondition for `initRandAndRevCSR`. -/
def InitRandSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := runState s (iterate collectRandStep p p.n (0, 0))
  let s2 := runState s1 (iterate countInDegStep p p.m 0)
  let s3 := runState s2 (iterate prefixRevStep p p.n 0)
  let s4 := runState s3 (iterate scatterRevOuter p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe collectRandStep CollectRandSafe w p p.n (0, 0) s ∧
    iterationSafe countInDegStep CountInDegSafe w p p.m 0 s1 ∧
    iterationSafe prefixRevStep PrefixRevSafe w p p.n 0 s2 ∧
    iterationSafe scatterRevOuter ScatterRevOuterSafe w p p.n 0 s3 ∧
    iterationSafe initPermStep InitPermSafe w p p.r 0 s4

private abbrev AttrResetSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1))

private abbrev SeedSink1Safe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.n

private abbrev AttrEdgeSafe (w : ℕ) (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.m ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (revEdgeBase d.1.1 + d.2.1) < d.1.1.n ∧
    (s.mem (rankBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)) = 0 →
      s.mem (vtypeAddr (s.mem (revEdgeBase d.1.1 + d.2.1))) = 3 →
      1 ≤ s.mem (degBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)))

private abbrev AttrPopSafe (w : ℕ) (d : (SSGParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.n ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (queueBase d.1.1 + d.2.1) < d.1.1.n ∧
    let cur := s.mem (queueBase d.1.1 + d.2.1)
    s.mem (revOffBase d.1.1 + cur) ≤ s.mem (revOffBase d.1.1 + cur + 1) ∧
    s.mem (revOffBase d.1.1 + cur + 1) ≤ d.1.1.m ∧
    iterationSafe attrEdgeStep AttrEdgeSafe w (d.1.1, cur, d.1.2)
      (s.mem (revOffBase d.1.1 + cur + 1) - s.mem (revOffBase d.1.1 + cur))
      (s.mem (revOffBase d.1.1 + cur), d.2.2) s

private def AttrLevelSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let p := d.1
  let t := d.2.1
  let qh := d.2.2.1
  let qt := d.2.2.2
  let lvl := p.r + 1 - t
  ssgBaseSafe w p s ∧ t ≤ p.r ∧ qh ≤ p.n ∧ qt ≤ p.n ∧
    if t = 0 then
      let seeded := runRes s (iterate seedSink1Step p p.n (0, qt))
      let s1 := runState s (iterate seedSink1Step p p.n (0, qt))
      iterationSafe seedSink1Step SeedSink1Safe w p p.n (0, qt) s ∧
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, seeded.2) s1
    else
      let pi := s.mem (permBase p + (p.r - t))
      let a := s.mem (randBase p + pi)
      pi < p.r ∧ a < p.n ∧ qt < p.n ∧
        let s1 := writeMem (writeMem s (rankBase p + a) lvl) (queueBase p + qt) a
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, qt + 1) s1

/-- Word-width and address safety precondition for `runNestedAttrBFS`. -/
def RunAttrBFSSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := runState s (iterate attrResetStep p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe attrResetStep AttrResetSafe w p p.n 0 s ∧
    iterationSafe attrLevelStep AttrLevelSafe w p (p.r + 1) (0, 0, 0) s1

private abbrev FindAscSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 + 1 < d.1.r

private abbrev FindGtSafe (w : ℕ) (d : (SSGParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.r

private abbrev RevSufSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 ≤ d.1.1.r ∧ d.2 < (d.1.1.r - d.1.2) / 2

/-- Word-width and address safety precondition for `nextPermProg`. -/
def NextPermSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  ssgBaseSafe w p s ∧
    (2 ≤ p.r →
      let asc := runRes s (iterate findAscStep p (p.r - 1) (0, p.r))
      let s1 := runState s (iterate findAscStep p (p.r - 1) (0, p.r))
      iterationSafe findAscStep FindAscSafe w p (p.r - 1) (0, p.r) s ∧
      (asc.2 ≠ p.r →
        let piv := asc.2
        let pivVal := s1.mem (permBase p + piv)
        let gt := runRes s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let s2 := runState s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let swp := gt.2
        let swpVal := s2.mem (permBase p + swp)
        let s3 := writeMem (writeMem s2 (permBase p + piv) swpVal) (permBase p + swp) pivVal
        piv < p.r ∧ swp < p.r ∧
        iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s1 ∧
        iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 s3))

/-- The CSR input prefix `[0, inEnd p)` in memory faithfully holds `inst`. -/
structure InputIntact (inst : SSGInstance) (s : Memory.State) : Prop where
  mem1 : s.mem 1 = inst.game.n
  mem2 : s.mem 2 = inst.game.m
  mem3 : s.mem 3 = inst.start.val
  mem4 : s.mem 4 = inst.game.r
  vtype : ∀ u : Fin inst.game.n, s.mem (vtypeAddr u.val) = (inst.game.vtype u).tag
  off : ∀ u : Fin (inst.game.n + 1), s.mem (offAddr (pInst inst) u.val) = ssgOffset inst.game u.val
  edge : ∀ (u : Fin inst.game.n) (k : ℕ) (hk : k < (inst.game.adj u).length),
    s.mem (edgeAddr (pInst inst) (ssgOffset inst.game u.val + k)) = ((inst.game.adj u)[k]'hk).val
  avgL : ∀ u : Fin inst.game.n, s.mem (avgLAddr (pInst inst) u.val) = (inst.game.avgLeft u).val
  avgR : ∀ u : Fin inst.game.n, s.mem (avgRAddr (pInst inst) u.val) = (inst.game.avgRight u).val

/-- Random-vertex lookup table `randBase[k] = (G.randomVertex k).val`. -/
@[expose] def RandListIntact (inst : SSGInstance) (s : Memory.State) : Prop :=
  ∀ k : Fin inst.game.r, s.mem (randBase (pInst inst) + k.val) = (inst.game.randomVertex k).val

/-- Reverse adjacency CSR in `[revOffBase, permBase)` faithfully represents `revAdj G` as a
multiset per vertex (exact same predecessor counts as `revAdj G v`, which is all BFS uses). -/
structure RevCSRIntact (inst : SSGInstance) (s : Memory.State) : Prop where
  off_zero : s.mem (revOffBase (pInst inst)) = 0
  off_succ : ∀ v : Fin inst.game.n,
    s.mem (revOffBase (pInst inst) + (v.val + 1)) =
      s.mem (revOffBase (pInst inst) + v.val) + (revAdj inst.game v).length
  off_n : s.mem (revOffBase (pInst inst) + inst.game.n) = inst.game.m
  edge_lt : ∀ e < inst.game.m, s.mem (revEdgeBase (pInst inst) + e) < inst.game.n
  edge_count : ∀ (v u : Fin inst.game.n),
    let e0 := s.mem (revOffBase (pInst inst) + v.val)
    let e1 := s.mem (revOffBase (pInst inst) + (v.val + 1))
    ((List.range (e1 - e0)).map fun d => s.mem (revEdgeBase (pInst inst) + (e0 + d))).count u.val =
      (inst.game.adj u).count v

/-- The permutation buffer `permBase[0..r-1]` holds `l` (a permutation of `List.range r`). -/
@[expose] def PermIntact (inst : SSGInstance) (l : List ℕ) (s : Memory.State) : Prop :=
  l.Perm (List.range inst.game.r) ∧
    ∀ i < inst.game.r, s.mem (permBase (pInst inst) + i) = l.getD i 0

/-- Convert a permutation list `l` of `List.range r` into an `Equiv.Perm (Fin r)`. -/
@[expose] noncomputable def permOfList {r : ℕ} {l : List ℕ} (hl : l.Perm (List.range r)) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective
    (fun i : Fin r => ⟨l.getD i.val 0, by
      have hlen : l.length = r := by simpa using hl.length_eq
      have hmem : l[i.val]'(by omega) ∈ List.range r := hl.subset (List.getElem_mem _)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_range.mp hmem⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij
      have hlen : l.length = r := by simpa using hl.length_eq
      have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range
      have hv : l[i.val]'(by omega) = l[j.val]'(by omega) := by
        have hval : l.getD i.val 0 = l.getD j.val 0 := congrArg Fin.val hij
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some, Option.getD_some] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv), rfl⟩)

/-- Postcondition of `runNestedAttrBFS`: `rankBase` holds `G.permRank π` and `stratBase` induces an
exact `IsAttrWitness G π σ ord`. -/
structure AttrResultIntact (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (s : Memory.State) : Prop where
  rank_eq : ∀ u : Fin inst.game.n,
    s.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  witness : ∃ (σ : Fin inst.game.n → Fin inst.game.n) (ord : Fin inst.game.n → ℕ),
    inst.game.IsAttrWitness π σ ord ∧
    ∀ u : Fin inst.game.n, inst.game.vtype u = .max → 0 < inst.game.permRank π u →
      s.mem (stratBase (pInst inst) + u.val) = (σ u).val

/-- Auxiliary BFS queue invariant for `runNestedAttrBFS` at level `tLvl` (`lvl = r + 1 - tLvl`),
with queue head `qh` and queue tail `qt`. -/
private structure AttrQueueInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (s : Memory.State) : Prop where
  qh_le : qh ≤ qt
  qt_le : qt ≤ inst.game.n
  q_lt : ∀ i < qt, s.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < qt, ∀ j < qt,
    s.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, s.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < qt, s.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ s.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < s.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < s.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, s.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) →
      s.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    s.mem (rankBase (pInst inst) + u.val) = 0 →
      s.mem (degBase (pInst inst) + u.val) =
        ((inst.game.adj u).filter fun w =>
          decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val)).length
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    s.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < s.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, s.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        s.mem (rankBase (pInst inst) + w.val) = s.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, s.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, s.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < s.mem (rankBase (pInst inst) + u.val)

/-- Inner edge-scan invariant for `attrEdgeStep` scanning the first `d` reverse edges of `cur`
starting at `e0 = s.mem (revOffBase p + cur.val)`. -/
private structure AttrEdgeInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh : ℕ) (cur : Fin inst.game.n) (e0 : ℕ) (s : Memory.State)
    (d : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop where
  st1_eq : st.1 = e0 + d
  qh_lt : qh < st.2
  st2_le : st.2 ≤ inst.game.n
  q_pref : ∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)
  q_lt : ∀ i < st.2, t.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < st.2, ∀ j < st.2,
    t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < st.2, t.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ t.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, t.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      t.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      t.mem (degBase (pInst inst) + u.val) +
        ((List.range d).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))).count u.val =
        ((inst.game.adj u).filter fun w =>
          decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val)).length
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < t.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < st.2, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, t.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        t.mem (rankBase (pInst inst) + w.val) = t.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < st.2, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < t.mem (rankBase (pInst inst) + u.val)
  pref_closed : ∀ u : Fin inst.game.n, inst.game.vtype u = .max →
    u.val ∈ ((List.range d).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))) →
      0 < t.mem (rankBase (pInst inst) + u.val)
  rk_keep : ∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
    t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)

private structure AttrEnqueueCore (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (t' : Memory.State) : Prop where
  q_lt : ∀ i < qt + 1, t'.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < qt + 1, ∀ j < qt + 1,
    t'.mem (queueBase (pInst inst) + i) = t'.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < qt + 1, t'.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ t'.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t'.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t'.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, t'.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) →
      t'.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t'.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < t'.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < qt + 1, ∀ u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        t'.mem (rankBase (pInst inst) + w.val) = t'.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, t'.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < qt + 1, ∀ u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, t'.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < t'.mem (rankBase (pInst inst) + u.val)

theorem memEnd_eq_inEnd_add_scratch (p : SSGParams) :
    memEnd p = inEnd p + ssgScratch p := by
  dsimp only [memEnd, metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase,
    reachBase, queueBase, degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase,
    revOffBase, randBase, inEnd, ssgScratch]
  ring

theorem fits_ssgBase_of_allowed (inst : SSGInstance) {w : ℕ}
    (hw : ssgAllowed inst w) :
    Fits w (memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8) ∧
      Fits w (2 ^ (2 * inst.game.r + 3)) := by
  have hr : inst.game.r ≤ inst.game.n := inst.game.r_le_n
  have hw1 : 2 * inst.game.r + 5 ≤ w := le_trans (le_max_left _ _) hw
  have hw2 : logWidth 5 (inst.game.n + inst.game.m + 4) ≤ w := le_trans (le_max_right _ _) hw
  have hpow1 : 2 ^ (2 * inst.game.r + 4) ≤ 2 ^ (w - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : (inst.game.n + inst.game.m + 5) ^ 5 ≤
      2 ^ (logWidth 5 (inst.game.n + inst.game.m + 4)) := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (inst.game.n + inst.game.m + 4)
    calc (inst.game.n + inst.game.m + 5) ^ 5
        ≤ (2 ^ (Nat.log 2 (inst.game.n + inst.game.m + 4) + 1)) ^ 5 := Nat.pow_le_pow_left hlt 5
      _ = 2 ^ (logWidth 5 (inst.game.n + inst.game.m + 4)) := by
          rw [← pow_mul, logWidth, Nat.mul_comm]
  have hpow2' : (inst.game.n + inst.game.m + 5) ^ 5 ≤ 2 ^ w :=
    hpow2.trans (Nat.pow_le_pow_right (by decide) hw2)
  have hmem_le : memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8 <
      2 ^ (w - 1) := by
    set s := inst.game.n + inst.game.m + 5
    have hs5 : 5 ≤ s := by omega
    have hpoly : 2 * (memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8) <
        s ^ 5 := by
      have hrr : inst.game.r * (inst.game.r + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      have hs1 : s ≤ s * s := Nat.le_mul_of_pos_left s (by omega)
      have hs2 : s * s = s ^ 2 := (sq s).symm
      have hsq : memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8 ≤
          20 * s ^ 2 := by
        dsimp only [memEnd]; omega
      have h1 : 125 ≤ s ^ 3 := le_trans (by decide : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_left hs5 3)
      have h40 : 40 * s ^ 2 < s ^ 5 := by
        have h2 : s ^ 5 = s ^ 3 * s ^ 2 := by rw [← pow_add]
        have hs2_pos : 0 < s ^ 2 := hs2 ▸ Nat.mul_pos (by omega) (by omega)
        rw [h2]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 40 < 125) hs2_pos)
          (Nat.mul_le_mul_right _ h1)
      omega
    have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : 1 ≤ w := by omega
      conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hpow_lt : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h2r : 2 ^ (2 * inst.game.r + 3) < 2 ^ (2 * inst.game.r + 4) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨lt_of_lt_of_le hmem_le hpow_lt, lt_of_lt_of_le (lt_of_lt_of_le h2r hpow1) hpow_lt⟩

/-! #### `Realizes .exact` certificates via `realize` (zero local work) -/

private theorem realizes_collectRandStep :
    Realizes .exact collectRandStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r)
      (fun _ _ => 0) := by
  unfold collectRandStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hcnt⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_countInDegStep :
    Realizes .exact countInDegStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
        s.mem (edgeAddr d.1 d.2) < d.1.n ∧
        s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold countInDegStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, he, hv, hc⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_prefixRevStep :
    Realizes .exact prefixRevStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold prefixRevStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hsum⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevInner :
    Realizes .exact scatterRevInner WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
        s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
        s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m)
      (fun _ _ => 0) := by
  unfold scatterRevInner
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, he, hv, hpos⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevOuter :
    Realizes .exact scatterRevOuter WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
        s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
        iterationSafe scatterRevInner
          (fun w' d' s' => ssgBaseSafe w' d'.1.1 s' ∧ d'.1.2 < d'.1.1.n ∧ d'.2 < d'.1.1.m ∧
            s'.mem (edgeAddr d'.1.1 d'.2) < d'.1.1.n ∧
            s'.mem (revCurBase d'.1.1 + s'.mem (edgeAddr d'.1.1 d'.2)) < d'.1.1.m)
          w (d.1, d.2) (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2))
          (s.mem (offAddr d.1 d.2)) s)
      (fun _ _ => 0) := by
  unfold scatterRevOuter
  realize [realizes_scatterRevInner]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hle, hlm, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_initPermStep :
    Realizes .exact initPermStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.r)
      (fun _ _ => 0) := by
  unfold initPermStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_attrResetStep :
    Realizes .exact attrResetStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)))
      (fun _ _ => 0) := by
  unfold attrResetStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hle⟩ := h
    first
    | exact hle
    | exact hw.of_le (by ssg_omega)

private theorem realizes_seedSink1Step :
    Realizes .exact seedSink1Step WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.n)
      (fun _ _ => 0) := by
  unfold seedSink1Step
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hqt⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_attrEdgeStep :
    Realizes .exact attrEdgeStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.m ∧ d.2.2 ≤ d.1.1.n ∧
        s.mem (revEdgeBase d.1.1 + d.2.1) < d.1.1.n ∧
        (s.mem (rankBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)) = 0 →
          s.mem (vtypeAddr (s.mem (revEdgeBase d.1.1 + d.2.1))) = 3 →
          1 ≤ s.mem (degBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1))))
      (fun _ _ => 0) := by
  unfold attrEdgeStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, he, hqt, hpred, hdg⟩ := h
    first
    | exact hdg ‹_› ‹_›
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_attrPopBody :
    Realizes .exact attrPopBody WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.n ∧ d.2.2 ≤ d.1.1.n ∧
        s.mem (queueBase d.1.1 + d.2.1) < d.1.1.n ∧
        let cur := s.mem (queueBase d.1.1 + d.2.1)
        s.mem (revOffBase d.1.1 + cur) ≤ s.mem (revOffBase d.1.1 + cur + 1) ∧
        s.mem (revOffBase d.1.1 + cur + 1) ≤ d.1.1.m ∧
        iterationSafe attrEdgeStep
          (fun w' d' s' => ssgBaseSafe w' d'.1.1 s' ∧ d'.2.1 < d'.1.1.m ∧ d'.2.2 ≤ d'.1.1.n ∧
            s'.mem (revEdgeBase d'.1.1 + d'.2.1) < d'.1.1.n ∧
            (s'.mem (rankBase d'.1.1 + s'.mem (revEdgeBase d'.1.1 + d'.2.1)) = 0 →
              s'.mem (vtypeAddr (s'.mem (revEdgeBase d'.1.1 + d'.2.1))) = 3 →
              1 ≤ s'.mem (degBase d'.1.1 + s'.mem (revEdgeBase d'.1.1 + d'.2.1))))
          w (d.1.1, cur, d.1.2)
          (s.mem (revOffBase d.1.1 + cur + 1) - s.mem (revOffBase d.1.1 + cur))
          (s.mem (revOffBase d.1.1 + cur), d.2.2) s)
      (fun _ _ => 0) := by
  unfold attrPopBody
  realize [realizes_attrEdgeStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hqh, hqt, hcur, hle, hlm, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_findAscStep :
    Realizes .exact findAscStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 + 1 < d.1.r)
      (fun _ _ => 0) := by
  unfold findAscStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_findGtStep :
    Realizes .exact findGtStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.r)
      (fun _ _ => 0) := by
  unfold findGtStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hj⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_revSufStep :
    Realizes .exact revSufStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 ≤ d.1.1.r ∧
        d.2 < (d.1.1.r - d.1.2) / 2)
      (fun _ _ => 0) := by
  unfold revSufStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hlo, hk⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)

theorem realizes_initRandAndRevCSR :
    Realizes .exact initRandAndRevCSR WordEncoding.encode WordEncoding.encode
      InitRandSafe (fun _ _ => 0) := by
  unfold initRandAndRevCSR
  realize [realizes_collectRandStep, realizes_countInDegStep, realizes_prefixRevStep,
    realizes_scatterRevOuter, realizes_initPermStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, h1, h2, h3, h4, h5⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h3 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h4 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h5 (fun _ => rfl) (fun _ _ hx => hx)

private theorem realizes_attrLevelStep :
    Realizes .exact attrLevelStep WordEncoding.encode WordEncoding.encode
      AttrLevelSafe (fun _ _ => 0) := by
  unfold attrLevelStep
  realize [realizes_seedSink1Step, realizes_attrPopBody]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, ht, hqh, hqt, hbr⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)
    | (by_cases ht0 : d.2.1 = 0
       · rw [ite_eq_left ht0] at hbr
         first
         | omega
         | exact iterationSafe_imp hbr.1 (fun _ => rfl) (fun _ _ hx => hx)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by ssg_omega)⟩, hx⟩) hbr.2
       · rw [ite_eq_right ht0] at hbr
         obtain ⟨hpi, ha, hqt', hwh⟩ := hbr
         first
         | omega
         | exact hw.of_le (by ssg_omega_all)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by ssg_omega)⟩, hx⟩) hwh)

theorem realizes_runNestedAttrBFS :
    Realizes .exact runNestedAttrBFS WordEncoding.encode WordEncoding.encode
      RunAttrBFSSafe (fun _ _ => 0) := by
  unfold runNestedAttrBFS
  realize [realizes_attrResetStep, realizes_attrLevelStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, h1, h2⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

theorem realizes_nextPermProg :
    Realizes .exact nextPermProg WordEncoding.encode WordEncoding.encode
      NextPermSafe (fun _ _ => 0) := by
  unfold nextPermProg
  realize [realizes_findAscStep, realizes_findGtStep, realizes_revSufStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hge⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)
    | (obtain ⟨hasc, hne⟩ := hge (by omega)
       first
       | exact iterationSafe_imp hasc (fun _ => rfl) (fun _ _ hx => hx)
       | (obtain ⟨hpiv, hswp, hgt, hrev⟩ := hne ‹_›
          first
          | ssg_omega_all
          | exact hw.of_le (by ssg_omega_all)
          | exact iterationSafe_imp hgt (fun _ => rfl) (fun _ _ hx => hx)
          | exact iterationSafe_imp hrev (fun _ => rfl)
              (fun _ _ hx => ⟨hw.of_le (by ssg_omega_all), hx⟩)))

/-! #### Functional correctness, `ValidHistory`, and `memoryCost` specifications -/

/-- Generic `FramedTriple` + `whileSafe` combinator for `boundedWhile` with a potential function
bounding total amortized memory cost and a rank proving termination within `N` iterations. -/
private theorem framedTriple_boundedWhile_potential {δ σ : Type}
    {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {S : Set ℕ}
    (inv : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ) (pot : σ → Memory.State → ℕ)
    (hstep : ∀ a t, inv a t → guard d a →
      safe w (d, a) t ∧
        ∃ c, Memory.FramedTriple w t (body (d, a)) c S
          (fun a' t' => inv a' t' ∧ rank a' t' < rank a t ∧ c + pot a' t' ≤ pot a t))
    (hterm : ∀ a t, inv a t → rank a t = 0 → ¬guard d a)
    {N : ℕ} {a₀ : σ} {s₀ : Memory.State}
    (h₀ : inv a₀ s₀) (hr₀ : rank a₀ s₀ ≤ N) :
    whileSafe guard body safe w d N a₀ s₀ ∧
      ∃ c, Memory.FramedTriple w s₀ (boundedWhile guard body d N a₀) c S
        (fun a t => inv a t ∧ ¬guard d a ∧ c + pot a t ≤ pot a₀ s₀) := by
  obtain ⟨hws, hv, hng, hinv, hmod, hle⟩ :=
    boundedWhile_potential_spec guard body safe w d 0 inv rank pot S hterm
      (fun a t hI hg => by
        obtain ⟨hs, c, hft⟩ := hstep a t hI hg
        obtain ⟨hv', hc', hm', hinv', hr', hpot'⟩ := framedTriple_iff_realization.mp hft
        exact ⟨hs, hv', by omega, hm', hinv', hr'⟩)
      N a₀ s₀ h₀ hr₀
  exact ⟨hws, memoryCost (boundedWhile guard body d N a₀) s₀,
    framedTriple_iff_realization.mpr ⟨hv, le_rfl, hmod, hinv, hng, by simpa using hle⟩⟩

theorem ssgOffset_mono {G : SimpleStochasticGame} {a b : ℕ} (hab : a ≤ b) :
    ssgOffset G a ≤ ssgOffset G b :=
  Cslib.Algorithms.WordRAM.CSR.offset_mono G.n (fun x => (G.adj x).map fun w => (w, ())) hab

theorem ssgOffset_le_m {G : SimpleStochasticGame} {u : ℕ} (hu : u ≤ G.n) :
    ssgOffset G u ≤ G.m :=
  (ssgOffset_mono hu).trans_eq (ssgOffset_n G)

private theorem exists_edge_slot {G : SimpleStochasticGame} {e : ℕ} (he : e < G.m) :
    ∃ (u : Fin G.n) (k : ℕ) (_ : k < (G.adj u).length), ssgOffset G u.val + k = e := by
  have haux : ∀ n', n' ≤ G.n → e < ssgOffset G n' →
      ∃ (u : Fin G.n) (k : ℕ) (_ : k < (G.adj u).length), ssgOffset G u.val + k = e := by
    intro n'
    induction n' with
    | zero => intro _ h; rw [ssgOffset_zero] at h; omega
    | succ n' ih =>
      intro hn' hlt
      by_cases hprev : e < ssgOffset G n'
      · exact ih (by omega) hprev
      · have hlt' : n' < G.n := by omega
        have hge : ssgOffset G n' ≤ e := Nat.le_of_not_lt hprev
        rw [ssgOffset_succ G hlt'] at hlt
        exact ⟨⟨n', hlt'⟩, e - ssgOffset G n', Nat.sub_lt_left_of_lt_add hge hlt,
          Nat.add_sub_of_le hge⟩
  exact haux G.n le_rfl (by rwa [ssgOffset_n G])

private theorem InputIntact.edge_lt_n {inst : SSGInstance} {s : Memory.State}
    (hin : InputIntact inst s) {e : ℕ} (he : e < inst.game.m) :
    s.mem (edgeAddr (pInst inst) e) < inst.game.n := by
  obtain ⟨u, k, hk, rfl⟩ := exists_edge_slot he
  rw [hin.edge u k hk]
  exact ((inst.game.adj u)[k]'hk).isLt

theorem InputIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (hin : InputIntact inst s) (hfr : inEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t) (hS : ∀ a ∈ S, inEnd (pInst inst) ≤ a) :
    InputIntact inst t := by
  have heq : ∀ a < inEnd (pInst inst), t.mem a = s.mem a := fun a ha =>
    hm.2 a (lt_of_lt_of_le ha hfr) fun hmem => by have := hS a hmem; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq 1 (by ssg_omega), hin.mem1]
  · rw [heq 2 (by ssg_omega), hin.mem2]
  · rw [heq 3 (by ssg_omega), hin.mem3]
  · rw [heq 4 (by ssg_omega), hin.mem4]
  · intro u; rw [heq _ (by have := u.isLt; ssg_omega), hin.vtype u]
  · intro u; rw [heq _ (by have := u.isLt; ssg_omega), hin.off u]
  · intro u k hk
    have hlt : ssgOffset inst.game u.val + k < inst.game.m := by
      have h1 := ssgOffset_succ inst.game u.isLt
      have h2 := ssgOffset_le_m (G := inst.game) (u := u.val + 1) u.isLt
      have h3 : (⟨u.val, u.isLt⟩ : Fin inst.game.n) = u := Fin.eta u u.isLt
      rw [h3] at h1
      omega
    rw [heq _ (by ssg_omega), hin.edge u k hk]
  · intro u; rw [heq _ (by have := u.isLt; ssg_omega), hin.avgL u]
  · intro u; rw [heq _ (by have := u.isLt; ssg_omega), hin.avgR u]

theorem ssgBaseSafe_of_modifies {w : ℕ} {p : SSGParams} {s t : Memory.State} {S : Set ℕ}
    (h : ssgBaseSafe w p s) (hm : Memory.Modifies S s t) :
    ssgBaseSafe w p t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hm.1⟩

private theorem RevCSRIntact.off_mono {inst : SSGInstance} {s : Memory.State}
    (hr : RevCSRIntact inst s) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ inst.game.n) :
    s.mem (revOffBase (pInst inst) + a) ≤ s.mem (revOffBase (pInst inst) + b) := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hlt : m < inst.game.n := by omega
    have hs := hr.off_succ ⟨m, hlt⟩
    have := ih (by omega)
    dsimp only at hs
    rw [hs]; omega

theorem RevCSRIntact.off_le_m {inst : SSGInstance} {s : Memory.State}
    (hr : RevCSRIntact inst s) {v : ℕ} (hv : v ≤ inst.game.n) :
    s.mem (revOffBase (pInst inst) + v) ≤ inst.game.m :=
  (hr.off_mono hv le_rfl).trans_eq hr.off_n

theorem RandListIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (h : RandListIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < randBase (pInst inst) ∨ revOffBase (pInst inst) ≤ a) :
    RandListIntact inst t := by
  intro k
  have hk := k.isLt
  rw [hm.2 _ (lt_of_lt_of_le (by ssg_omega) hfr) fun hmem => by
    rcases hS _ hmem with h1 | h2 <;> ssg_omega_all]
  exact h k

theorem RevCSRIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (h : RevCSRIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < revOffBase (pInst inst) ∨ permBase (pInst inst) ≤ a) :
    RevCSRIntact inst t := by
  have heq : ∀ a, revOffBase (pInst inst) ≤ a → a < permBase (pInst inst) → t.mem a = s.mem a :=
    fun a h1 h2 => hm.2 a (lt_of_lt_of_le (lt_of_lt_of_le h2 (by ssg_omega)) hfr) fun hmem => by
      rcases hS _ hmem with h3 | h4 <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by ssg_omega) (by ssg_omega), h.off_zero]
  · intro v
    have hv := v.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), heq _ (by ssg_omega) (by ssg_omega)]
    exact h.off_succ v
  · rw [heq _ (by ssg_omega) (by ssg_omega), h.off_n]
  · intro e he
    rw [heq _ (by ssg_omega) (by ssg_omega)]
    exact h.edge_lt e he
  · intro v u
    have hv := v.isLt
    have h1 : t.mem (revOffBase (pInst inst) + v.val) = s.mem (revOffBase (pInst inst) + v.val) :=
      heq _ (by ssg_omega) (by ssg_omega)
    have h2 : t.mem (revOffBase (pInst inst) + (v.val + 1)) =
        s.mem (revOffBase (pInst inst) + (v.val + 1)) :=
      heq _ (by ssg_omega) (by ssg_omega)
    have hle := h.off_le_m (v := v.val + 1) v.isLt
    dsimp only
    rw [h1, h2]
    have hmap : ((List.range (s.mem (revOffBase (pInst inst) + (v.val + 1)) -
          s.mem (revOffBase (pInst inst) + v.val))).map fun d =>
          t.mem (revEdgeBase (pInst inst) + (s.mem (revOffBase (pInst inst) + v.val) + d))) =
        ((List.range (s.mem (revOffBase (pInst inst) + (v.val + 1)) -
          s.mem (revOffBase (pInst inst) + v.val))).map fun d =>
          s.mem (revEdgeBase (pInst inst) + (s.mem (revOffBase (pInst inst) + v.val) + d))) := by
      refine List.map_congr_left fun d hd => ?_
      have hdlt := List.mem_range.mp hd
      exact heq _ (by ssg_omega) (by ssg_omega_all)
    rw [hmap]
    exact h.edge_count v u

theorem PermIntact.of_modifies {inst : SSGInstance} {l : List ℕ} {s t : Memory.State}
    {S : Set ℕ} (h : PermIntact inst l s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < permBase (pInst inst) ∨ rankBase (pInst inst) ≤ a) :
    PermIntact inst l t := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [hm.2 _ (lt_of_lt_of_le (by ssg_omega) hfr) fun hmem => by
    rcases hS _ hmem with h1 | h2 <;> ssg_omega_all]
  exact h.2 i hi

private theorem InputIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : InputIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : inEnd (pInst inst) ≤ lo) :
    InputIntact inst t :=
  h.of_modifies (le_trans (by ssg_omega) hfr) hm fun _ ha => hlo.trans (Set.mem_Ico.mp ha).1

private theorem RandListIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : RandListIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : revOffBase (pInst inst) ≤ lo) :
    RandListIntact inst t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

private theorem RevCSRIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : RevCSRIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : permBase (pInst inst) ≤ lo) :
    RevCSRIntact inst t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

private theorem PermIntact.of_modifies_Ico {inst : SSGInstance} {l : List ℕ} {s t : Memory.State}
    {lo hi : ℕ} (h : PermIntact inst l s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : rankBase (pInst inst) ≤ lo) :
    PermIntact inst l t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

theorem permOfList_apply_val {r : ℕ} {l : List ℕ} (hl : l.Perm (List.range r))
    (i : Fin r) : (permOfList hl i).val = l.getD i.val 0 := rfl

theorem listOfPerm_perm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (List.ofFn fun i : Fin r => (π i).val).Perm (List.range r) := by
  have hnd : (List.ofFn fun i : Fin r => (π i).val).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact π.injective (Fin.ext h)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
  simp only [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact (π i).isLt
  · intro hx; exact ⟨π.symm ⟨x, hx⟩, by simp⟩

theorem permOfList_listOfPerm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    permOfList (listOfPerm_perm π) = π := by
  ext i
  simp [permOfList_apply_val]

/-! ##### Phase 5 (`nextPermProg`) specification -/

theorem nextPermProg_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s) :
    NextPermSafe w (pInst inst) s ∧
      Memory.FramedTriple w s (nextPermProg (pInst inst)) (6 * inst.game.r + 8)
        (Set.Ico (permBase (pInst inst)) (rankBase (pInst inst)))
        fun ret t =>
          match nextPermList l with
          | none => ret = 0 ∧ PermIntact inst l t
          | some l' => ret = 1 ∧ PermIntact inst l' t := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hps : p.start = inst.start.val := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  have hlen : l.length = inst.game.r := by simpa using hperm.1.length_eq
  have hlt_r : ∀ i < inst.game.r, l.getD i 0 < inst.game.r := fun i hi => by
    have hmem : l[i]'(by omega) ∈ List.range inst.game.r := hperm.1.subset (List.getElem_mem _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.mp hmem
  by_cases hr2 : inst.game.r < 2
  · have hnone : nextPermList l = none := by
      rw [nextPermList_eq]
      unfold findLastAsc
      have h0 : l.length - 1 = 0 := by omega
      simp [h0]
    refine ⟨⟨hbase, fun h => by omega⟩, ?_⟩
    unfold nextPermProg
    refine (Memory.FramedTriple.call (c₂ := 0) (ssg_read0_ft hfr) Set.Subset.rfl
      fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
    subst t
    rw [ite_eq_left (by omega : p.r < 2)]
    exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
      (by rw [hnone]; exact ⟨rfl, hperm⟩)
  · push Not at hr2
    let bestAsc : ℕ → ℕ := fun k =>
      ((List.range k).reverse.find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r
    have hbestAsc_succ : ∀ k < inst.game.r - 1,
        bestAsc (k + 1) = if l.getD k 0 < l.getD (k + 1) 0 then k else bestAsc k := by
      intro k _
      have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
        rw [List.range_succ, List.reverse_append]; rfl
      dsimp only [bestAsc]
      rw [hrev, List.find?_cons]
      by_cases hlt : l.getD k 0 < l.getD (k + 1) 0
      · rw [decide_eq_true hlt, ite_eq_left hlt]; rfl
      · rw [decide_eq_false hlt, ite_eq_right hlt]
    have hasc := Memory.FramedTriple.iterate (w := w) (s := s) (d := p) (n := p.r - 1)
      (a₀ := (0, p.r)) (body := findAscStep) (safe := FindAscSafe) (c := 2)
      (S := (∅ : Set ℕ)) (Q := fun st t => t = s ∧ st = (p.r - 1, bestAsc (p.r - 1)))
      (fun k st t => t = s ∧ st = (k, bestAsc k))
      ⟨rfl, by simp [bestAsc]⟩
      (fun k hk st t ⟨ht, hst⟩ _ => by
        subst t; subst hst
        refine ⟨⟨hbase, by dsimp only; omega⟩, ?_⟩
        unfold findAscStep
        have ha : s.mem (permBase p + k) = l.getD k 0 := hperm.2 k (by omega)
        have hb : s.mem (permBase p + k + 1) = l.getD (k + 1) 0 := by
          simpa [Nat.add_assoc] using hperm.2 (k + 1) (by omega)
        refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
        refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
        rw [ha, hb]
        by_cases hlt : l.getD k 0 < l.getD (k + 1) 0
        · rw [ite_eq_left hlt, hbestAsc_succ k (by omega), ite_eq_left hlt]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
        · rw [ite_eq_right hlt, hbestAsc_succ k (by omega), ite_eq_right hlt]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
      (fun st t h _ => h)
    have hasc_res : runRes s (iterate findAscStep p (p.r - 1) (0, p.r)) =
        (p.r - 1, bestAsc (p.r - 1)) := (framedTriple_iff_realization.mp hasc.2).2.2.2.2
    have hasc_st : runState s (iterate findAscStep p (p.r - 1) (0, p.r)) = s :=
      (framedTriple_iff_realization.mp hasc.2).2.2.2.1
    set optI := (List.range (l.length - 1)).reverse.find? fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0)
    have hbest_eq : bestAsc (p.r - 1) = optI.getD p.r := by
      dsimp only [bestAsc, optI]; rw [hlen, ← hpr]
    cases hoptI : optI with
    | none =>
      have hnone : nextPermList l = none := by
        rw [nextPermList_eq]; change (match optI with | none => none | some _ => _) = none
        rw [hoptI]
      have hpiv_eq : (runRes s (iterate findAscStep p (p.r - 1) (0, p.r))).2 = p.r := by
        rw [hasc_res, hbest_eq, hoptI]; rfl
      refine ⟨⟨hbase, fun _ => ⟨hasc.1, fun hne => absurd hpiv_eq hne⟩⟩, ?_⟩
      unfold nextPermProg
      refine (Memory.FramedTriple.call (c₂ := 2 * (p.r - 1)) (ssg_read0_ft hfr) Set.Subset.rfl
        fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
      subst t
      rw [ite_eq_right (by omega)]
      refine (Memory.FramedTriple.call (c₂ := 0) (hasc.2.frame_mono (Set.empty_subset _))
        Set.Subset.rfl fun asc t ⟨ht, hasc_eq⟩ _ => ?_).mono (by omega) fun _ _ h => h
      subst t; subst hasc_eq
      dsimp only
      rw [hbest_eq, hoptI, Option.getD_none, ite_eq_left rfl]
      exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
        (by rw [hnone]; exact ⟨rfl, hperm⟩)
    | some piv =>
      have hpiv_mem := List.mem_of_find?_eq_some hoptI
      have hpiv_lt : piv < p.r - 1 := by
        have := List.mem_range.mp (List.mem_reverse.mp hpiv_mem); omega
      have hpiv_asc : l.getD piv 0 < l.getD (piv + 1) 0 := by
        simpa using List.find?_some hoptI
      have hpiv_eq : (runRes s (iterate findAscStep p (p.r - 1) (0, p.r))).2 = piv := by
        rw [hasc_res, hbest_eq, hoptI]; rfl
      let pivVal := l.getD piv 0
      let bestGt : ℕ → ℕ := fun k =>
        ((List.range k).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv
      have hbestGt_succ : ∀ k < p.r,
          bestGt (k + 1) = if pivVal < l.getD k 0 then k else bestGt k := by
        intro k _
        have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
          rw [List.range_succ, List.reverse_append]; rfl
        dsimp only [bestGt]
        rw [hrev, List.find?_cons]
        by_cases hlt : pivVal < l.getD k 0
        · rw [decide_eq_true hlt, ite_eq_left hlt]; rfl
        · rw [decide_eq_false hlt, ite_eq_right hlt]
      have hgt := Memory.FramedTriple.iterate (w := w) (s := s) (d := (p, pivVal)) (n := p.r)
        (a₀ := (0, piv)) (body := findGtStep) (safe := FindGtSafe) (c := 1)
        (S := (∅ : Set ℕ)) (Q := fun st t => t = s ∧ st = (p.r, bestGt p.r))
        (fun k st t => t = s ∧ st = (k, bestGt k))
        ⟨rfl, by simp [bestGt]⟩
        (fun k hk st t ⟨ht, hst⟩ _ => by
          subst t; subst hst
          refine ⟨⟨hbase, hk⟩, ?_⟩
          unfold findGtStep
          have hv : s.mem (permBase p + k) = l.getD k 0 := hperm.2 k hk
          refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
          rw [hv]
          by_cases hlt : pivVal < l.getD k 0
          · rw [ite_eq_left hlt, hbestGt_succ k hk, ite_eq_left hlt]
            exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
          · rw [ite_eq_right hlt, hbestGt_succ k hk, ite_eq_right hlt]
            exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
        (fun st t h _ => h)
      have hgt_res : runRes s (iterate findGtStep (p, pivVal) p.r (0, piv)) =
          (p.r, bestGt p.r) := (framedTriple_iff_realization.mp hgt.2).2.2.2.2
      have hgt_st : runState s (iterate findGtStep (p, pivVal) p.r (0, piv)) = s :=
        (framedTriple_iff_realization.mp hgt.2).2.2.2.1
      set optJ := (List.range l.length).reverse.find? fun j => decide (pivVal < l.getD j 0)
      have hoptJ_some : ∃ swp, optJ = some swp := by
        cases h : optJ with
        | some j => exact ⟨j, rfl⟩
        | none =>
          exfalso
          have hnone := List.find?_eq_none.mp h (piv + 1)
            (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
          have hfalse : ¬(pivVal < l.getD (piv + 1) 0) := by simpa using hnone
          exact hfalse hpiv_asc
      obtain ⟨swp, hoptJ⟩ := hoptJ_some
      have hswp_lt : swp < p.r := by
        have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptJ)); omega
      have hbestGt_eq : bestGt p.r = swp := by
        have hlen' : p.r = l.length := by omega
        dsimp only [bestGt]
        rw [hlen']; change optJ.getD piv = swp; rw [hoptJ]; rfl
      have hswp_ne : swp ≠ piv := by
        have hlt : pivVal < l.getD swp 0 := by simpa using List.find?_some hoptJ
        intro heq; subst heq; omega
      let swpVal := l.getD swp 0
      let lSwapped := swapList l piv swp
      let lFinal := lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse
      have hnext_eq : nextPermList l = some lFinal := by
        have hoptI' : findLastAsc l = some piv := hoptI
        have hoptJ' : findLastGt l piv = swp := by
          unfold findLastGt
          change optJ.getD piv = swp
          rw [hoptJ]; rfl
        rw [nextPermList_eq]
        simp only [hoptI', hoptJ', reverseSuffix, lSwapped, lFinal]
      have hlSwapped_len : lSwapped.length = p.r := by simp [lSwapped, swapList, hlen, hpr]
      have hs3_mem : ∀ i < p.r,
          (writeMem (writeMem s (permBase p + piv) swpVal) (permBase p + swp) pivVal).mem
            (permBase p + i) = lSwapped.getD i 0 := by
        intro i hi
        have hget : lSwapped.getD i 0 =
            if i = swp then l.getD piv 0 else if i = piv then l.getD swp 0 else l.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [lSwapped, swapList]
          by_cases h1 : i = swp
          · subst h1
            rw [List.getElem_set_self (by simp; omega), ite_eq_left rfl]
          · rw [List.getElem_set_ne (by omega), ite_eq_right h1]
            by_cases h2 : i = piv
            · subst h2
              rw [List.getElem_set_self (by simp; omega), ite_eq_left rfl]
            · rw [List.getElem_set_ne (by omega), ite_eq_right h2]
              symm
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hget]
        dsimp only [writeMem]
        by_cases h1 : i = swp
        · subst h1; simp [pivVal]
        · rw [Function.update_of_ne (by omega), ite_eq_right h1]
          by_cases h2 : i = piv
          · subst h2; simp [swpVal]
          · rw [Function.update_of_ne (by omega), ite_eq_right h2]; exact hperm.2 i hi
      let s3 := writeMem (writeMem s (permBase p + piv) swpVal) (permBase p + swp) pivVal
      let revInv : ℕ → ℕ → Memory.State → Prop := fun k idx t =>
        idx = k ∧ t.frontier = s.frontier ∧
          ∀ i < p.r, t.mem (permBase p + i) =
            if i < piv + 1 then lSwapped.getD i 0
            else if i < piv + 1 + k ∨ p.r - k ≤ i then lFinal.getD i 0
            else lSwapped.getD i 0
      have hlFinal_len : lFinal.length = p.r := by
        simp [lFinal, hlSwapped_len]; omega
      have hlFinal_get : ∀ i < p.r, lFinal.getD i 0 =
          if i < piv + 1 then lSwapped.getD i 0
          else lSwapped.getD (p.r - 1 - (i - (piv + 1))) 0 := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp only [lFinal]
        by_cases hlt : i < piv + 1
        · rw [ite_eq_left hlt, List.getElem_append_left (by simp [hlSwapped_len]; omega),
            List.getElem_take]
          symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        · rw [ite_eq_right hlt, List.getElem_append_right (by simp [hlSwapped_len]; omega)]
          have hlen_t : (lSwapped.take (piv + 1)).length = piv + 1 := by
            simp [hlSwapped_len]; omega
          simp only [List.getElem_reverse, List.length_drop, List.getElem_drop, hlen_t]
          symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          congr 1; omega
      have hrev := Memory.FramedTriple.iterate (w := w) (s := s3) (d := (p, piv + 1))
        (n := (p.r - (piv + 1)) / 2) (a₀ := 0) (body := revSufStep) (safe := RevSufSafe) (c := 4)
        (S := Set.Ico (permBase p) (rankBase p))
        (Q := fun _ t => PermIntact inst lFinal t)
        revInv
        ⟨rfl, rfl, fun i hi => by
          rw [hs3_mem i hi]
          split_ifs with h1 h2
          · rfl
          · omega
          · rfl⟩
        (fun k hk idx t ⟨hidx, hfr_t, hmem_t⟩ _ => by
          subst idx
          have ht_base : ssgBaseSafe w p t := ⟨hw, hwpow, hrn, hsn, hfr_t ▸ hfr⟩
          have hfr_t' : memEnd p ≤ t.frontier := ht_base.2.2.2.2
          refine ⟨⟨ht_base, by dsimp only; omega, hk⟩, ?_⟩
          unfold revSufStep
          have hlo_lt : piv + 1 + k < p.r := by omega
          have hhi_lt : p.r - 1 - k < p.r := by omega
          have hval_a : t.mem (permBase p + (piv + 1 + k)) = lSwapped.getD (piv + 1 + k) 0 := by
            rw [hmem_t _ hlo_lt]; split_ifs <;> [omega; omega; rfl]
          have hval_b : t.mem (permBase p + (p.r - 1 - k)) = lSwapped.getD (p.r - 1 - k) 0 := by
            rw [hmem_t _ hhi_lt]; split_ifs <;> [omega; omega; rfl]
          have hperm_sw : lSwapped.Perm (List.range p.r) :=
            (swapList_perm (by omega) (by omega)).trans hperm.1
          have hlt_sw : ∀ q < p.r, lSwapped.getD q 0 < p.r := fun q hq => by
            have hm : lSwapped[q]'(by omega) ∈ List.range p.r :=
              hperm_sw.subset (List.getElem_mem _)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.mem_range.mp hm
          have hfit_a : Fits w (t.mem (permBase p + (piv + 1 + k))) := by
            rw [hval_a]; have := hlt_sw _ hlo_lt; exact hw.of_le (by ssg_omega)
          have hfit_b : Fits w (t.mem (permBase p + (p.r - 1 - k))) := by
            rw [hval_b]; have := hlt_sw _ hhi_lt; exact hw.of_le (by ssg_omega)
          refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
          refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
          refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
            hfit_b (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
          refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
            hfit_a (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
          refine Memory.FramedTriple.pure ⟨rfl, hfr_t, fun i hi => ?_⟩
          dsimp only
          by_cases hhi : i = p.r - 1 - k
          · subst hhi
            simp only [Function.update_self, hval_a]
            rw [ite_eq_right (by omega), ite_eq_left (by omega), hlFinal_get _ hi,
              ite_eq_right (by omega)]
            congr 1; omega
          · rw [Function.update_of_ne (by omega)]
            by_cases hlo : i = piv + 1 + k
            · subst hlo
              simp only [Function.update_self, hval_b]
              rw [ite_eq_right (by omega), ite_eq_left (by omega), hlFinal_get _ hi,
                ite_eq_right (by omega)]
              congr 1; omega
            · rw [Function.update_of_ne (by omega), hmem_t i hi]
              split_ifs with h1 h2 h3 <;> first | rfl | omega)
        (fun _ t ⟨_, _, hmem_t⟩ _ => by
          refine ⟨(nextPermList_perm hnext_eq).trans hperm.1, fun i hi => ?_⟩
          rw [hmem_t i hi]
          by_cases hlt : i < piv + 1
          · rw [ite_eq_left hlt, hlFinal_get i hi, ite_eq_left hlt]
          · rw [ite_eq_right hlt]
            by_cases hmid : i < piv + 1 + (p.r - (piv + 1)) / 2 ∨
                p.r - (p.r - (piv + 1)) / 2 ≤ i
            · rw [ite_eq_left hmid]
            · rw [ite_eq_right hmid, hlFinal_get i hi, ite_eq_right hlt]
              have hmid_eq : i = p.r - 1 - (i - (piv + 1)) := by omega
              rw [← hmid_eq])
      have hsafe_np : NextPermSafe w p s := by
        refine ⟨hbase, fun _ => ⟨hasc.1, fun _ => ?_⟩⟩
        dsimp only
        rw [hpiv_eq, hasc_st, hperm.2 piv (by omega)]
        change piv < p.r ∧
          (runRes s (iterate findGtStep (p, pivVal) p.r (0, piv))).2 < p.r ∧
          iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s ∧
          iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 _
        rw [hgt_res, hgt_st, hbestGt_eq, hperm.2 swp hswp_lt]
        exact ⟨by omega, hswp_lt, hgt.1, hrev.1⟩
      refine ⟨hsafe_np, ?_⟩
      unfold nextPermProg
      refine (Memory.FramedTriple.call
        (c₂ := 2 * (p.r - 1) + (1 + (1 * p.r + (1 + (1 + (1 + 4 * ((p.r - (piv + 1)) / 2)))))))
        (ssg_read0_ft hfr) Set.Subset.rfl fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
      subst t
      rw [ite_eq_right (by omega)]
      refine Memory.FramedTriple.call (hasc.2.frame_mono (Set.empty_subset _)) Set.Subset.rfl
        fun asc t ⟨ht, hasc_eq⟩ _ => ?_
      subst t; subst hasc_eq
      dsimp only
      rw [hbest_eq, hoptI, Option.getD_some, ite_eq_right (by omega)]
      refine Memory.FramedTriple.call (ssg_read_ft hfr (by ssg_omega) (hperm.2 piv (by omega)))
        Set.Subset.rfl fun pv t ⟨hpv, ht⟩ _ => ?_
      subst pv; subst t
      refine Memory.FramedTriple.call (hgt.2.frame_mono (Set.empty_subset _)) Set.Subset.rfl
        fun gt t ⟨ht, hgt_eq⟩ _ => ?_
      subst t; subst hgt_eq
      dsimp only
      rw [hbestGt_eq]
      refine Memory.FramedTriple.call (ssg_read_ft hfr (by ssg_omega) (hperm.2 swp hswp_lt))
        Set.Subset.rfl fun sv t ⟨hsv, ht⟩ _ => ?_
      subst sv; subst t
      refine Memory.FramedTriple.call
        (ssg_write_ft hw hfr (by ssg_omega) (by have := hlt_r swp hswp_lt; ssg_omega)
          (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
        Set.Subset.rfl fun _ t ht _ => ?_
      subst t
      refine Memory.FramedTriple.call
        (ssg_write_ft hw hfr (by ssg_omega) (by have := hlt_r piv (by omega); ssg_omega)
          (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
        Set.Subset.rfl fun _ t ht _ => ?_
      subst t
      refine (Memory.FramedTriple.call (c₂ := 0) hrev.2 Set.Subset.rfl
        fun _ t hfin _ => ?_).mono (by omega) fun _ _ h => h
      exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
        (by rw [hnext_eq]; exact ⟨rfl, hfin⟩)

/-! ##### Phase 1 (`initRandAndRevCSR`) specification -/

private theorem count_edges_eq_revAdj_length {inst : SSGInstance} {s : Memory.State}
    (hin : InputIntact inst s) (v : Fin inst.game.n) :
    ((List.range inst.game.m).map fun e => s.mem (edgeAddr (pInst inst) e)).count v.val =
      (revAdj inst.game v).length := by
  have haux : ∀ k (hk : k ≤ inst.game.n),
      ((List.range (ssgOffset inst.game k)).map fun e =>
          s.mem (edgeAddr (pInst inst) e)).count v.val =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n => u.val < k),
          (inst.game.adj u).count v := by
    intro k
    induction k with
    | zero => intro _; simp [ssgOffset_zero]
    | succ k ih =>
      intro hk
      have hlt : k < inst.game.n := by omega
      rw [ssgOffset_succ inst.game hlt, List.range_add, List.map_append, List.count_append,
        ih (by omega)]
      have hseg : ((List.range (inst.game.adj ⟨k, hlt⟩).length).map fun d =>
            s.mem (edgeAddr (pInst inst) (ssgOffset inst.game k + d))) =
          (inst.game.adj ⟨k, hlt⟩).map Fin.val := by
        refine List.ext_getElem (by simp) fun d hd1 _ => ?_
        simp only [List.length_map, List.length_range] at hd1
        simp only [List.getElem_map, List.getElem_range]
        exact hin.edge ⟨k, hlt⟩ d hd1
      have hcnt : ((List.range (inst.game.adj ⟨k, hlt⟩).length).map fun d =>
            s.mem (edgeAddr (pInst inst) (ssgOffset inst.game k + d))).count v.val =
          (inst.game.adj ⟨k, hlt⟩).count v := by
        rw [hseg, List.count_map_of_injective _ _ Fin.val_injective]
      have hfilt : Finset.univ.filter (fun u : Fin inst.game.n => u.val < k + 1) =
          insert ⟨k, hlt⟩ (Finset.univ.filter (fun u : Fin inst.game.n => u.val < k)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [List.map_map, hfilt, Finset.sum_insert (by simp), Nat.add_comm]
      exact congrArg (· + _) hcnt
  have hfull := haux inst.game.n le_rfl
  rw [ssgOffset_n inst.game] at hfull
  rw [hfull]
  have huniv : Finset.univ.filter (fun u : Fin inst.game.n => u.val < inst.game.n) =
      Finset.univ := by
    ext u; simp
  rw [huniv, ← sum_count_fin_eq_length (revAdj inst.game v)]
  refine Finset.sum_congr rfl fun u _ => (revAdj_count inst.game u v).symm

theorem initRandAndRevCSR_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hzero : ∀ a, inEnd (pInst inst) ≤ a → a < memEnd (pInst inst) → s₀.mem a = 0) :
    InitRandSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (initRandAndRevCSR (pInst inst))
        (8 * inst.game.n + 7 * inst.game.m + inst.game.r)
        (Set.Ico (inEnd (pInst inst)) (rankBase (pInst inst)))
        fun _ t =>
          InputIntact inst t ∧ RandListIntact inst t ∧ RevCSRIntact inst t ∧
            PermIntact inst (List.range inst.game.r) t := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hps : p.start = inst.start.val := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  let prefRand : ℕ → List (Fin inst.game.n) := fun k =>
    ((List.finRange inst.game.n).take k).filter fun u => inst.game.vtype u == .avg
  have hpref_len : ∀ k ≤ inst.game.n, (prefRand k).length ≤ inst.game.r := fun k _ => by
    have hsub : (prefRand k).Sublist inst.game.randomVertices :=
      (List.take_sublist k (List.finRange inst.game.n)).filter _
    exact hsub.length_le
  have hpref_succ : ∀ k (hk : k < inst.game.n),
      prefRand (k + 1) =
        if inst.game.vtype ⟨k, hk⟩ == .avg then prefRand k ++ [⟨k, hk⟩] else prefRand k := by
    intro k hk
    have htake : (List.finRange inst.game.n).take (k + 1) =
        (List.finRange inst.game.n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
      simp [List.getElem_finRange]
    simp only [prefRand, htake, List.filter_append, List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  -- Loop 1: `collectRandStep`
  have hL1 := Memory.FramedTriple.iterate (w := w) (s := s₀) (d := p) (n := p.n)
    (a₀ := (0, 0)) (body := collectRandStep) (safe := CollectRandSafe) (c := 2)
    (S := Set.Ico (randBase p) (revOffBase p))
    (Q := fun _ t => RandListIntact inst t)
    (fun k st t => st = (k, (prefRand k).length) ∧
      ∀ j (hj : j < (prefRand k).length), t.mem (randBase p + j) = ((prefRand k)[j]'hj).val)
    ⟨by simp [prefRand], fun j hj => by simp [prefRand] at hj⟩
    (fun k hk st t ⟨hst, hrand⟩ hmod => by
      subst hst
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      have hcnt_le := hpref_len k (Nat.le_of_lt hk)
      refine ⟨⟨ht_base, hk, hcnt_le⟩, ?_⟩
      unfold collectRandStep
      have hvt : t.mem (vtypeAddr k) = (inst.game.vtype ⟨k, hk⟩).tag := ht_in.vtype ⟨k, hk⟩
      have hvt_iff : (inst.game.vtype ⟨k, hk⟩).tag = 4 ↔ inst.game.vtype ⟨k, hk⟩ = .avg := by
        cases inst.game.vtype ⟨k, hk⟩ <;> decide
      have hlt_r_if : (inst.game.vtype ⟨k, hk⟩).tag = 4 → (prefRand k).length < p.r := by
        intro h4
        have havg : (inst.game.vtype ⟨k, hk⟩ == .avg) = true := by simp [hvt_iff.mp h4]
        have hs := hpref_succ k hk
        rw [ite_eq_left havg] at hs
        have hle := hpref_len (k + 1) hk
        rw [hs, List.length_append] at hle; simp at hle; omega
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      by_cases h4 : t.mem (vtypeAddr k) = 4
      · rw [ite_eq_left h4]
        have hlt_r := hlt_r_if (hvt.symm.trans h4)
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
          (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        have havg : (inst.game.vtype ⟨k, hk⟩ == .avg) = true := by
          simp [hvt_iff.mp (hvt.symm.trans h4)]
        have hs := hpref_succ k hk; rw [ite_eq_left havg] at hs
        refine Memory.FramedTriple.pure ⟨by rw [hs, List.length_append]; simp, fun j hj => ?_⟩
        dsimp only
        by_cases hlast : j = (prefRand k).length
        · subst hlast
          simp only [Function.update_self]
          have hget : (prefRand (k + 1))[((prefRand k).length)]'hj = ⟨k, hk⟩ := by
            simp [hs]
          rw [hget]
        · rw [Function.update_of_ne (by omega)]
          have hj' : j < (prefRand k).length := by
            rw [hs, List.length_append] at hj; simp at hj; omega
          rw [hrand j hj']
          have hget : (prefRand (k + 1))[j]'hj = (prefRand k)[j]'hj' := by
            simp [hs, List.getElem_append_left hj']
          rw [hget]
      · rw [ite_eq_right h4]
        have hnavg : ¬((inst.game.vtype ⟨k, hk⟩ == .avg) = true) := by
          simp [beq_iff_eq, ← hvt_iff, ← hvt, h4]
        have hs := hpref_succ k hk; rw [ite_eq_right hnavg] at hs
        refine Memory.FramedTriple.pure ⟨by rw [hs], fun j hj => ?_⟩
        have hj' : j < (prefRand k).length := by rwa [hs] at hj
        rw [hrand j hj']
        have hget : (prefRand (k + 1))[j]'hj = (prefRand k)[j]'hj' := by simp [hs]
        rw [hget])
    (fun _ t ⟨_, hrand⟩ _ => by
      have hfull : prefRand p.n = inst.game.randomVertices := by
        simp only [prefRand, SimpleStochasticGame.randomVertices, hpn]
        rw [List.take_of_length_le (by simp)]
      have hget_eq : ∀ (l₁ l₂ : List (Fin inst.game.n)) (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length),
          l₁[i]'h1 = l₂[i]'(h ▸ h1) := fun _ _ h _ _ => by subst h; rfl
      intro k
      have hk : k.val < (prefRand p.n).length := by rw [hfull]; exact k.isLt
      rw [hrand k.val hk]
      simp only [SimpleStochasticGame.randomVertex]
      exact congrArg Fin.val (hget_eq _ _ hfull k.val hk))
  -- Loop 2: `countInDegStep`
  let s1 := runState s₀ (iterate collectRandStep p p.n (0, 0))
  have hs1_base : ssgBaseSafe w p s1 :=
    ssgBaseSafe_of_modifies hbase (framedTriple_iff_realization.mp hL1.2).2.2.1
  have hfr1 : memEnd p ≤ s1.frontier := hs1_base.2.2.2.2
  have hs1_in : InputIntact inst s1 :=
    hin.of_modifies_Ico hfr (framedTriple_iff_realization.mp hL1.2).2.2.1 (by ssg_omega)
  have hs1_z : ∀ a, revOffBase p ≤ a → a < memEnd p → s1.mem a = 0 := fun a h1 h2 => by
    rw [mem_eq_of_modifies_Ico_ge hfr (framedTriple_iff_realization.mp hL1.2).2.2.1 h2 h1]
    exact hzero a (le_trans (by ssg_omega) h1) h2
  have hL2 := Memory.FramedTriple.iterate (w := w) (s := s1) (d := p) (n := p.m)
    (a₀ := 0) (body := countInDegStep) (safe := CountInDegSafe) (c := 3)
    (S := Set.Ico (revOffBase p) (revCurBase p))
    (Q := fun _ t => t.mem (revOffBase p) = 0 ∧
      ∀ v : Fin inst.game.n, t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length)
    (fun k idx t => idx = k ∧ t.mem (revOffBase p) = 0 ∧
      ∀ v : Fin inst.game.n, t.mem (revOffBase p + v.val + 1) =
        ((List.range k).map fun e => s1.mem (edgeAddr p e)).count v.val)
    ⟨rfl, hs1_z _ le_rfl (by ssg_omega), fun v => by
      have hv := v.isLt
      have hz := hs1_z (revOffBase p + v.val + 1) (by ssg_omega) (by ssg_omega)
      simpa using hz⟩
    (fun k hk idx t ⟨hidx, hz0, hcnt⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs1_in.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have hv_lt : t.mem (edgeAddr p k) < p.n := ht_in.edge_lt_n hk
      have hcnt_le : t.mem (revOffBase p + t.mem (edgeAddr p k) + 1) ≤ p.m := by
        have hcv := hcnt ⟨t.mem (edgeAddr p k), hv_lt⟩
        dsimp only at hcv
        rw [hcv]
        have := List.count_le_length (a := t.mem (edgeAddr p k))
          (l := (List.range k).map fun e => s1.mem (edgeAddr p e))
        simp only [List.length_map, List.length_range] at this; omega
      refine ⟨⟨ht_base, hk, hv_lt, hcnt_le⟩, ?_⟩
      unfold countInDegStep
      have he_eq : t.mem (edgeAddr p k) = s1.mem (edgeAddr p k) :=
        mem_eq_of_modifies_Ico_lt hfr1 hmod (by ssg_omega) (by ssg_omega)
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind
        (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
          (by ssg_omega)) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem
        (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
          (by ssg_omega)) hfr_t)
        (hw.of_le ((Nat.add_le_add_right hcnt_le 1).trans (by ssg_omega)))
        (Set.mem_Ico.mpr ⟨by ssg_omega,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
            (by ssg_omega)⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, ?_, fun v => ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hz0
      · dsimp only
        rw [List.range_succ, List.map_append, List.count_append]
        simp only [List.map_cons, List.map_nil, List.count_singleton]
        by_cases heqv : v.val = t.mem (edgeAddr p k)
        · have hcv := hcnt v
          rw [heqv, Function.update_self, ← heqv, hcv, ← he_eq, ← heqv]
          simp
        · rw [Function.update_of_ne (by omega), hcnt v, ← he_eq]
          have : (t.mem (edgeAddr p k) == v.val) = false := by
            simp [Ne.symm heqv]
          simp [this])
    (fun _ t ⟨_, hz0, hcnt⟩ _ => ⟨hz0, fun v => by
      rw [hcnt v]; exact count_edges_eq_revAdj_length hs1_in v⟩)
  -- Loop 3: `prefixRevStep`
  let s2 := runState s1 (iterate countInDegStep p p.m 0)
  have hs2_base : ssgBaseSafe w p s2 :=
    ssgBaseSafe_of_modifies hs1_base (framedTriple_iff_realization.mp hL2.2).2.2.1
  have hfr2 : memEnd p ≤ s2.frontier := hs2_base.2.2.2.2
  have hs2_post := (framedTriple_iff_realization.mp hL2.2).2.2.2
  have hsum_rev : ∀ k (hk : k ≤ inst.game.n),
      (∑ v ∈ Finset.univ.filter (fun v : Fin inst.game.n => v.val < k),
        (revAdj inst.game v).length) ≤ inst.game.m := fun k _ => by
    have h1 : (∑ v ∈ Finset.univ.filter (fun v : Fin inst.game.n => v.val < k),
          (revAdj inst.game v).length) ≤
        ∑ v : Fin inst.game.n, (revAdj inst.game v).length :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact h1.trans_eq (sum_revAdj_length inst.game)
  let revPref : ℕ → ℕ := fun k =>
    ∑ v ∈ Finset.univ.filter (fun v : Fin inst.game.n => v.val < k), (revAdj inst.game v).length
  have hrevPref_succ : ∀ k (hk : k < inst.game.n),
      revPref (k + 1) = revPref k + (revAdj inst.game ⟨k, hk⟩).length := fun k hk => by
    have hfilt : Finset.univ.filter (fun v : Fin inst.game.n => v.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin inst.game.n => v.val < k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin inst.game.n) ∉
        Finset.univ.filter (fun v : Fin inst.game.n => v.val < k) := by simp
    dsimp only [revPref]
    rw [hfilt, Finset.sum_insert hnotmem, Nat.add_comm]
  have hL3 := Memory.FramedTriple.iterate (w := w) (s := s2) (d := p) (n := p.n)
    (a₀ := 0) (body := prefixRevStep) (safe := PrefixRevSafe) (c := 4)
    (S := Set.Ico (revOffBase p) (revEdgeBase p))
    (Q := fun _ t => (∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref u) ∧
      (∀ u < p.n, t.mem (revCurBase p + u) = revPref u))
    (fun k idx t => idx = k ∧
      (∀ u ≤ k, t.mem (revOffBase p + u) = revPref u) ∧
      (∀ v : Fin inst.game.n, k ≤ v.val →
        t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length) ∧
      (∀ u < k, t.mem (revCurBase p + u) = revPref u))
    ⟨rfl, fun u hu => by
        have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
        subst hu0; simpa [revPref] using hs2_post.1,
      fun v _ => hs2_post.2 v, fun _ hu => by omega⟩
    (fun k hk idx t ⟨hidx, hoff, hrem, hcur⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs2_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have h1 : t.mem (revOffBase p + k) = revPref k := hoff k le_rfl
      have h2 : t.mem (revOffBase p + k + 1) = (revAdj inst.game ⟨k, hk⟩).length :=
        hrem ⟨k, hk⟩ le_rfl
      have hsum_le : t.mem (revOffBase p + k) + t.mem (revOffBase p + k + 1) ≤ p.m := by
        rw [h1, h2, ← hrevPref_succ k hk]; exact hsum_rev (k + 1) hk
      refine ⟨⟨ht_base, hk, hsum_le⟩, ?_⟩
      unfold prefixRevStep
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le ((Nat.le_add_right _ _).trans (hsum_le.trans (by ssg_omega))))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (hsum_le.trans (by ssg_omega)))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun u hu => ?_, fun v hv => ?_, fun u hu => ?_⟩
      · dsimp only
        by_cases huk : u = k + 1
        · subst huk
          have heq_addr : revOffBase p + (k + 1) = revOffBase p + k + 1 := by omega
          rw [heq_addr, Function.update_self, h1, h2, hrevPref_succ k hk]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
          exact hoff u (by omega)
      · have := v.isLt
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
        exact hrem v (by omega)
      · dsimp only
        rw [Function.update_of_ne (by ssg_omega)]
        by_cases huk : u = k
        · subst huk; simp [h1]
        · rw [Function.update_of_ne (by omega)]; exact hcur u (by omega))
    (fun _ t ⟨_, hoff, _, hcur⟩ _ => ⟨hoff, hcur⟩)
  -- Loop 4: `scatterRevOuter`
  let s3 := runState s2 (iterate prefixRevStep p p.n 0)
  have hs3_base : ssgBaseSafe w p s3 :=
    ssgBaseSafe_of_modifies hs2_base (framedTriple_iff_realization.mp hL3.2).2.2.1
  have hfr3 : memEnd p ≤ s3.frontier := hs3_base.2.2.2.2
  have hs2_in : InputIntact inst s2 :=
    hs1_in.of_modifies_Ico hfr1 (framedTriple_iff_realization.mp hL2.2).2.2.1 (by ssg_omega)
  have hs3_in : InputIntact inst s3 :=
    hs2_in.of_modifies_Ico hfr2 (framedTriple_iff_realization.mp hL3.2).2.2.1 (by ssg_omega)
  have hs3_post := (framedTriple_iff_realization.mp hL3.2).2.2.2
  let writtenBefore : ℕ → ℕ → Fin inst.game.n → ℕ := fun u k v =>
    (∑ w ∈ Finset.univ.filter (fun w : Fin inst.game.n => w.val < u), (inst.game.adj w).count v) +
      if hu : u < inst.game.n then ((inst.game.adj ⟨u, hu⟩).take k).count v else 0
  let scatInv : ℕ → ℕ → Memory.State → Prop := fun u k t =>
    (∀ v : Fin inst.game.n, t.mem (revCurBase p + v.val) = revPref v.val + writtenBefore u k v) ∧
    (∀ v : Fin inst.game.n, ∀ d < writtenBefore u k v,
      t.mem (revEdgeBase p + (revPref v.val + d)) < p.n) ∧
    (∀ v w : Fin inst.game.n,
      ((List.range (writtenBefore u k v)).map fun d =>
        t.mem (revEdgeBase p + (revPref v.val + d))).count w.val =
      if w.val < u then (inst.game.adj w).count v
      else if hu : w.val = u then ((inst.game.adj w).take k).count v else 0)
  have hwritten_le : ∀ u (hu : u ≤ inst.game.n) k (v : Fin inst.game.n),
      writtenBefore u k v ≤ (revAdj inst.game v).length := by
    intro u hu k v
    have hrev_eq :
        (revAdj inst.game v).length = ∑ w : Fin inst.game.n, (inst.game.adj w).count v := by
      rw [← sum_count_fin_eq_length (revAdj inst.game v)]
      exact Finset.sum_congr rfl fun w _ => revAdj_count inst.game w v
    rw [hrev_eq]
    dsimp only [writtenBefore]
    split_ifs with hlt
    · have htake_le :
          ((inst.game.adj ⟨u, hlt⟩).take k).count v ≤ (inst.game.adj ⟨u, hlt⟩).count v :=
        (List.take_sublist k _).count_le v
      have hfilt : Finset.univ.filter (fun w : Fin inst.game.n => w.val < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun w : Fin inst.game.n => w.val < u)) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hle_univ := Finset.sum_le_univ_sum_of_nonneg
        (f := fun w : Fin inst.game.n => (inst.game.adj w).count v) (fun _ => Nat.zero_le _)
        (s := Finset.univ.filter fun w : Fin inst.game.n => w.val < u + 1)
      rw [hfilt, Finset.sum_insert (by simp)] at hle_univ
      omega
    · rw [Nat.add_zero]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hL4 := Memory.FramedTriple.iterate_sum (w := w) (s := s3) (d := p) (n := p.n)
    (a₀ := 0) (body := scatterRevOuter) (safe := ScatterRevOuterSafe)
    (cost := fun u => if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2)
    (S := Set.Ico (revCurBase p) (permBase p))
    (Q := fun _ t => RevCSRIntact inst t)
    (fun u idx t => idx = u ∧ scatInv u 0 t)
    ⟨rfl,
      fun v => by simpa [writtenBefore] using hs3_post.2 v.val v.isLt,
      fun v d hd => by simp [writtenBefore] at hd,
      fun v w => by simp [writtenBefore]⟩
    (fun u hu idx t ⟨hidx, hcur, hed_lt, hcnt⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs3_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs3_in.of_modifies_Ico hfr3 hmod (by ssg_omega)
      have hs0_eq : t.mem (offAddr p u) = ssgOffset inst.game u := ht_in.off ⟨u, by omega⟩
      have hs1_eq : t.mem (offAddr p (u + 1)) = ssgOffset inst.game (u + 1) :=
        ht_in.off ⟨u + 1, by omega⟩
      have hdiff : ssgOffset inst.game (u + 1) - ssgOffset inst.game u =
          (inst.game.adj ⟨u, hu⟩).length := by rw [ssgOffset_succ inst.game hu]; omega
      have hinner := Memory.FramedTriple.iterate (w := w) (s := t) (d := (p, u))
        (n := (inst.game.adj ⟨u, hu⟩).length) (a₀ := ssgOffset inst.game u)
        (body := scatterRevInner) (safe := ScatterRevInnerSafe) (c := 4)
        (S := Set.Ico (revCurBase p) (permBase p))
        (Q := fun _ t' => scatInv u (inst.game.adj ⟨u, hu⟩).length t')
        (fun k e t' => e = ssgOffset inst.game u + k ∧ scatInv u k t')
        ⟨by omega, hcur, hed_lt, hcnt⟩
        (fun k hk e t' ⟨he, hcur', hed_lt', hcnt'⟩ hmod' => by
          subst e
          have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
          have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
          have ht'_in := ht_in.of_modifies_Ico hfr_t hmod' (by ssg_omega)
          have he_lt_m : ssgOffset inst.game u + k < p.m := by
            have h1 := ssgOffset_succ inst.game hu
            have h2 := ssgOffset_le_m (G := inst.game) (u := u + 1) hu
            omega
          let v : Fin inst.game.n := (inst.game.adj ⟨u, hu⟩)[k]'hk
          have hv_eq : t'.mem (edgeAddr p (ssgOffset inst.game u + k)) = v.val :=
            ht'_in.edge ⟨u, hu⟩ k hk
          have hwb_lt : writtenBefore u k v < (revAdj inst.game v).length := by
            have htake_lt : ((inst.game.adj ⟨u, hu⟩).take k).count v <
                ((inst.game.adj ⟨u, hu⟩).take (k + 1)).count v := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
                List.count_append, List.count_singleton]
              simp [v]
            have hle := hwritten_le u (Nat.le_of_lt hu) (k + 1) v
            dsimp only [writtenBefore] at hle ⊢
            rw [dite_eq_left hu] at hle ⊢; omega
          have hpos_eq : t'.mem (revCurBase p + v.val) = revPref v.val + writtenBefore u k v :=
            hcur' v
          have hpos_lt_m : t'.mem (revCurBase p + v.val) < p.m := by
            rw [hpos_eq]
            have h1 := hrevPref_succ v.val v.isLt
            have h2 := hsum_rev (v.val + 1) v.isLt
            have h3 : (⟨v.val, v.isLt⟩ : Fin inst.game.n) = v := Fin.eta v v.isLt
            rw [h3] at h1
            have h2' : revPref (v.val + 1) ≤ p.m := h2
            omega
          refine ⟨⟨ht'_base, hu, he_lt_m, by rw [hv_eq]; exact v.isLt,
            by rw [hv_eq]; exact hpos_lt_m⟩, ?_⟩
          unfold scatterRevInner
          have hrevPref_mono : ∀ {a b : ℕ}, a ≤ b → revPref a ≤ revPref b := fun hab =>
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
              (fun _ _ _ => Nat.zero_le _)
          have hdisj_slot : ∀ {v' : Fin inst.game.n} {d : ℕ},
              v' ≠ v → d < writtenBefore u k v' →
              revEdgeBase p + (revPref v'.val + d) ≠
                revEdgeBase p + (revPref v.val + writtenBefore u k v) := by
            intro v' d hvv hd
            have hd' : d < (revAdj inst.game v').length :=
              lt_of_lt_of_le hd (hwritten_le u (Nat.le_of_lt hu) k v')
            have hne_val : v'.val ≠ v.val := fun h => hvv (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt | hlt
            · have h1 := hrevPref_succ v'.val v'.isLt; rw [Fin.eta v' v'.isLt] at h1
              have h2 := hrevPref_mono (Nat.succ_le_of_lt hlt)
              exact Nat.ne_of_lt (Nat.add_lt_add_left
                (lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left hd' _)
                  (h2.trans (Nat.le_add_right _ _))) _)
            · have h1 := hrevPref_succ v.val v.isLt; rw [Fin.eta v v.isLt] at h1
              have h2 := hrevPref_mono (Nat.succ_le_of_lt hlt)
              exact (Nat.ne_of_lt (Nat.add_lt_add_left
                (lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left hwb_lt _)
                  (h2.trans (Nat.le_add_right _ _))) _)).symm
          refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
          rw [hv_eq]
          have hv_isLt := v.isLt
          refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
          refine Memory.FramedTriple.write_bind_of_mem
            (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt_m _) (by ssg_omega))
              hfr_t')
            (hw.of_le (by ssg_omega))
            (Set.mem_Ico.mpr ⟨by ssg_omega,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt_m _) (by ssg_omega)⟩) ?_
          refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
            (hw.of_le ((Nat.succ_le_of_lt hpos_lt_m).trans (by ssg_omega)))
            (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
          have hwb_step : ∀ v' : Fin inst.game.n,
              writtenBefore u (k + 1) v' =
                writtenBefore u k v' + if v' = v then 1 else 0 := fun v' => by
            dsimp only [writtenBefore]
            rw [dite_eq_left hu, dite_eq_left hu, List.take_add_one, List.getElem?_eq_getElem hk]
            simp only [Option.toList_some, List.count_append, List.count_singleton]
            by_cases hvv : v' = v
            · subst hvv; simp [v]; omega
            · have : (v == v') = false := by simp [Ne.symm hvv]
              simp [v, hvv, this]
          refine Memory.FramedTriple.pure
            ⟨by omega, fun v' => ?_, fun v' d hd => ?_, fun v' w' => ?_⟩
          · dsimp only; rw [hwb_step v']
            by_cases hvv : v' = v
            · subst hvv; simp [hpos_eq]; omega
            · rw [Function.update_of_ne (by intro h; apply hvv; exact Fin.ext (by omega)),
                Function.update_of_ne (by ssg_omega), hcur' v']
              simp [hvv]
          · dsimp only
            rw [Function.update_of_ne (by ssg_omega)]
            rw [hwb_step v'] at hd
            by_cases hvv : v' = v
            · subst hvv
              by_cases hlast : d = writtenBefore u k v
              · subst hlast; rw [hpos_eq, Function.update_self]; exact hu
              · rw [Function.update_of_ne (by rw [hpos_eq]; omega)]
                exact hed_lt' v d (by simp at hd; omega)
            · simp only [hvv, ite_false, Nat.add_zero] at hd
              rw [Function.update_of_ne (hpos_eq ▸ hdisj_slot hvv hd)]
              exact hed_lt' v' d hd
          · dsimp only
            rw [hwb_step v']
            have hupd_eq : ∀ d < writtenBefore u k v',
                Function.update
                  (Function.update t'.mem (revEdgeBase p + t'.mem (revCurBase p + v.val)) u)
                  (revCurBase p + v.val) (t'.mem (revCurBase p + v.val) + 1)
                  (revEdgeBase p + (revPref v'.val + d)) =
                t'.mem (revEdgeBase p + (revPref v'.val + d)) := fun d hd => by
              rw [Function.update_of_ne (by ssg_omega)]
              by_cases hvv : v' = v
              · subst hvv; rw [Function.update_of_ne (by rw [hpos_eq]; omega)]
              · rw [Function.update_of_ne (hpos_eq ▸ hdisj_slot hvv hd)]
            by_cases hvv : v' = v
            · subst hvv
              simp only [ite_true, List.range_succ, List.map_append, List.count_append,
                List.map_cons, List.map_nil, List.count_singleton]
              have hpref_map : ((List.range (writtenBefore u k v)).map fun d =>
                    Function.update
                      (Function.update t'.mem (revEdgeBase p + t'.mem (revCurBase p + v.val)) u)
                      (revCurBase p + v.val) (t'.mem (revCurBase p + v.val) + 1)
                      (revEdgeBase p + (revPref v.val + d))) =
                  ((List.range (writtenBefore u k v)).map fun d =>
                    t'.mem (revEdgeBase p + (revPref v.val + d))) :=
                List.map_congr_left fun d hd => hupd_eq d (List.mem_range.mp hd)
              rw [hpref_map, hcnt' v w', Function.update_of_ne (by ssg_omega), hpos_eq,
                Function.update_self]
              by_cases hw_lt : w'.val < u
              · rw [ite_eq_left hw_lt, ite_eq_left hw_lt]
                have : (u == w'.val) = false := by simp; omega
                simp [this]
              · rw [ite_eq_right hw_lt, ite_eq_right hw_lt]
                by_cases hw_eq : w'.val = u
                · rw [dite_eq_left hw_eq, dite_eq_left hw_eq]
                  have hw_fin : w' = ⟨u, hu⟩ := Fin.ext hw_eq
                  rw [hw_fin, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
                    List.count_append, List.count_singleton]
                  simp [v]
                · rw [dite_eq_right hw_eq, dite_eq_right hw_eq]
                  have : (u == w'.val) = false := by simp; omega
                  simp [this]
            · simp only [hvv, ite_false, Nat.add_zero]
              have hpref_map : ((List.range (writtenBefore u k v')).map fun d =>
                    Function.update
                      (Function.update t'.mem (revEdgeBase p + t'.mem (revCurBase p + v.val)) u)
                      (revCurBase p + v.val) (t'.mem (revCurBase p + v.val) + 1)
                      (revEdgeBase p + (revPref v'.val + d))) =
                  ((List.range (writtenBefore u k v')).map fun d =>
                    t'.mem (revEdgeBase p + (revPref v'.val + d))) :=
                List.map_congr_left fun d hd => hupd_eq d (List.mem_range.mp hd)
              rw [hpref_map, hcnt' v' w']
              by_cases hw_lt : w'.val < u
              · simp [hw_lt]
              · rw [ite_eq_right hw_lt, ite_eq_right hw_lt]
                by_cases hw_eq : w'.val = u
                · rw [dite_eq_left hw_eq, dite_eq_left hw_eq]
                  have hw_fin : w' = ⟨u, hu⟩ := Fin.ext hw_eq
                  rw [hw_fin, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
                    List.count_append, List.count_singleton]
                  have hneq : ((inst.game.adj ⟨u, hu⟩)[k]'hk == v') = false :=
                    beq_eq_false_iff_ne.mpr (Ne.symm hvv)
                  simp [hneq]
                · simp [hw_eq])
        (fun _ t' ⟨_, hsc⟩ _ => hsc)
      have hwb_shift : ∀ v : Fin inst.game.n,
          writtenBefore (u + 1) 0 v = writtenBefore u (inst.game.adj ⟨u, hu⟩).length v :=
        fun v => by
        dsimp only [writtenBefore]
        have hfilt : Finset.univ.filter (fun w : Fin inst.game.n => w.val < u + 1) =
            insert ⟨u, hu⟩ (Finset.univ.filter (fun w : Fin inst.game.n => w.val < u)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), dite_eq_left hu, List.take_length]
        split_ifs <;> simp [Nat.add_comm]
      have hsc_shift : ∀ t',
          scatInv u (inst.game.adj ⟨u, hu⟩).length t' → scatInv (u + 1) 0 t' := by
        intro t' ⟨h1, h2, h3⟩
        refine ⟨fun v => by rw [hwb_shift v]; exact h1 v,
          fun v d hd => h2 v d (by rwa [← hwb_shift v]), fun v w => ?_⟩
        rw [hwb_shift v, h3 v w]
        by_cases hw_lt : w.val < u
        · rw [ite_eq_left hw_lt, ite_eq_left (by omega : w.val < u + 1)]
        · rw [ite_eq_right hw_lt]
          by_cases hw_eq : w.val = u
          · rw [dite_eq_left hw_eq, ite_eq_left (by omega : w.val < u + 1)]
            have hw_fin : w = ⟨u, hu⟩ := Fin.ext hw_eq
            rw [hw_fin, List.take_length]
          · rw [dite_eq_right hw_eq, ite_eq_right (by omega : ¬w.val < u + 1)]
            split_ifs <;> simp
      refine ⟨⟨ht_base, hu, by rw [hs0_eq, hs1_eq]; exact ssgOffset_mono (by omega),
        by rw [hs1_eq]; exact ssgOffset_le_m hu,
        by rw [hs0_eq, hs1_eq, hdiff]; exact hinner.1⟩, ?_⟩
      unfold scatterRevOuter
      refine (Memory.FramedTriple.call (c₂ := 1 + 4 * (inst.game.adj ⟨u, hu⟩).length)
        (ssg_read_ft hfr_t (by ssg_omega) hs0_eq) Set.Subset.rfl fun v0 t' ⟨hv0, ht'⟩ _ => ?_).mono
        (by rw [dite_eq_left hu]; omega) fun _ _ h => h
      subst v0; subst t'
      refine Memory.FramedTriple.call (ssg_read_ft hfr_t (by ssg_omega) hs1_eq)
        Set.Subset.rfl fun v1 t' ⟨hv1, ht'⟩ _ => ?_
      subst v1; subst t'
      rw [hdiff]
      refine (Memory.FramedTriple.call (c₂ := 0) hinner.2 Set.Subset.rfl
        fun _ t' hsc _ => ?_).mono (by omega) fun _ _ h => h
      exact Memory.FramedTriple.pure (S := Set.Ico (revCurBase p) (permBase p))
        ⟨rfl, hsc_shift t' hsc⟩)
    (fun _ t ⟨_, _, hed_lt, hcnt⟩ hmod => by
      have hoff : ∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref u := fun u hu => by
        rw [mem_eq_of_modifies_Ico_lt hfr3 hmod (by ssg_omega) (by ssg_omega)]
        exact hs3_post.1 u hu
      have hwb_full : ∀ v : Fin inst.game.n,
          writtenBefore p.n 0 v = (revAdj inst.game v).length := by
        intro v
        dsimp only [writtenBefore]
        rw [dite_eq_right (by omega : ¬p.n < inst.game.n), Nat.add_zero]
        have huniv : Finset.univ.filter (fun w : Fin inst.game.n => w.val < p.n) = Finset.univ := by
          ext w; simp [p]
        rw [huniv, ← sum_count_fin_eq_length (revAdj inst.game v)]
        exact Finset.sum_congr rfl fun w _ => (revAdj_count inst.game w v).symm
      have hrev_n : revPref p.n = p.m := by
        have huniv : Finset.univ.filter (fun v : Fin inst.game.n => v.val < p.n) = Finset.univ := by
          ext v; simp [p]
        simp only [revPref, huniv, p]
        exact sum_revAdj_length inst.game
      refine ⟨by simpa [revPref] using hoff 0 (Nat.zero_le _),
        fun v => by
          rw [hoff (v.val + 1) v.isLt, hoff v.val (Nat.le_of_lt v.isLt),
            hrevPref_succ v.val v.isLt],
        by rw [hoff p.n le_rfl, hrev_n],
        fun e he => by
          have hslot : ∀ n' ≤ inst.game.n, e < revPref n' →
              ∃ (v : Fin inst.game.n) (d : ℕ), d < (revAdj inst.game v).length ∧
                revPref v.val + d = e := by
            intro n'
            induction n' with
            | zero => intro _ h; simp [revPref] at h
            | succ n' ih =>
              intro hn' hlt
              by_cases hp : e < revPref n'
              · exact ih (by omega) hp
              · have hlt' : n' < inst.game.n := by omega
                have hge : revPref n' ≤ e := Nat.le_of_not_lt hp
                rw [hrevPref_succ n' hlt'] at hlt
                exact ⟨⟨n', hlt'⟩, e - revPref n', Nat.sub_lt_left_of_lt_add hge hlt,
                  Nat.add_sub_of_le hge⟩
          obtain ⟨v, d, hd, rfl⟩ := hslot inst.game.n le_rfl (by rwa [hrev_n])
          exact hed_lt v d (by rw [hwb_full v]; exact hd),
        fun v u => by
          dsimp only
          rw [hoff v.val (Nat.le_of_lt v.isLt), hoff (v.val + 1) v.isLt,
            hrevPref_succ v.val v.isLt, Nat.add_sub_cancel_left]
          have h := hcnt v u
          rw [hwb_full v, ite_eq_left u.isLt] at h
          exact h⟩)
  -- Loop 5: `initPermStep`
  let s4 := runState s3 (iterate scatterRevOuter p p.n 0)
  have hs4_base : ssgBaseSafe w p s4 :=
    ssgBaseSafe_of_modifies hs3_base (framedTriple_iff_realization.mp hL4.2).2.2.1
  have hfr4 : memEnd p ≤ s4.frontier := hs4_base.2.2.2.2
  have hL5 := Memory.FramedTriple.iterate (w := w) (s := s4) (d := p) (n := p.r)
    (a₀ := 0) (body := initPermStep) (safe := InitPermSafe) (c := 1)
    (S := Set.Ico (permBase p) (rankBase p))
    (Q := fun _ t => PermIntact inst (List.range inst.game.r) t)
    (fun k idx t => idx = k ∧ ∀ i < k, t.mem (permBase p + i) = i)
    ⟨rfl, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hdone⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs4_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      refine ⟨⟨ht_base, hk⟩, ?_⟩
      unfold initPermStep
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun i hi => ?_⟩
      dsimp only
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne (by omega)]; exact hdone i (by omega))
    (fun _ t ⟨_, hdone⟩ _ => ⟨List.Perm.refl _, fun i hi => by
      rw [hdone i hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]
      simp⟩)
  -- Sum cost of Loop 4: `∑ u ∈ range n, (2 + 4 * |adj u|) = 2 * n + 4 * m`.
  have hsum_L4 : (∑ u ∈ Finset.range p.n,
      if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) =
      2 * p.n + 4 * p.m := by
    have h1 : (∑ u ∈ Finset.range p.n,
        if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) =
        ∑ u : Fin inst.game.n, (2 + 4 * (inst.game.adj u).length) := by
      rw [← Fin.sum_univ_eq_sum_range (fun u =>
        if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) inst.game.n]
      exact Finset.sum_congr rfl fun u _ => by simp [u.isLt]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    simp [SimpleStochasticGame.m, p, Nat.mul_comm]
  refine ⟨⟨hbase, hL1.1, hL2.1, hL3.1, hL4.1, hL5.1⟩, ?_⟩
  unfold initRandAndRevCSR
  have hsub1 : Set.Ico (randBase p) (revOffBase p) ⊆ Set.Ico (inEnd p) (rankBase p) :=
    Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)
  have hsub2 : Set.Ico (revOffBase p) (revCurBase p) ⊆ Set.Ico (inEnd p) (rankBase p) :=
    Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)
  have hsub3 : Set.Ico (revOffBase p) (revEdgeBase p) ⊆ Set.Ico (inEnd p) (rankBase p) :=
    Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)
  have hsub4 : Set.Ico (revCurBase p) (permBase p) ⊆ Set.Ico (inEnd p) (rankBase p) :=
    Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)
  have hsub5 : Set.Ico (permBase p) (rankBase p) ⊆ Set.Ico (inEnd p) (rankBase p) :=
    Set.Ico_subset_Ico (by ssg_omega) le_rfl
  have hpost1 := (framedTriple_iff_realization.mp hL1.2).2.2.2
  have hmod2 := (framedTriple_iff_realization.mp hL2.2).2.2.1
  have hmod3 := (framedTriple_iff_realization.mp hL3.2).2.2.1
  have hmod4 := (framedTriple_iff_realization.mp hL4.2).2.2.1
  have hpost4 := (framedTriple_iff_realization.mp hL4.2).2.2.2
  have hmod5 := (framedTriple_iff_realization.mp hL5.2).2.2.1
  have hpost5 := (framedTriple_iff_realization.mp hL5.2).2.2.2
  have h_in4 : InputIntact inst s4 := hs3_in.of_modifies_Ico hfr3 hmod4 (by ssg_omega)
  have h_in5 : InputIntact inst (runState s4 (iterate initPermStep p p.r 0)) :=
    h_in4.of_modifies_Ico hfr4 hmod5 (by ssg_omega)
  have h_rl2 : RandListIntact inst s2 := hpost1.of_modifies_Ico hfr1 hmod2 le_rfl
  have h_rl3 : RandListIntact inst s3 := h_rl2.of_modifies_Ico hfr2 hmod3 le_rfl
  have h_rl4 : RandListIntact inst s4 := h_rl3.of_modifies_Ico hfr3 hmod4 (by ssg_omega)
  have h_rl5 : RandListIntact inst (runState s4 (iterate initPermStep p p.r 0)) :=
    h_rl4.of_modifies_Ico hfr4 hmod5 (by ssg_omega)
  have h_rev5 : RevCSRIntact inst (runState s4 (iterate initPermStep p p.r 0)) :=
    hpost4.of_modifies_Ico hfr4 hmod5 le_rfl
  have hseq5 := Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure ()) hL5.2 hsub5
    (Memory.FramedTriple.pure (S := Set.Ico (inEnd p) (rankBase p))
      (Q := fun _ t => InputIntact inst t ∧ RandListIntact inst t ∧ RevCSRIntact inst t ∧
        PermIntact inst (List.range inst.game.r) t)
      ⟨h_in5, h_rl5, h_rev5, hpost5⟩)
  have hseq4 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate initPermStep p p.r 0
    pure ()) hL4.2 hsub4 hseq5
  have hseq3 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate scatterRevOuter p p.n 0
    let _ ← iterate initPermStep p p.r 0
    pure ()) hL3.2 hsub3 hseq4
  have hseq2 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate prefixRevStep p p.n 0
    let _ ← iterate scatterRevOuter p p.n 0
    let _ ← iterate initPermStep p p.r 0
    pure ()) hL2.2 hsub2 hseq3
  have hseq1 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate countInDegStep p p.m 0
    let _ ← iterate prefixRevStep p p.n 0
    let _ ← iterate scatterRevOuter p p.n 0
    let _ ← iterate initPermStep p p.r 0
    pure ()) hL1.2 hsub1 hseq2
  exact hseq1.mono (by rw [hsum_L4]; omega) fun _ _ h => h

/-! ##### Phase 2 (`runNestedAttrBFS`) specification -/

theorem AttrResultIntact.of_modifies {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {s t : Memory.State} {S : Set ℕ}
    (h : AttrResultIntact inst π s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < rankBase (pInst inst) ∨ degBase (pInst inst) ≤ a) :
    AttrResultIntact inst π t := by
  have heq : ∀ a, rankBase (pInst inst) ≤ a → a < degBase (pInst inst) → t.mem a = s.mem a :=
    fun a h1 h2 => hm.2 a (lt_of_lt_of_le (lt_of_lt_of_le h2 (by ssg_omega)) hfr) fun hmem => by
      rcases hS _ hmem with h3 | h4 <;> omega
  refine ⟨fun u => ?_, ?_⟩
  · have hu := u.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), h.rank_eq u]
  · obtain ⟨σ, ord, hw, hst⟩ := h.witness
    refine ⟨σ, ord, hw, fun u hvt hrk => ?_⟩
    have hu := u.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), hst u hvt hrk]

theorem vtype_tag_eq_iff (t : SSGVertexType) :
    (t.tag = 0 ↔ t = .sink0) ∧ (t.tag = 1 ↔ t = .sink1) ∧
    (t.tag = 2 ↔ t = .max) ∧ (t.tag = 3 ↔ t = .min) ∧ (t.tag = 4 ↔ t = .avg) := by
  cases t <;> decide

private theorem framedTriple_and_modifies {α : Type} {w c : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {S : Set ℕ} {Q : α → Memory.State → Prop}
    (h : Memory.FramedTriple w s p c S Q) :
    Memory.FramedTriple w s p c S fun a t => Memory.Modifies S s t ∧ Q a t := by
  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp h
  exact framedTriple_iff_realization.mpr ⟨hv, hc, hm, hm, hq⟩

private theorem mem_permAttr_of_max_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u w : Fin G.n} (hvt : G.vtype u = .max) (hw : w ∈ G.adj u)
    (hwA : w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hwA ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  exact (G.mem_maxAttrStep_iff _ u).mpr (Or.inr (by rw [hvt]; exact ⟨w, hw, hwA⟩))

private theorem mem_permAttr_of_min_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u : Fin G.n} (hvt : G.vtype u = .min)
    (hall : ∀ w ∈ G.adj u, w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hall ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  exact (G.mem_maxAttrStep_iff _ u).mpr (Or.inr (by rw [hvt]; exact hall))

private theorem permRank_eq_of_mem_permAttr {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {tLvl : ℕ} (ht : tLvl ≤ G.r) {u : Fin G.n}
    (hnotgt : ¬(G.r + 1 - tLvl < G.permRank π u))
    (hmem : u ∈ G.permAttr π (G.r - tLvl)) :
    G.permRank π u = G.r + 1 - tLvl := by
  have hgt : G.r - tLvl < G.permRank π u :=
    (G.lt_permRank_iff_mem_permAttr π u (Nat.sub_le G.r tLvl)).mpr hmem
  omega

private theorem enqueue_attr_core
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (ht : tLvl ≤ inst.game.r) (hqh_le : qh ≤ qt)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hq_lt : ∀ i < qt, t.mem (queueBase (pInst inst) + i) < inst.game.n)
    (hq_inj : ∀ i < qt, ∀ j < qt,
      t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j)
    (hrk_le : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1)
    (hrk_pos_iff : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) ↔
        ∃ i < qt, t.mem (queueBase (pInst inst) + i) = u.val)
    (hrk_ge_lvl : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) →
        inst.game.r + 1 - tLvl ≤ t.mem (rankBase (pInst inst) + u.val))
    (hrk_gt_iff : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) ↔
        inst.game.r + 1 - tLvl < inst.game.permRank π u)
    (hrk_gt_popped : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) →
        ∃ i < qh, t.mem (queueBase (pInst inst) + i) = u.val)
    (hrk_sound : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) →
        t.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u)
    (hdeg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
      t.mem (rankBase (pInst inst) + u.val) = 0 →
        0 < t.mem (degBase (pInst inst) + u.val))
    (hmax_wit : ∀ i < qt, ∀ u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
        ∃ w : Fin inst.game.n, t.mem (stratBase (pInst inst) + u.val) = w.val ∧
          w ∈ inst.game.adj u ∧
          t.mem (rankBase (pInst inst) + w.val) = t.mem (rankBase (pInst inst) + u.val) ∧
          ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_wit : ∀ i < qt, ∀ u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
        ∀ w ∈ inst.game.adj u, ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val)
    (hmax_pop : ∀ i < qh, ∀ c u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
        c ∈ inst.game.adj u → 0 < t.mem (rankBase (pInst inst) + u.val))
    (hm_q_lt : ∀ i < qt, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = v then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrEnqueueCore inst π tLvl qh qt t' := by
  have hv_not_q : ∀ i < qt, t.mem (queueBase (pInst inst) + i) ≠ v.val := fun i hi heq => by
    have := (hrk_pos_iff v).mpr ⟨i, hi, heq⟩; omega
  refine ⟨
    fun i hi => by
      by_cases hil : i = qt
      · subst hil; rw [hm_q_last]; exact v.isLt
      · rw [hm_q_lt i (by omega)]; exact hq_lt i (by omega),
    fun i hi j hj heq => by
      by_cases hi' : i = qt <;> by_cases hj' : j = qt
      · omega
      · subst hi'; rw [hm_q_last, hm_q_lt j (by omega)] at heq
        exact absurd heq.symm (hv_not_q j (by omega))
      · subst hj'; rw [hm_q_last, hm_q_lt i (by omega)] at heq
        exact absurd heq (hv_not_q i (by omega))
      · rw [hm_q_lt i (by omega), hm_q_lt j (by omega)] at heq
        exact hq_inj i (by omega) j (by omega) heq,
    fun u => by rw [hm_rk u]; split_ifs <;> [omega; exact hrk_le u],
    fun u => by
      rw [hm_rk u]
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl]
        exact ⟨fun _ => ⟨qt, by omega, hm_q_last⟩, fun _ => by omega⟩
      · rw [ite_eq_right huv, hrk_pos_iff u]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, by rw [hm_q_lt i hi]; exact h⟩,
          fun ⟨i, hi, h⟩ => by
            by_cases hil : i = qt
            · subst hil; rw [hm_q_last] at h; exact absurd (Fin.ext h.symm) huv
            · rw [hm_q_lt i (by omega)] at h; exact ⟨i, by omega, h⟩⟩,
    fun u hpos => by
      rw [hm_rk u] at hpos ⊢
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl]
      · rw [ite_eq_right huv] at hpos ⊢; exact hrk_ge_lvl u hpos,
    fun u => by
      rw [hm_rk u]
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl, hv_rk]
      · rw [ite_eq_right huv]; exact hrk_gt_iff u,
    fun u hgt => by
      rw [hm_rk u] at hgt
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl] at hgt; omega
      · rw [ite_eq_right huv] at hgt
        obtain ⟨i, hi, heq⟩ := hrk_gt_popped u hgt
        exact ⟨i, hi, by rw [hm_q_lt i (by omega)]; exact heq⟩,
    fun u hpos => by
      rw [hm_rk u] at hpos ⊢
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl, hv_rk]
      · rw [ite_eq_right huv] at hpos ⊢; exact hrk_sound u hpos,
    fun u hvt_u hrk_u => by
      have huv : u ≠ v := fun h => by subst h; rw [hm_rk u, ite_eq_left rfl] at hrk_u; omega
      rw [hm_rk u, ite_eq_right huv] at hrk_u
      rw [hm_dg_ne u huv]; exact hdeg_pos u hvt_u hrk_u,
    fun i hi u hqi hvt_u => by
      by_cases hil : i = qt
      · subst hil; rw [hm_q_last] at hqi
        have huv : u = v := Fin.ext hqi.symm
        subst huv
        obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hmax_new hvt_u
        exact ⟨w', hsw, hwa, by rw [hrw, hm_rk u, ite_eq_left rfl], j, hj, hqj⟩
      · rw [hm_q_lt i (by omega)] at hqi
        have huv : u ≠ v := fun h => by subst h; exact hv_not_q i (by omega) hqi
        obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hmax_wit i (by omega) u hqi hvt_u
        have hwv : w' ≠ v := fun h => by subst h; exact hv_not_q j (by omega) hqj
        exact ⟨w', by rw [hm_st_ne u huv, hsw], hwa,
          by rw [hm_rk w', ite_eq_right hwv, hm_rk u, ite_eq_right huv, hrw],
          j, hj, by rw [hm_q_lt j (by omega), hqj]⟩,
    fun i hi u hqi hvt_u w' hw' => by
      by_cases hil : i = qt
      · subst hil; rw [hm_q_last] at hqi
        have huv : u = v := Fin.ext hqi.symm
        subst huv; exact hmin_new hvt_u w' hw'
      · rw [hm_q_lt i (by omega)] at hqi
        obtain ⟨j, hj, hqj⟩ := hmin_wit i (by omega) u hqi hvt_u w' hw'
        exact ⟨j, hj, by rw [hm_q_lt j (by omega), hqj]⟩,
    fun i hi c u hqi hvt_u hc => by
      rw [hm_q_lt i (by omega)] at hqi
      rw [hm_rk u]
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right huv]; exact hmax_pop i hi c u hqi hvt_u hc⟩

private theorem AttrQueueInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (hq : AttrQueueInv inst π tLvl qh qt t)
    (ht : tLvl ≤ inst.game.r) (hqt_lt : qt < inst.game.n)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hm_q_lt : ∀ i < qt, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = v then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrQueueInv inst π tLvl qh (qt + 1) t' := by
  have hc := enqueue_attr_core ht hq.qh_le hv_rk0 hv_rk
    hq.q_lt hq.q_inj hq.rk_le hq.rk_pos_iff hq.rk_ge_lvl hq.rk_gt_iff hq.rk_gt_popped hq.rk_sound
    hq.deg_pos hq.max_witness hq.min_witness hq.max_popped_closed
    hm_q_lt hm_q_last hm_rk hm_st_ne hm_dg_ne hmax_new hmin_new
  refine ⟨by have := hq.qh_le; omega, by omega, hc.q_lt, hc.q_inj, hc.rk_le, hc.rk_pos_iff,
    hc.rk_ge_lvl, hc.rk_gt_iff, hc.rk_gt_popped, hc.rk_sound, fun u hvt_u hrk_u => ?_,
    hc.deg_pos, hc.max_witness, hc.min_witness, hc.max_popped_closed⟩
  have huv : u ≠ v := fun h => by subst h; rw [hm_rk u, ite_eq_left rfl] at hrk_u; omega
  rw [hm_rk u, ite_eq_right huv] at hrk_u
  rw [hm_dg_ne u huv, hq.deg_eq u hvt_u hrk_u]
  congr 1; refine List.filter_congr fun w _ => ?_
  congr 1; apply propext
  exact ⟨fun h ⟨i, hi, heq⟩ => h ⟨i, hi, by rwa [hm_q_lt i (lt_of_lt_of_le hi hq.qh_le)] at heq⟩,
    fun h ⟨i, hi, heq⟩ => h ⟨i, hi, by rw [hm_q_lt i (lt_of_lt_of_le hi hq.qh_le)]; exact heq⟩⟩

private theorem AttrEdgeInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t t' : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (ht : tLvl ≤ inst.game.r) (hst2_lt : st.2 < inst.game.n)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hpred_rk : inst.game.permRank π pred = inst.game.r + 1 - tLvl)
    (hm_q_lt : ∀ i < st.2, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + st.2) = pred.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = pred then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ pred →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ pred →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype pred = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + pred.val) = w.val ∧
        w ∈ inst.game.adj pred ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < st.2, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype pred = .min →
      ∀ w ∈ inst.game.adj pred, ∃ j < st.2, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2 + 1) t' := by
  have hc := enqueue_attr_core ht (Nat.le_of_lt hE.qh_lt) hrk0 hpred_rk
    hE.q_lt hE.q_inj hE.rk_le hE.rk_pos_iff hE.rk_ge_lvl hE.rk_gt_iff hE.rk_gt_popped hE.rk_sound
    hE.deg_pos hE.max_witness hE.min_witness hE.max_popped_closed
    hm_q_lt hm_q_last hm_rk hm_st_ne hm_dg_ne hmax_new hmin_new
  have hpref_succ :
      ((List.range (d + 1)).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))) =
        ((List.range d).map fun j =>
          s.mem (revEdgeBase (pInst inst) + (e0 + j))) ++ [pred.val] := by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  refine ⟨by have := hE.st1_eq; omega, by have := hE.qh_lt; omega, by omega,
    fun i hi => by rw [hm_q_lt i (by have := hE.qh_lt; omega), hE.q_pref i hi],
    hc.q_lt, hc.q_inj, hc.rk_le, hc.rk_pos_iff, hc.rk_ge_lvl, hc.rk_gt_iff, hc.rk_gt_popped,
    hc.rk_sound,
    fun u hvt_u hrk_u => by
      have hup : u ≠ pred := fun h => by subst h; rw [hm_rk u, ite_eq_left rfl] at hrk_u; omega
      rw [hm_rk u, ite_eq_right hup] at hrk_u
      rw [hm_dg_ne u hup, hpref_succ, List.count_append, List.count_singleton,
        beq_eq_false_iff_ne.mpr (fun h => hup (Fin.ext h.symm))]
      simpa using hE.deg_eq u hvt_u hrk_u,
    hc.deg_pos, hc.max_witness, hc.min_witness, hc.max_popped_closed,
    fun u hvt_u hum => by
      rw [hm_rk u]
      rw [hpref_succ, List.mem_append, List.mem_singleton] at hum
      rcases hum with hprev | hnew
      · by_cases hup : u = pred
        · subst hup; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hup]; exact hE.pref_closed u hvt_u hprev
      · have hup : u = pred := Fin.ext hnew; subst hup; rw [ite_eq_left rfl]; omega,
    fun u hpos => by
      rw [hm_rk u]
      have hup : u ≠ pred := fun h => by
        have hkp := hE.rk_keep u hpos; rw [h] at hkp hpos; omega
      rw [ite_eq_right hup]; exact hE.rk_keep u hpos⟩

private theorem attrEdgeStep_branch3 {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hvt3 : inst.game.vtype pred = .min)
    (hdg_gt1 : 1 < t.mem (degBase (pInst inst) + pred.val)) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2)
      ⟨Function.update t.mem (degBase (pInst inst) + pred.val)
        (t.mem (degBase (pInst inst) + pred.val) - 1), t.frontier⟩ := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  let m' := Function.update t.mem (degBase p + pred.val) (t.mem (degBase p + pred.val) - 1)
  have hpred_isLt := pred.isLt
  have hm'_q : ∀ i, m' (queueBase p + i) = t.mem (queueBase p + i) := fun i =>
    Function.update_of_ne (by dsimp only [p]; ssg_omega) _ _
  have hm'_rk : ∀ u : Fin inst.game.n, m' (rankBase p + u.val) = t.mem (rankBase p + u.val) :=
    fun u => Function.update_of_ne (by have := u.isLt; dsimp only [p]; ssg_omega) _ _
  have hm'_st : ∀ u : Fin inst.game.n, m' (stratBase p + u.val) = t.mem (stratBase p + u.val) :=
    fun u => Function.update_of_ne (by have := u.isLt; dsimp only [p]; ssg_omega) _ _
  have hpref_succ : ((List.range (d + 1)).map fun j => s.mem (revEdgeBase p + (e0 + j))) =
      ((List.range d).map fun j => s.mem (revEdgeBase p + (e0 + j))) ++ [pred.val] := by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  change AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2) ⟨m', t.frontier⟩
  refine ⟨by have := hE.st1_eq; omega, hE.qh_lt, hE.st2_le,
    fun i hi => by dsimp only; rw [hm'_q]; exact hE.q_pref i hi,
    fun i hi => by dsimp only; rw [hm'_q]; exact hE.q_lt i hi,
    fun i hi j hj heq => by
      dsimp only at heq; rw [hm'_q, hm'_q] at heq; exact hE.q_inj i hi j hj heq,
    fun u => by dsimp only; rw [hm'_rk]; exact hE.rk_le u,
    fun u => by
      dsimp only; rw [hm'_rk, hE.rk_pos_iff u]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [hm'_q]; exact h⟩,
        fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [hm'_q] at h; exact h⟩⟩,
    fun u hpos => by dsimp only at hpos ⊢; rw [hm'_rk] at hpos ⊢; exact hE.rk_ge_lvl u hpos,
    fun u => by dsimp only; rw [hm'_rk]; exact hE.rk_gt_iff u,
    fun u hgt => by
      dsimp only at hgt ⊢; rw [hm'_rk] at hgt
      obtain ⟨i, hi, heq⟩ := hE.rk_gt_popped u hgt
      exact ⟨i, hi, by rw [hm'_q]; exact heq⟩,
    fun u hpos => by dsimp only at hpos ⊢; rw [hm'_rk] at hpos ⊢; exact hE.rk_sound u hpos,
    fun u hvt_u hrk_u => by
      dsimp only at hrk_u ⊢; rw [hm'_rk] at hrk_u
      rw [hpref_succ, List.count_append, List.count_singleton]
      dsimp only [m']
      by_cases hup : u = pred
      · subst hup; rw [Function.update_self, beq_self_eq_true]
        have hdg := hE.deg_eq u hvt_u hrk_u
        dsimp only [p] at *; simp only [ite_true]; omega
      · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
          beq_eq_false_iff_ne.mpr (fun h => hup (Fin.ext h.symm))]
        simpa using hE.deg_eq u hvt_u hrk_u,
    fun u hvt_u hrk_u => by
      dsimp only at hrk_u ⊢; rw [hm'_rk] at hrk_u; dsimp only [m']
      by_cases hup : u = pred
      · subst hup; rw [Function.update_self]; omega
      · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h)))]
        exact hE.deg_pos u hvt_u hrk_u,
    fun i hi u hqi hvt_u => by
      dsimp only at hqi ⊢; rw [hm'_q] at hqi
      obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hE.max_witness i hi u hqi hvt_u
      exact ⟨w', by rw [hm'_st, hsw], hwa, by rw [hm'_rk, hm'_rk, hrw], j, hj, by rw [hm'_q, hqj]⟩,
    fun i hi u hqi hvt_u w' hw' => by
      dsimp only at hqi ⊢; rw [hm'_q] at hqi
      obtain ⟨j, hj, hqj⟩ := hE.min_witness i hi u hqi hvt_u w' hw'
      exact ⟨j, hj, by rw [hm'_q, hqj]⟩,
    fun i hi c u hqi hvt_u hc => by
      dsimp only at hqi ⊢; rw [hm'_q] at hqi; rw [hm'_rk]
      exact hE.max_popped_closed i hi c u hqi hvt_u hc,
    fun u hvt_u hum => by
      dsimp only; rw [hm'_rk]
      rw [hpref_succ, List.mem_append, List.mem_singleton] at hum
      rcases hum with hprev | hnew
      · exact hE.pref_closed u hvt_u hprev
      · have hup : u = pred := Fin.ext hnew; subst hup; rw [hvt3] at hvt_u
        exact absurd hvt_u (by decide),
    fun u hpos => by dsimp only; rw [hm'_rk]; exact hE.rk_keep u hpos⟩

private theorem attrEdgeStep_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (hrev : RevCSRIntact inst s)
    (hrev_t : ∀ a, revEdgeBase (pInst inst) ≤ a → a < permBase (pInst inst) → t.mem a = s.mem a)
    (ht : tLvl ≤ inst.game.r)
    (he0 : e0 = s.mem (revOffBase (pInst inst) + cur.val))
    (hd : d < s.mem (revOffBase (pInst inst) + (cur.val + 1)) - e0)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_not_prev : ∀ i < qh, s.mem (queueBase (pInst inst) + i) ≠ cur.val)
    (hcur_rk_eq : s.mem (rankBase (pInst inst) + cur.val) = inst.game.r + 1 - tLvl)
    (hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t) :
    AttrEdgeSafe w ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st) t ∧
      Memory.FramedTriple w t
        (attrEdgeStep ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st)) 9
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1)) := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hps : p.start = inst.start.val := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := ht_base
  let lvl := p.r + 1 - tLvl
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hed_lt_m : e0 + d < p.m := by omega
  have hst1_lt_m : st.1 < p.m := by rw [hE.st1_eq]; exact hed_lt_m
  have hpred_eq : t.mem (revEdgeBase p + st.1) = s.mem (revEdgeBase p + (e0 + d)) := by
    rw [hE.st1_eq]; exact hrev_t _ (by ssg_omega) (by ssg_omega)
  let pred : Fin inst.game.n := ⟨s.mem (revEdgeBase p + (e0 + d)), hrev.edge_lt _ hed_lt_m⟩
  have hpred_lt : t.mem (revEdgeBase p + st.1) < p.n := by rw [hpred_eq]; exact pred.isLt
  have hdg_ge1 : t.mem (rankBase p + t.mem (revEdgeBase p + st.1)) = 0 →
      t.mem (vtypeAddr (t.mem (revEdgeBase p + st.1))) = 3 →
      1 ≤ t.mem (degBase p + t.mem (revEdgeBase p + st.1)) := by
    intro hrk0 hvt3
    rw [hpred_eq] at hrk0 hvt3 ⊢
    have hvt_min : inst.game.vtype pred = .min := by
      rw [ht_in.vtype pred] at hvt3; exact (vtype_tag_eq_iff _).2.2.2.1.mp hvt3
    exact hE.deg_pos pred hvt_min hrk0
  refine ⟨⟨ht_base, hst1_lt_m, hE.st2_le, hpred_lt, hdg_ge1⟩, ?_⟩
  let prefEdges : ℕ → List ℕ := fun k =>
    (List.range k).map fun j => s.mem (revEdgeBase p + (e0 + j))
  have hpref_succ : prefEdges (d + 1) = prefEdges d ++ [pred.val] := by
    simp only [prefEdges, List.range_succ, List.map_append, List.map_cons, List.map_nil, pred]
  have hcur_adj : cur ∈ inst.game.adj pred := by
    have hcnt := hrev.edge_count cur pred
    dsimp only at hcnt
    rw [← he0] at hcnt
    have hmem : pred.val ∈ (List.range (e1 - e0)).map fun j => s.mem (revEdgeBase p + (e0 + j)) :=
      List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
    have hpos : 0 < ((List.range (e1 - e0)).map fun j =>
        s.mem (revEdgeBase p + (e0 + j))).count pred.val := List.count_pos_iff.mpr hmem
    rw [hcnt] at hpos
    exact List.count_pos_iff.mp hpos
  have hst2_lt_of_rk0 : t.mem (rankBase p + pred.val) = 0 → st.2 < inst.game.n := by
    intro hrk0
    by_contra hge
    have hst2_eq : st.2 = inst.game.n := by have := hE.st2_le; omega
    let f : Fin inst.game.n → Fin inst.game.n := fun i =>
      ⟨t.mem (queueBase p + i.val), hE.q_lt i.val (by omega)⟩
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp fun i j hij =>
      Fin.ext (hE.q_inj i.val (by omega) j.val (by omega) (congrArg Fin.val hij))
    obtain ⟨i, hi⟩ := hf_surj pred
    have hpos := (hE.rk_pos_iff pred).mpr ⟨i.val, by omega, congrArg Fin.val hi⟩
    dsimp only [p] at hrk0; omega
  have hpred_not_gt : t.mem (rankBase p + pred.val) = 0 →
      ¬(lvl < inst.game.permRank π pred) := fun hrk0 hgt => by
    have := (hE.rk_gt_iff pred).mpr hgt; dsimp only [lvl, p] at *; omega
  have hcur_mem_pa : cur ∈ inst.game.permAttr π (inst.game.r - tLvl) :=
    (inst.game.lt_permRank_iff_mem_permAttr π cur (Nat.sub_le _ _)).mp (by omega)
  have hpred_max_rk : t.mem (rankBase p + pred.val) = 0 →
      inst.game.vtype pred = .max → inst.game.permRank π pred = lvl := fun hrk0 hvt =>
    permRank_eq_of_mem_permAttr ht (hpred_not_gt hrk0)
      (mem_permAttr_of_max_step hvt hcur_adj hcur_mem_pa)
  have hpred_min_all_in : t.mem (rankBase p + pred.val) = 0 →
      inst.game.vtype pred = .min → t.mem (degBase p + pred.val) = 1 →
      ∀ w ∈ inst.game.adj pred, ∃ j < qh + 1, t.mem (queueBase p + j) = w.val := by
    intro hrk0 hvt hdg1 w hw_adj
    by_cases hwc : w = cur
    · subst w; exact ⟨qh, by omega, by dsimp only [p]; rw [hE.q_pref qh (by omega), hcur_q]⟩
    · by_contra hnot
      have hnot_s : ¬∃ i < qh, s.mem (queueBase p + i) = w.val := fun ⟨i, hi, heq⟩ =>
        hnot ⟨i, by omega, by dsimp only [p] at heq ⊢; rw [hE.q_pref i (by omega), heq]⟩
      have hcur_cnt : (prefEdges d).count pred.val + 1 ≤ (inst.game.adj pred).count cur := by
        have hcnt_all := hrev.edge_count cur pred
        dsimp only at hcnt_all
        rw [← he0] at hcnt_all
        have hsub : (prefEdges (d + 1)).Sublist
            ((List.range (e1 - e0)).map fun j => s.mem (revEdgeBase p + (e0 + j))) := by
          have htake : List.range (d + 1) = (List.range (e1 - e0)).take (d + 1) := by
            rw [List.take_range, Nat.min_eq_left (by omega)]
          simpa [prefEdges, htake] using (List.take_sublist (d + 1) (List.range (e1 - e0))).map _
        have hle := hsub.count_le pred.val
        rw [hcnt_all, hpref_succ, List.count_append, List.count_singleton_self] at hle
        exact hle
      have hsub_cur : ∀ (xs : List (Fin inst.game.n)),
          xs.count cur ≤ (xs.filter fun x =>
            decide (¬∃ i < qh, s.mem (queueBase p + i) = x.val)).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons z zs ihz =>
          simp only [List.count_cons, List.filter_cons]
          by_cases hzc : z = cur
          · subst z
            have hnot_c : ¬∃ i < qh, s.mem (queueBase p + i) = cur.val :=
              fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq
            rw [decide_eq_true hnot_c, beq_self_eq_true]
            simp only [List.length_cons, ↓reduceIte]; omega
          · rw [beq_eq_false_iff_ne.mpr hzc]
            cases hdec : decide (¬∃ i < qh, s.mem (queueBase p + i) = z.val)
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihz
            · simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      have hfilt_ge : (inst.game.adj pred).count cur + 1 ≤
          ((inst.game.adj pred).filter fun x =>
            decide (¬∃ i < qh, s.mem (queueBase p + i) = x.val)).length := by
        have hsplit : ∀ (xs : List (Fin inst.game.n)), w ∈ xs →
            xs.count cur + 1 ≤ (xs.filter fun x =>
              decide (¬∃ i < qh, s.mem (queueBase p + i) = x.val)).length := by
          intro xs hwx
          induction xs with
          | nil => cases hwx
          | cons y ys ih =>
            simp only [List.count_cons, List.filter_cons]
            by_cases hyc : y = cur
            · subst y
              have hnot_c : ¬∃ i < qh, s.mem (queueBase p + i) = cur.val :=
                fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq
              rw [decide_eq_true hnot_c, beq_self_eq_true]
              have hw_ys : w ∈ ys := by
                rcases List.mem_cons.mp hwx with rfl | h'
                · exact absurd rfl hwc
                · exact h'
              have := ih hw_ys
              simp only [List.length_cons, ↓reduceIte]; omega
            · rw [beq_eq_false_iff_ne.mpr hyc]
              rcases List.mem_cons.mp hwx with rfl | h'
              · rw [decide_eq_true hnot_s]; have := hsub_cur ys
                simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
              · have := ih h'
                cases hdec : decide (¬∃ i < qh, s.mem (queueBase p + i) = y.val)
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact this
                · simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        exact hsplit (inst.game.adj pred) hw_adj
      have hdeq := hE.deg_eq pred hvt hrk0
      dsimp only [prefEdges, p] at hdeq hcur_cnt hfilt_ge hdg1 ⊢
      omega
  have hst2_le := hE.st2_le
  have hqh_lt := hE.qh_lt
  have hpred_isLt := pred.isLt
  have hcur_isLt := cur.isLt
  have hdeg_le_m : t.mem (rankBase p + pred.val) = 0 → inst.game.vtype pred = .min →
      t.mem (degBase p + pred.val) ≤ p.m := fun hrk0 hvt => by
    have hdeq := hE.deg_eq pred hvt hrk0
    have hfl := List.length_filter_le
      (fun w : Fin inst.game.n => decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val))
      (inst.game.adj pred)
    have hadj_le : (inst.game.adj pred).length ≤ inst.game.m := by
      have h1 := ssgOffset_succ inst.game pred.isLt
      have h2 := ssgOffset_le_m (G := inst.game) (u := pred.val + 1) pred.isLt
      rw [Fin.eta pred pred.isLt] at h1; omega
    dsimp only [p] at *; omega
  unfold attrEdgeStep
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
  rw [hpred_eq]
  change Memory.FramedTriple w t (do
    let rk ← Memory.read (rankBase p + pred.val)
    if rk = 0 then
      let vt ← Memory.read (vtypeAddr pred.val)
      if vt = 2 then
        Memory.write (rankBase p + pred.val) lvl
        Memory.write (stratBase p + pred.val) cur.val
        Memory.write (queueBase p + st.2) pred.val
        pure (st.1 + 1, st.2 + 1)
      else if vt = 3 then
        let dg ← Memory.read (degBase p + pred.val)
        let dg' := dg - 1
        Memory.write (degBase p + pred.val) dg'
        if dg' = 0 then
          Memory.write (rankBase p + pred.val) lvl
          Memory.write (queueBase p + st.2) pred.val
          pure (st.1 + 1, st.2 + 1)
        else
          pure (st.1 + 1, st.2)
      else
        pure (st.1 + 1, st.2)
    else
      pure (st.1 + 1, st.2)) 8 (Set.Ico (rankBase p) (reachBase p))
    (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1))
  have hskip : ∀ (hmin_ne : ∀ u, inst.game.vtype u = .min →
      t.mem (rankBase (pInst inst) + u.val) = 0 → u ≠ pred)
      (hmax_ok : inst.game.vtype pred = .max → 0 < t.mem (rankBase (pInst inst) + pred.val)),
      AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2) t := fun hmin_ne hmax_ok =>
    ⟨by rw [hE.st1_eq, Nat.add_assoc], hqh_lt, hst2_le, hE.q_pref,
      hE.q_lt, hE.q_inj, hE.rk_le, hE.rk_pos_iff, hE.rk_ge_lvl, hE.rk_gt_iff, hE.rk_gt_popped,
      hE.rk_sound,
      fun u hvt_u hrk_u => by
        rw [show (List.range (d + 1)).map _ = prefEdges (d + 1) from rfl, hpref_succ,
          List.count_append, List.count_singleton,
          beq_eq_false_iff_ne.mpr (fun h => hmin_ne u hvt_u hrk_u (Fin.ext h.symm))]
        simpa [prefEdges] using hE.deg_eq u hvt_u hrk_u,
      hE.deg_pos, hE.max_witness, hE.min_witness, hE.max_popped_closed,
      fun u hvt_u hum => by
        rw [show (List.range (d + 1)).map _ = prefEdges (d + 1) from rfl, hpref_succ,
          List.mem_append, List.mem_singleton] at hum
        rcases hum with hprev | hnew
        · exact hE.pref_closed u hvt_u hprev
        · rw [Fin.ext hnew]; exact hmax_ok (Fin.ext hnew ▸ hvt_u),
      hE.rk_keep⟩
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
  by_cases hrk0 : t.mem (rankBase p + pred.val) = 0
  · rw [ite_eq_left hrk0]
    refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
    have hvt_eq : t.mem (vtypeAddr pred.val) = (inst.game.vtype pred).tag := ht_in.vtype pred
    by_cases hvt2_tag : t.mem (vtypeAddr pred.val) = 2
    · rw [ite_eq_left hvt2_tag]
      have hvt2 : inst.game.vtype pred = .max :=
        (vtype_tag_eq_iff _).2.2.1.mp (hvt_eq.symm.trans hvt2_tag)
      have hst2_lt := hst2_lt_of_rk0 hrk0
      have hpred_rk := hpred_max_rk hrk0 hvt2
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      let m' := Function.update (Function.update (Function.update t.mem
        (rankBase p + pred.val) lvl) (stratBase p + pred.val) cur.val)
        (queueBase p + st.2) pred.val
      have hm'_q_lt : ∀ i < st.2, m' (queueBase p + i) = t.mem (queueBase p + i) := fun i hi => by
        dsimp only [m']
        rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
          Function.update_of_ne (Ne.symm (strat_ne_queue pred.isLt)),
          Function.update_of_ne (Ne.symm (rank_ne_queue pred.isLt))]
      have hm'_rk : ∀ u : Fin inst.game.n, m' (rankBase p + u.val) =
          if u = pred then lvl else t.mem (rankBase p + u.val) := fun u => by
        dsimp only [m']
        rw [Function.update_of_ne (rank_ne_queue u.isLt),
          Function.update_of_ne (rank_ne_strat u.isLt)]
        by_cases hup : u = pred
        · subst hup; rw [Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
            ite_eq_right hup]
      have hm'_st : ∀ u : Fin inst.game.n, m' (stratBase p + u.val) =
          if u = pred then cur.val else t.mem (stratBase p + u.val) := fun u => by
        dsimp only [m']
        rw [Function.update_of_ne (strat_ne_queue u.isLt)]
        by_cases hup : u = pred
        · subst hup; rw [Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
            Function.update_of_ne (Ne.symm (rank_ne_strat pred.isLt)), ite_eq_right hup]
      refine Memory.FramedTriple.pure (hE.enqueue (t' := ⟨m', t.frontier⟩) ht hst2_lt rfl hrk0
        hpred_rk hm'_q_lt (by dsimp only [m']; rw [Function.update_self]) hm'_rk
        (fun u hup => by dsimp only; rw [hm'_st u, ite_eq_right hup])
        (fun u _ => by
          dsimp only [m']
          rw [Function.update_of_ne (deg_ne_queue u.isLt),
            Function.update_of_ne (Ne.symm (strat_ne_deg pred.isLt)),
            Function.update_of_ne (Ne.symm (rank_ne_deg pred.isLt))])
        (fun _ => by
          have hcur_pos : 0 < s.mem (rankBase (pInst inst) + cur.val) := by rw [hcur_rk_eq]; omega
          have hcur_ne : cur ≠ pred := fun h => by
            have hkp := hE.rk_keep cur hcur_pos
            rw [hcur_rk_eq] at hkp; rw [h] at hkp; dsimp only [p] at hrk0; omega
          refine ⟨cur, by dsimp only; rw [hm'_st pred, ite_eq_left rfl], hcur_adj, ?_,
            qh, hqh_lt,
            by dsimp only; rw [hm'_q_lt qh hqh_lt, hE.q_pref qh (Nat.lt_succ_self qh), hcur_q]⟩
          dsimp only
          rw [hm'_rk cur, ite_eq_right hcur_ne, hE.rk_keep cur hcur_pos, hcur_rk_eq])
        (fun h => by rw [hvt2] at h; cases h))
    · rw [ite_eq_right hvt2_tag]
      by_cases hvt3_tag : t.mem (vtypeAddr pred.val) = 3
      · rw [ite_eq_left hvt3_tag]
        have hvt3 : inst.game.vtype pred = .min :=
          (vtype_tag_eq_iff _).2.2.2.1.mp (hvt_eq.symm.trans hvt3_tag)
        have hdg_le := hdeg_le_m hrk0 hvt3
        refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
          (hw.of_le ((Nat.sub_le _ 1).trans (hdg_le.trans (by ssg_omega))))
          (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        by_cases hdg0 : t.mem (degBase p + pred.val) - 1 = 0
        · rw [ite_eq_left hdg0]
          have hdg1 : t.mem (degBase p + pred.val) = 1 :=
            Nat.le_antisymm (Nat.le_of_sub_eq_zero hdg0) (hE.deg_pos pred hvt3 hrk0)
          have hall_in := hpred_min_all_in hrk0 hvt3 hdg1
          have hst2_lt := hst2_lt_of_rk0 hrk0
          have hpred_rk : inst.game.permRank π pred = lvl :=
            permRank_eq_of_mem_permAttr ht (hpred_not_gt hrk0)
              (mem_permAttr_of_min_step hvt3 fun w hw => by
                obtain ⟨j, hj, hqj⟩ := hall_in w hw
                have hw_pos : 0 < t.mem (rankBase p + w.val) :=
                  (hE.rk_pos_iff w).mpr ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hqh_lt), hqj⟩
                have hw_ge : lvl ≤ inst.game.permRank π w := by
                  rw [← hE.rk_sound w hw_pos]; exact hE.rk_ge_lvl w hw_pos
                exact (inst.game.lt_permRank_iff_mem_permAttr π w (Nat.sub_le _ _)).mp (by omega))
          refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
            (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
          refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
            (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
          let m' := Function.update (Function.update (Function.update t.mem
            (degBase p + pred.val) (t.mem (degBase p + pred.val) - 1))
            (rankBase p + pred.val) lvl) (queueBase p + st.2) pred.val
          have hm'_q_lt : ∀ i < st.2, m' (queueBase p + i) = t.mem (queueBase p + i) :=
            fun i hi => by
              dsimp only [m']
              rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
                Function.update_of_ne (Ne.symm (rank_ne_queue pred.isLt)),
                Function.update_of_ne (Ne.symm (deg_ne_queue pred.isLt))]
          refine Memory.FramedTriple.pure (hE.enqueue (t' := ⟨m', t.frontier⟩) ht hst2_lt rfl hrk0
            hpred_rk hm'_q_lt (by dsimp only [m']; rw [Function.update_self])
            (fun u => by
              dsimp only [m']
              rw [Function.update_of_ne (rank_ne_queue u.isLt)]
              by_cases hup : u = pred
              · subst hup; rw [Function.update_self, ite_eq_left rfl]
              · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
                  Function.update_of_ne (rank_ne_deg u.isLt), ite_eq_right hup])
            (fun u _ => by
              dsimp only [m']
              rw [Function.update_of_ne (strat_ne_queue u.isLt),
                Function.update_of_ne (Ne.symm (rank_ne_strat pred.isLt)),
                Function.update_of_ne (strat_ne_deg u.isLt)])
            (fun u hup => by
              dsimp only [m']
              rw [Function.update_of_ne (deg_ne_queue u.isLt),
                Function.update_of_ne (Ne.symm (rank_ne_deg pred.isLt)),
                Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h)))])
            (fun h => by rw [hvt3] at h; cases h)
            (fun _ w' hw' => by
              obtain ⟨j, hj, hqj⟩ := hall_in w' hw'
              have hj2 : j < st.2 := lt_of_lt_of_le hj (Nat.succ_le_of_lt hqh_lt)
              exact ⟨j, hj2, by dsimp only; rw [hm'_q_lt j hj2, hqj]⟩))
        · rw [ite_eq_right hdg0]
          have hdg_gt1 : 1 < t.mem (degBase (pInst inst) + pred.val) :=
            Nat.lt_of_le_of_ne (hE.deg_pos pred hvt3 hrk0) (fun h => hdg0 (by rw [← h]))
          exact Memory.FramedTriple.pure (attrEdgeStep_branch3 hE rfl hvt3 hdg_gt1)
      · rw [ite_eq_right hvt3_tag]
        have hvt_ne2 : inst.game.vtype pred ≠ .max := fun h =>
          hvt2_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.1.mpr h))
        have hvt_ne3 : inst.game.vtype pred ≠ .min := fun h =>
          hvt3_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.2.1.mpr h))
        exact Memory.FramedTriple.pure (hskip (fun u hvt_u _ h => hvt_ne3 (h ▸ hvt_u))
          (fun h => absurd h hvt_ne2))
  · rw [ite_eq_right hrk0]
    exact Memory.FramedTriple.pure (hskip (fun _ _ hrk_u h => hrk0 (h ▸ hrk_u))
      (fun _ => Nat.pos_of_ne_zero hrk0))

private theorem attrPopBody_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hin : InputIntact inst s)
    (hrev : RevCSRIntact inst s) (ht : tLvl ≤ inst.game.r)
    (hinv : AttrQueueInv inst π tLvl qh qt s) (hlt : qh < qt) :
    AttrPopSafe w ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)) s ∧
      let cur : Fin inst.game.n := ⟨s.mem (queueBase (pInst inst) + qh), hinv.q_lt qh hlt⟩
      Memory.FramedTriple w s (attrPopBody ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)))
        (3 + 9 * (revAdj inst.game cur).length)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun st t =>
          st.1 = qh + 1 ∧ AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
          (∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)) ∧
          (∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
            t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)) := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hps : p.start = inst.start.val := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  let cur : Fin inst.game.n := ⟨s.mem (queueBase p + qh), hinv.q_lt qh hlt⟩
  let e0 := s.mem (revOffBase p + cur.val)
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_eq : e1 = e0 + (revAdj inst.game cur).length := hrev.off_succ cur
  have he_le : e0 ≤ e1 := by omega
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hdiff : e1 - e0 = (revAdj inst.game cur).length := by omega
  have hcur_not_prev : ∀ i < qh, s.mem (queueBase p + i) ≠ cur.val := fun i hi h => by
    have := hinv.q_inj i (lt_trans hi hlt) qh hlt h; omega
  have hcur_rk_pos : 0 < s.mem (rankBase p + cur.val) :=
    (hinv.rk_pos_iff cur).mpr ⟨qh, hlt, rfl⟩
  have hcur_rk_eq : s.mem (rankBase p + cur.val) = inst.game.r + 1 - tLvl := by
    have hge := hinv.rk_ge_lvl cur hcur_rk_pos
    have hnotgt : ¬(inst.game.r + 1 - tLvl < s.mem (rankBase p + cur.val)) := fun hgt => by
      obtain ⟨i, hi, heq⟩ := hinv.rk_gt_popped cur hgt
      exact hcur_not_prev i hi heq
    dsimp only [p] at *; omega
  have hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl := by
    rw [← hinv.rk_sound cur hcur_rk_pos, hcur_rk_eq]
  have hedge := Memory.FramedTriple.iterate (w := w) (s := s)
    (d := (p, cur.val, inst.game.r + 1 - tLvl)) (n := e1 - e0) (a₀ := (e0, qt))
    (body := attrEdgeStep) (safe := AttrEdgeSafe) (c := 9)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun st t => AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
      (∀ i < qh + 1, t.mem (queueBase p + i) = s.mem (queueBase p + i)) ∧
      (∀ u : Fin inst.game.n, 0 < s.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = s.mem (rankBase p + u.val)))
    (AttrEdgeInv inst π tLvl qh cur e0 s)
    ⟨by omega, hlt, hinv.qt_le, fun _ _ => rfl, hinv.q_lt, hinv.q_inj, hinv.rk_le,
      hinv.rk_pos_iff, hinv.rk_ge_lvl, hinv.rk_gt_iff, hinv.rk_gt_popped, hinv.rk_sound,
      fun u hvt hrk => by simpa using hinv.deg_eq u hvt hrk, hinv.deg_pos, hinv.max_witness,
      hinv.min_witness, hinv.max_popped_closed, fun _ _ h => by simp at h, fun _ _ => rfl⟩
    (fun d hd st t hE hmod => by
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      have hrev_t : ∀ a, revEdgeBase p ≤ a → a < permBase p → t.mem a = s.mem a := fun a _ h2 =>
        mem_eq_of_modifies_Ico_lt hfr hmod (lt_of_lt_of_le h2 (by ssg_omega))
          (lt_of_lt_of_le h2 (by ssg_omega))
      exact attrEdgeStep_spec ht_base ht_in hrev hrev_t ht rfl hd rfl hcur_not_prev
        hcur_rk_eq hcur_permRank hE)
    (fun st t hE _ => by
      refine ⟨⟨by have := hE.qh_lt; omega, hE.st2_le, hE.q_lt, hE.q_inj, hE.rk_le, hE.rk_pos_iff,
        hE.rk_ge_lvl, hE.rk_gt_iff,
        fun u hgt => by obtain ⟨i, hi, heq⟩ := hE.rk_gt_popped u hgt; exact ⟨i, by omega, heq⟩,
        hE.rk_sound, fun u hvt_u hrk_u => ?_, hE.deg_pos, hE.max_witness, hE.min_witness,
        fun i hi c u hqi hvt_u hc => ?_⟩, hE.q_pref, hE.rk_keep⟩
      · have hdeq := hE.deg_eq u hvt_u hrk_u
        have hcnt_cur : ((List.range (e1 - e0)).map fun j =>
            s.mem (revEdgeBase p + (e0 + j))).count u.val = (inst.game.adj u).count cur :=
          hrev.edge_count cur u
        have hfilt_split : ((inst.game.adj u).filter fun w =>
              decide (¬∃ i < qh, s.mem (queueBase p + i) = w.val)).length =
            ((inst.game.adj u).filter fun w =>
              decide (¬∃ i < qh + 1, t.mem (queueBase p + i) = w.val)).length +
            (inst.game.adj u).count cur := by
          induction (inst.game.adj u) with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter_cons, List.count_cons]
            by_cases hxc : x = cur
            · subst x
              have hnot_s : ¬∃ i < qh, s.mem (queueBase p + i) = cur.val :=
                fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq
              have hyes_t : ∃ i < qh + 1, t.mem (queueBase p + i) = cur.val :=
                ⟨qh, by omega, by dsimp only [p]; exact hE.q_pref qh (by omega)⟩
              rw [decide_eq_true hnot_s, decide_eq_false (not_not.mpr hyes_t), beq_self_eq_true]
              simp only [List.length_cons, eq_self, ↓reduceIte, Bool.false_eq_true]; omega
            · have hiff : (∃ i < qh, s.mem (queueBase p + i) = x.val) ↔
                  (∃ i < qh + 1, t.mem (queueBase p + i) = x.val) := by
                constructor
                · rintro ⟨i, hi, heq⟩
                  exact ⟨i, by omega, by dsimp only [p] at heq ⊢; rw [hE.q_pref i (by omega), heq]⟩
                · rintro ⟨i, hi, heq⟩
                  by_cases hiq : i = qh
                  · subst i; dsimp only [p] at heq; rw [hE.q_pref qh (by omega)] at heq
                    exact absurd (Fin.ext heq.symm) hxc
                  · exact ⟨i, by omega, by
                      dsimp only [p] at heq ⊢; rw [← hE.q_pref i (by omega), heq]⟩
              rw [beq_eq_false_iff_ne.mpr hxc]
              by_cases hex : ∃ i < qh, s.mem (queueBase p + i) = x.val
              · have hex' := hiff.mp hex
                rw [decide_eq_false (not_not.mpr hex), decide_eq_false (not_not.mpr hex')]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
              · have hex' : ¬∃ i < qh + 1, t.mem (queueBase p + i) = x.val :=
                  fun h => hex (hiff.mpr h)
                rw [decide_eq_true hex, decide_eq_true hex']
                simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        dsimp only [p] at hdeq hcnt_cur hfilt_split ⊢; omega
      · by_cases hiq : i = qh
        · subst i
          rw [hE.q_pref qh (by omega)] at hqi
          have hceq : c = cur := Fin.ext hqi.symm
          subst c
          have hcnt_pos : 0 < ((List.range (e1 - e0)).map fun j =>
              s.mem (revEdgeBase p + (e0 + j))).count u.val := by
            rw [hrev.edge_count cur u]; exact List.count_pos_iff.mpr hc
          exact hE.pref_closed u hvt_u (List.count_pos_iff.mp hcnt_pos)
        · exact hE.max_popped_closed i (by omega) c u hqi hvt_u hc)
  have hqh_lt_n : qh < p.n := lt_of_lt_of_le hlt hinv.qt_le
  have hcur_isLt := cur.isLt
  refine ⟨⟨hbase, hqh_lt_n, hinv.qt_le, hinv.q_lt qh hlt, he_le, he1_le_m, hedge.1⟩, ?_⟩
  unfold attrPopBody
  refine (Memory.FramedTriple.call (c₂ := 1 + (1 + 9 * (e1 - e0)))
    (ssg_read_ft hfr (by ssg_omega) rfl) Set.Subset.rfl fun cval t ⟨hc, ht⟩ _ => ?_).mono
      (by dsimp only [cur, p] at hdiff ⊢; omega) fun _ _ h => h
  subst cval; subst t
  refine Memory.FramedTriple.call
    (ssg_read_ft hfr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left cur.isLt _) (by ssg_omega)) rfl)
    Set.Subset.rfl fun v0 t ⟨hv0, ht⟩ _ => ?_
  subst v0; subst t
  refine Memory.FramedTriple.call
    (ssg_read_ft (v := e1) hfr
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left cur.isLt _) 1) (by ssg_omega))
      (by rw [Nat.add_assoc])) Set.Subset.rfl
    fun v1 t ⟨hv1, ht⟩ _ => ?_
  subst v1; subst t
  refine (Memory.FramedTriple.call (c₂ := 0) hedge.2 Set.Subset.rfl
    fun res t hpost _ => ?_).mono (by omega) fun _ _ h => h
  exact Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
    ⟨rfl, hpost.1, hpost.2.1, hpost.2.2⟩

/-- Remaining pop and reverse-edge budget, determined by the popped prefix alone. -/
private def attrPopPot (inst : SSGInstance) (head : ℕ) (t : Memory.State) : ℕ :=
  let p := pInst inst
  3 * (p.n - head) + 9 * ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n =>
    ¬∃ i < head, t.mem (queueBase p + i) = u.val), (revAdj inst.game u).length

private theorem attrPopPot_congr {inst : SSGInstance} {head : ℕ} {s t : Memory.State}
    (h : ∀ i < head, s.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i)) :
    attrPopPot inst head s = attrPopPot inst head t := by
  unfold attrPopPot
  have heq (u : Fin inst.game.n) :
      (∃ i < head, s.mem (queueBase (pInst inst) + i) = u.val) ↔
      (∃ i < head, t.mem (queueBase (pInst inst) + i) = u.val) :=
    ⟨fun ⟨i, hi, hq⟩ => ⟨i, hi, (h i hi).symm.trans hq⟩,
      fun ⟨i, hi, hq⟩ => ⟨i, hi, (h i hi).trans hq⟩⟩
  simp only [heq]

/-- A seeded drain closes its whole attractor, including vertices enqueued during this
drain. Its residual budget pays for later levels without resetting the potential. -/
private theorem drainAttrQueue_spec {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {w tLvl qh qt : ℕ} {t_in : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t_in) (ht_in : InputIntact inst t_in)
    (ht_rev : RevCSRIntact inst t_in) (ht : tLvl ≤ inst.game.r)
    (hinv : AttrQueueInv inst π tLvl qh qt t_in)
    (hseed : if h0 : tLvl = 0 then ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
        0 < t_in.mem (rankBase (pInst inst) + u.val)
      else 0 < t_in.mem (rankBase (pInst inst) +
        (inst.game.randomVertex (π ⟨inst.game.r - tLvl, by omega⟩)).val)) :
    let p := pInst inst
    whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe w (p, p.r + 1 - tLvl) p.n
      (qh, qt) t_in ∧
      ∃ c, Memory.FramedTriple w t_in
        (boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, p.r + 1 - tLvl) p.n (qh, qt))
        c (Set.Ico (rankBase p) (reachBase p)) fun st t =>
          st.1 = st.2 ∧ AttrQueueInv inst π tLvl st.1 st.2 t ∧
          c + attrPopPot inst st.1 t ≤ attrPopPot inst qh t_in ∧
          ∀ u : Fin inst.game.n,
            p.r + 1 - tLvl ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val) := by
  intro p
  have hpn : p.n = inst.game.n := rfl
  have hpr : p.r = inst.game.r := rfl
  have hdrained_complete : ∀ (tLvl : ℕ) (ht : tLvl ≤ p.r) (qt : ℕ) (t : Memory.State),
      AttrQueueInv inst π tLvl qt qt t →
      (if h0 : tLvl = 0 then ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
          0 < t.mem (rankBase p + u.val)
        else 0 < t.mem (rankBase p + (inst.game.randomVertex (π ⟨p.r - tLvl, by omega⟩)).val)) →
      ∀ u : Fin inst.game.n,
        p.r + 1 - tLvl ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val) := by
    intro tLvl ht qt t hq hseed u
    constructor
    · intro hge
      have hmem : u ∈ inst.game.permAttr π (inst.game.r - tLvl) :=
        (inst.game.lt_permRank_iff_mem_permAttr π u (Nat.sub_le _ _)).mp (by omega)
      have hT_ok : ∀ w ∈ inst.game.permTarget π (inst.game.r - tLvl),
          0 < t.mem (rankBase p + w.val) := by
        intro w hw
        rw [inst.game.mem_permTarget_iff] at hw
        rcases hw with hs1 | ⟨j, hj, rfl⟩
        · by_cases h0 : tLvl = 0
          · rw [dite_eq_left h0] at hseed; exact hseed w hs1
          · have hrk := inst.game.permRank_sink1 π hs1
            have := (hq.rk_gt_iff w).mpr (by omega); dsimp only [p]; omega
        · by_cases h0 : tLvl = 0
          · have := j.isLt; omega
          · rw [dite_eq_right h0] at hseed
            by_cases hjeq : j.val = inst.game.r - tLvl
            · have hj' : j = ⟨p.r - tLvl, by omega⟩ := Fin.ext hjeq
              rw [hj']; exact hseed
            · have hrk := inst.game.permRank_randomVertex π j
              have := (hq.rk_gt_iff (inst.game.randomVertex (π j))).mpr (by omega)
              dsimp only [p]; omega
      have hind : ∀ d (w : Fin inst.game.n),
          w ∈ (inst.game.maxAttrStep^[d]) (inst.game.permTarget π (inst.game.r - tLvl)) →
          0 < t.mem (rankBase p + w.val) := by
        intro d
        induction d with
        | zero => intro w hw; exact hT_ok w hw
        | succ d ih =>
          intro w hw
          rw [Function.iterate_succ_apply', inst.game.mem_maxAttrStep_iff] at hw
          rcases hw with hprev | hstep
          · exact ih w hprev
          · cases hvt : inst.game.vtype w with
            | sink0 | sink1 | avg => rw [hvt] at hstep; exact False.elim hstep
            | max =>
              rw [hvt] at hstep
              obtain ⟨z, hz_adj, hz_d⟩ := hstep
              obtain ⟨i, hi, hqi⟩ := (hq.rk_pos_iff z).mp (ih z hz_d)
              exact hq.max_popped_closed i hi z w hqi hvt hz_adj
            | min =>
              rw [hvt] at hstep
              by_contra hnotpos
              have hrk0 : t.mem (rankBase p + w.val) = 0 := by omega
              have hdeq := hq.deg_eq w hvt hrk0
              have hdpos := hq.deg_pos w hvt hrk0
              have hfilt_nil : ((inst.game.adj w).filter fun z =>
                  decide (¬∃ i < qt, t.mem (queueBase p + i) = z.val)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro z hz
                simp only [decide_eq_true_eq, not_not]
                exact (hq.rk_pos_iff z).mp (ih z (hstep z hz))
              rw [hfilt_nil, List.length_nil] at hdeq
              omega
      exact hind inst.game.n u hmem
    · intro hpos
      rw [← hq.rk_sound u hpos]
      exact hq.rk_ge_lvl u hpos
  have hwh := framedTriple_boundedWhile_potential (w := w) (d := (p, p.r + 1 - tLvl))
    (guard := fun _ st => st.1 < st.2) (body := attrPopBody) (safe := AttrPopSafe)
    (S := Set.Ico (rankBase p) (reachBase p)) (N := p.n) (a₀ := (qh, qt))
    (inv := fun st t => ssgBaseSafe w p t ∧ InputIntact inst t ∧ RevCSRIntact inst t ∧
      AttrQueueInv inst π tLvl st.1 st.2 t ∧
      ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = t_in.mem (rankBase p + u.val))
    (rank := fun st _ => p.n - st.1)
    (pot := fun st t => attrPopPot inst st.1 t)
    (fun st t ⟨hb, hi, hr, hq, hkeep⟩ hg => by
      obtain ⟨hsafe, hft⟩ := attrPopBody_spec hb hi hr ht hq hg
      let cur : Fin inst.game.n := ⟨t.mem (queueBase p + st.1), hq.q_lt st.1 hg⟩
      refine ⟨hsafe, 3 + 9 * (revAdj inst.game cur).length, ?_⟩
      refine (framedTriple_and_modifies hft).mono le_rfl
        fun st' t' ⟨hmod', hst1', hq', hq_same, hrk_same⟩ => ?_
      have hb' := ssgBaseSafe_of_modifies hb hmod'
      have hi' := hi.of_modifies_Ico hb.2.2.2.2 hmod' (by ssg_omega)
      have hr' := hr.of_modifies_Ico hb.2.2.2.2 hmod' (by ssg_omega)
      have hkeep' : ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase p + u.val) →
          t'.mem (rankBase p + u.val) = t_in.mem (rankBase p + u.val) := fun u hpos => by
        have hprev := hkeep u hpos
        rw [hrk_same u (hprev ▸ hpos), hprev]
      let U : Finset (Fin inst.game.n) := Finset.univ.filter fun u =>
        ¬∃ i < st.1, t.mem (queueBase p + i) = u.val
      let U' : Finset (Fin inst.game.n) := Finset.univ.filter fun u =>
        ¬∃ i < st'.1, t'.mem (queueBase p + i) = u.val
      have hU_eq : U = insert cur U' := by
        ext u
        simp only [U, U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          hst1']
        constructor
        · intro hnot
          by_cases huc : u = cur
          · exact Or.inl huc
          · refine Or.inr fun ⟨i, hi, heq⟩ => ?_
            by_cases hi1 : i = st.1
            · subst i; rw [hq_same st.1 (by omega)] at heq; exact huc (Fin.ext heq.symm)
            · exact hnot ⟨i, by omega, by rw [← hq_same i (by omega), heq]⟩
        · rintro (rfl | hnot') ⟨i, hi, heq⟩
          · have := hq.q_inj i (lt_trans hi hg) st.1 hg heq; omega
          · exact hnot' ⟨i, by omega, by rw [hq_same i (by omega), heq]⟩
      have hcur_not : cur ∉ U' := by
        simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, hst1', not_not]
        exact ⟨st.1, by omega, hq_same st.1 (by omega)⟩
      have hsum_drop : (∑ u ∈ U, (revAdj inst.game u).length) =
          (revAdj inst.game cur).length + ∑ u ∈ U', (revAdj inst.game u).length := by
        rw [hU_eq, Finset.sum_insert hcur_not]
      have hst1_lt : st.1 < p.n := lt_of_lt_of_le hg hq.qt_le
      refine ⟨⟨hb', hi', hr', hst1'.symm ▸ hq', hkeep'⟩, by omega, ?_⟩
      change 3 + 9 * (revAdj inst.game cur).length +
          (3 * (p.n - st'.1) + 9 * ∑ u ∈ U', (revAdj inst.game u).length) ≤
        3 * (p.n - st.1) + 9 * ∑ u ∈ U, (revAdj inst.game u).length
      rw [hsum_drop, hst1']; omega)
    (fun st t ⟨_, _, _, hq, _⟩ hr0 => by have := hq.qt_le; omega)
    ⟨ht_base, ht_in, ht_rev, hinv, fun _ _ => rfl⟩ (by omega)
  obtain ⟨hsafe, c, hcost⟩ := hwh
  refine ⟨hsafe, c, hcost.mono le_rfl ?_⟩
  rintro st t ⟨⟨_, _, _, hq, hkeep⟩, hng, hpot⟩
  have heq : st.1 = st.2 := by have := hq.qh_le; omega
  refine ⟨heq, hq, hpot, ?_⟩
  rw [heq] at hq
  apply hdrained_complete tLvl ht st.2 t hq
  by_cases h0 : tLvl = 0
  · rw [dite_eq_left h0] at hseed ⊢
    intro u hu
    rw [hkeep u (hseed u hu)]
    exact hseed u hu
  · rw [dite_eq_right h0] at hseed ⊢
    rw [hkeep _ hseed]
    exact hseed

/-- Across all levels the queue work costs at most `3 n + 9 m`. Initializing the
scratch cells, seeding the terminal vertices and stepping through the permutation give
a linear total bound while retaining the rank, strategy and frame postconditions. -/
theorem runNestedAttrBFS_amortized_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hrand : RandListIntact inst s₀) (hrev : RevCSRIntact inst s₀) (hperm : PermIntact inst l s₀) :
    RunAttrBFSSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runNestedAttrBFS (pInst inst))
        (11 * inst.game.n + 9 * inst.game.m + 5 * (inst.game.r + 1))
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t => AttrResultIntact inst (permOfList hperm.1) t := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hps : p.start = inst.start.val := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  let π := permOfList hperm.1
  -- Step 1: `iterate attrResetStep p p.n 0`
  have hReset := Memory.FramedTriple.iterate (w := w) (s := s₀) (d := p) (n := p.n)
    (a₀ := 0) (body := attrResetStep) (safe := AttrResetSafe) (c := 5)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun _ t =>
      (∀ u : Fin inst.game.n, t.mem (rankBase p + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, t.mem (degBase p + u.val) = (inst.game.adj u).length))
    (fun k idx t => idx = k ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (rankBase p + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (degBase p + u.val) = (inst.game.adj u).length))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hrk, hdg⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      have hs0 : t.mem (offAddr p k) = ssgOffset inst.game k := ht_in.off ⟨k, by omega⟩
      have hs1 : t.mem (offAddr p (k + 1)) = ssgOffset inst.game (k + 1) :=
        ht_in.off ⟨k + 1, by omega⟩
      have hdiff : ssgOffset inst.game (k + 1) - ssgOffset inst.game k =
          (inst.game.adj ⟨k, hk⟩).length := by rw [ssgOffset_succ inst.game hk]; omega
      have hle_m : (inst.game.adj ⟨k, hk⟩).length ≤ p.m := by
        have := ssgOffset_le_m (G := inst.game) (u := k + 1) hk
        rw [ssgOffset_succ inst.game hk] at this; omega
      refine ⟨⟨ht_base, hk, by rw [hs0, hs1]; exact ssgOffset_mono (by omega)⟩, ?_⟩
      unfold attrResetStep
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by rw [hs0, hs1, hdiff]; ssg_omega))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun u hu => ?_, fun u hu => ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by have := u.isLt; ssg_omega),
          Function.update_of_ne (by have := u.isLt; ssg_omega)]
        by_cases huk : u.val = k
        · rw [huk, Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hrk u (by omega)
      · dsimp only
        by_cases huk : u.val = k
        · rw [huk, Function.update_self, hs0, hs1, hdiff]
          exact congrArg (fun x => (inst.game.adj x).length) (Fin.ext huk.symm)
        · have := u.isLt
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega),
            Function.update_of_ne (by ssg_omega)]
          exact hdg u (by omega))
    (fun _ t ⟨_, hrk, hdg⟩ _ => ⟨fun u => hrk u u.isLt, fun u => hdg u u.isLt⟩)
  -- Step 2: `iterate attrLevelStep p (p.r + 1) (0, 0, 0)`
  let s1 := runState s₀ (iterate attrResetStep p p.n 0)
  have hs1_base : ssgBaseSafe w p s1 :=
    ssgBaseSafe_of_modifies hbase (framedTriple_iff_realization.mp hReset.2).2.2.1
  have hfr1 : memEnd p ≤ s1.frontier := hs1_base.2.2.2.2
  have hs1_in : InputIntact inst s1 :=
    hin.of_modifies_Ico hfr (framedTriple_iff_realization.mp hReset.2).2.2.1 (by ssg_omega)
  have hs1_rand : RandListIntact inst s1 :=
    hrand.of_modifies_Ico hfr (framedTriple_iff_realization.mp hReset.2).2.2.1 (by ssg_omega)
  have hs1_rev : RevCSRIntact inst s1 :=
    hrev.of_modifies_Ico hfr (framedTriple_iff_realization.mp hReset.2).2.2.1 (by ssg_omega)
  have hs1_perm : PermIntact inst l s1 :=
    hperm.of_modifies_Ico hfr (framedTriple_iff_realization.mp hReset.2).2.2.1 le_rfl
  have hs1_post := (framedTriple_iff_realization.mp hReset.2).2.2.2
  let budget (level : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) :=
    attrPopPot inst st.2.1 t + if level = 0 then 3 * p.n else 0
  let lvlInv : ℕ → (ℕ × ℕ × ℕ) → Memory.State → Prop := fun tLvl st t =>
    st.1 = tLvl ∧ st.2.1 = st.2.2 ∧
      (if tLvl = 0 then
        st.2.1 = 0 ∧
        (∀ u : Fin inst.game.n, t.mem (rankBase p + u.val) = 0) ∧
        (∀ u : Fin inst.game.n, t.mem (degBase p + u.val) = (inst.game.adj u).length)
      else
        AttrQueueInv inst π (tLvl - 1) st.2.1 st.2.2 t ∧
        ∀ u : Fin inst.game.n,
          p.r + 1 - (tLvl - 1) ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val))
  have hLvls := Memory.FramedTriple.iterate_state_potential
    (w := w) (s := s1) (d := p) (n := p.r + 1) (B := 5)
    (a₀ := (0, 0, 0)) (body := attrLevelStep) (safe := AttrLevelSafe)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun st t => AttrQueueInv inst π p.r st.2.1 st.2.2 t ∧ st.2.1 = st.2.2 ∧
      ∀ u : Fin inst.game.n, 1 ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val))
    budget lvlInv
    ⟨rfl, rfl, by rw [ite_eq_left rfl]; exact ⟨rfl, hs1_post.1, hs1_post.2⟩⟩
    (fun tLvl ht st t ⟨hst1, hq_eq, hbody⟩ hmod => by
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs1_in.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_rand := hs1_rand.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_rev := hs1_rev.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_perm := hs1_perm.of_modifies_Ico hfr1 hmod le_rfl
      rcases st with ⟨t0, qh, qt⟩
      dsimp only at hst1 hq_eq hbody
      subst t0; subst hq_eq
      by_cases ht0 : tLvl = 0
      · subst ht0
        simp only [ite_true] at hbody
        obtain ⟨hqh0, hrk0, hdg0⟩ := hbody
        subst hqh0
        let prefS1 : ℕ → List (Fin inst.game.n) := fun k =>
          ((List.finRange inst.game.n).take k).filter fun u => inst.game.vtype u == .sink1
        have hps1_len : ∀ k ≤ p.n, (prefS1 k).length ≤ k := fun k hk => by
          have h1 := List.length_filter_le (fun u : Fin inst.game.n => inst.game.vtype u == .sink1)
            ((List.finRange inst.game.n).take k)
          have h2 : ((List.finRange inst.game.n).take k).length ≤ k := by simp
          exact h1.trans h2
        have hps1_succ : ∀ k (hk : k < inst.game.n),
            prefS1 (k + 1) =
              if inst.game.vtype ⟨k, hk⟩ == .sink1 then prefS1 k ++ [⟨k, hk⟩] else prefS1 k := by
          intro k hk
          have htake : (List.finRange inst.game.n).take (k + 1) =
              (List.finRange inst.game.n).take k ++ [⟨k, hk⟩] := by
            rw [List.take_add_one,
              List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
            simp [List.getElem_finRange]
          simp only [prefS1, htake, List.filter_append, List.filter_cons, List.filter_nil]
          split_ifs <;> simp
        have hSeed := Memory.FramedTriple.iterate (w := w) (s := t) (d := p) (n := p.n)
          (a₀ := (0, 0)) (body := seedSink1Step) (safe := SeedSink1Safe) (c := 3)
          (S := Set.Ico (rankBase p) (reachBase p))
          (Q := fun res t' => AttrQueueInv inst π 0 0 res.2 t' ∧
            ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 → 0 < t'.mem (rankBase p + u.val))
          (fun k res t' => res = (k, (prefS1 k).length) ∧
            (∀ j (hj : j < (prefS1 k).length), t'.mem (queueBase p + j) = ((prefS1 k)[j]'hj).val) ∧
            (∀ u : Fin inst.game.n, t'.mem (rankBase p + u.val) =
              if u.val < k ∧ inst.game.vtype u = .sink1 then p.r + 1 else 0) ∧
            (∀ u : Fin inst.game.n, t'.mem (degBase p + u.val) = (inst.game.adj u).length))
          ⟨by simp [prefS1], fun _ h => by simp [prefS1] at h,
            fun u => by simp [hrk0 u], hdg0⟩
          (fun k hk res t' ⟨hres, hq_s, hrk_s, hdg_s⟩ hmod' => by
            subst hres
            have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
            have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
            have ht'_in := ht_in.of_modifies_Ico hfr_t hmod' (by ssg_omega)
            have hlen_le : (prefS1 k).length ≤ p.n :=
              le_trans (hps1_len k (Nat.le_of_lt hk)) (Nat.le_of_lt hk)
            have hlen_lt : (prefS1 k).length < p.n :=
              lt_of_le_of_lt (hps1_len k (Nat.le_of_lt hk)) hk
            have hvt : t'.mem (vtypeAddr k) = (inst.game.vtype ⟨k, hk⟩).tag := ht'_in.vtype ⟨k, hk⟩
            refine ⟨⟨ht'_base, hk, hlen_le⟩, ?_⟩
            unfold seedSink1Step
            refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
            by_cases h1 : t'.mem (vtypeAddr k) = 1
            · rw [ite_eq_left h1]
              refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
                (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
              refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
                (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
              have hs1 : inst.game.vtype ⟨k, hk⟩ = .sink1 :=
                (vtype_tag_eq_iff _).2.1.mp (hvt.symm.trans h1)
              have hbeq : (inst.game.vtype ⟨k, hk⟩ == .sink1) = true := by simp [hs1]
              have hs := hps1_succ k hk; rw [ite_eq_left hbeq] at hs
              refine Memory.FramedTriple.pure ⟨by rw [hs, List.length_append]; simp,
                fun j hj => ?_, fun u => ?_, fun u => ?_⟩
              · dsimp only
                by_cases hlast : j = (prefS1 k).length
                · subst hlast; simp [hs]
                · rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
                  have hj' : j < (prefS1 k).length := by
                    rw [hs, List.length_append] at hj; simp at hj; omega
                  rw [hq_s j hj']; simp [hs, List.getElem_append_left hj']
              · dsimp only
                rw [Function.update_of_ne (by have := u.isLt; ssg_omega)]
                by_cases huk : u.val = k
                · have huf : u = ⟨k, hk⟩ := Fin.ext huk
                  rw [huk, Function.update_self, huf, hs1]; rw [ite_eq_left ⟨by omega, rfl⟩]
                · rw [Function.update_of_ne (by omega), hrk_s u]
                  by_cases hu_lt : u.val < k
                  · by_cases hvs : inst.game.vtype u = .sink1
                    · rw [ite_eq_left ⟨hu_lt, hvs⟩, ite_eq_left ⟨by omega, hvs⟩]
                    · rw [ite_eq_right (fun h => hvs h.2), ite_eq_right (fun h => hvs h.2)]
                  · rw [ite_eq_right (fun h => hu_lt h.1), ite_eq_right (fun h => by omega)]
              · dsimp only
                rw [Function.update_of_ne (by have := u.isLt; ssg_omega),
                  Function.update_of_ne (by have := u.isLt; ssg_omega)]
                exact hdg_s u
            · rw [ite_eq_right h1]
              have hns1 : inst.game.vtype ⟨k, hk⟩ ≠ .sink1 := fun h =>
                h1 (hvt.trans ((vtype_tag_eq_iff _).2.1.mpr h))
              have hbeq : ¬((inst.game.vtype ⟨k, hk⟩ == .sink1) = true) := by simp [hns1]
              have hs := hps1_succ k hk; rw [ite_eq_right hbeq] at hs
              refine Memory.FramedTriple.pure ⟨by rw [hs], fun j hj => ?_, fun u => ?_, hdg_s⟩
              · have hj' : j < (prefS1 k).length := by rwa [hs] at hj
                rw [hq_s j hj']; congr 1; simp [hs]
              · rw [hrk_s u]
                by_cases hu_lt : u.val < k
                · by_cases hvs : inst.game.vtype u = .sink1
                  · rw [ite_eq_left ⟨hu_lt, hvs⟩, ite_eq_left ⟨by omega, hvs⟩]
                  · rw [ite_eq_right (fun h => hvs h.2), ite_eq_right (fun h => hvs h.2)]
                · rw [ite_eq_right (fun h => hu_lt h.1), ite_eq_right fun ⟨hlt, hvt_u⟩ => by
                    have huk : u = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                    exact hns1 (huk ▸ hvt_u)])
          (fun res t' ⟨hres, hq_s, hrk_s, hdg_s⟩ _ => by
            have hres2 : res.2 = (prefS1 p.n).length := congrArg Prod.snd hres
            have hnd : (prefS1 p.n).Nodup :=
              (List.nodup_finRange inst.game.n).take.filter _
            have hmem_ps1 : ∀ u : Fin inst.game.n, u ∈ prefS1 p.n ↔ inst.game.vtype u = .sink1 := by
              intro u
              have htake : (List.finRange inst.game.n).take p.n = List.finRange inst.game.n :=
                List.take_of_length_le (by simp [hpn])
              simp [prefS1, htake, List.mem_finRange]
            refine ⟨⟨Nat.zero_le _, by rw [hres2]; exact hps1_len p.n le_rfl,
              fun i hi => by rw [hq_s i (by omega)]; exact ((prefS1 p.n)[i]'(by omega)).isLt,
              fun i hi j hj heq => by
                rw [hq_s i (by omega), hq_s j (by omega)] at heq
                exact (List.Nodup.getElem_inj_iff hnd).mp (Fin.ext heq),
              fun u => by rw [hrk_s u]; split_ifs <;> omega,
              fun u => by
                rw [hrk_s u]
                constructor
                · intro hpos
                  have hs1 : inst.game.vtype u = .sink1 := by
                    by_contra h; rw [ite_eq_right (by intro h'; exact h h'.2)] at hpos; omega
                  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem_ps1 u).mpr hs1)
                  exact ⟨i, by omega, by rw [hq_s i hi, hget]⟩
                · rintro ⟨i, hi, heq⟩
                  have hmem : (prefS1 p.n)[i]'(by omega) ∈ prefS1 p.n := List.getElem_mem _
                  have hs1 : inst.game.vtype ((prefS1 p.n)[i]'(by omega)) = .sink1 :=
                    (hmem_ps1 _).mp hmem
                  have hu_eq : u = (prefS1 p.n)[i]'(by omega) :=
                    Fin.ext (by rw [← heq, hq_s i (by omega)])
                  rw [hu_eq, ite_eq_left ⟨((prefS1 p.n)[i]'(by omega)).isLt, hs1⟩]; omega,
              fun u hpos => by rw [hrk_s u] at hpos ⊢; split_ifs at hpos ⊢ <;> omega,
              fun u => by
                rw [hrk_s u]
                have hle := inst.game.permRank_le π u
                constructor
                · intro h; split_ifs at h <;> omega
                · intro h; omega,
              fun u hgt => by rw [hrk_s u] at hgt; split_ifs at hgt <;> omega,
              fun u hpos => by
                rw [hrk_s u] at hpos ⊢
                split_ifs at hpos ⊢ with hc
                · exact (inst.game.permRank_sink1 π hc.2).symm
                · omega,
              fun u _ _ => by rw [hdg_s u]; simp,
              fun u _ _ => by
                rw [hdg_s u]
                exact List.length_pos_iff.mpr (inst.game.adj_ne_nil u),
              fun i hi u hqi hmax => by
                have hu_eq : u = (prefS1 p.n)[i]'(by omega) :=
                  Fin.ext (by rw [← hqi, hq_s i (by omega)])
                rw [hu_eq, (hmem_ps1 _).mp (List.getElem_mem _)] at hmax
                exact absurd hmax (by decide),
              fun i hi u hqi hmin => by
                have hu_eq : u = (prefS1 p.n)[i]'(by omega) :=
                  Fin.ext (by rw [← hqi, hq_s i (by omega)])
                rw [hu_eq, (hmem_ps1 _).mp (List.getElem_mem _)] at hmin
                exact absurd hmin (by decide),
              fun _ hi => by omega⟩,
              fun u hs1 => by rw [hrk_s u, ite_eq_left ⟨u.isLt, hs1⟩]; omega⟩)
        let s_sd := runState t (iterate seedSink1Step p p.n (0, 0))
        let r_sd := runRes t (iterate seedSink1Step p p.n (0, 0))
        have hsd_mod := (framedTriple_iff_realization.mp hSeed.2).2.2.1
        have hsd_post := (framedTriple_iff_realization.mp hSeed.2).2.2.2
        have hsd_base := ssgBaseSafe_of_modifies ht_base hsd_mod
        have hsd_in := ht_in.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
        have hsd_rev := ht_rev.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
        obtain ⟨hSafe, c, hDr⟩ := drainAttrQueue_spec hsd_base hsd_in hsd_rev (Nat.zero_le _)
          hsd_post.1 (by rw [dite_eq_left rfl]; exact hsd_post.2)
        have hbudget : attrPopPot inst 0 s_sd = attrPopPot inst 0 t :=
          attrPopPot_congr (fun _ h => by omega)
        refine ⟨⟨ht_base, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by
          dsimp only; rw [ite_eq_left rfl]; exact ⟨hSeed.1, hSafe⟩⟩, 1 + (3 * p.n + c), ?_⟩
        unfold attrLevelStep
        refine (Memory.FramedTriple.call (c₂ := 3 * p.n + c)
          (ssg_read0_ft hfr_t) Set.Subset.rfl fun _ t' ht' _ => ?_).mono (by omega) fun _ _ h => h
        subst t'
        rw [ite_eq_left rfl]
        refine Memory.FramedTriple.seq (k := fun seeded => do
          let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, p.r + 1 - 0) p.n
            (0, seeded.2)
          pure (0 + 1, drained.1, drained.2)) hSeed.2 Set.Subset.rfl ?_
        refine (Memory.FramedTriple.call (c₂ := 0) hDr Set.Subset.rfl
          fun drained t'' ⟨hd_eq, hq_fin, hpot, hcomplete⟩ _ => ?_).mono (by omega) fun _ _ h => h
        rcases drained with ⟨d1, d2⟩
        dsimp only at hd_eq hq_fin hpot ⊢
        subst d2
        rw [hbudget] at hpot
        refine Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
          ⟨⟨rfl, rfl, ?_⟩, ?_⟩
        · rw [ite_eq_right (by omega : ¬(0 + 1 = 0))]
          exact ⟨hq_fin, hcomplete⟩
        · change 1 + (3 * p.n + c) + (attrPopPot inst d1 t'' + 0) ≤
            attrPopPot inst 0 t + 3 * p.n + 5
          omega
      · simp only [ite_eq_right ht0] at hbody
        obtain ⟨hq_prev, hcomp_prev⟩ := hbody
        let kIdx : Fin inst.game.r := ⟨p.r - tLvl, by omega⟩
        let piVal : ℕ := (π kIdx).val
        let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
        have hpi_eq : t.mem (permBase p + (p.r - tLvl)) = piVal := by
          rw [ht_perm.2 (p.r - tLvl) (by omega)]; rfl
        have ha_eq : t.mem (randBase p + piVal) = aVert.val := ht_rand (π kIdx)
        have ha_rk_val : inst.game.permRank π aVert = p.r + 1 - tLvl := by
          have := inst.game.permRank_randomVertex π kIdx
          dsimp only [aVert, kIdx] at this ⊢; omega
        have ha_not_prev : ¬(p.r + 1 - (tLvl - 1) ≤ inst.game.permRank π aVert) := by omega
        have ha_rk0 : t.mem (rankBase p + aVert.val) = 0 := by
          have := (hcomp_prev aVert).not.mp ha_not_prev; dsimp only [p] at *; omega
        have ha_not_q : ∀ i < qh, t.mem (queueBase p + i) ≠ aVert.val := fun i hi heq => by
          have := (hq_prev.rk_pos_iff aVert).mpr ⟨i, hi, heq⟩; dsimp only [p] at ha_rk0; omega
        have hqh_lt_n : qh < inst.game.n := by
          by_contra hge
          have hqh_eq : qh = inst.game.n := by have := hq_prev.qt_le; omega
          let f : Fin inst.game.n → Fin inst.game.n := fun i =>
            ⟨t.mem (queueBase p + i.val), hq_prev.q_lt i.val (by omega)⟩
          have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp fun i j hij =>
            Fin.ext (hq_prev.q_inj i.val (by omega) j.val (by omega) (congrArg Fin.val hij))
          obtain ⟨i, hi⟩ := hf_surj aVert
          exact ha_not_q i.val (by omega) (congrArg Fin.val hi)
        let lvl := p.r + 1 - tLvl
        let s_sd := writeMem (writeMem t (rankBase p + aVert.val) lvl) (queueBase p + qh) aVert.val
        have hsd_base : ssgBaseSafe w p s_sd := ht_base
        have hsd_mod : Memory.Modifies (Set.Ico (rankBase p) (reachBase p)) t s_sd := by
          refine ⟨le_rfl, fun x hx hnot => ?_⟩
          dsimp only [s_sd, writeMem]
          have h1 : x ≠ queueBase p + qh := fun h =>
            hnot (h ▸ Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩)
          have h2 : x ≠ rankBase p + aVert.val := fun h =>
            hnot (h ▸ Set.mem_Ico.mpr ⟨by ssg_omega, by have := aVert.isLt; ssg_omega⟩)
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
        have hsd_in := ht_in.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
        have hsd_rev := ht_rev.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
        have hsd_inv : AttrQueueInv inst π tLvl qh (qh + 1) s_sd := by
          have ha_avg : inst.game.vtype aVert = .avg := inst.game.vtype_randomVertex (π kIdx)
          have hq_cur : AttrQueueInv inst π tLvl qh qh t :=
            ⟨hq_prev.qh_le, hq_prev.qt_le, hq_prev.q_lt, hq_prev.q_inj, hq_prev.rk_le,
              hq_prev.rk_pos_iff,
              fun u hpos => by have := hq_prev.rk_ge_lvl u hpos; dsimp only [p] at *; omega,
              fun u => by
                have hcomp := hcomp_prev u
                have hstep_eq : p.r + 1 - (tLvl - 1) = p.r + 1 - tLvl + 1 := by omega
                rw [hstep_eq] at hcomp
                dsimp only [p] at hcomp
                exact ⟨fun hgt => by have := hcomp.mpr (by omega); omega,
                  fun hgt => by
                    have hpos := hcomp.mp (by omega)
                    rw [hq_prev.rk_sound u hpos]; exact hgt⟩,
              fun u hgt => (hq_prev.rk_pos_iff u).mp (by omega),
              hq_prev.rk_sound, hq_prev.deg_eq, hq_prev.deg_pos, hq_prev.max_witness,
              hq_prev.min_witness, hq_prev.max_popped_closed⟩
          exact hq_cur.enqueue (by omega) hqh_lt_n ha_rk0 ha_rk_val
            (fun i hi => by
              dsimp only [s_sd, writeMem]
              rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
                Function.update_of_ne (Ne.symm (rank_ne_queue aVert.isLt))])
            (by dsimp only [s_sd, writeMem]; rw [Function.update_self])
            (fun u => by
              dsimp only [s_sd, writeMem]
              rw [Function.update_of_ne (rank_ne_queue u.isLt)]
              by_cases hua : u = aVert
              · subst hua; rw [Function.update_self, ite_eq_left rfl]
              · rw [Function.update_of_ne (fun h => hua (Fin.ext (Nat.add_left_cancel h))),
                  ite_eq_right hua])
            (fun u _ => by
              dsimp only [s_sd, writeMem]
              rw [Function.update_of_ne (strat_ne_queue u.isLt),
                Function.update_of_ne (Ne.symm (rank_ne_strat aVert.isLt))])
            (fun u _ => by
              dsimp only [s_sd, writeMem]
              rw [Function.update_of_ne (deg_ne_queue u.isLt),
                Function.update_of_ne (Ne.symm (rank_ne_deg aVert.isLt))])
            (fun h => by rw [ha_avg] at h; cases h)
            (fun h => by rw [ha_avg] at h; cases h)
        have ha_pos : 0 < s_sd.mem (rankBase p + aVert.val) := by
          dsimp only [s_sd, writeMem]
          rw [Function.update_of_ne (by have := aVert.isLt; ssg_omega), Function.update_self]
          omega
        obtain ⟨hSafe, c, hDr⟩ := drainAttrQueue_spec hsd_base hsd_in hsd_rev (by omega)
          hsd_inv (by rw [dite_eq_right ht0]; exact ha_pos)
        have hbudget : attrPopPot inst qh s_sd = attrPopPot inst qh t := by
          apply attrPopPot_congr
          intro i hi
          dsimp only [s_sd, writeMem]
          rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
            Function.update_of_ne (Ne.symm (rank_ne_queue aVert.isLt))]
        refine ⟨⟨ht_base, by dsimp only; omega, hq_prev.qt_le, hq_prev.qt_le, by
          dsimp only; rw [ite_eq_right ht0, hpi_eq, ha_eq]
          exact ⟨(π kIdx).isLt, aVert.isLt, hqh_lt_n, hSafe⟩⟩, 5 + c, ?_⟩
        unfold attrLevelStep
        refine (Memory.FramedTriple.call (c₂ := 1 + (1 + (1 + (1 + c))))
          (ssg_read0_ft hfr_t) Set.Subset.rfl fun _ t' ht' _ => ?_).mono (by omega) fun _ _ h => h
        subst t'
        rw [ite_eq_right ht0]
        refine Memory.FramedTriple.call (ssg_read_ft hfr_t (by ssg_omega) hpi_eq) Set.Subset.rfl
          fun piv t' ⟨hpiv, ht'⟩ _ => ?_
        subst piv; subst t'
        refine Memory.FramedTriple.call
          (ssg_read_ft hfr_t (by have := (π kIdx).isLt; ssg_omega) ha_eq) Set.Subset.rfl
          fun av t' ⟨hav, ht'⟩ _ => ?_
        subst av; subst t'
        refine Memory.FramedTriple.call
          (ssg_write_ft hw hfr_t (by have := aVert.isLt; ssg_omega) (by ssg_omega)
            (Set.mem_Ico.mpr ⟨by ssg_omega, by have := aVert.isLt; ssg_omega⟩))
          Set.Subset.rfl fun _ t' ht' _ => ?_
        subst t'
        refine Memory.FramedTriple.call
          (ssg_write_ft hw hfr_t (by ssg_omega) (by have := aVert.isLt; ssg_omega)
            (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
          Set.Subset.rfl fun _ t' ht' _ => ?_
        subst t'
        refine (Memory.FramedTriple.call (c₂ := 0) hDr Set.Subset.rfl
          fun drained t'' ⟨hd_eq, hq_fin, hpot, hcomplete⟩ _ => ?_).mono (by omega) fun _ _ h => h
        rcases drained with ⟨d1, d2⟩
        dsimp only at hd_eq hq_fin hpot ⊢
        subst d2
        rw [hbudget] at hpot
        refine Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
          ⟨⟨rfl, rfl, ?_⟩, ?_⟩
        · rw [ite_eq_right (by omega : ¬(tLvl + 1 = 0)), Nat.add_sub_cancel]
          exact ⟨hq_fin, hcomplete⟩
        · simp only [budget, ite_eq_right ht0, ite_eq_right (Nat.succ_ne_zero tLvl)]
          omega)
    (fun st t ⟨_, hq_eq, hbody⟩ _ => by
      rw [ite_eq_right (by omega : ¬(p.r + 1 = 0))] at hbody
      have hsub : p.r + 1 - 1 = p.r := by omega
      have hsub1 : p.r + 1 - p.r = 1 := by omega
      rw [hsub, hsub1] at hbody
      exact ⟨hbody.1, hq_eq, hbody.2⟩)
  have hFinal : ∀ (st : ℕ × ℕ × ℕ) (t : Memory.State),
      (AttrQueueInv inst π p.r st.2.1 st.2.2 t ∧ st.2.1 = st.2.2 ∧
        ∀ u : Fin inst.game.n, 1 ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val)) →
      AttrResultIntact inst π t := by
    rintro ⟨_, qh, qt⟩ t ⟨hq, hq_eq, hcomp⟩
    dsimp only at hq hq_eq
    subst qt
    have hrk_all : ∀ u : Fin inst.game.n, t.mem (rankBase p + u.val) = inst.game.permRank π u := by
      intro u
      by_cases hpos : 0 < t.mem (rankBase p + u.val)
      · exact hq.rk_sound u hpos
      · have h0 : t.mem (rankBase p + u.val) = 0 := by omega
        have hnot1 : ¬(1 ≤ inst.game.permRank π u) := fun h => hpos ((hcomp u).mp h)
        omega
    let ord : Fin inst.game.n → ℕ := fun u =>
      if h : ∃ i < qh, t.mem (queueBase p + i) = u.val then Nat.find h else inst.game.n
    have hord_eq : ∀ i (hi : i < qh) (u : Fin inst.game.n),
        t.mem (queueBase p + i) = u.val → ord u = i := fun i hi u hqi => by
      have hex : ∃ j < qh, t.mem (queueBase p + j) = u.val := ⟨i, hi, hqi⟩
      dsimp only [ord]
      rw [dite_eq_left hex]
      have hspec := Nat.find_spec hex
      exact hq.q_inj _ hspec.1 i hi (hspec.2.trans hqi.symm)
    let σ : Fin inst.game.n → Fin inst.game.n := fun u =>
      if h : inst.game.vtype u = .max ∧ 0 < inst.game.permRank π u then
        have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact h.2
        have hex := (hq.rk_pos_iff u).mp hpos
        ⟨t.mem (stratBase p + u.val), by
          obtain ⟨w, hsw, _, _, _, _, _⟩ :=
            hq.max_witness (Nat.find hex) (Nat.find_spec hex).1 u (Nat.find_spec hex).2 h.1
          rw [hsw]; exact w.isLt⟩
      else
        (inst.game.adj u).head (inst.game.adj_ne_nil u)
    refine ⟨hrk_all, σ, ord, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u _
      dsimp only [σ]
      split_ifs with h
      · have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact h.2
        have hex := (hq.rk_pos_iff u).mp hpos
        obtain ⟨w, hsw, hwa, _, _, _, _⟩ :=
          hq.max_witness (Nat.find hex) (Nat.find_spec hex).1 u (Nat.find_spec hex).2 h.1
        convert hwa using 1
        exact Fin.ext hsw
      · exact List.head_mem (inst.game.adj_ne_nil u)
    · intro u hmax hrk
      have hc : inst.game.vtype u = .max ∧ 0 < inst.game.permRank π u := ⟨hmax, hrk⟩
      have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact hrk
      have hex := (hq.rk_pos_iff u).mp hpos
      let i := Nat.find hex
      have hi := Nat.find_spec hex
      obtain ⟨w, hsw, _, hrw, j, hj, hqj⟩ := hq.max_witness i hi.1 u hi.2 hmax
      have hσ_eq : σ u = w := by dsimp only [σ]; rw [dite_eq_left hc]; exact Fin.ext hsw
      rw [hσ_eq]
      refine ⟨by rw [← hrk_all w, ← hrk_all u, hrw], ?_⟩
      rw [hord_eq j (lt_trans hj hi.1) w hqj, hord_eq i hi.1 u hi.2]
      exact hj
    · intro u hmin hrk w hw_adj _
      have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact hrk
      have hex := (hq.rk_pos_iff u).mp hpos
      let i := Nat.find hex
      have hi := Nat.find_spec hex
      obtain ⟨j, hj, hqj⟩ := hq.min_witness i hi.1 u hi.2 hmin w hw_adj
      rw [hord_eq j (lt_trans hj hi.1) w hqj, hord_eq i hi.1 u hi.2]
      exact hj
    · intro u hmax hrk
      dsimp only [σ]
      rw [dite_eq_left ⟨hmax, hrk⟩]
  refine ⟨⟨hbase, hReset.1, hLvls.1⟩, ?_⟩
  unfold runNestedAttrBFS
  have hseq2 := Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure ()) hLvls.2 Set.Subset.rfl
    (Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
      (Q := fun _ t => AttrResultIntact inst π t)
      (hFinal _ _ (framedTriple_iff_realization.mp hLvls.2).2.2.2))
  have hseq1 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate attrLevelStep p (p.r + 1) (0, 0, 0)
    pure ()) hReset.2 Set.Subset.rfl hseq2
  have hbudget : budget 0 (0, 0, 0) s1 = 3 * p.n + 9 * p.m + 3 * p.n := by
    simp [budget, attrPopPot, sum_revAdj_length, p]
  exact hseq1.mono (by rw [hbudget]; omega) fun _ _ h => h


theorem runNestedAttrBFS_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hrand : RandListIntact inst s₀) (hrev : RevCSRIntact inst s₀) (hperm : PermIntact inst l s₀) :
    RunAttrBFSSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runNestedAttrBFS (pInst inst))
        ((inst.game.r + 1) * (7 * inst.game.n + 9 * inst.game.m + 5) + 5 * inst.game.n)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t => AttrResultIntact inst (permOfList hperm.1) t := by
  obtain ⟨hsafe, hft⟩ := runNestedAttrBFS_amortized_spec hbase hin hrand hrev hperm
  refine ⟨hsafe, hft.mono ?_ (fun _ _ h => h)⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

end WordRAMSolver

end Cslib.Algorithms.WordRAM.StochasticGame
