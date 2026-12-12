/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# LP-Free SSG CSR Encoding, Sign-Magnitude Bareiss Kernel, and Lexicographic Permutations

Pure specification layer for the Word-RAM LP-free permutation-order Simple Stochastic Game (SSG)
solver, independent of Bareiss M-matrix theory and Word-RAM memory programs:

## Main definitions

* `SSGInstance`, `ssgOffset`, `SSGInstance.encode`: unweighted CSR word-list encoding of a Simple
  Stochastic Game decision instance `(game, start)`.
* `decodeSM`, `signedBareissCell`: canonical sign-magnitude representation and exact cell update
  for `(piv * a - b * c) / det`.
* `revAdj`: reverse adjacency list preserving exact edge multiplicities.
* `nextPermList`, `permOfList`: pure lexicographic next-permutation enumeration on `List ℕ` and
  conversion to `Equiv.Perm (Fin r)`.

## Main results

* `SSGInstance.encode_length`, `SSGInstance.encode_injective`.
* `decodeSM_signedBareissCell`.
* `revAdj_count`, `revAdj_length`, `sum_revAdj_length`.
* `nextPermList_perm`, `nextPermList_lex_lt`, `nextPermList_reaches_all`.
* `permOfList_apply_val`, `listOfPerm_perm`, `permOfList_listOfPerm`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators

/-! ## CSR word encoding of Simple Stochastic Game instances -/

/-- A Simple Stochastic Game decision instance `(game, start)`. -/
structure SSGInstance where
  /-- Underlying Simple Stochastic Game. -/
  game : SimpleStochasticGame
  /-- Starting vertex queried for `v*(start) ≥ 1 / 2`. -/
  start : Fin game.n

/-- Unweighted CSR offset of vertex `u` in `G`, reusing `Cslib.Algorithms.WordRAM.CSR.offset`. -/
@[expose] def ssgOffset (G : SimpleStochasticGame) (u : ℕ) : ℕ :=
  Cslib.Algorithms.WordRAM.CSR.offset G.n (fun x => (G.adj x).map fun w => (w, ())) u

/-- Successor recurrence for CSR offsets `ssgOffset G (u + 1)`. -/
theorem ssgOffset_succ (G : SimpleStochasticGame) {u : ℕ} (hu : u < G.n) :
    ssgOffset G (u + 1) = ssgOffset G u + (G.adj ⟨u, hu⟩).length := by
  simpa [ssgOffset] using
    Cslib.Algorithms.WordRAM.CSR.offset_succ G.n (fun x => (G.adj x).map fun w => (w, ())) hu

/-- Total CSR offset at `G.n` equals the edge count `G.m`. -/
theorem ssgOffset_n (G : SimpleStochasticGame) : ssgOffset G G.n = G.m := by
  simpa [ssgOffset, SimpleStochasticGame.m, Cslib.Algorithms.WordRAM.CSR.m] using
    Cslib.Algorithms.WordRAM.CSR.offset_n G.n (fun x => (G.adj x).map fun w => (w, ()))

/-- Initial CSR offset at `0` is `0`. -/
theorem ssgOffset_zero (G : SimpleStochasticGame) : ssgOffset G 0 = 0 := by
  simp [ssgOffset, Cslib.Algorithms.WordRAM.CSR.offset]

/-- Monotonicity of CSR offsets `ssgOffset G`. -/
theorem ssgOffset_mono {G : SimpleStochasticGame} {a b : ℕ} (hab : a ≤ b) :
    ssgOffset G a ≤ ssgOffset G b :=
  Cslib.Algorithms.WordRAM.CSR.offset_mono G.n (fun x => (G.adj x).map fun w => (w, ())) hab

/-- Upper bound `ssgOffset G u ≤ G.m` for `u ≤ G.n`. -/
theorem ssgOffset_le_m {G : SimpleStochasticGame} {u : ℕ} (hu : u ≤ G.n) :
    ssgOffset G u ≤ G.m :=
  (ssgOffset_mono hu).trans_eq (ssgOffset_n G)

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

/-- Exact word length of `SSGInstance.encode`. -/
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
    | nil =>
      intro _ _ _ h
      cases h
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

/-- Injectivity of the CSR encoding `SSGInstance.encode`. -/
theorem SSGInstance.encode_injective : Function.Injective SSGInstance.encode := by
  intro a b hab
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
            rw [List.getElem?_eq_getElem (by simp [u.isLt]), List.getElem_finRange]
            rfl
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

/-! ## Pure sign-magnitude Bareiss cell and reverse adjacency -/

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

/-- Exactness and canonical sign preservation of `signedBareissCell`. -/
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
  set p1 := piv * ma
  set p2 := mb * mc
  set s2 := if sb = sc then 1 else 0
  have hs2 : s2 = 0 ∨ s2 = 1 := by
    dsimp [s2]
    split_ifs <;> simp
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
      · rw [ite_eq_left hq, ite_eq_left rfl, hq, ← hdiv_neg x hdx, hq]
        simp
      · rw [ite_eq_right hq, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
        exact hdiv_neg x hdx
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
      rw [← hss]
      rcases hsa with rfl | rfl <;> simp [decodeSM]
      ring
    rw [hsum] at hdvd ⊢
    exact hmk sa (p1 + p2) hsa hdvd
  · rw [ite_eq_right hss]
    by_cases hle : p2 ≤ p1
    · rw [ite_eq_left hle]
      have hsub : decodeSM sa p1 + decodeSM s2 p2 = decodeSM sa (p1 - p2) := by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss
        · simp [decodeSM, h2, Nat.cast_sub hle]
          ring
        · simp [decodeSM, h2, Nat.cast_sub hle]
          ring
      rw [hsub] at hdvd ⊢
      exact hmk sa (p1 - p2) hsa hdvd
    · rw [ite_eq_right hle]
      have hle' : p1 ≤ p2 := by omega
      have hsub : decodeSM sa p1 + decodeSM s2 p2 = decodeSM s2 (p2 - p1) := by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss
        · simp [decodeSM, h2, Nat.cast_sub hle']
          ring
        · simp [decodeSM, h2, Nat.cast_sub hle']
          ring
      rw [hsub] at hdvd ⊢
      exact hmk s2 (p2 - p1) hs2 hdvd

/-- Reverse adjacency list of `v` in `G` (preserving exact edge multiplicities). -/
@[expose] def revAdj (G : SimpleStochasticGame) (v : Fin G.n) : List (Fin G.n) :=
  (List.finRange G.n).flatMap fun u => (G.adj u).filterMap fun w => if w = v then some u else none

/-- Edge multiplicity in `revAdj G v` matches outgoing multiplicity in `G.adj u`. -/
theorem revAdj_count (G : SimpleStochasticGame) (u v : Fin G.n) :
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
            · subst hxu
              simp
            · have hux : (x == u) = false := beq_false_of_ne hxu
              simp [hxu, hux]
          · rw [ite_eq_right hyv, List.count_cons, ihy]
            have hvy : (y == v) = false := beq_false_of_ne hyv
            simp [hvy]
      rw [hfm]
      by_cases hux : u = x
      · subst hux
        simp [hnd.1]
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
      rw [hsum]
      simp
    omega

/-- In-degree expression for `(revAdj G v).length`. -/
theorem revAdj_length (G : SimpleStochasticGame) (v : Fin G.n) :
    (revAdj G v).length = ∑ u : Fin G.n, (G.adj u).count v := by
  rw [← sum_count_fin_eq_length (revAdj G v)]
  exact Finset.sum_congr rfl fun u _ => revAdj_count G u v

/-- Total length of all reverse adjacency lists equals the edge count `G.m`. -/
theorem sum_revAdj_length (G : SimpleStochasticGame) :
    ∑ v : Fin G.n, (revAdj G v).length = G.m := by
  simp_rw [revAdj_length]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => sum_count_fin_eq_length (G.adj u)

/-! ## Pure lexicographic next-permutation on `List ℕ` -/

private def findLastAsc (l : List ℕ) : Option ℕ :=
  ((List.range (l.length - 1)).reverse).find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)

private def findLastGt (l : List ℕ) (piv : ℕ) : ℕ :=
  (((List.range l.length).reverse).find? fun j => decide (l.getD piv 0 < l.getD j 0)).getD piv

private def swapList (l : List ℕ) (i j : ℕ) : List ℕ :=
  let vi := l.getD i 0
  let vj := l.getD j 0
  (l.set i vj).set j vi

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

private theorem lex_total_of_length_eq : ∀ {a b : List ℕ}, a.length = b.length →
    a = b ∨ List.Lex (· < ·) a b ∨ List.Lex (· < ·) b a
  | [], [], _ => Or.inl rfl
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | x :: xs, y :: ys, hlen => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inr (Or.inl (.rel hxy))
    · rcases lex_total_of_length_eq (by simpa using hlen) with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (.cons h1))
      · exact Or.inr (Or.inr (.cons h2))
    · exact Or.inr (Or.inr (.rel hyx))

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
        rw [this]
        simp [sw]
      have hrhs : l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] = l[i]'hi := by simp [hsw_j]
      rw [hrhs]
      simp [swapList, hkj, List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
    · by_cases hki : k.val = i
      · have hsw_i : sw ⟨k.val, hlen ▸ k.isLt⟩ = ⟨j, hj⟩ := by
          have : (⟨k.val, hlen ▸ k.isLt⟩ : Fin l.length) = ⟨i, hi⟩ := Fin.ext hki
          rw [this]
          simp [sw]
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
        have hrhs : l[(sw ⟨k.val, hlen ▸ k.isLt⟩).val] = l[k.val]'(hlen ▸ k.isLt) := by
          simp [hsw_k]
        rw [hrhs]
        simp [swapList, List.getElem_set_of_ne (Ne.symm hkj), List.getElem_set_of_ne (Ne.symm hki)]
  simp only [hget_eq]

/-- `nextPermList` returns a permutation of its input list. -/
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
      | none =>
        simp only [Option.getD_none]
        omega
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
  have hj_eq : findLastGt l i = j := by
    dsimp only [findLastGt]
    rw [hfj]
    rfl
  have hj_lt : j < l.length :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hfj))
  have hlj : l.getD i 0 < l.getD j 0 := of_decide_eq_true (by simpa using List.find?_some hfj)
  have hij : i < j := by
    by_contra hle
    push Not at hle
    obtain ⟨_, pre, suf, hrev, hpre⟩ := List.find?_eq_some_iff_append.mp hfj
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
    simp only [List.getElem_take]
    exact hpre_k t (by simp at ht1; omega)
  have hdrop_perm : (q.drop k).Perm (l.drop k) := by
    have h1 : (l.take k ++ q.drop k).Perm (l.take k ++ l.drop k) := by
      rw [List.take_append_drop, htake, List.take_append_drop]
      exact hq
    exact (List.perm_append_left_iff _).mp h1
  have hqk_mem : q[k]'hkq ∈ l.drop k :=
    hdrop_perm.subset (by
      have : (q.drop k)[0]'(by simp; omega) = q[k]'hkq := by simp
      rw [← this]
      exact List.getElem_mem _)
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

private theorem reverseSuffix_swapList_length {l : List ℕ} {i j : ℕ} :
    (reverseSuffix (swapList l i j) (i + 1)).length = l.length := by
  simp [reverseSuffix, swapList]
  omega

private theorem reverseSuffix_swapList_getElem_lt {l : List ℕ} {i j t : ℕ}
    (hij : i < j) (hj : j < l.length) (ht : t < i) :
    (reverseSuffix (swapList l i j) (i + 1))[t]'(by rw [reverseSuffix_swapList_length]; omega) =
      l[t]'(by omega) := by
  have ht_sw : t < (swapList l i j).length := by
    simp [swapList]
    omega
  have h1 : (reverseSuffix (swapList l i j) (i + 1))[t]'(by
        rw [reverseSuffix_swapList_length]
        omega) =
      (swapList l i j)[t]'ht_sw := by
    simp only [reverseSuffix, List.getElem_append_left
      (show t < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
      List.getElem_take]
  rw [h1]
  simp [swapList, List.getElem_set_of_ne (show j ≠ t by omega),
    List.getElem_set_of_ne (show i ≠ t by omega)]

private theorem reverseSuffix_swapList_getElem_pivot {l : List ℕ} {i j : ℕ}
    (hij : i < j) (hj : j < l.length) :
    (reverseSuffix (swapList l i j) (i + 1))[i]'(by rw [reverseSuffix_swapList_length]; omega) =
      l[j]'hj := by
  have hi_sw : i < (swapList l i j).length := by
    simp [swapList]
    omega
  have h1 : (reverseSuffix (swapList l i j) (i + 1))[i]'(by
        rw [reverseSuffix_swapList_length]
        omega) =
      (swapList l i j)[i]'hi_sw := by
    simp only [reverseSuffix, List.getElem_append_left
      (show i < ((swapList l i j).take (i + 1)).length by simp [swapList]; omega),
      List.getElem_take]
  rw [h1]
  simp [swapList, List.getElem_set_of_ne (show j ≠ i by omega), List.getElem_set_self,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- `nextPermList` strictly increases the list in lexicographic order. -/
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
    have hlen₂ : (reverseSuffix (swapList l i j) (i + 1)).length = l.length :=
      reverseSuffix_swapList_length
    have hat_i : l[i]'(by omega) <
        (reverseSuffix (swapList l i j) (i + 1))[i]'(by omega) := by
      rw [reverseSuffix_swapList_getElem_pivot hij hj_lt]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
        List.getElem?_eq_getElem hj_lt] using hlj
    exact lex_of_diff l _ i (by omega) (by omega)
      (fun t ht => (reverseSuffix_swapList_getElem_lt hij hj_lt ht).symm) hat_i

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
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 t hsuf
      omega

private theorem strictAnti_of_no_ascent {l : List ℕ} {start : ℕ} (hnd : l.Nodup)
    (hno : ∀ t, start ≤ t → t + 1 < l.length → ¬(l.getD t 0 < l.getD (t + 1) 0)) :
    ∀ a b (_ha : start ≤ a) (hab : a < b) (hb : b < l.length),
      l[b]'hb < l[a]'(Nat.lt_trans hab hb) := by
  have hadj : ∀ t (ht1 : start ≤ t) (ht2 : t + 1 < l.length),
      l[t + 1]'ht2 < l[t]'(Nat.lt_trans (Nat.lt_succ_self t) ht2) := fun t ht1 ht2 => by
    have hnotlt := hno t ht1 ht2
    have hne : l[t]'(by omega) ≠ l[t + 1]'ht2 := fun heq => by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show t < l.length by omega),
      List.getElem?_eq_getElem ht2, Option.getD_some] at hnotlt
    omega
  intro a b ha hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hadj a ha hb
  | succ d ih => exact lt_trans (hadj (a + d + 1) (by omega) hb) (ih (by omega) (by omega))

private theorem reverseSuffix_swapList_drop_pairwise_lt {l : List ℕ} {k j : ℕ}
    (hnd : l.Nodup) (hkl : k < l.length) (hj_lt : j < l.length) (hkj : k < j)
    (hfj : (List.range l.length).reverse.find? (fun t => decide (l.getD k 0 < l.getD t 0)) = some j)
    (hlj : l[k]'hkl < l[j]'hj_lt)
    (hsuf_dec : ∀ a b (_ha : k + 1 ≤ a) (hab : a < b) (hb : b < l.length),
      l[b]'hb < l[a]'(Nat.lt_trans hab hb)) :
    ((reverseSuffix (swapList l k j) (k + 1)).drop (k + 1)).Pairwise (· < ·) := by
  have hsw_len : (swapList l k j).length = l.length := by simp [swapList]
  have hsw_at : ∀ x (hx : x < l.length), k + 1 ≤ x →
      (swapList l k j)[x]'(hsw_len.symm ▸ hx) =
        if x = j then l[k]'hkl else l[x]'hx := fun x hx hxk => by
    by_cases hxj : x = j
    · subst hxj
      simp [swapList, List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkl]
    · simp [swapList, hxj, List.getElem_set_of_ne (Ne.symm hxj),
        List.getElem_set_of_ne (show k ≠ x by omega)]
  have hsw_dec : ∀ a b (_ha : k + 1 ≤ a) (hab : a < b) (hb : b < l.length),
      (swapList l k j)[b]'(hsw_len.symm ▸ hb) <
        (swapList l k j)[a]'(hsw_len.symm ▸ Nat.lt_trans hab hb) := by
    intro a b ha hab hb
    rw [hsw_at a (by omega) ha, hsw_at b hb (by omega)]
    by_cases haj : a = j
    · subst haj
      rw [ite_eq_left rfl, ite_eq_right (by omega : b ≠ a)]
      have hf0 : ¬(l.getD k 0 < l.getD b 0) := by
        simpa using find?_revRange_false hfj hab hb
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
        List.getElem?_eq_getElem hb, Option.getD_some] at hf0
      have hne : l[b]'hb ≠ l[k]'hkl := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h
        omega
      omega
    · by_cases hbj : b = j
      · subst hbj
        rw [ite_eq_right haj, ite_eq_left rfl]
        have hlt1 : l[b]'hb < l[a]'(by omega) := hsuf_dec a b ha hab hb
        omega
      · rw [ite_eq_right haj, ite_eq_right hbj]
        exact hsuf_dec a b ha hab hb
  have htake_len : ((swapList l k j).take (k + 1)).length = k + 1 := by
    simp [swapList]
    omega
  have hdrop_eq : (reverseSuffix (swapList l k j) (k + 1)).drop (k + 1) =
      ((swapList l k j).drop (k + 1)).reverse := by
    dsimp only [reverseSuffix]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  rw [hdrop_eq, List.pairwise_reverse, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_drop, List.getElem_drop] at ha hb ⊢
  exact hsw_dec (k + 1 + a) (k + 1 + b) (by omega) (by omega) (by omega)

private theorem lex_append_left : ∀ (p xs ys : List ℕ), List.Lex (· < ·) xs ys →
    List.Lex (· < ·) (p ++ xs) (p ++ ys)
  | [], _, _, hxy => hxy
  | _ :: as, xs, ys, hxy => .cons (lex_append_left as xs ys hxy)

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
    have hq_len : q.length = l.length := hq.length_eq
    obtain ⟨k, hkl, hkq, hpre_k, hlt_k⟩ := exists_diff_of_lex hq_len.symm hlt
    have hsuf_dec := strictAnti_of_no_ascent (start := i + 1) hnd fun t ht1 ht2 => by
      simpa using find?_revRange_false hf (by omega) (by omega)
    have hki : k ≤ i := by
      by_contra hgt
      push Not at hgt
      obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hq hkq hkl hpre_k
      by_cases ht0 : t = 0
      · subst ht0
        simp at hget
        omega
      · have := hsuf_dec k (k + t) (by omega) (by omega) (by omega)
        omega
    obtain ⟨j, hfj, hj_eq, hj_lt, hij, hlj_d⟩ := findLastGt_spec_of_findLastAsc hf
    have hlj : l[i]'(by omega) < l[j]'hj_lt := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
        List.getElem?_eq_getElem hj_lt] using hlj_d
    rw [hj_eq]
    set l₂ := reverseSuffix (swapList l i j) (i + 1)
    have hlen₂ : l₂.length = l.length := reverseSuffix_swapList_length
    have hl₂_pre : ∀ t (ht : t < i), l₂[t]'(by omega) = l[t]'(by omega) := fun t ht =>
      reverseSuffix_swapList_getElem_lt hij hj_lt ht
    have hl₂_i : l₂[i]'(by omega) = l[j]'hj_lt :=
      reverseSuffix_swapList_getElem_pivot hij hj_lt
    by_cases hki_lt : k < i
    · right
      exact lex_of_diff l₂ q k (by omega) hkq
        (fun t ht => (hl₂_pre t (by omega)).trans (hpre_k t ht))
        ((hl₂_pre k hki_lt).symm ▸ hlt_k)
    · have hkeq : k = i := by omega
      subst hkeq
      obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hq hkq hkl hpre_k
      have hkt_gt : k < k + t := by
        by_contra h0
        have : t = 0 := by omega
        subst this
        simp at hget
        omega
      have hle_j : k + t ≤ j := by
        by_contra hgt_j
        push Not at hgt_j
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
            · have : t = k := by
                simp at ht1
                omega
              subst this
              exact heq_qk
        have hl₂_perm_q : l₂.Perm q := (nextPermList_perm (by
          rw [nextPermList_eq]
          simp only [hf, hj_eq]
          rfl)).trans hq.symm
        have hdrop1_perm : (l₂.drop (k + 1)).Perm (q.drop (k + 1)) := by
          have h1 : (l₂.take (k + 1) ++ l₂.drop (k + 1)).Perm
              (l₂.take (k + 1) ++ q.drop (k + 1)) := by
            rw [List.take_append_drop, htake1, List.take_append_drop]
            exact hl₂_perm_q
          exact (List.perm_append_left_iff _).mp h1
        have hl₂_asc := reverseSuffix_swapList_drop_pairwise_lt hnd hkl hj_lt hij hfj hlj hsuf_dec
        rcases eq_or_lex_of_pairwise_lt_perm hl₂_asc hdrop1_perm with hdeq | hdlt
        · left
          rw [← List.take_append_drop (k + 1) l₂, ← List.take_append_drop (k + 1) q, htake1, hdeq]
        · right
          rw [← List.take_append_drop (k + 1) l₂, ← List.take_append_drop (k + 1) q, htake1]
          exact lex_append_left _ _ _ hdlt

private noncomputable def allRangePerms (r : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun π =>
    (List.finRange r).map fun i => (π i).val

private theorem mem_allRangePerms_iff (r : ℕ) (l : List ℕ) :
    l ∈ allRangePerms r ↔ l.Perm (List.range r) := by
  simp only [allRangePerms, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨π, rfl⟩
    have h1 : (List.finRange r).map (fun i => (π i).val) =
        ((List.finRange r).map π).map Fin.val := by
      rw [List.map_map]
      rfl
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
          congr 1
          simp [Equiv.eq_symm_apply]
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

private theorem exists_lex_max_of_finset {r : ℕ} {S : Finset (List ℕ)}
    (hS : S.Nonempty) (hlenS : ∀ x ∈ S, x.length = r) :
    ∃ p ∈ S, ∀ x ∈ S, x = p ∨ List.Lex (· < ·) x p := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ihs =>
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, hmax⟩ := ihs hs (fun x hx => hlenS x (Finset.mem_insert_of_mem hx))
      rcases lex_total_of_length_eq
          ((hlenS a (Finset.mem_insert_self _ _)).trans
            (hlenS p (Finset.mem_insert_of_mem hp)).symm)
        with heq | hap | hpa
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
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩

private theorem nextPermList_ne_none_of_lex_lt {p l : List ℕ}
    (hp_nd : p.Nodup) (hperm : l.Perm p) (hlt : List.Lex (· < ·) p l) :
    nextPermList p ≠ none := by
  intro hnp
  rw [nextPermList_eq] at hnp
  cases hf : findLastAsc p with
  | some i => simp [hf] at hnp
  | none =>
    have hdec := strictAnti_of_no_ascent (start := 0) hp_nd fun t _ ht => by
      have hnone := List.find?_eq_none.mp hf t
        (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
      simpa using hnone
    obtain ⟨k, hkp, hkl, hpre_k, hlt_k⟩ := exists_diff_of_lex hperm.length_eq.symm hlt
    obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hperm hkl hkp hpre_k
    by_cases ht0 : t = 0
    · subst ht0
      simp at hget
      omega
    · have := hdec k (k + t) (Nat.zero_le _) (by omega) (by omega)
      omega

/-- Enumerating `nextPermList` starting from `List.range r` reaches every permutation of
`List.range r` in strictly increasing lexicographic order, in at most `r!` steps. -/
theorem nextPermList_reaches_all (r : ℕ) :
    ∀ l : List ℕ, l.Perm (List.range r) →
      ∃ step < r.factorial,
        (fun opt => opt.bind nextPermList)^[step] (some (List.range r)) = some l := by
  classical
  have hcard_all : (allRangePerms r).card ≤ r.factorial := by
    calc (allRangePerms r).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
      _ = Fintype.card (Equiv.Perm (Fin r)) := Finset.card_univ
      _ = r.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  let below : List ℕ → Finset (List ℕ) := fun l =>
    (allRangePerms r).filter fun x => List.Lex (· < ·) x l
  have hbelow_lt : ∀ l, l.Perm (List.range r) → (below l).card < r.factorial := by
    intro l hl
    have hss : below l ⊂ allRangePerms r := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : l ∈ below l := heq ▸ (mem_allRangePerms_iff r l).mpr hl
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
      have hmem : x ∈ below l := Finset.mem_filter.mpr ⟨(mem_allRangePerms_iff r x).mpr hx, hlex⟩
      have hpos : 0 < (below l).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    rcases eq_or_lex_of_pairwise_lt_perm List.pairwise_lt_range hl.symm with heq | hlt
    · simp [heq]
    · exact absurd hlt (hzero _ (List.Perm.refl _))
  | succ m ih =>
    intro l hl hcard
    have hne : (below l).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_in, hp_max⟩ := exists_lex_max_of_finset (r := r) hne fun x hx => by
      have := ((mem_allRangePerms_iff r x).mp (Finset.mem_filter.mp hx).1).length_eq
      simpa using this
    have hp_perm : p.Perm (List.range r) :=
      (mem_allRangePerms_iff r p).mp (Finset.mem_filter.mp hp_in).1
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
      rw [hbelow_p, Finset.card_erase_of_mem hp_in, hcard]
      rfl
    have hih := ih p hp_perm hcard_p
    have hnext_p : nextPermList p = some l := by
      cases hnp : nextPermList p with
      | none =>
        exact absurd hnp (nextPermList_ne_none_of_lex_lt
          (hp_perm.nodup_iff.mpr List.nodup_range) (hl.trans hp_perm.symm) hp_lt_l)
      | some p' =>
        have hp'_perm : p'.Perm (List.range r) := (nextPermList_perm hnp).trans hp_perm
        have hp_lt_p' : List.Lex (· < ·) p p' := nextPermList_lex_lt hnp
        have hmin := nextPermList_minimal hnp (hp_perm.nodup_iff.mpr List.nodup_range)
          (hl.trans hp_perm.symm) hp_lt_l
        rcases hmin with rfl | hp'_lt_l
        · rfl
        · exfalso
          have hp'_in : p' ∈ below l :=
            Finset.mem_filter.mpr ⟨(mem_allRangePerms_iff r p').mpr hp'_perm, hp'_lt_l⟩
          rcases hp_max p' hp'_in with rfl | hp'_lt_p
          · exact lex_irrefl p' hp_lt_p'
          · exact lex_irrefl p (lex_trans hp_lt_p' hp'_lt_p)
    rw [Function.iterate_succ_apply', hih]
    exact hnext_p

/-! ## Conversion between permutation lists and `Equiv.Perm (Fin r)` -/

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

/-- Value of `permOfList hl` at `i : Fin r`. -/
theorem permOfList_apply_val {r : ℕ} {l : List ℕ} (hl : l.Perm (List.range r))
    (i : Fin r) : (permOfList hl i).val = l.getD i.val 0 := rfl

/-- Converting an `Equiv.Perm (Fin r)` to a list via `List.ofFn` yields a permutation of
`List.range r`. -/
theorem listOfPerm_perm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (List.ofFn fun i : Fin r => (π i).val).Perm (List.range r) := by
  have hnd : (List.ofFn fun i : Fin r => (π i).val).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact π.injective (Fin.ext h)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
  simp only [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact (π i).isLt
  · intro hx
    exact ⟨π.symm ⟨x, hx⟩, by simp⟩

/-- Round-trip identity `permOfList (listOfPerm_perm π) = π`. -/
theorem permOfList_listOfPerm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    permOfList (listOfPerm_perm π) = π := by
  ext i
  simp [permOfList_apply_val]

end Cslib.Algorithms.WordRAM.StochasticGame
