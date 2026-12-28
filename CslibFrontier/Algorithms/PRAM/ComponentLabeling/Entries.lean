/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.Perm.CycleOrder
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fin.Basic

/-!
# The entries of an edge list

An edge list with `m` records has `2 * m` entries: record `j` has the entry `2 * j` at
its left end and the entry `2 * j + 1` at its right end. Entries are numbers, so that a
table can be indexed by them; proofs use the edge `edgeOf d` and the vertex `ptOf lv rv d`
of an entry.

The cyclic successor of an entry among related entries is read from two minima, each
taken with the number of entries as a sentinel for "none".

## Main definitions

* `Cslib.PRAM.ComponentLabeling.mate`, `Cslib.PRAM.ComponentLabeling.mateFin`: the other
  entry of the same edge.
* `Cslib.PRAM.ComponentLabeling.vert`: the vertex of an entry, as a number.
* `Cslib.PRAM.ComponentLabeling.edgeOf`, `Cslib.PRAM.ComponentLabeling.ptOf`: the edge and
  the vertex of an entry.

## Main results

* `Cslib.PRAM.ComponentLabeling.exists_entry`: every edge has an entry at each end.
* `Cslib.PRAM.ComponentLabeling.ends_edgeOf`: an edge joins the vertices of its two entries.
* `Cslib.PRAM.ComponentLabeling.eq_or_eq_mate`: two entries of one edge are equal or mates.
* `Cslib.PRAM.ComponentLabeling.sentinel_min`: reading a minimum taken with a sentinel.
* `Cslib.PRAM.ComponentLabeling.isCyclicSucc_of_minima`: two such minima give the cyclic
  successor.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §2, where an
  edge is stored as two copies, each the mate of the other.
-/

public section

namespace Cslib.PRAM.ComponentLabeling

/-- The other entry of the same edge. -/
@[expose] def mate (x : ℕ) : ℕ :=
  if x % 2 = 0 then x + 1 else x - 1

theorem mate_div (x : ℕ) : mate x / 2 = x / 2 := by
  unfold mate
  split_ifs <;> omega

theorem mate_mate (x : ℕ) : mate (mate x) = x := by
  unfold mate
  split_ifs <;> omega

theorem mate_ne (x : ℕ) : mate x ≠ x := by
  unfold mate
  split_ifs <;> omega

theorem mate_mod (x : ℕ) : mate x % 2 = 0 ↔ ¬x % 2 = 0 := by
  unfold mate
  split_ifs <;> omega

theorem mate_lt {m x : ℕ} (h : x < 2 * m) : mate x < 2 * m := by
  unfold mate
  split_ifs <;> omega

/-- The vertex of an entry. -/
@[expose] def vert (left right : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % 2 = 0 then left (x / 2) else right (x / 2)

variable {m n : ℕ} {left right : ℕ → ℕ} {lv rv : Fin m → Fin n}

/-- The edge of an entry. -/
@[expose] def edgeOf (d : Fin (2 * m)) : Fin m :=
  ⟨d / 2, by have := d.isLt; omega⟩

/-- The other entry of the same edge. -/
@[expose] def mateFin (d : Fin (2 * m)) : Fin (2 * m) :=
  ⟨mate d, mate_lt d.isLt⟩

/-- The vertex of an entry. -/
@[expose] def ptOf (lv rv : Fin m → Fin n) (d : Fin (2 * m)) : Fin n :=
  if d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d)

theorem vert_eq (hleft : ∀ j : Fin m, left j = lv j) (hright : ∀ j : Fin m, right j = rv j)
    (d : Fin (2 * m)) : vert left right d = (ptOf lv rv d : Fin n) := by
  unfold vert ptOf
  split_ifs
  exacts [hleft (edgeOf d), hright (edgeOf d)]

/-- Both ends of an edge have an entry. -/
theorem exists_entry (lv rv : Fin m → Fin n) (e : Fin m) :
    (∃ d : Fin (2 * m), edgeOf d = e ∧ ptOf lv rv d = lv e) ∧
      ∃ d : Fin (2 * m), edgeOf d = e ∧ ptOf lv rv d = rv e := by
  have he := e.isLt
  have h0 : edgeOf (⟨2 * e, by omega⟩ : Fin (2 * m)) = e :=
    Fin.ext (Nat.mul_div_cancel_left e.val (Nat.succ_pos 1))
  have h1 : edgeOf (⟨2 * e + 1, by omega⟩ : Fin (2 * m)) = e :=
    Fin.ext (by change (2 * e.val + 1) / 2 = e.val; omega)
  refine ⟨⟨⟨2 * e, by omega⟩, h0, ?_⟩, ⟨⟨2 * e + 1, by omega⟩, h1, ?_⟩⟩
  · unfold ptOf
    rw [h0]
    simp only [Nat.mul_mod_right, ↓reduceIte]
  · unfold ptOf
    rw [h1]
    simp only [Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte]

/-- An edge joins the vertices of its two entries. -/
theorem ends_edgeOf {ends : Fin m → Sym2 (Fin n)} (hends : ∀ j, ends j = s(lv j, rv j))
    (d : Fin (2 * m)) : ends (edgeOf d) = s(ptOf lv rv d, ptOf lv rv (mateFin d)) := by
  have he : edgeOf (mateFin d) = edgeOf d := Fin.ext (mate_div d)
  rw [hends]
  unfold ptOf
  rw [he]
  change s(lv (edgeOf d), rv (edgeOf d)) =
    s(if d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d),
      if mate d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d))
  by_cases hpar : d.val % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_right ((mate_mod d.val).not.2 (not_not.2 hpar))]
  · rw [ite_eq_right hpar, ite_eq_left ((mate_mod d.val).2 hpar)]
    exact Sym2.eq_swap

/-- Two entries of one edge are equal or mates. -/
theorem eq_or_eq_mate {d d' : Fin (2 * m)} (he : edgeOf d' = edgeOf d) :
    d'.val = d.val ∨ d'.val = mate d := by
  have hdiv : d'.val / 2 = d.val / 2 := congrArg Fin.val he
  unfold mate
  split_ifs <;> omega

/-- **A minimum with a sentinel.** The least of `g x` over the `x ∈ s` with `p x`, with
`N` standing for every other `x`: the minimum is below `N` exactly when some `x` has
`p x`, and is then attained at one of them. -/
theorem sentinel_min {γ : Type*} {s : Set γ} {N : ℕ} {p : γ → Prop} [DecidablePred p]
    {g : γ → ℕ} {m : ℕ} (h : IsLeast ((fun x => if p x then g x else N) '' s) m)
    (hg : ∀ x ∈ s, p x → g x < N) :
    ((∃ x ∈ s, p x) → m < N ∧ (∃ x ∈ s, p x ∧ m = g x) ∧ ∀ y ∈ s, p y → m ≤ g y) ∧
      ((¬∃ x ∈ s, p x) → m = N) := by
  obtain ⟨x₀, hx₀, hm⟩ := h.1
  have hle (y : γ) (hy : y ∈ s) (hp : p y) : m ≤ g y := by
    have := h.2 (Set.mem_image_of_mem _ hy)
    simp only [hp, ↓reduceIte] at this
    exact this
  constructor
  · rintro ⟨x, hx, hpx⟩
    have hlt : m < N := (hle x hx hpx).trans_lt (hg x hx hpx)
    refine ⟨hlt, ⟨x₀, hx₀, ?_⟩, hle⟩
    by_cases hp₀ : p x₀
    · simp only [hp₀, ↓reduceIte] at hm
      exact ⟨hp₀, hm.symm⟩
    · simp only [hp₀, ↓reduceIte] at hm
      exact absurd hm hlt.ne'
  · intro hnone
    have hp₀ : ¬p x₀ := fun hp => hnone ⟨x₀, hx₀, hp⟩
    simp only [hp₀, ↓reduceIte] at hm
    exact hm.symm

open Cslib.ForMathlib.Equiv.Perm.CycleOrder (IsCyclicSucc) in
/-- **The cyclic successor from two minima.** For a stored `d < N`, let `up d` be the
least `x > d` related to `d`, or `N` if there is none, and `wrap d` the least `x` related
to `d`. Taking `up d` if it is below `N` and `wrap d` otherwise, and fixing the entries
that are not stored, is the cyclic successor. -/
theorem isCyclicSucc_of_minima {N : ℕ} {stored : ℕ → Prop} {q : ℕ → ℕ → Prop}
    [DecidablePred stored] [DecidableRel q] {up wrap : ℕ → ℕ} {nxt : Fin N → Fin N}
    (hq : ∀ d < N, stored d → q d d)
    (hup : ∀ d < N, stored d →
      IsLeast ((fun x => if d < x ∧ q d x then x else N) '' Set.Iio N) (up d))
    (hwrap : ∀ d < N, stored d →
      IsLeast ((fun x => if q d x then x else N) '' Set.Iio N) (wrap d))
    (hnxt : ∀ d : Fin N, (nxt d).val =
      if stored d then (if up d < N then up d else wrap d) else d) :
    IsCyclicSucc (fun d d' : Fin N => d = d' ∨ stored d ∧ q d d') nxt := by
  refine ⟨fun x hex => ?_, fun x hex => ?_⟩
  · obtain ⟨y, hS, hlt⟩ := hex
    obtain ⟨hst, hqy⟩ := hS.resolve_left hlt.ne
    obtain ⟨hlt', ⟨x₀, -, hp₀, hm⟩, hle⟩ := (sentinel_min (g := fun z => z)
      (hup x x.isLt hst) fun z hz _ => hz).1 ⟨y, y.isLt, hlt, hqy⟩
    have hval : (nxt x).val = up x := by
      rw [hnxt]
      simp only [hst, hlt', ↓reduceIte]
    refine ⟨⟨.inr ⟨hst, ?_⟩, Fin.lt_def.2 ?_⟩, fun z hz => Fin.le_def.2 ?_⟩
    · rw [hval, hm]
      exact hp₀.2
    · rw [hval, hm]
      exact hp₀.1
    · rw [hval]
      exact hle z z.isLt ⟨hz.2, (hz.1.resolve_left hz.2.ne).2⟩
  · by_cases hst : stored x
    · have hup' := (sentinel_min (g := fun z => z) (hup x x.isLt hst) fun z hz _ => hz).2
        fun ⟨z, hz, hxz, hqz⟩ => hex ⟨⟨z, hz⟩, .inr ⟨hst, hqz⟩, hxz⟩
      obtain ⟨-, ⟨x₀, -, hp₀, hm⟩, hle⟩ := (sentinel_min (g := fun z => z)
        (hwrap x x.isLt hst) fun z hz _ => hz).1 ⟨x, x.isLt, hq x x.isLt hst⟩
      have hval : (nxt x).val = wrap x := by
        rw [hnxt]
        simp only [hst, hup', lt_irrefl, ↓reduceIte]
      refine ⟨.inr ⟨hst, ?_⟩, fun z hz => Fin.le_def.2 ?_⟩
      · rw [hval, hm]
        exact hp₀
      · rw [hval]
        rcases hz with rfl | ⟨-, hqz⟩
        exacts [hle x x.isLt (hq x x.isLt hst), hle z z.isLt hqz]
    · have hval : nxt x = x := Fin.ext (by
        rw [hnxt]
        simp only [hst, ↓reduceIte])
      rw [hval]
      exact ⟨.inl rfl, fun z hz => (hz.resolve_right fun h => hst h.1).le⟩

end Cslib.PRAM.ComponentLabeling
