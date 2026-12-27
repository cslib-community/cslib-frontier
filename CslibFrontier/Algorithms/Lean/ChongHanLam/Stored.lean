/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CircularLists

/-!
# Chong–Han–Lam threads: lists stored as circular lists of entries

The lists of a thread of [ChongHanLam2001] are circular linked lists (§4). Here an entry
`d` stands for the edge `edge d` at its end `pt d`, the entry `mate d` for the same edge
at its other end, and a permutation `next` gives the successor in a list (`Stores`). This
file states the two changes that one phase (`step`) makes to such lists:

* the merging of step 1(a) of procedure Thread i is one exchange of successors across the
  edges stored at both ends (`Stores.merged`), as in §3.3;
* the entries that survive steps 1(b) to 3, each linked to the next larger survivor of its
  merged list and the largest to the least, store the lists after the phase
  (`Stores.step`). The paper does not fix this order: it leaves the relinking to standard
  list techniques (proof of Lemma 6.1).

No pointers, machine or time: the lists are the cycles of a permutation.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.IsEntries`: entries of edges and their mates.
* `Cslib.Algorithms.ChongHanLam.Stores`: circular lists of entries store the lists of a
  thread.
* `Cslib.Algorithms.ChongHanLam.IsCross`: the exchange across the edges stored at both
  ends.

## Main results

* `Cslib.Algorithms.ChongHanLam.Stores.merged`: merging by exchanging successors.
* `Cslib.Algorithms.ChongHanLam.Stores.step`: the lists after a phase.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3.3, §4, §5.4 and the proof of Lemma 6.1.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph Equiv Cslib.ForMathlib.Equiv.Perm

variable {V E W δ : Type*} [LinearOrder W]

/-- Entries of edges: `d` is the edge `edge d` at its end `pt d`, and `mate d` is the same
edge at its other end. -/
structure IsEntries (ends : E → Sym2 V) (edge : δ → E) (pt : δ → V) (mate : δ → δ) :
    Prop where
  /-- Mates are entries of one edge. -/
  edge_mate (d : δ) : edge (mate d) = edge d
  /-- An entry and its mate are at the two ends of their edge. -/
  ends_edge (d : δ) : ends (edge d) = s(pt d, pt (mate d))
  /-- An edge has no entries other than an entry and its mate. -/
  eq_or_eq_mate {d d' : δ} : edge d' = edge d → d' = d ∨ d' = mate d

/-- The stored entries `D` with the successor `next` store the lists `σ`: the stored
entries are the entries of the lists, and two of them are in one circular list exactly
when their vertices are in one group. -/
structure Stores (ends : E → Sym2 V) (σ : State V E W) (edge : δ → E) (pt : δ → V)
    (mate : δ → δ) (D : Set δ) (next : Perm δ) : Prop where
  /-- The circular lists are the groups. -/
  listing : IsListing ends σ.group pt D next
  /-- The stored entries are the entries of the lists. -/
  mem_darts (d : δ) : (edge d, pt d) ∈ σ.darts ↔ d ∈ D
  /-- Every entry of a list is an entry. -/
  exists_entry {e : E} {x : V} : (e, x) ∈ σ.darts → ∃ d, edge d = e ∧ pt d = x

/-- `θ` exchanges the two entries of every edge of `I` stored at both ends. -/
structure IsCross (I : Set E) (edge : δ → E) (mate : δ → δ) (D : Set δ) (θ : Perm δ) :
    Prop where
  /-- An entry of an edge of `I` stored at both ends goes to its mate. -/
  cross {d : δ} : d ∈ D → mate d ∈ D → edge d ∈ I → θ d = mate d
  /-- Every other entry stays. -/
  fix {d : δ} : ¬(d ∈ D ∧ mate d ∈ D ∧ edge d ∈ I) → θ d = d

namespace Stores

variable {ends : E → Sym2 V} {w : E → W} {σ : State V E W} {I : Set E} {m : ℕ}
  {c' : ℕ} {edge : δ → E} {pt : δ → V} {mate : δ → δ} {D : Set δ} {next θ P : Perm δ}

omit [LinearOrder W] in
/-- The edge of an entry is stored at both ends when the entry and its mate are stored. -/
theorem edge_mem_full (h : Stores ends σ edge pt mate D next)
    (he : IsEntries ends edge pt mate) {d : δ} :
    edge d ∈ full ends σ I ↔ edge d ∈ I ∧ d ∈ D ∧ mate d ∈ D := by
  constructor
  · rintro ⟨hI, hall⟩
    refine ⟨hI, (h.mem_darts d).1 (hall _ ?_), (h.mem_darts (mate d)).1 ?_⟩
    · rw [he.ends_edge]
      exact Sym2.mem_mk_left _ _
    · rw [he.edge_mate]
      exact hall _ (by rw [he.ends_edge]; exact Sym2.mem_mk_right _ _)
  · rintro ⟨hI, hd, hmd⟩
    refine ⟨hI, fun x hx => ?_⟩
    rw [he.ends_edge, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact (h.mem_darts d).2 hd
    · have := (h.mem_darts (mate d)).2 hmd
      rwa [he.edge_mate] at this

omit [LinearOrder W] in
/-- **Merging lists.** Exchanging the successors of the two entries of every edge of `I`
stored at both ends merges the lists along these edges, when none of them closes a
circuit. -/
theorem merged (h : Stores ends σ edge pt mate D next) (hD : D.Finite)
    (he : IsEntries ends edge pt mate) (hθ : IsCross I edge mate D θ)
    (forest : ∀ e ∈ full ends σ I, ∀ x y, ends e = s(x, y) →
      ¬Joins ends (σ.group ∪ full ends σ I \ {e}) x y) :
    IsListing ends (merged ends σ I) pt D (next * θ) := by
  have hcross {d : δ} (hd : θ d ≠ d) : d ∈ D ∧ mate d ∈ D ∧ edge d ∈ I :=
    not_not.1 fun hc => hd (hθ.fix hc)
  refine h.listing.mul (θ := θ) (T := full ends σ I) (edge := edge) hD
    (fun d hd => ?_) (fun d d' hd _ hedge => ?_) (fun e hfull => ?_) forest
  · have hc := hcross hd
    refine ⟨hc.1, (h.edge_mem_full he).2 ⟨hc.2.2, hc.1, hc.2.1⟩, ?_⟩
    rw [hθ.cross hc.1 hc.2.1 hc.2.2]
    exact he.ends_edge d
  · have hc := hcross hd
    rw [hθ.cross hc.1 hc.2.1 hc.2.2]
    exact he.eq_or_eq_mate hedge
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ends e)
    obtain ⟨d, rfl, rfl⟩ := h.exists_entry (hfull.2 x hx)
    have hc := (h.edge_mem_full he).1 hfull
    refine ⟨d, fun heq => forest _ hfull _ _ (he.ends_edge d) ?_, rfl⟩
    rw [← hθ.cross hc.2.1 hc.2.2 hc.1, heq]

variable (hm : IsListing ends (ChongHanLam.merged ends σ I) pt D P)
include hm

/-- **The lists after a phase.** The stored entries that survive the phase, each sent to
the next larger survivor of its merged list and the largest to the least, store the lists
after the phase. -/
theorem step [LinearOrder δ] (h : Stores ends σ edge pt mate D next) (hD : D.Finite)
    {D' : Set δ} {nxt : δ → δ}
    (hD' : ∀ d, d ∈ D' ↔ d ∈ D ∧ Survives ends w σ I m (pt d) ∧
      (edge d, pt d) ∈ truncatedList ends w σ I m c' (pt d) ∧
      (w (edge d) : WithTop W) < newThreshold ends w σ I m c' (pt d))
    (hcyc : CycleOrder.IsCyclicSucc
      (fun d d' => d = d' ∨ d ∈ D' ∧ d' ∈ D' ∧ P.SameCycle d d') nxt) :
    ∃ next' : Perm δ, (∀ d, next' d = nxt d) ∧
      Stores ends (ChongHanLam.step ends w σ I m c') edge pt mate D' next' := by
  obtain ⟨next', hnext, hlist⟩ := IsListing.exists_of_isCyclicSucc
    (hD.subset fun d hd => ((hD' d).1 hd).1) hcyc fun d d' =>
    or_congr_right (and_congr_right fun hd => and_congr_right fun hd' =>
      hm.sameCycle_iff ((hD' d).1 hd).1 ((hD' d').1 hd').1)
  exact ⟨next', hnext, hlist,
    fun d => mem_darts_step.trans ((and_congr_left' (h.mem_darts d)).trans (hD' d).symm),
    fun hdart => h.exists_entry (mem_darts_step.1 hdart).1⟩

end Stores

end Cslib.Algorithms.ChongHanLam
