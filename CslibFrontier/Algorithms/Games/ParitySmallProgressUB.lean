/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core
import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jurdziński Small Progress Measures for Parity Games

Completeness, positional determinacy, combinatorial lifting-trace bounds (including existence of a
terminating strict lifting trace reaching `leastProgressMeasure`), and a 1-player Even
cycle-detection solver built atop `CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core`.

## Scope

* Attribution: M. Jurdziński (*Small Progress Measures for Solving Parity Games*, STACS 2000) and
  W. Zielonka (*Infinite games on finitely coloured graphs with applications to automata on
  infinite trees*, TCS 1998).
* Cost-model scope: All quantitative bounds in this module are purely combinatorial lattice-size
  and lifting-trace counts, **not** `WordRAM` or `MultiTapeTM` machine running-time theorems:
  - Lattice size: `G.maxRank = ∏ j, (oddCount G j + 1)` satisfies exact integer AM-GM, balanced
    discrete ceiling product, `(n + 1)^(d / 2)`, and universal `2^n` bounds (specializing to
    `n + 1` for `d ≤ 3`, covering Büchi and co-Büchi games).
  - Lifting-trace edge counts: `strictLiftEdgeWork` and `inEdgeTriggerWork` sum `outdeg` / `indeg`
    along any strictly increasing lifting trace (`StrictLiftTrace`), bounded by `|E| · G.maxRank`
    (and `|E| · (n + 1)` for `d ≤ 3`), and `exists_strictLiftTrace_eq_leastProgressMeasure` proves
    existence of a terminating trace from `⊥` reaching `leastProgressMeasure G`. These counts cover
    successful lifts only and do **not** charge the `⌊d / 2⌋`-coordinate tuple comparison /
    `progStep` cost per edge, the initial `|E|` worklist seeding pass, liftable-vertex scheduling
    or failed lift checks, or the `List.finRange n` vertex scans in `lift` and
    `leastProgressMeasure`.
  - 1-player Even cycle solver: `onePlayerEvenSolve` decides winning regions in 1-player Even
    parity games via backward reachability from bounded even-dominated cycles, proved correct in
    `onePlayerEvenSolve_iff_leastProgressMeasure` with **no** machine running-time bound.
  - Does **NOT** claim a quasipolynomial or strongly polynomial algorithm for general two-player
    parity games (`Parity ∈ P`).
-/

public section

namespace Cslib.Algorithms.Games.ParitySPM

open Finset

variable {n d : ℕ}

private theorem nat_add_one_mod (x m : ℕ) : (x % m + 1) % m = (x + 1) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! #### Bridge to `Cslib.Automata.Omega.ParityGame` -/

private def toOmegaGame (G : ParityGame n d) : Automata.Omega.ParityGame (Fin n) where
  adj u v := G.edge u v = true
  sinkFree := G.total
  owner v := match G.owner v with
    | .even => true
    | .odd => false
  prio v := (G.prio v).val

private def toOmegaIdx (d : ℕ) (j : Fin (d / 2)) : Fin ((d + 1) / 2) :=
  ⟨d / 2 - 1 - j.val, by omega⟩

private def ofOmegaTuple (G : ParityGame n d) (f : Fin ((d + 1) / 2) → ℕ)
    (hf : ∀ i : Fin ((d + 1) / 2),
      f i ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card) :
    OddTuple G where
  coord j := ⟨f (toOmegaIdx d j), Nat.lt_succ_of_le <|
    (hf (toOmegaIdx d j)).trans (Finset.card_le_card fun w hw =>
      mem_filter.mpr ⟨mem_univ w, Fin.ext (mem_filter.mp hw).2⟩)⟩

private theorem ofOmegaTuple_trunc_eq {G : ParityGame n d} {p : Fin d}
    {x y : Fin ((d + 1) / 2) → ℕ}
    {hx : ∀ i, x i ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card}
    {hy : ∀ i, y i ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card}
    (heq : Automata.Omega.tupleEqAbove p.val y x) :
    (ofOmegaTuple G y hy).trunc G p = (ofOmegaTuple G x hx).trunc G p := by
  refine OddTuple.ext fun j => ?_
  by_cases hj : j.val < truncLen d p
  · rw [OddTuple.trunc_coord_lt hj, OddTuple.trunc_coord_lt hj]
    exact Fin.ext (heq (toOmegaIdx d j) ((oddPrio_ge_iff d p j).mpr hj))
  · rw [OddTuple.trunc_coord_ge (le_of_not_gt hj), OddTuple.trunc_coord_ge (le_of_not_gt hj)]

private theorem ofOmegaTuple_trunc_lt {G : ParityGame n d} {p : Fin d}
    {x y : Fin ((d + 1) / 2) → ℕ}
    {hx : ∀ i, x i ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card}
    {hy : ∀ i, y i ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card}
    (hlt : Automata.Omega.tupleLtAbove p.val y x) :
    (ofOmegaTuple G y hy).trunc G p < (ofOmegaTuple G x hx).trunc G p := by
  obtain ⟨i, hip, hxy, hhi⟩ := hlt
  have hi_lt : i.val < d / 2 := by
    by_contra hge
    have hemp : (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1) = ∅ :=
      filter_eq_empty_iff.mpr fun w _ hw => by
        have hlt_d : (G.prio w).val < d := (G.prio w).isLt
        dsimp only [toOmegaGame] at hw
        omega
    have hxi := hx i
    rw [hemp, card_empty] at hxi
    omega
  let j : Fin (d / 2) := ⟨d / 2 - 1 - i.val, by omega⟩
  have hji : toOmegaIdx d j = i := Fin.ext (by
    dsimp only [toOmegaIdx, j]
    omega)
  have hj_cut : j.val < truncLen d p := by
    simp only [j, truncLen]
    omega
  refine ⟨j, fun r hr => ?_, ?_⟩
  · have hr_cut : r.val < truncLen d p := Nat.lt_trans hr hj_cut
    rw [OddTuple.trunc_coord_lt hr_cut, OddTuple.trunc_coord_lt hr_cut]
    refine Fin.ext (hhi (toOmegaIdx d r) ?_)
    have hrv : r.val < d / 2 - 1 - i.val := hr
    change i.val < d / 2 - 1 - r.val
    omega
  · rw [OddTuple.trunc_coord_lt hj_cut, OddTuple.trunc_coord_lt hj_cut]
    change y (toOmegaIdx d j) < x (toOmegaIdx d j)
    rwa [hji]

private def ofSmallMeasure (G : ParityGame n d)
    (μ : Automata.Omega.SmallMeasure (Fin n) ((d + 1) / 2))
    (hcap : ∀ u f i, μ u = some f →
      (f i).val ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card)
    (u : Fin n) : ProgVal G :=
  match h : μ u with
  | none => ⊤
  | some f => (ofOmegaTuple G (fun i => (f i).val) (fun i => hcap u f i h) : OddTuple G)

private theorem ofSmallMeasure_edgeProgress {G : ParityGame n d}
    {μ : Automata.Omega.SmallMeasure (Fin n) ((d + 1) / 2)}
    (hcap : ∀ u f i, μ u = some f →
      (f i).val ≤ (univ.filter fun w : Fin n => (toOmegaGame G).prio w = 2 * i.val + 1).card)
    {v w : Fin n}
    (hstep : Automata.Omega.ProgStep (G.prio v).val (μ.valAt v) (μ.valAt w)) :
    EdgeProgress G (G.prio v) (ofSmallMeasure G μ hcap w) (ofSmallMeasure G μ hcap v) := by
  dsimp only [ofSmallMeasure]
  split
  · next hw =>
    split
    · exact edgeProgress_top G (G.prio v) _
    · next fv hv =>
      simp only [Automata.Omega.SmallMeasure.valAt, hv, hw, Option.map_some, Option.map_none,
        Automata.Omega.ProgStep] at hstep
  · next fw hw =>
    split
    · exact edgeProgress_top G (G.prio v) _
    · next fv hv =>
      simp only [Automata.Omega.SmallMeasure.valAt, hv, hw, Option.map_some,
        Automata.Omega.ProgStep] at hstep
      by_cases hev : Even (G.prio v).val
      · simp only [Nat.even_iff.mp hev, ↓reduceIte] at hstep
        simp only [EdgeProgress, hev, ↓reduceIte, TruncLe, ProgVal.trunc, WithTop.coe_le_coe]
        rcases hstep with heq | hlt
        · exact Or.inr (ofOmegaTuple_trunc_eq heq)
        · exact Or.inl (ofOmegaTuple_trunc_lt hlt)
      · have hmod : (G.prio v).val % 2 ≠ 0 := mt Nat.even_iff.mpr hev
        simp only [hmod, ↓reduceIte] at hstep
        simp only [EdgeProgress, hev, ↓reduceIte, TruncLtTop, ProgVal.trunc, WithTop.coe_lt_coe]
        exact Or.inr (ofOmegaTuple_trunc_lt hstep)

private theorem ofSmallMeasure_isProgressMeasure {G : ParityGame n d}
    {μ : Automata.Omega.SmallMeasure (Fin n) ((d + 1) / 2)}
    (hμ : (toOmegaGame G).IsSmallProgressMeasure ((d + 1) / 2) μ) :
    IsParityProgressMeasure G (ofSmallMeasure G μ hμ.1) := by
  intro v
  have hv := hμ.2 v
  cases hown : G.owner v with
  | even =>
    simp only [toOmegaGame, hown, ↓reduceIte] at hv
    obtain ⟨w, hvw, hstep⟩ := hv
    exact ⟨w, hvw, ofSmallMeasure_edgeProgress hμ.1 hstep⟩
  | odd =>
    simp only [toOmegaGame, hown, Bool.false_eq_true, ↓reduceIte] at hv
    exact fun w hvw => ofSmallMeasure_edgeProgress hμ.1 (hv w hvw)

private theorem oddWinsPlay_of_posWinsOddFrom {G : ParityGame n d}
    {τ : Automata.Omega.PosStrategy (Fin n)} {v₀ : Fin n}
    (hτ : (toOmegaGame G).PosWinsOddFrom τ v₀)
    {π : ℕ → Fin n} (hvalid : IsValidPlay G π) (hπ0 : π 0 = v₀)
    (hconf : ConformsTo G .odd τ π) :
    OddWinsPlay G π := by
  choose fAny hfAny using G.total
  let σ : Automata.Omega.HistStrategy (Fin n) := fun h =>
    if G.edge (h.val.getLast h.property) (π h.val.length) = true then π h.val.length
    else fAny (h.val.getLast h.property)
  have hσ_leg : (toOmegaGame G).IsLegalHist true σ := fun h _ => by
    dsimp only [toOmegaGame, σ]
    split_ifs with he
    · exact he
    · exact hfAny _
  have hlen : ∀ k, ((toOmegaGame G).playPrefix σ τ.toHist v₀ k).val.length = k + 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Automata.Omega.ParityGame.playPrefix, List.length_append, List.length_singleton,
        ih]
  have hplay : (toOmegaGame G).playOf σ τ.toHist v₀ = π := funext fun k => by
    induction k with
    | zero => exact hπ0.symm
    | succ k ih =>
      rw [Automata.Omega.ParityGame.playOf_succ, ih]
      have hlast : ((toOmegaGame G).playPrefix σ τ.toHist v₀ k).val.getLast _ = π k := ih
      cases hown : G.owner (π k) with
      | even =>
        rw [ite_eq_left (by simp only [toOmegaGame, hown])]
        change (if G.edge (((toOmegaGame G).playPrefix σ τ.toHist v₀ k).val.getLast _)
            (π ((toOmegaGame G).playPrefix σ τ.toHist v₀ k).val.length) = true then _ else _) = _
        rw [hlast, hlen k, ite_eq_left (hvalid k)]
      | odd =>
        rw [ite_eq_right (by simp only [toOmegaGame, hown, Bool.false_eq_true, not_false_eq_true]),
          Automata.Omega.PosStrategy.toHist, hlast]
        exact (hconf k hown).symm
  obtain ⟨p, hodd, hinf, hbd⟩ := hplay ▸ hτ.2 σ hσ_leg
  obtain ⟨k₀, _, hk₀⟩ := hinf 0
  refine ⟨⟨p, hk₀ ▸ (G.prio (π k₀)).isLt⟩, hodd, fun T => ?_, hbd⟩
  obtain ⟨k, hk, hpk⟩ := hinf T
  exact ⟨k, hk, Fin.ext hpk⟩

/-! #### Completeness, Exact Winning Regions, and Positional Determinacy -/

/-- Completeness of Jurdziński's least progress measure: on `{v | leastProgressMeasure G v = ⊤}`,
Odd has a positional winning strategy. -/
theorem completeness_oddStrategy (G : ParityGame n d) :
    ∃ σO : Fin n → Fin n,
      IsWinningStrategyOddOn G σO {v : Fin n | leastProgressMeasure G v = ⊤} := by
  obtain ⟨_, hunion, _, τ, hτ⟩ := (toOmegaGame G).positional_determinacy
  have hPrio : ∀ u : Fin n, (toOmegaGame G).prio u < 2 * ((d + 1) / 2) := fun u =>
    lt_of_lt_of_le (G.prio u).isLt (by omega)
  have htop_odd : ∀ v₀, leastProgressMeasure G v₀ = ⊤ → v₀ ∈ (toOmegaGame G).winOdd :=
    fun v₀ hv₀ => Or.resolve_left (hunion.symm ▸ Set.mem_univ v₀) fun hvE => by
      obtain ⟨μ, hμ, hsome⟩ :=
        ((toOmegaGame G).mem_winEven_iff_smallProgressMeasure hPrio v₀).mp hvE
      have hle := leastProgressMeasure_le (ofSmallMeasure_isProgressMeasure hμ) v₀
      rw [hv₀, top_le_iff] at hle
      dsimp only [ofSmallMeasure] at hle
      split at hle
      · next hnone => simp only [hnone, Option.isSome_none, Bool.false_eq_true] at hsome
      · exact WithTop.coe_ne_top hle
  rcases (toOmegaGame G).winOdd.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · choose σO hσO using G.total
    exact ⟨σO, fun v _ => hσO v, fun v₀ hv₀ => (hemp ▸ htop_odd v₀ hv₀ : v₀ ∈ (∅ : Set _)).elim⟩
  · exact ⟨τ, fun v hown => (hτ u₀ hu₀).1 v (by simp only [toOmegaGame, hown]),
      fun v₀ hv₀ π hvalid hπ0 hconf =>
        oddWinsPlay_of_posWinsOddFrom (hτ v₀ (htop_odd v₀ hv₀)) hvalid hπ0 hconf⟩

/-- Exact characterization of Even's winning region: Even wins from `v` iff
`leastProgressMeasure G v ≠ ⊤`. -/
theorem evenWinsFrom_iff_leastProgressMeasure_ne_top (G : ParityGame n d) (v : Fin n) :
    EvenWinsFrom G v ↔ leastProgressMeasure G v ≠ ⊤ := by
  constructor
  · intro hEv heq
    obtain ⟨σO, hO⟩ := completeness_oddStrategy G
    refine not_evenWinsFrom_and_oddWinsFrom G v ⟨hEv, ⟨σO, hO.1, fun u hu => ?_⟩⟩
    exact hO.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact heq)
  · intro hne
    have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
    refine ⟨evenStrategy G (leastProgressMeasure G), hsound.1, fun u hu => ?_⟩
    exact hsound.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact hne)

/-- Exact characterization of Odd's winning region: Odd wins from `v` iff
`leastProgressMeasure G v = ⊤`. -/
theorem oddWinsFrom_iff_leastProgressMeasure_eq_top (G : ParityGame n d) (v : Fin n) :
    OddWinsFrom G v ↔ leastProgressMeasure G v = ⊤ := by
  constructor
  · intro hOdd; by_contra hne
    exact not_evenWinsFrom_and_oddWinsFrom G v
      ⟨(evenWinsFrom_iff_leastProgressMeasure_ne_top G v).mpr hne, hOdd⟩
  · intro heq
    obtain ⟨σO, hO⟩ := completeness_oddStrategy G
    refine ⟨σO, hO.1, fun u hu => ?_⟩
    exact hO.2 u (by rw [Set.mem_singleton_iff.mp hu]; exact heq)

/-- Uniform positional determinacy of finite total parity games, refining the internal Zielonka
attractor-induction positional-determinacy proof (via `completeness_oddStrategy`) with the
computable `leastProgressMeasure` winning-region partition and `evenStrategy` extraction. -/
theorem positional_determinacy (G : ParityGame n d) :
    ∃ σO : Fin n → Fin n,
      IsWinningStrategyEvenOn G (evenStrategy G (leastProgressMeasure G))
        {v : Fin n | leastProgressMeasure G v ≠ ⊤} ∧
      IsWinningStrategyOddOn G σO {v : Fin n | leastProgressMeasure G v = ⊤} := by
  obtain ⟨σO, hO⟩ := completeness_oddStrategy G
  exact ⟨σO, soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G), hO⟩

/-! ### 5. Combinatorial Lift-Trace Edge Counts & Specializations -/

/-- A list `vs` of vertices is a valid strict single-vertex lifting trace from `ρ₀` if each step
strictly increases the lifted vertex's measure. -/
@[expose] def StrictLiftTrace (G : ParityGame n d) : List (Fin n) → (Fin n → ProgVal G) → Prop
  | [], _ => True
  | v :: vs, ρ => ρ v < lift G ρ v ∧ StrictLiftTrace G vs (liftAt G ρ v)

/-- Result of applying a sequence of single-vertex lifts `liftAt G` starting from `ρ₀`. -/
@[expose] def applyLifts (G : ParityGame n d) (vs : List (Fin n)) (ρ₀ : Fin n → ProgVal G) :
    Fin n → ProgVal G :=
  vs.foldl (liftAt G) ρ₀

/-- Combinatorial sum of outgoing degrees `G.outdeg v` along a lifting trace `vs`. Counts
edge-progress evaluations for strictly successful lifts only; does not charge `⌊d / 2⌋`-coordinate
tuple comparisons, liftable-vertex search, or `List.finRange n` scans in `lift`. -/
@[expose] def strictLiftEdgeWork (G : ParityGame n d) (vs : List (Fin n)) : ℕ :=
  (vs.map G.outdeg).sum

/-- Combinatorial sum of incoming degrees `G.indeg v` (predecessor-notification triggers) along a
lifting trace `vs`. Omits the initial `|E|` worklist seeding pass and does not charge
`⌊d / 2⌋`-coordinate tuple comparisons or liftable-vertex scheduling. -/
@[expose] def inEdgeTriggerWork (G : ParityGame n d) (vs : List (Fin n)) : ℕ :=
  (vs.map G.indeg).sum

private theorem applyLifts_le_of_pm {G : ParityGame n d} {ρ₀ ρ : Fin n → ProgVal G}
    (hpm : IsParityProgressMeasure G ρ) (h0 : ρ₀ ≤ ρ) (vs : List (Fin n)) :
    applyLifts G vs ρ₀ ≤ ρ := by
  induction vs generalizing ρ₀ with
  | nil => exact h0
  | cons v vs ih =>
    refine ih (fun u => ?_)
    dsimp only [liftAt]
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self]
      exact max_le (h0 u) (le_trans (lift_mono G u h0)
        ((isParityProgressMeasure_iff_lift_le G ρ).mp hpm u))
    · simp only [Function.update_of_ne huv]; exact h0 u

private theorem strictLiftTrace_count_rank {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (u : Fin n) :
    (ρ₀ u).rank + vs.count u ≤ (applyLifts G vs ρ₀ u).rank := by
  induction vs generalizing ρ₀ with
  | nil => simp only [List.count_nil, add_zero, applyLifts, List.foldl_nil, le_refl]
  | cons v vs ih =>
    obtain ⟨hlt, htail⟩ := h
    have hih := ih htail
    simp only [applyLifts, List.foldl_cons] at hih ⊢
    by_cases huv : u = v
    · subst huv
      have hupd : liftAt G ρ₀ u u = lift G ρ₀ u := by
        simp only [liftAt, Function.update_self, max_eq_right (le_of_lt hlt)]
      have hrank_lt : (ρ₀ u).rank < (liftAt G ρ₀ u u).rank := by
        rw [hupd]; exact ProgVal.rank_lt_iff.mpr hlt
      rw [List.count_cons_self]; omega
    · have hcnt : (v :: vs).count u = vs.count u := List.count_cons_of_ne (Ne.symm huv)
      have hupd : liftAt G ρ₀ v u = ρ₀ u := by simp only [liftAt, Function.update_of_ne huv]
      rw [hupd] at hih; rw [hcnt]; exact hih

/-- Per-vertex strict lift bound: every vertex `u` is strictly lifted at most
`G.maxRank = ∏ j, (oddCount G j + 1)` times in any valid lifting trace. -/
theorem strictLiftTrace_count_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (u : Fin n) :
    vs.count u ≤ G.maxRank := by
  have h1 := strictLiftTrace_count_rank h u
  have h2 := (applyLifts G vs ρ₀ u).rank_le_maxRank
  omega

private theorem list_map_sum_eq_finset_sum {f : Fin n → ℕ} (vs : List (Fin n)) :
    (vs.map f).sum = ∑ u : Fin n, vs.count u * f u := by
  induction vs with
  | nil => simp only [List.map_nil, List.sum_nil, List.count_nil, zero_mul, Finset.sum_const_zero]
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h1 := Finset.add_sum_erase Finset.univ (fun u : Fin n => (v :: vs).count u * f u)
      (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ (fun u : Fin n => vs.count u * f u)
      (Finset.mem_univ v)
    have hrest : ∑ u ∈ Finset.univ.erase v, (v :: vs).count u * f u =
        ∑ u ∈ Finset.univ.erase v, vs.count u * f u :=
      Finset.sum_congr rfl fun u hu => by
        rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hu).1)]
    rw [← h1, ← h2, hrest, List.count_cons_self]; ring

/-- Total strict lifts in any arbitrary-order lifting trace is bounded by
`n * ∏ j, (oddCount G j + 1)`. -/
theorem strictLiftTrace_length_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    vs.length ≤ G.maxTotalRank := by
  have hlen : vs.length = ∑ u : Fin n, vs.count u := by
    have h1 := list_map_sum_eq_finset_sum (f := fun _ : Fin n => 1) vs
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using h1
  rw [hlen]
  calc ∑ u : Fin n, vs.count u
      ≤ ∑ _u : Fin n, G.maxRank := Finset.sum_le_sum fun u _ => strictLiftTrace_count_le h u
    _ = G.maxTotalRank := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ParityGame.maxTotalRank]

private theorem trace_weighted_sum_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) (w : Fin n → ℕ) :
    (vs.map w).sum ≤ (∑ u : Fin n, w u) * G.maxRank := by
  rw [list_map_sum_eq_finset_sum]
  calc ∑ u : Fin n, vs.count u * w u
      ≤ ∑ u : Fin n, G.maxRank * w u :=
        Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (strictLiftTrace_count_le h u)
    _ = (∑ u : Fin n, w u) * G.maxRank := by rw [← Finset.mul_sum, Nat.mul_comm]

/-- Combinatorial outgoing-degree sum bound along any strict lifting trace:
`strictLiftEdgeWork G vs ≤ |E| * ∏ j, (oddCount G j + 1)`. -/
theorem strictLiftEdgeWork_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * G.maxRank :=
  trace_weighted_sum_le h G.outdeg

/-- Combinatorial incoming predecessor-trigger sum bound along any strict lifting trace:
`inEdgeTriggerWork G vs ≤ |E| * ∏ j, (oddCount G j + 1)`. -/
theorem inEdgeTriggerWork_le {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    inEdgeTriggerWork G vs ≤ G.edgeCount * G.maxRank := by
  unfold inEdgeTriggerWork
  simpa only [G.sum_indeg_eq_edgeCount] using trace_weighted_sum_le h G.indeg

/-- Confluence of chaotic/arbitrary-order lifting: any lifting trace from `⊥` that terminates
at a locally stable measure produces the exact least parity progress measure. -/
theorem strictLiftTrace_eq_leastProgressMeasure {G : ParityGame n d} {vs : List (Fin n)}
    (hstable : ∀ v : Fin n,
      ¬ (applyLifts G vs (fun _ => ⊥) v < lift G (applyLifts G vs (fun _ => ⊥)) v)) :
    applyLifts G vs (fun _ => ⊥) = leastProgressMeasure G := by
  have hpm : IsParityProgressMeasure G (applyLifts G vs (fun _ => ⊥)) :=
    (isParityProgressMeasure_iff_lift_le G _).mpr fun v => le_of_not_gt (hstable v)
  exact le_antisymm
    (applyLifts_le_of_pm (leastProgressMeasure_isProgressMeasure G) (fun _ => bot_le) vs)
    (leastProgressMeasure_le hpm)

private theorem potential_lt_liftAt {G : ParityGame n d} {ρ : Fin n → ProgVal G} {v : Fin n}
    (hv : ρ v < lift G ρ v) : potential G ρ < potential G (liftAt G ρ v) :=
  potential_lt_of_lt (le_liftAt G ρ v) fun heq => by
    have h1 : liftAt G ρ v v = ρ v := congrFun heq.symm v
    simp only [liftAt, Function.update_self, max_eq_right (le_of_lt hv)] at h1
    exact _root_.lt_irrefl _ (h1 ▸ hv)

private theorem exists_strictLiftTrace_to_stable (G : ParityGame n d) :
    ∀ (k : ℕ) (ρ : Fin n → ProgVal G), G.maxTotalRank - potential G ρ ≤ k →
      ∃ vs : List (Fin n), StrictLiftTrace G vs ρ ∧
        ∀ v : Fin n, ¬ (applyLifts G vs ρ v < lift G (applyLifts G vs ρ) v) := by
  intro k
  induction k with
  | zero =>
    intro ρ hk
    refine ⟨[], trivial, fun v hv => ?_⟩
    simp only [applyLifts, List.foldl_nil] at hv
    have hlt := potential_lt_liftAt hv
    have hcap := potential_le_maxTotalRank G (liftAt G ρ v)
    omega
  | succ k ih =>
    intro ρ hk
    by_cases hstable : ∀ v : Fin n, ¬ (ρ v < lift G ρ v)
    · exact ⟨[], trivial, hstable⟩
    · push Not at hstable
      obtain ⟨v, hv⟩ := hstable
      have hlt := potential_lt_liftAt hv
      obtain ⟨vs, htrace, hfin⟩ := ih (liftAt G ρ v) (by omega)
      exact ⟨v :: vs, ⟨hv, htrace⟩, hfin⟩

/-- Existence of a terminating strict single-vertex lifting trace from `⊥` reaching
`leastProgressMeasure G`, linking asynchronous trace bounds (`strictLiftEdgeWork_le`,
`inEdgeTriggerWork_le`, `strictLiftTrace_length_le`) directly to solving `G`. -/
theorem exists_strictLiftTrace_eq_leastProgressMeasure (G : ParityGame n d) :
    ∃ vs : List (Fin n),
      StrictLiftTrace G vs (fun _ => ⊥) ∧
      applyLifts G vs (fun _ => ⊥) = leastProgressMeasure G := by
  obtain ⟨vs, htrace, hstable⟩ :=
    exists_strictLiftTrace_to_stable G G.maxTotalRank (fun _ => ⊥) (Nat.sub_le _ _)
  exact ⟨vs, htrace, strictLiftTrace_eq_leastProgressMeasure hstable⟩

/-- Combined AM-GM outgoing-degree trace bound:
`(d / 2)^(d / 2) * strictLiftEdgeWork G vs ≤ |E| * (n + d / 2)^(d / 2)`. -/
theorem strictLiftEdgeWork_am_gm_bound {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    (d / 2) ^ (d / 2) * strictLiftEdgeWork G vs ≤ G.edgeCount * (n + d / 2) ^ (d / 2) := by
  calc (d / 2) ^ (d / 2) * strictLiftEdgeWork G vs
      ≤ (d / 2) ^ (d / 2) * (G.edgeCount * G.maxRank) :=
        Nat.mul_le_mul_left _ (strictLiftEdgeWork_le h)
    _ = G.edgeCount * ((d / 2) ^ (d / 2) * G.maxRank) := by ring
    _ ≤ G.edgeCount * (n + d / 2) ^ (d / 2) := Nat.mul_le_mul_left _ (maxRank_am_gm_bound G)

/-- Combined truncation-free ceiling-power outgoing-degree trace bound for `1 ≤ d / 2`. -/
theorem strictLiftEdgeWork_ceil_bound {G : ParityGame n d} (hk : 1 ≤ d / 2) {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * ((n + d / 2 - 1) / (d / 2) + 1) ^ (d / 2) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_ceil_bound G hk))

/-- Fixed-priority combinatorial trace edge-count bound: for any priority bound `d`,
`strictLiftEdgeWork G vs ≤ |E| * (n + 1)^(d / 2)`. -/
theorem strictLiftEdgeWork_poly_fixed_d {G : ParityGame n d} {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * (n + 1) ^ (d / 2) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_le_succ_pow G))

/-- Combinatorial synchronous-round edge-count product bound:
`G.maxTotalRank * |E| ≤ n * |E| * (n + 1)^(d / 2)`. -/
theorem syncLiftEdgeWork_le (G : ParityGame n d) :
    G.maxTotalRank * G.edgeCount ≤ n * G.edgeCount * (n + 1) ^ (d / 2) := by
  calc G.maxTotalRank * G.edgeCount
      = n * G.edgeCount * G.maxRank := by rw [ParityGame.maxTotalRank]; ring
    _ ≤ n * G.edgeCount * (n + 1) ^ (d / 2) := Nat.mul_le_mul_left _ (maxRank_le_succ_pow G)

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`, including Büchi/co-Büchi games): `G.maxRank ≤ n + 1`. -/
theorem maxRank_le_of_d_le_three (G : ParityGame n d) (hd : d ≤ 3) :
    G.maxRank ≤ n + 1 := by
  have hk : d / 2 ≤ 1 := by omega
  calc G.maxRank
      ≤ (n + 1) ^ (d / 2) := maxRank_le_succ_pow G
    _ ≤ (n + 1) ^ 1 := Nat.pow_le_pow_right (Nat.succ_pos n) hk
    _ = n + 1 := pow_one (n + 1)

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`, including Büchi/co-Büchi games):
`strictLiftEdgeWork G vs ≤ |E| * (n + 1)`. -/
theorem strictLiftEdgeWork_le_of_d_le_three {G : ParityGame n d} (hd : d ≤ 3) {vs : List (Fin n)}
    {ρ₀ : Fin n → ProgVal G} (h : StrictLiftTrace G vs ρ₀) :
    strictLiftEdgeWork G vs ≤ G.edgeCount * (n + 1) :=
  le_trans (strictLiftEdgeWork_le h) (Nat.mul_le_mul_left _ (maxRank_le_of_d_le_three G hd))

/-- Specialization to `d ≤ 3` (`d / 2 ≤ 1`): synchronous-round upper bound `n * (n + 1)`. -/
theorem maxTotalRank_le_of_d_le_three (G : ParityGame n d) (hd : d ≤ 3) :
    G.maxTotalRank ≤ n * (n + 1) :=
  Nat.mul_le_mul_left n (maxRank_le_of_d_le_three G hd)

/-- For `d ≤ 1` (all priorities are `0`, even), the least progress measure is identically `⊥`. -/
theorem leastProgressMeasure_eq_bot_of_d_le_one (G : ParityGame n d) (hd : d ≤ 1) :
    leastProgressMeasure G = fun _ => ⊥ := by
  have hpm : IsParityProgressMeasure G (fun _ => ⊥) := fun v => by
    have h0 : (G.prio v).val = 0 := by have := (G.prio v).isLt; omega
    have hev : Even (G.prio v).val := h0 ▸ ⟨0, rfl⟩
    have hstep : EdgeProgress G (G.prio v) ⊥ ⊥ := by
      simp only [EdgeProgress, hev, ↓reduceIte, TruncLe, le_refl]
    cases G.owner v
    · obtain ⟨w, hvw⟩ := G.total v; exact ⟨w, hvw, hstep⟩
    · exact fun _ _ => hstep
  exact le_antisymm (leastProgressMeasure_le hpm) (fun _ => bot_le)

/-- For `d ≤ 3` (including Büchi/co-Büchi games), any vertex in Even's winning region undergoes
strictly fewer than `n` strict lifts (`≤ n - 1`) in any valid lifting trace from `⊥`. -/
theorem win_vertex_lift_lt_n_of_d_le_three {G : ParityGame n d} (hd : d ≤ 3) {vs : List (Fin n)}
    (h : StrictLiftTrace G vs (fun _ => ⊥)) {v : Fin n} (hwin : leastProgressMeasure G v ≠ ⊤) :
    vs.count v < n := by
  have hle_lpm :=
    applyLifts_le_of_pm (leastProgressMeasure_isProgressMeasure G) (fun _ => bot_le) vs
  have hcnt := strictLiftTrace_count_rank h v
  rw [ProgVal.rank_bot, zero_add] at hcnt
  have hfin_rank : (leastProgressMeasure G v).rank < G.maxRank := by
    cases hval : leastProgressMeasure G v with
    | none => exact absurd hval hwin
    | some t => exact t.rank_lt_maxRank
  have hrank_le : (applyLifts G vs (fun _ => ⊥) v).rank ≤ (leastProgressMeasure G v).rank :=
    ProgVal.rank_le_iff.mpr (hle_lpm v)
  have hmax_le : G.maxRank ≤ n := by
    have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
    let σE := evenStrategy G (leastProgressMeasure G)
    let σO : Fin n → Fin n := fun u => (G.outNeighbors u).min' (G.outNeighbors_nonempty u)
    have hOvalid : IsValidStrategyFor G .odd σO := fun u _ =>
      G.mem_outNeighbors.mp (Finset.min'_mem _ (G.outNeighbors_nonempty u))
    let π := inducedPlay G σE σO v
    obtain ⟨p, hp_ev, hinf, _⟩ := hsound.2 v hwin π
      (inducedPlay_valid hsound.1 hOvalid v) rfl (inducedPlay_conforms_even G _ _ v)
    obtain ⟨t, _, hpt⟩ := hinf 0
    have heven_v : Even (G.prio (π t)).val := hpt ▸ hp_ev
    rcases (by omega : d / 2 = 0 ∨ d / 2 = 1) with hk0 | hk1
    · have h1 : G.maxRank = 1 :=
        Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by subst hn0; exact Fin.elim0 v
      omega
    · have hprod : G.maxRank = G.oddCount ⟨0, by omega⟩ + 1 := by
        unfold ParityGame.maxRank
        have hcard : ∀ (k : ℕ) (hk : k = 1) (f : Fin k → ℕ),
            ∏ j : Fin k, f j = f ⟨0, by omega⟩ := fun k hk f => by
          subst hk; exact Fin.prod_univ_one f
        exact hcard (d / 2) hk1 (fun j => G.oddCount j + 1)
      have hne_odd : G.prio (π t) ≠ oddPrio d ⟨0, by omega⟩ := fun heq =>
        Nat.not_even_iff_odd.mpr (heq ▸ oddPrio_odd d ⟨0, by omega⟩) heven_v
      have hlt_card : G.oddCount ⟨0, by omega⟩ < n := by
        have hss : (Finset.univ.filter fun u : Fin n => G.prio u = oddPrio d ⟨0, by omega⟩) ⊂
            Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
          ⟨π t, Finset.mem_univ _, by simp only [mem_filter, mem_univ, true_and]; exact hne_odd⟩
        simpa only [ParityGame.oddCount, Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card hss
      omega
  omega

/-! #### 1-Player Even Parity Game Cycle-Detection Characterization & Computable Solver -/

/-- A 1-player Even parity game: every vertex is owned by Even. -/
@[expose] def IsOnePlayerEven (G : ParityGame n d) : Prop :=
  ∀ v : Fin n, G.owner v = .even

/-- `u` can reach `v` in `G` via a directed walk of length at most `k`. -/
@[expose] def ReachInLe (G : ParityGame n d) (u v : Fin n) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ f : ℕ → Fin n, f 0 = u ∧ f m = v ∧ ∀ i < m, G.edge (f i) (f (i + 1)) = true

/-- Vertex `c` has even priority `p` and lies on a nonempty directed cycle of length `L` with
`1 ≤ L ≤ n` whose vertices all have priority `≤ p`. -/
@[expose] def HasBoundedEvenCycle (G : ParityGame n d) (c : Fin n) : Prop :=
  Even (G.prio c).val ∧
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n ∧
      ∃ f : ℕ → Fin n, f 0 = c ∧ f L = c ∧
        (∀ i < L, G.edge (f i) (f (i + 1)) = true) ∧
        (∀ i ≤ L, G.prio (f i) ≤ G.prio c)

private theorem fin_pigeonhole_lt {m : ℕ} (hm : n ≤ m) (f : ℕ → Fin n) :
    ∃ a b : ℕ, a < b ∧ b ≤ m ∧ f a = f b := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (m + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hfab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) => f i.val) hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hfab.symm
      (by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega)
  exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hfab⟩

private theorem reachInLe_shorten {G : ParityGame n d} {P : Fin n → Prop}
    {u v : Fin n} {m : ℕ} {f : ℕ → Fin n} (hf0 : f 0 = u) (hfm : f m = v)
    (hE : ∀ i < m, G.edge (f i) (f (i + 1)) = true) (hP : ∀ i ≤ m, P (f i)) :
    ∃ m' < n, ∃ g : ℕ → Fin n, g 0 = u ∧ g m' = v ∧
      (∀ i < m', G.edge (g i) (g (i + 1)) = true) ∧ (∀ i ≤ m', P (g i)) := by
  classical
  have hex : ∃ k : ℕ, ∃ g : ℕ → Fin n, g 0 = u ∧ g k = v ∧
      (∀ i < k, G.edge (g i) (g (i + 1)) = true) ∧ (∀ i ≤ k, P (g i)) :=
    ⟨m, f, hf0, hfm, hE, hP⟩
  let k := Nat.find hex
  obtain ⟨g, hg0, hgk, hgE, hgP⟩ := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    obtain ⟨a, b, hlt, hbk_le, hgab⟩ := fin_pigeonhole_lt (by omega : n ≤ k) g
    let k' := k - (b - a)
    let g' : ℕ → Fin n := fun i => if i ≤ a then g i else g (i + (b - a))
    have hg'k : g' k' = v := by
      simp only [g']; split_ifs with hle
      · have hbk : b = k := by omega
        have hak' : k' = a := by omega
        rw [hak', hgab, hbk, hgk]
      · have hadd : k' + (b - a) = k := by omega
        rw [hadd, hgk]
    have hg'E : ∀ i < k', G.edge (g' i) (g' (i + 1)) = true := by
      intro i hi
      by_cases hia : i < a
      · simp only [g', le_of_lt hia, Nat.succ_le_of_lt hia, ↓reduceIte]; exact hgE i (by omega)
      · by_cases hieq : i = a
        · rw [hieq]
          simp only [g', le_rfl, not_le_of_gt (Nat.lt_succ_self a), ↓reduceIte]
          have hadd : a + 1 + (b - a) = b + 1 := by omega
          rw [hadd, hgab]; exact hgE b (by omega)
        · have h1 : ¬ (i ≤ a) := by omega
          have h2 : ¬ (i + 1 ≤ a) := by omega
          simp only [g', h1, h2, ↓reduceIte]
          have hadd : i + 1 + (b - a) = i + (b - a) + 1 := by omega
          rw [hadd]; exact hgE (i + (b - a)) (by omega)
    have hg'P : ∀ i ≤ k', P (g' i) := fun i hi => by
      simp only [g']; split_ifs <;> exact hgP _ (by omega)
    exact Nat.find_min hex (by omega : k' < k)
      ⟨g', by simp only [g', Nat.zero_le, ↓reduceIte, hg0], hg'k, hg'E, hg'P⟩
  exact ⟨k, hk_lt, g, hg0, hgk, hgE, hgP⟩

private theorem onePlayerEven_win_imp_evenCycle {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    {v₀ : Fin n} (hne : leastProgressMeasure G v₀ ≠ ⊤) :
    ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c := by
  have hsound := soundness_evenStrategy (leastProgressMeasure_isProgressMeasure G)
  let σ := evenStrategy G (leastProgressMeasure G)
  let π : ℕ → Fin n := fun t => σ^[t] v₀
  have hvalid : IsValidPlay G π := fun t => by
    simp only [π, Function.iterate_succ_apply']; exact hsound.1 _ (h1 _)
  have hwin : EvenWinsPlay G π :=
    hsound.2 v₀ hne π hvalid rfl (fun t _ => by simp only [π, Function.iterate_succ_apply', σ])
  obtain ⟨a, b, hlt, hbn, hπab⟩ := fin_pigeonhole_lt le_rfl π
  let L := b - a
  have hL1 : 1 ≤ L := by omega
  have hper : ∀ k : ℕ, π (a + k) = π (a + k % L) := by
    have hstep_per : ∀ t : ℕ, π (a + L + t) = π (a + t) := fun t => by
      induction t with
      | zero => simpa only [add_zero, show a + L = b by omega] using hπab.symm
      | succ t ih => simp only [π, ← Nat.add_assoc, Function.iterate_succ_apply'] at ih ⊢; rw [ih]
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      by_cases hkL : k < L
      · rw [Nat.mod_eq_of_lt hkL]
      · have heq2 : k % L = (k - L) % L := by
          conv_lhs => rw [show k = (k - L) + L by omega, Nat.add_mod_right]
        rw [show a + k = a + L + (k - L) by omega, hstep_per (k - L), ihk (k - L) (by omega), heq2]
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin L => G.prio (π (a + i.val))) ⟨⟨0, hL1⟩, Finset.mem_univ _⟩
  let c := π (a + imax.val)
  have hdom : IsDominantPrio G π (G.prio c) := by
    refine ⟨fun T => ⟨a + ((T + 1) * L + imax.val), by nlinarith, ?_⟩, a, fun t ht => ?_⟩
    · rw [hper, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt imax.isLt]
    · rw [show t = a + (t - a) by omega, hper]
      exact himax ⟨(t - a) % L, Nat.mod_lt _ hL1⟩ (Finset.mem_univ _)
  obtain ⟨p, hp_ev, hp_dom⟩ := hwin
  have hc_ev : Even (G.prio c).val :=
    ((exists_unique_dominantPrio G π).unique hdom hp_dom).symm ▸ hp_ev
  obtain ⟨m', hm', g, hg0, hgm', hgE, _⟩ := reachInLe_shorten (P := fun _ => True)
    (u := v₀) (v := c) (m := a + imax.val) (f := π) rfl rfl
    (fun i _ => hvalid i) (fun _ _ => trivial)
  refine ⟨c, ⟨m', by omega, g, hg0, hgm', hgE⟩, hc_ev, L, hL1, by omega,
    fun i => π (a + imax.val + i), by simp only [add_zero, c], ?_,
    fun i _ => hvalid (a + imax.val + i), fun i _ => ?_⟩
  · dsimp only
    rw [show a + imax.val + L = a + (imax.val + L) by omega, hper, Nat.add_mod_right,
      Nat.mod_eq_of_lt imax.isLt]
  · dsimp only
    rw [show a + imax.val + i = a + (imax.val + i) by omega, hper]
    exact himax ⟨(imax.val + i) % L, Nat.mod_lt _ hL1⟩ (Finset.mem_univ _)

private theorem onePlayerEven_evenCycle_imp_win {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    {v₀ : Fin n} (h : ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c) :
    leastProgressMeasure G v₀ ≠ ⊤ := by
  rcases h with ⟨c, ⟨m, _, g, hg0, hgm, hgE⟩, hc_ev, L, hL1, _, f, hf0, hfL, hfE, hfP⟩
  intro heq_top
  obtain ⟨σO, hO⟩ := completeness_oddStrategy G
  let π : ℕ → Fin n := fun t => if t < m then g t else f ((t - m) % L)
  have hvalid : IsValidPlay G π := by
    intro t
    by_cases ht : t + 1 < m
    · have htm : t < m := by omega
      simp only [π, htm, ht, ↓reduceIte]; exact hgE t htm
    · by_cases htm : t < m
      · have heq : t + 1 = m := by omega
        simp only [π, htm, ht, ↓reduceIte]
        rw [heq, Nat.sub_self, Nat.zero_mod, hf0, ← hgm, ← heq]; exact hgE t htm
      · simp only [π, htm, ht, ↓reduceIte, show t + 1 - m = t - m + 1 by omega]
        by_cases hlast : (t - m) % L = L - 1
        · have hnext : (t - m + 1) % L = 0 := by
            rw [← nat_add_one_mod, hlast, Nat.sub_add_cancel hL1, Nat.mod_self]
          rw [hlast, hnext, hf0, ← hfL]
          have hstep := hfE (L - 1) (by omega)
          rwa [Nat.sub_add_cancel hL1] at hstep
        · have hlt_mod := Nat.mod_lt (t - m) hL1
          have hnext : (t - m + 1) % L = (t - m) % L + 1 := by
            rw [← nat_add_one_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hnext]; exact hfE ((t - m) % L) hlt_mod
  have hπ0 : π 0 = v₀ := by
    simp only [π]; split_ifs with h0
    · exact hg0
    · have hm0 : m = 0 := by omega
      rw [Nat.zero_sub, Nat.zero_mod, hf0, ← hgm, hm0, hg0]
  have hconfO : ConformsTo G .odd σO π := fun t hown =>
    absurd ((h1 (π t)).symm.trans hown) (by decide)
  have hOdd : OddWinsPlay G π := hO.2 v₀ heq_top π hvalid hπ0 hconfO
  have hdom : IsDominantPrio G π (G.prio c) :=
    ⟨fun T => ⟨m + (T + 1) * L, by nlinarith, by
      have hnot : ¬ (m + (T + 1) * L < m) := by omega
      simp only [π, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hf0]⟩,
     m, fun t ht => by
      simp only [π, not_lt_of_ge ht, ↓reduceIte]
      exact hfP ((t - m) % L) (le_of_lt (Nat.mod_lt _ hL1))⟩
  exact (evenWinsPlay_iff_not_oddWinsPlay G π).mp ⟨G.prio c, hc_ev, hdom⟩ hOdd

/-- Exact cycle-detection characterization for 1-player Even parity games:
Even wins from `v₀` (equivalently `leastProgressMeasure G v₀ ≠ ⊤`) iff `v₀` can reach in
`< n` steps a vertex `c` lying on an even-dominated cycle of length `1 ≤ L ≤ n`. -/
theorem onePlayerEven_win_iff_evenCycle {G : ParityGame n d} (h1 : IsOnePlayerEven G) (v₀ : Fin n) :
    leastProgressMeasure G v₀ ≠ ⊤ ↔
      ∃ c : Fin n, ReachInLe G v₀ c (n - 1) ∧ HasBoundedEvenCycle G c :=
  ⟨onePlayerEven_win_imp_evenCycle h1, onePlayerEven_evenCycle_imp_win h1⟩

/-- Generic computable one-step backward reachability restricted to vertices satisfying `P`. -/
@[expose] def predBackStep (G : ParityGame n d) (P : Fin n → Bool) (S : Fin n → Bool) :
    Fin n → Bool :=
  fun u => S u || (P u && (List.finRange n).any fun w => G.edge u w && S w)

/-- Computable test whether vertex `c` has even priority and reaches itself in `1 .. n + 1` steps
within `{u | G.prio u ≤ G.prio c}` (equivalently `1 .. n` steps by pigeonhole). -/
@[expose] def hasEvenCycleAt (G : ParityGame n d) (c : Fin n) : Bool :=
  if (G.prio c).val % 2 = 0 then
    let init : Fin n → Bool := fun u => decide (G.prio u ≤ G.prio c) && G.edge u c
    ((predBackStep G fun u => decide (G.prio u ≤ G.prio c))^[n] init) c
  else false

/-- Computable reference solver for 1-player Even parity games via `≤ n`-step backward
reachability from bounded even-dominated cycles. Carries a correctness proof only
(`onePlayerEvenSolve_iff_leastProgressMeasure`), with no machine running-time bound. -/
@[expose] def onePlayerEvenSolve (G : ParityGame n d) : Fin n → Bool :=
  (predBackStep G fun _ => true)^[n] (hasEvenCycleAt G)

private theorem predBackStep_iter_iff (G : ParityGame n d) (P init : Fin n → Bool) (k : ℕ)
    (u : Fin n) :
    ((predBackStep G P)^[k] init) u = true ↔
      ∃ m ≤ k, ∃ f : ℕ → Fin n, f 0 = u ∧ init (f m) = true ∧
        (∀ i < m, P (f i) = true ∧ G.edge (f i) (f (i + 1)) = true) := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨fun h => ⟨0, le_rfl, fun _ => u, rfl, h, fun i hi => by omega⟩, ?_⟩
    rintro ⟨m, hm, f, hf0, hfm, _⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; simpa only [hf0] using hfm
  | succ k ih =>
    rw [Function.iterate_succ_apply' (predBackStep G P) k]
    simp only [predBackStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.mem_finRange, true_and]
    constructor
    · rintro (hprev | ⟨hPu, w, hvw, hwprev⟩)
      · obtain ⟨m, hm, f, hf0, hfm, hfstep⟩ := (ih u).mp hprev
        exact ⟨m, by omega, f, hf0, hfm, hfstep⟩
      · obtain ⟨m, hm, f, hf0, hfm, hfstep⟩ := (ih w).mp hwprev
        refine ⟨m + 1, by omega, fun i => match i with | 0 => u | r + 1 => f r, rfl, hfm,
          fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨hPu, by simpa only [hf0] using hvw⟩
        | succ r => exact hfstep r (by omega)
    · rintro ⟨m, hm, f, hf0, hfm, hfstep⟩
      cases m with
      | zero => exact Or.inl ((ih u).mpr ⟨0, Nat.zero_le k, f, hf0, hfm, fun i hi => by omega⟩)
      | succ m' =>
        obtain ⟨hPu, hvw⟩ := hfstep 0 (Nat.succ_pos m')
        exact Or.inr ⟨hf0 ▸ hPu, f 1, hf0 ▸ hvw,
          (ih (f 1)).mpr ⟨m', by omega, fun i => f (i + 1), rfl, hfm,
            fun i hi => hfstep (i + 1) (by omega)⟩⟩

private theorem hasEvenCycleAt_iff (G : ParityGame n d) (c : Fin n) :
    hasEvenCycleAt G c = true ↔ HasBoundedEvenCycle G c := by
  unfold hasEvenCycleAt HasBoundedEvenCycle
  by_cases hev : Even (G.prio c).val
  · have hmod : (G.prio c).val % 2 = 0 := Nat.even_iff.mp hev
    simp only [hmod, ↓reduceIte, predBackStep_iter_iff, hev, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨m, _, f, hf0, ⟨hpm, hm_edge⟩, hfstep⟩
      obtain ⟨m', hm', g, hg0, hgm', hgE, hgP⟩ :=
        reachInLe_shorten (P := fun x => G.prio x ≤ G.prio c) (u := c) (v := f m) (m := m) (f := f)
          hf0 rfl (fun i hi => (hfstep i hi).2)
          (fun i hi => by
            rcases lt_or_eq_of_le hi with hlt | rfl
            · exact (hfstep i hlt).1
            · exact hpm)
      refine ⟨m' + 1, by omega, by omega, fun i => if i ≤ m' then g i else c,
        by simp only [Nat.zero_le, ↓reduceIte, hg0],
        by simp only [not_le_of_gt (Nat.lt_succ_self m'), ↓reduceIte],
        fun i hi => ?_, fun i _ => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · simp only [le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceIte]; exact hgE i hlt
        · subst heq
          simp only [le_rfl, not_le_of_gt (Nat.lt_succ_self i), ↓reduceIte, hgm']
          exact hm_edge
      · dsimp only
        split_ifs with hle
        · exact hgP i hle
        · exact le_rfl
    · rintro ⟨L, hL1, hLn, f, hf0, hfL, hfE, hfP⟩
      refine ⟨L - 1, by omega, f, hf0, ⟨hfP (L - 1) (by omega), ?_⟩,
        fun i hi => ⟨hfP i (by omega), hfE i (by omega)⟩⟩
      have hstep := hfE (L - 1) (by omega)
      rwa [Nat.sub_add_cancel hL1, hfL] at hstep
  · have hmod : ¬ ((G.prio c).val % 2 = 0) := fun h0 => hev (Nat.even_iff.mpr h0)
    simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun h => absurd h hev

/-- Correctness of the computable 1-player Even parity game cycle-detection solver:
`onePlayerEvenSolve G v = true ↔ leastProgressMeasure G v ≠ ⊤`. -/
theorem onePlayerEvenSolve_iff_leastProgressMeasure {G : ParityGame n d} (h1 : IsOnePlayerEven G)
    (v : Fin n) :
    onePlayerEvenSolve G v = true ↔ leastProgressMeasure G v ≠ ⊤ := by
  rw [onePlayerEven_win_iff_evenCycle h1 v, onePlayerEvenSolve, predBackStep_iter_iff]
  constructor
  · rintro ⟨m, _, f, hf0, hfm, hfstep⟩
    have hc : HasBoundedEvenCycle G (f m) := (hasEvenCycleAt_iff G (f m)).mp hfm
    obtain ⟨m', hm', g, hg0, hgm', hgE, _⟩ := reachInLe_shorten (P := fun _ => True) hf0 rfl
      (fun i hi => (hfstep i hi).2) (fun _ _ => trivial)
    exact ⟨f m, ⟨m', by omega, g, hg0, hgm', hgE⟩, hc⟩
  · rintro ⟨c, ⟨m, hm, f, hf0, hfm, hfE⟩, hc⟩
    exact ⟨m, by omega, f, hf0, hfm.symm ▸ (hasEvenCycleAt_iff G c).mpr hc,
      fun i hi => ⟨rfl, hfE i hi⟩⟩

end Cslib.Algorithms.Games.ParitySPM
