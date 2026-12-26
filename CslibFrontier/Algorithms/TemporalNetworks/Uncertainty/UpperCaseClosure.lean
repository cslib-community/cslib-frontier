/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseReduction
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential

/-!
# Dynamic controllability by reducing away upper-case edges

The rules of Cairo, Hunsberger and Rizzi (called RUL⁻ in the source) generate ordinary edges
(`STNU.ReductionEdge`). A network is dynamically controllable with instantaneous reaction exactly
when the generated edges and the lower-case edges have no negative loop.

`UpperCaseReduction` proves that a potential suffices for a matrix of ordinary edges that is closed
under the rules. The rules can generate infinitely many edges between two time-points, so it remains
to find such a matrix among the generated edges. This file does it by rounds like those of the
source's algorithm.

## Main definitions

* `STNU.LowerOrdinaryEdge`: the generated edges and the lower-case edges, the LO-graph of the
  closure in the source.
* `STNU.IsLowerConsistent`: they have no negative loop.

## Main results

* `STNU.isDynamicallyControllable_iff_isLowerConsistent`: the characterization.
* `STNU.IsLowerConsistent.exists_isReduced`: without negative loops, some matrix of generated edges
  is closed under the rules.

## Proof

A round for a link `k` finds the shortest edges into its end that the rules give, by Dijkstra's
algorithm with a potential (`exists_guarded_distance`): a time-point is only passed if its distance
is less than `upper k - lower k`. Then it shortens the edges into the activation (`exists_round`).
Later rounds can undo this only if the activation of an unfinished link `j` is at such a distance.
Then `j` comes first (`exists_finish`). There is now a negative edge from the activation of `j` to
that of `k`, so the potential of the activation increases with each link reached, and none is
reached twice.

## Relation to the source

* One direction of the equivalence is the source's Theorem 1. The other follows from its
  Propositions 1 to 3, which are `STNU.IsDynamic.le_of_reductionEdge`.
* The source assumes that activations are executable: see `UpperCaseReduction` for why this is
  needed. Times lie in any linearly ordered commutative group.
* The rounds follow the idea of the source's Algorithm 1: a link that blocks another is finished
  first. The source then returns to the blocked link. Here the search starts again from any
  unfinished link. This is an existence proof and not a program, and there is no claim about running
  time.

## References

* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Table 3, Propositions 1 to 3, Theorem 1 and
  Section 3.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- The ordinary edges that the rules generate, and the lower-case edges. -/
inductive LowerOrdinaryEdge (N : STNU V K G) : Edge V K G → Prop
  | ordinary {p q : V} {w : G} (h : N.ReductionEdge p q w) :
      N.LowerOrdinaryEdge ⟨p, .ordinary, w, q⟩
  | lower (k : K) : N.LowerOrdinaryEdge ⟨N.act k, .lower k, N.lower k, N.tgt k⟩

/-- The generated ordinary edges and the lower-case edges have no negative loop. -/
def IsLowerConsistent (N : STNU V K G) : Prop :=
  ∀ u es, (edgeGraph V K G).IsWalk N.LowerOrdinaryEdge u u es → 0 ≤ (edgeGraph V K G).walkWeight es

variable [IsOrderedAddMonoid G]

/-- **Dijkstra's algorithm with a guard.** Distances to a target that start from `d₀` and are
extended backwards along `arc` from the time-points at a distance less than `Δ`. The potential `h`
gives the order in which the time-points are settled. `R` is what is known about each length
found. -/
private theorem exists_guarded_distance [Finite V] {arc : V → V → WithTop G} {h : V → G}
    (hh : ∀ p q, (h q : WithTop G) ≤ h p + arc p q) (Δ : G) {R : V → G → Prop}
    (hR : ∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ → R p (v + w)) (d₀ : V → WithTop G)
    (hd₀ : ∀ {p w}, d₀ p = (w : G) → R p w) :
    ∃ d : V → WithTop G, (∀ p, d p ≤ d₀ p) ∧ (∀ {p w}, d p = (w : G) → R p w) ∧
      ∀ p q, d q < Δ → d p ≤ arc p q + d q := by
  classical
  have := Fintype.ofFinite V
  suffices ∀ n (F : Finset V) (d : V → WithTop G), Fᶜ.card = n → (∀ p, d p ≤ d₀ p) →
      (∀ {p w}, d p = (w : G) → R p w) → (∀ p, ∀ q ∈ F, d q < Δ → d p ≤ arc p q + d q) →
      (∀ q ∈ F, ∀ p ∉ F, h q + d q ≤ h p + d p) →
      ∃ d : V → WithTop G, (∀ p, d p ≤ d₀ p) ∧ (∀ {p w}, d p = (w : G) → R p w) ∧
        ∀ p q, d q < Δ → d p ≤ arc p q + d q from
    this _ ∅ d₀ rfl (fun _ => le_rfl) hd₀ (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro F d hF hle hd hc _
    obtain rfl : F = Finset.univ := by simpa using hF
    exact ⟨d, hle, hd, fun p q => hc p q (Finset.mem_univ q)⟩
  | succ n ih =>
    intro F d hF hle hd hc ho
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image Fᶜ (fun q => (h q : WithTop G) + d q)
      (Finset.card_pos.mp (by omega))
    rw [Finset.mem_compl] at hq
    have hF' : (insert q F)ᶜ.card = n := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hq]
      rw [Finset.card_compl] at hF
      omega
    have key (p : V) : (h q : WithTop G) + d q ≤ h p + (arc p q + d q) := by
      rw [← add_assoc]
      exact add_le_add_left (hh p q) _
    have cancel {p : V} {a b : WithTop G} (hab : (h p : WithTop G) + a ≤ h p + b) : a ≤ b :=
      (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hab
    by_cases hg : d q < Δ
    · have old {p : V} (hp : p ∈ insert q F) : min (d p) (arc p q + d q) = d p := by
        refine min_eq_left (cancel (p := p) ?_)
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact key p
        · exact (ho p hp q hq).trans (key p)
      refine ih (insert q F) (fun p => min (d p) (arc p q + d q)) hF'
        (fun p => (min_le_left _ _).trans (hle p)) (fun {p w} hw => ?_) (fun p r hr => ?_)
        fun r hr p hp => ?_
      · rcases min_choice (d p) (arc p q + d q) with e | e <;> rw [e] at hw
        · exact hd hw
        · obtain ⟨v, u, hv, hu, rfl⟩ := WithTop.add_eq_coe.mp hw
          exact hR hv.symm (hd hu.symm) (WithTop.coe_lt_coe.mp (hu.symm ▸ hg))
      · rw [old hr]
        intro hr'
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hc p r hr hr')
      · rw [old hr]
        have hp' : p ∉ F := fun h => hp (Finset.mem_insert_of_mem h)
        have hqp := hmin p (Finset.mem_compl.mpr hp')
        rcases Finset.mem_insert.mp hr with rfl | hr
        · rcases min_choice (d p) (arc p r + d r) with e | e <;> rw [e]
          exacts [hqp, key p]
        · rcases min_choice (d p) (arc p q + d q) with e | e <;> rw [e]
          exacts [ho r hr p hp', (ho r hr q hq).trans (key p)]
    · refine ih (insert q F) d hF' hle hd (fun p r hr hr' => ?_) fun r hr p hp => ?_
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · exact absurd hr' hg
        · exact hc p r hr hr'
      · have hp' : p ∉ F := fun h => hp (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hmin p (Finset.mem_compl.mpr hp')
        · exact ho r hr p hp'

variable {N : STNU V K G} {O O' : V → V → WithTop G} {k : K}

/-- Every finite entry is the length of a generated edge. -/
private def Generated (N : STNU V K G) (O : V → V → WithTop G) : Prop :=
  ∀ {p q w}, O p q = (w : G) → N.ReductionEdge p q w

/-- Closed under the rules for the link `k`. -/
private structure ReducedAt (N : STNU V K G) (O : V → V → WithTop G) (k : K) : Prop where
  relax {p q : V} : ¬ N.IsContingent q → p ≠ N.tgt k →
    O q (N.tgt k) < (N.upper k - N.lower k : G) → O p (N.tgt k) ≤ O p q + O q (N.tgt k)
  lower {j : K} : j ≠ k → O (N.tgt j) (N.tgt k) < (N.upper k - N.lower k : G) →
    O (N.act j) (N.tgt k) ≤ N.lower j + O (N.tgt j) (N.tgt k)
  upper {p : V} {v : G} : O p (N.tgt k) ≤ v →
    O p (N.act k) ≤ (max (v - N.upper k) (-N.lower k) : G)

private theorem IsLowerPotential.anti {h : V → G} (hh : N.IsLowerPotential O h)
    (hO : ∀ p q, O p q ≤ O' p q) : N.IsLowerPotential O' h :=
  ⟨fun p q => (hh.ordinary p q).trans (add_le_add_right (hO p q) _), hh.lower⟩

/-- A matrix of generated edges has a potential together with the lower-case edges. -/
private theorem IsLowerConsistent.exists_isLowerPotential [Finite V] [Finite K]
    (hc : N.IsLowerConsistent) (hO : N.Generated O) : ∃ h, N.IsLowerPotential O h := by
  classical
  have := Fintype.ofFinite K
  let L : V → V → WithTop G := fun p q => min (O p q) (Finset.univ.inf fun j =>
    if N.act j = p ∧ N.tgt j = q then ((N.lower j : G) : WithTop G) else ⊤)
  have hL {p q : V} {w : G} (h : L p q = w) :
      ∃ l, N.LowerOrdinaryEdge ⟨p, l, w, q⟩ := by
    rcases min_choice (O p q) (Finset.univ.inf fun j =>
      if N.act j = p ∧ N.tgt j = q then ((N.lower j : G) : WithTop G) else ⊤) with h' | h' <;>
      rw [show L p q = _ from h'] at h
    · exact ⟨_, .ordinary (hO h)⟩
    · obtain ⟨j, ⟨rfl, rfl⟩, hj⟩ := exists_of_inf_ite_eq h
      obtain rfl := WithTop.coe_injective hj
      exact ⟨_, .lower j⟩
  have hw : ∀ l u v, (distanceGraph L).IsWalk (fun _ => True) u v l → ∃ es,
      (edgeGraph V K G).IsWalk N.LowerOrdinaryEdge u v es ∧
        (edgeGraph V K G).walkWeight es = (distanceGraph L).walkWeight l := by
    intro l
    induction l with
    | nil => exact fun u v h => ⟨[], h, rfl⟩
    | cons e l ih =>
      rintro _ v ⟨rfl, -, h⟩
      obtain ⟨es, h, hes⟩ := ih _ _ h
      obtain ⟨l', hl⟩ := hL (WithTop.coe_untop _ e.property).symm
      exact ⟨_ :: es, ⟨rfl, hl, h⟩, by
        rw [ArcGraph.walkWeight_cons, ArcGraph.walkWeight_cons, hes]; rfl⟩
  obtain ⟨h, hh⟩ := exists_isShortestDistanceMatrix_iff.mp <|
    exists_isShortestDistanceMatrix_iff_walkWeight_nonneg.mpr fun v l hl => by
      obtain ⟨es, h, e⟩ := hw l v v hl
      exact e ▸ hc v es h
  rw [isFeasiblePotential_distanceGraph_iff] at hh
  refine ⟨h, fun p q => (hh p q).trans (add_le_add_right (min_le_left _ _) _), fun k => ?_⟩
  have hk : L (N.act k) (N.tgt k) ≤ N.lower k :=
    (min_le_right _ _).trans ((Finset.inf_le (Finset.mem_univ k)).trans (by simp))
  exact_mod_cast (hh (N.act k) (N.tgt k)).trans (add_le_add_right hk _)

/-- **One round.** The edges into the end of a link `k` and into its activation can be shortened so
that they are closed under the rules for `k`. -/
private theorem exists_round [Finite V] [Finite K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hc : N.IsLowerConsistent) (hO : N.Generated O) (k : K) :
    ∃ O' : V → V → WithTop G, N.Generated O' ∧ (∀ p q, O' p q ≤ O p q) ∧ N.ReducedAt O' k ∧
      ∀ p q, q ≠ N.tgt k → q ≠ N.act k → O' p q = O p q := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨h, hh⟩ := hc.exists_isLowerPotential hO
  have hlk := hN.lower_pos k
  let arc : V → V → WithTop G := fun p q =>
    if N.IsContingent q then Finset.univ.inf fun j =>
      if j ≠ k ∧ N.act j = p ∧ N.tgt j = q then ((N.lower j : G) : WithTop G) else ⊤
    else if p = N.tgt k then ⊤ else O p q
  have harc (p q : V) : (h q : WithTop G) ≤ h p + arc p q := by
    dsimp only [arc]
    split_ifs with h₁ h₂
    · cases e : Finset.univ.inf fun j =>
        if j ≠ k ∧ N.act j = p ∧ N.tgt j = q then ((N.lower j : G) : WithTop G) else ⊤ with
      | top => simp
      | coe w =>
        obtain ⟨j, ⟨-, rfl, rfl⟩, hj⟩ := exists_of_inf_ite_eq e
        rw [← hj]
        exact_mod_cast hh.lower j
    · simp
    · exact hh.ordinary p q
  obtain ⟨d, hd, hdR, hdc⟩ := exists_guarded_distance harc (N.upper k - N.lower k)
    (R := fun p w => N.ReductionEdge p (N.tgt k) w) (fun {p q v w} hv hw hg => by
      dsimp only [arc] at hv
      split_ifs at hv with h₁ h₂
      · obtain ⟨j, ⟨hj, rfl, rfl⟩, hv'⟩ := exists_of_inf_ite_eq hv
        obtain rfl := WithTop.coe_injective hv'
        exact .lower hj hw hg
      · exact absurd hv WithTop.top_ne_coe
      · exact .relax h₁ (hO hv) hw hg) (fun p => O p (N.tgt k)) hO
  let O' : V → V → WithTop G := fun p q =>
    if q = N.tgt k then d p
    else if q = N.act k then
      min (O p q) ((d p).map fun v => max (v - N.upper k) (-N.lower k))
    else O p q
  have hC (p : V) : O' p (N.tgt k) = d p := by simp [O']
  have hne : N.act k ≠ N.tgt k := fun e => hA k ⟨k, e.symm⟩
  have hAk (p : V) : O' p (N.act k) =
      min (O p (N.act k)) ((d p).map fun v => max (v - N.upper k) (-N.lower k)) := by
    simp [O', hne]
  have hO' : N.Generated O' := fun {p q w} hw => by
    dsimp only [O'] at hw
    split_ifs at hw with h₁ h₂
    · exact h₁ ▸ hdR hw
    · rcases min_choice (O p q) ((d p).map fun v => max (v - N.upper k) (-N.lower k)) with e | e <;>
        rw [e] at hw
      · exact hO hw
      · obtain ⟨v, hv, rfl⟩ := WithTop.map_eq_some_iff.mp hw
        exact h₂ ▸ .upper (hdR hv)
    · exact hO hw
  have upper {p : V} {v : G} (hv : O' p (N.tgt k) ≤ v) :
      O' p (N.act k) ≤ (max (v - N.upper k) (-N.lower k) : G) := by
    rw [hC] at hv
    rw [hAk]
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hv)
    rw [← hu] at hv ⊢
    refine (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ?_)
    exact max_le_max (sub_le_sub_right (WithTop.coe_le_coe.mp hv) _) le_rfl
  obtain ⟨h', hh'⟩ := hc.exists_isLowerPotential hO'
  refine ⟨O', hO', fun p q => ?_, ⟨fun {p q} hq hp hg => ?_, fun {j} hj hg => ?_, upper⟩,
    fun p q h₁ h₂ => by simp [O', h₁, h₂]⟩
  · dsimp only [O']
    split_ifs with h₁ h₂
    exacts [h₁ ▸ hd p, min_le_left _ _, le_rfl]
  · by_cases hqa : q = N.act k
    · subst hqa
      exfalso
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hg.ne_top
      rw [← hu, WithTop.coe_lt_coe] at hg
      have := (hh'.ordinary (N.act k) (N.act k)).trans (add_le_add_right (upper hu.symm.le) _)
      have : h' (N.act k) ≤ h' (N.act k) + max (u - N.upper k) (-N.lower k) := by
        exact_mod_cast this
      grind
    · have hqt : q ≠ N.tgt k := fun e => hq ⟨k, e.symm⟩
      rw [hC] at hg ⊢
      rw [hC]
      have := hdc p q hg
      simpa [arc, hq, hp, O', hqa, hqt] using this
  · rw [hC] at hg ⊢
    rw [hC]
    refine (hdc (N.act j) (N.tgt j) hg).trans (add_le_add_left ?_ _)
    simp only [arc, ite_eq_left (show N.IsContingent (N.tgt j) from ⟨j, rfl⟩)]
    exact (Finset.inf_le (Finset.mem_univ j)).trans (by simp [hj])

/-- The links in `P` are finished: their rules are closed, and no other link can change that. -/
private def Finished (N : STNU V K G) (O : V → V → WithTop G) (P : Finset K) : Prop :=
  ∀ k ∈ P, N.ReducedAt O k ∧ ∀ j ∉ P, ¬ O (N.act j) (N.tgt k) < (N.upper k - N.lower k : G)

omit [IsOrderedAddMonoid G] in
/-- A round for an unfinished link leaves the finished ones finished. -/
private theorem Finished.of_round (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k))
    {P : Finset K} (hP : N.Finished O P) (hk : k ∉ P) (hle : ∀ p q, O' p q ≤ O p q)
    (heq : ∀ p q, q ≠ N.tgt k → q ≠ N.act k → O' p q = O p q) : N.Finished O' P := by
  intro i hi
  have hik : N.tgt i ≠ N.tgt k := fun e => hk (hN.tgt_injective e ▸ hi)
  have e (p : V) : O' p (N.tgt i) = O p (N.tgt i) :=
    heq p _ hik fun e => hA k ⟨i, e⟩
  obtain ⟨h, h'⟩ := hP i hi
  refine ⟨⟨fun {p q} hq hp hg => ?_, fun hj hg => ?_, fun hv => ?_⟩, fun j hj => ?_⟩
  · rw [e] at hg ⊢
    rw [e, heq p q (fun e => hq ⟨k, e.symm⟩) fun e => h' k hk (e ▸ hg)]
    exact h.relax hq hp hg
  · rw [e] at hg ⊢
    rw [e]
    exact h.lower hj hg
  · rw [e] at hv
    exact (hle _ _).trans (h.upper hv)
  · rw [e]
    exact h' j hj

/-- **Finishing one more link.** The links in `S` are under way, and `k` was reached last. In every
potential its activation is the highest, so a link that blocks `k` is not in `S`. -/
private theorem exists_finish [Finite V] [Fintype K] [DecidableEq K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hc : N.IsLowerConsistent) {P : Finset K} (n : ℕ) :
    ∀ (O : V → V → WithTop G) (S : Finset K) (k : K), Sᶜ.card = n → N.Generated O →
      N.Finished O P → k ∈ S → k ∉ P →
      (∀ h, N.IsLowerPotential O h → ∀ i ∈ S, h (N.act i) ≤ h (N.act k)) →
      ∃ O' : V → V → WithTop G, ∃ i ∉ P, N.Generated O' ∧ (∀ p q, O' p q ≤ O p q) ∧
        N.Finished O' (insert i P) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro O S k hS hO hP hkS hkP hord
  obtain ⟨O', hO', hle, hred, heq⟩ := exists_round hN hA hc hO k
  have hP' := hP.of_round hN hA hkP hle heq
  by_cases hb : ∃ j ∉ P, O' (N.act j) (N.tgt k) < (N.upper k - N.lower k : G)
  · obtain ⟨j, hj, hg⟩ := hb
    have hlt {h : V → G} (hh : N.IsLowerPotential O' h) : h (N.act k) < h (N.act j) := by
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hg.ne_top
      rw [← hu, WithTop.coe_lt_coe] at hg
      have := (hh.ordinary (N.act j) (N.act k)).trans (add_le_add_right (hred.upper hu.symm.le) _)
      have : h (N.act k) ≤ h (N.act j) + max (u - N.upper k) (-N.lower k) := by exact_mod_cast this
      have := hN.lower_pos k
      grind
    have hord' {h : V → G} (hh : N.IsLowerPotential O' h) : ∀ i ∈ S, h (N.act i) ≤ h (N.act k) :=
      hord h (hh.anti hle)
    obtain ⟨h, hh⟩ := hc.exists_isLowerPotential hO'
    have hjS : j ∉ S := fun h' => ((hord' hh j h').trans_lt (hlt hh)).false
    obtain ⟨O'', i, hi, h₁, h₂, h₃⟩ := ih (insert j S)ᶜ.card (by
        rw [← hS, Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem hjS]
        have := Finset.card_lt_univ_of_notMem hjS
        omega) O' (insert j S) j rfl hO' hP' (Finset.mem_insert_self j S) hj fun h hh i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      exacts [le_rfl, (hord' hh i hi).trans (hlt hh).le]
    exact ⟨O'', i, hi, h₁, fun p q => (h₂ p q).trans (hle p q), h₃⟩
  · push Not at hb
    refine ⟨O', k, hkP, hO', hle, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hred, fun j hj => (hb j fun h => hj (Finset.mem_insert_of_mem h)).not_gt⟩
    · exact ⟨(hP' i hi).1, fun j hj => (hP' i hi).2 j fun h => hj (Finset.mem_insert_of_mem h)⟩

/-- **The generated edges contain a closed matrix**, if they have no negative loop together with the
lower-case edges. -/
theorem IsLowerConsistent.exists_isReduced [Finite V] (hc : N.IsLowerConsistent)
    (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k)) :
    ∃ O : V → V → WithTop G, N.IsReduced O ∧ (∀ p q, O p q ≤ N.req p q) ∧
      (∀ p q w, O p q = (w : G) → N.ReductionEdge p q w) ∧ ∃ h, N.IsLowerPotential O h := by
  classical
  have := Finite.of_injective N.tgt hN.tgt_injective
  have := Fintype.ofFinite K
  suffices ∀ n (P : Finset K) (O : V → V → WithTop G), Pᶜ.card = n → N.Generated O →
      (∀ p q, O p q ≤ N.req p q) → N.Finished O P → ∃ O : V → V → WithTop G,
        N.Generated O ∧ (∀ p q, O p q ≤ N.req p q) ∧ ∀ k, N.ReducedAt O k by
    obtain ⟨O, h₁, h₂, h₃⟩ := this _ ∅ N.req rfl .requirement (fun _ _ => le_rfl)
      (by simp [Finished])
    refine ⟨O, ⟨fun hq hp hv hw hg => ?_, fun {j k w} hj hw hg => ?_, fun hv => (h₃ _).upper hv⟩,
      h₂, fun _ _ _ => h₁, hc.exists_isLowerPotential h₁⟩
    · exact ((h₃ _).relax hq hp (hw.trans_lt (WithTop.coe_lt_coe.mpr hg))).trans (add_le_add hv hw)
    · exact ((h₃ k).lower hj (hw.trans_lt (WithTop.coe_lt_coe.mpr hg))).trans
        (add_le_add_right hw _)
  intro n
  induction n with
  | zero =>
    intro P O hP h₁ h₂ h₃
    obtain rfl : P = Finset.univ := by simpa using hP
    exact ⟨O, h₁, h₂, fun k => (h₃ k (Finset.mem_univ k)).1⟩
  | succ n ih =>
    intro P O hP h₁ h₂ h₃
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < Pᶜ.card by omega)
    obtain ⟨O', i, hi, h₁', hle, h₃'⟩ := exists_finish hN hA hc _ O {k} k rfl h₁ h₃
      (Finset.mem_singleton_self k) (Finset.mem_compl.mp hk) (by simp)
    exact ih (insert i P) O' (by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hi]
      rw [Finset.card_compl] at hP
      omega) h₁' (fun p q => (hle p q).trans (h₂ p q)) h₃'

/-- **The reduction rules decide dynamic controllability**
(after [CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018]): a network with executable activations
is dynamically controllable with instantaneous reaction if and only if the ordinary edges that the
rules generate and the lower-case edges have no negative loop. The condition suffices by Theorem 1
of the source, and it is necessary because the rules are sound. -/
theorem isDynamicallyControllable_iff_isLowerConsistent [Finite V] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) :
    N.IsDynamicallyControllable .instantaneous ↔ N.IsLowerConsistent := by
  refine ⟨fun h u es hw => ?_, fun hc => ?_⟩
  · obtain ⟨s, h₁, h₂⟩ := h.exists_potential hN
    have hs : (edgeGraph V K G).IsFeasiblePotential N.LowerOrdinaryEdge s := by
      rintro _ (h | k)
      exacts [h₁ h, (h₂ k).le]
    exact hs.walkWeight_nonneg hw
  · obtain ⟨O, h₁, h₂, -, h, hh⟩ := hc.exists_isReduced hN hA
    exact h₁.isDynamicallyControllable hN hA h₂ hh

end Cslib.Algorithms.TemporalNetworks.STNU
