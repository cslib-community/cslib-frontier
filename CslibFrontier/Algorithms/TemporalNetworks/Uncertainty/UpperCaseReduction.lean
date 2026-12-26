/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EdgeGeneration
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Soundness
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential

/-!
# Reducing away upper-case edges

Cairo, Hunsberger and Rizzi decide dynamic controllability with instantaneous reaction by three
rules, called RUL⁻, that generate ordinary edges only, into the ends of contingent links and into
their activations. For a link `k` from `A` to `C` with bounds `x` and `y`:

* *relax*: `P → Q` of length `v` and `Q → C` of length `w < y - x` give `P → C` of length `v + w`,
  if `Q` is executable;
* *lower*: `Q → C` of length `w < y - x` gives `B → C` of length `z + w`, if `Q ≠ C` ends a link
  from `B` with least duration `z`;
* *upper*: `P → C` of length `v` gives `P → A` of length `max (v - y) (-x)`.

If the ordinary edges are closed under the rules, and have together with the lower-case edges no
negative loop, then the network is dynamically controllable. Every viable dynamic strategy meets
the generated edges.

## Main definitions

* `STNU.IsReduced`: a matrix of ordinary edges is closed under the rules.
* `STNU.IsLowerPotential`: a potential for ordinary edges and the lower-case edges, which witnesses
  that they have no negative loop.
* `STNU.ReductionEdge`: the edges that the rules generate from the requirements.

## Main results

* `STNU.IsReduced.isDynamicallyControllable`: completeness of the rules.
* `STNU.IsDynamic.le_of_lower`, `STNU.IsDynamic.le_of_upper`,
  `STNU.IsDynamic.le_of_reductionEdge`: soundness of the rules.
* `STNU.IsDynamicallyControllable.exists_potential`: in a controllable network the generated edges
  and the lower-case edges have no negative loop.

## Proof of completeness

The source transforms a semi-reducible negative loop. Here a strategy is constructed. It starts from
a potential, in which every link takes its least duration at most. The link whose least duration
passes first then reveals its duration, and the potential is raised where it has to be
(`exists_reveal`). By the main lemma (`Walk.reaches`) this moves no executable time-point that comes
before that moment: a path to the end of the link gives one to its activation that is as short as
the upper-case rule allows. So no executable time-point depends on a duration that is revealed
later than it (`IsPlan`). This strategy sees durations when the least one has passed,
possibly before the link ends. That it exists excludes semi-reducible negative loops, by
`STNU.not_isDynamicallyControllableRevealing_of_hasSRNLoop`, so the network is controllable.

## Relation to the source

* The source has the closure of the graph under the rules. Completeness is stated here for any
  matrix of ordinary edges that is closed and not above the requirements, with a potential
  instead of the absence of negative loops. `UpperCaseClosure` finds such a matrix among the
  generated edges, which gives the source's Theorem 1. *Relax* need not hold for paths that start at
  `C`.
* The source assumes that activations are executable, without loss of generality. The assumption
  is needed: see the example `cycle`, where two links start at each other's end.
* Times lie in any linearly ordered commutative group, and there are finitely many time-points.

## References

* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Table 3, Propositions 1 to 3 and
  Theorem 1.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- The ordinary edges `O` are closed under the three rules of
[CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018], Table 3, except that `relax` leaves out paths
that start at the end of the link. -/
structure IsReduced (N : STNU V K G) (O : V → V → WithTop G) : Prop where
  relax {k : K} {p q : V} {v w : G} : ¬ N.IsContingent q → p ≠ N.tgt k → O p q ≤ v →
    O q (N.tgt k) ≤ w → w < N.upper k - N.lower k → O p (N.tgt k) ≤ (v + w : G)
  lower {j k : K} {w : G} : j ≠ k → O (N.tgt j) (N.tgt k) ≤ w → w < N.upper k - N.lower k →
    O (N.act j) (N.tgt k) ≤ (N.lower j + w : G)
  upper {k : K} {p : V} {v : G} : O p (N.tgt k) ≤ v →
    O p (N.act k) ≤ (max (v - N.upper k) (-N.lower k) : G)

/-- `h` is a potential for the ordinary and the lower-case edges. -/
structure IsLowerPotential (N : STNU V K G) (O : V → V → WithTop G) (h : V → G) : Prop where
  ordinary (p q : V) : (h q : WithTop G) ≤ h p + O p q
  lower (k : K) : h (N.tgt k) ≤ h (N.act k) + N.lower k

/-- A potential remains one when the ordinary edges get longer. -/
theorem IsLowerPotential.anti [AddLeftMono G] {N : STNU V K G} {O O' : V → V → WithTop G}
    {h : V → G} (hh : N.IsLowerPotential O h)
    (hO : ∀ p q, O p q ≤ O' p q) : N.IsLowerPotential O' h :=
  ⟨fun p q => (hh.ordinary p q).trans (add_le_add_right (hO p q) _), hh.lower⟩

/-- The least of the lengths `a k` over the links `k` from `p` to `q`. -/
def linkArc [Fintype K] [DecidableEq V] (N : STNU V K G) (a : K → WithTop G) (p q : V) :
    WithTop G :=
  Finset.univ.inf fun j => if N.act j = p ∧ N.tgt j = q then a j else ⊤

omit [AddCommGroup G] in
theorem linkArc_le [Fintype K] [DecidableEq V] (N : STNU V K G) (a : K → WithTop G) (k : K) :
    N.linkArc a (N.act k) (N.tgt k) ≤ a k :=
  (Finset.inf_le (Finset.mem_univ k)).trans (by simp)

omit [AddCommGroup G] in
theorem exists_of_linkArc_eq [Fintype K] [DecidableEq V] {N : STNU V K G} {a : K → WithTop G}
    {p q : V} {w : G} (h : N.linkArc a p q = w) : ∃ k, N.act k = p ∧ N.tgt k = q ∧ a k = w :=
  let ⟨k, ⟨h₁, h₂⟩, h₃⟩ := exists_of_inf_ite_eq h
  ⟨k, h₁, h₂, h₃⟩

variable {N : STNU V K G} {O : V → V → WithTop G} {a : K → WithTop G} {S : Set K} {θ : K → G}
  {g : V → G}

/-- The edges while the links in `S` have the durations `θ`. A link `j` has an edge of length `a j`
from its activation. -/
private inductive Step (N : STNU V K G) (O : V → V → WithTop G) (a : K → WithTop G) (S : Set K)
    (θ : K → G) : V → V → G → Prop
  | ordinary {p q e} (h : O p q ≤ (e : G)) : Step N O a S θ p q e
  | link {j e} (h : a j ≤ (e : G)) : Step N O a S θ (N.act j) (N.tgt j) e
  | back {j e} (hj : j ∈ S) (h : -θ j ≤ e) : Step N O a S θ (N.tgt j) (N.act j) e

open Classical in
/-- `1` for a contingent time-point and `0` for an executable one. -/
private noncomputable def cost (N : STNU V K G) (x : V) : ℕ := if N.IsContingent x then 1 else 0

omit [AddCommGroup G] [LinearOrder G] in
private theorem cost_tgt (k : K) : N.cost (N.tgt k) = 1 := ite_eq_left ⟨k, rfl⟩

omit [AddCommGroup G] [LinearOrder G] in
private theorem cost_act (hA : ∀ k, ¬ N.IsContingent (N.act k)) (k : K) : N.cost (N.act k) = 0 :=
  ite_eq_right (hA k)

/-- A walk of length at most `w` that leaves at most `n` contingent time-points. -/
private inductive Walk (N : STNU V K G) (O : V → V → WithTop G) (a : K → WithTop G) (S : Set K)
    (θ : K → G) (x : V) : V → G → ℕ → Prop
  | nil {n} : Walk N O a S θ x x 0 n
  | snoc {p q r e w m n} (h : Walk N O a S θ x p r m) (hs : N.Step O a S θ p q e)
      (hw : r + e ≤ w) (hn : m + N.cost p ≤ n) : Walk N O a S θ x q w n

variable [IsOrderedAddMonoid G]

/-- What the main lemma says about a walk to the end of the link `k`: it is trivial, or it comes
through the activation of `k` by the edge of the link, or it gives a walk to the activation that is
as short as the upper-case rule allows. -/
private def Reaches (N : STNU V K G) (O : V → V → WithTop G) (a : K → WithTop G) (S : Set K)
    (θ : K → G) (x : V) (k : K) (w : G) (n : ℕ) : Prop :=
  (x = N.tgt k ∧ 0 ≤ w) ∨ (∃ r, N.Walk O a S θ x (N.act k) r n ∧ a k + r ≤ w) ∨
    ∃ r ≤ max (w - N.upper k) (-N.lower k), N.Walk O a S θ x (N.act k) r n

omit [IsOrderedAddMonoid G] in
private theorem Walk.mono {x y : V} {w : G} {n n' : ℕ} (h : N.Walk O a S θ x y w n)
    (hn : n ≤ n') : N.Walk O a S θ x y w n' := by
  cases h with
  | nil => exact .nil
  | snoc h hs hw hn' => exact .snoc h hs hw (hn'.trans hn)

private theorem Reaches.mono {x : V} {k : K} {w w' : G} {n n' : ℕ} (h : N.Reaches O a S θ x k w n)
    (hw : w ≤ w') (hn : n ≤ n') : N.Reaches O a S θ x k w' n' := by
  rcases h with ⟨h, h'⟩ | ⟨r, h, h'⟩ | ⟨r, h, h'⟩
  · exact .inl ⟨h, h'.trans hw⟩
  · exact .inr (.inl ⟨r, h.mono hn, h'.trans (WithTop.coe_le_coe.mpr hw)⟩)
  · exact .inr (.inr ⟨r, by grind, h'.mono hn⟩)

/-- **Main lemma.** A walk to the end of a link gives a walk to its activation. The last edges are
composed into one ordinary edge into the end, as long as the rules allow. If a contingent time-point
is in the way, the lemma for its link gives a walk that avoids it. -/
private theorem Walk.reaches (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k))
    (hO : N.IsReduced O) (ha : ∀ j, (N.lower j : WithTop G) ≤ a j)
    (hθ : ∀ j ∈ S, N.lower j ≤ θ j ∧ θ j ≤ N.upper j ∧ (θ j : WithTop G) ≤ a j)
    (hg : ∀ {p q e}, N.Step O a S θ p q e → g q ≤ g p + e) {x : V} :
    ∀ {n : ℕ} {k : K} {w : G}, N.Walk O a S θ x (N.tgt k) w n → N.Reaches O a S θ x k w n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih
  intro k w hw
  have hlk := hN.lower_pos k
  -- the last edge, after the edges behind it were composed
  have key : ∀ {p r m}, N.Walk O a S θ x p r m → ∀ {v : G}, O p (N.tgt k) ≤ v →
      m + N.cost p ≤ n → N.Reaches O a S θ x k (r + v) n := by
    intro p r m hp
    induction hp with
    | nil =>
      intro v hv hn
      exact .inr (.inr ⟨_, (by rw [zero_add]),
        .snoc .nil (.ordinary (hO.upper hv)) (zero_add _).le hn⟩)
    | @snoc y p r' e r m' m hy hs hr hm iy =>
      intro v hv hn
      have hp := Walk.snoc hy hs hr hm
      rcases le_or_gt (N.upper k - N.lower k) v with hv' | hv'
      · exact .inr (.inr ⟨r + (v - N.upper k), by grind,
          .snoc hp (.ordinary (hO.upper hv)) (by grind) hn⟩)
      have hmax : max (v - N.upper k) (-N.lower k) = -N.lower k := by grind
      by_cases hc : N.IsContingent p
      · obtain ⟨j, rfl⟩ := hc
        rw [cost_tgt] at hn
        by_cases hjk : j = k
        · subst hjk
          have := hg (.ordinary hv)
          exact (ih m (by omega) hp).mono (by grind) (by omega)
        have hl := hO.lower hjk hv hv'
        have hlj := hN.lower_pos j
        have hju := hN.lower_le_upper j
        rcases ih m (by omega) hp with ⟨rfl, h0⟩ | ⟨s, h, hs⟩ | ⟨s, hs, h⟩
        · exact .inr (.inr ⟨_, by grind, .snoc (n := n) .nil (.ordinary (hO.upper hv))
            (zero_add _).le (by rw [cost_tgt]; omega)⟩)
        · have hs' : N.lower j + s ≤ r := by
            exact_mod_cast (add_le_add_left (ha j) _).trans hs
          exact (ih m (by omega) (.snoc h (.ordinary hl) (w := r + v) (by grind)
            (by rw [cost_act hA, add_zero]))).mono le_rfl (by omega)
        · rcases le_or_gt r 0 with hr0 | hr0
          · exact .inr (.inr ⟨r + -N.lower k, by grind, .snoc hp (.ordinary (hO.upper hv))
              (by rw [hmax]) (by rw [cost_tgt]; omega)⟩)
          · exact (ih m (by omega) (.snoc h (.ordinary hl) (w := r + v) (by grind)
              (by rw [cost_act hA, add_zero]))).mono le_rfl (by omega)
      · have hcp : N.cost p = 0 := ite_eq_right hc
        rw [hcp] at hn
        cases hs with
        | ordinary h =>
          by_cases hyk : y = N.tgt k
          · subst hyk
            have h₁ := hg (.ordinary h)
            have h₂ := hg (.ordinary hv)
            rw [cost_tgt] at hm
            exact (ih m' (by omega) hy).mono (by grind) (by omega)
          · exact (iy (hO.relax hc hyk h hv hv') (by omega)).mono (by grind) le_rfl
        | link h => exact absurd ⟨_, rfl⟩ hc
        | @back j _ hj h =>
          rw [cost_tgt] at hm
          have hθj := hθ j hj
          have hlj := hN.lower_pos j
          by_cases hjk : j = k
          · subst hjk
            have := hg (.ordinary (hO.upper hv))
            grind
          have direct {s : G} (h' : N.Walk O a S θ x (N.act j) s m) (hs : s ≤ 0) :
              N.Reaches O a S θ x k (r + v) n :=
            .inr (.inr ⟨s + -N.lower k, by grind, .snoc h' (.ordinary (hO.upper hv))
              (by rw [hmax]) (by rw [cost_act hA]; omega)⟩)
          rcases ih m' (by omega) hy with ⟨rfl, h0⟩ | ⟨s, h', hs⟩ | ⟨s, hs, h'⟩
          · exact direct (.snoc .nil (.back hj le_rfl) (zero_add _).le (by rw [cost_tgt]; omega))
              (by grind)
          · have hs' : θ j + s ≤ r' := by
              exact_mod_cast (add_le_add_left hθj.2.2 _).trans hs
            exact (ih m' (by omega) (.snoc h' (.ordinary hv) (w := r + v) (by grind)
              (by rw [cost_act hA, add_zero]))).mono le_rfl (by omega)
          · rcases le_or_gt r 0 with hr0 | hr0
            · exact direct hp hr0
            · exact (ih m' (by omega) (.snoc h' (.ordinary hv) (w := r + v) (by grind)
                (by rw [cost_act hA, add_zero]))).mono le_rfl (by omega)
  cases hw with
  | nil => exact .inl ⟨rfl, le_rfl⟩
  | @snoc p _ r e _ m _ hp hs hr hm =>
    generalize hq : N.tgt k = q at hs
    cases hs with
    | ordinary h => exact (key hp (hq ▸ h) hm).mono hr le_rfl
    | link h =>
      obtain rfl := hN.tgt_injective hq
      exact .inr (.inl ⟨r, hp.mono (by omega), (add_le_add_left h _).trans
        (by exact_mod_cast (add_comm r e ▸ hr))⟩)
    | back => exact absurd ⟨_, hq⟩ (hA _)

omit [IsOrderedAddMonoid G] in
private theorem Step.mono {a' : K → WithTop G} (h : ∀ j, a j ≤ a' j) {p q : V} {e : G}
    (hs : N.Step O a' S θ p q e) : N.Step O a S θ p q e := by
  cases hs with
  | ordinary h' => exact .ordinary h'
  | link h' => exact .link ((h _).trans h')
  | back hj h' => exact .back hj h'

private theorem Walk.le (hg : ∀ {p q e}, N.Step O a S θ p q e → g q ≤ g p + e) {x y : V} {w : G}
    {n : ℕ} (h : N.Walk O a S θ x y w n) : g y ≤ g x + w := by
  induction h with
  | nil => simp
  | snoc _ hs hw _ ih => have := hg hs; grind

/-- Distances in the graph of the edges `Step`. -/
private theorem exists_distance [Finite V] [Finite K]
    (hg : ∀ {p q e}, N.Step O a S θ p q e → g q ≤ g p + e) :
    ∃ D : V → V → WithTop G, (∀ x, D x x = 0) ∧
      (∀ {p q y e}, N.Step O a S θ p q e → D p y ≤ e + D q y) ∧
      ∀ {x y w}, D x y = (w : G) → ∃ n, N.Walk O a S θ x y w n := by
  classical
  have := Fintype.ofFinite K
  let M : V → V → WithTop G := fun p q =>
    min (O p q) (min (N.linkArc a p q) (N.linkArc (fun j => if j ∈ S then (-θ j : G) else ⊤) q p))
  have hM {p q : V} {w : G} (h : M p q = w) : N.Step O a S θ p q w := by
    rcases min_choice (O p q) _ with h' | h' <;> rw [show M p q = _ from h'] at h
    · exact .ordinary h.le
    rcases min_choice (N.linkArc a p q) _ with h' | h' <;> rw [h'] at h <;>
      obtain ⟨j, rfl, rfl, hj⟩ := exists_of_linkArc_eq h
    · exact .link hj.le
    · split_ifs at hj with hS
      · exact .back hS (WithTop.coe_le_coe.mp hj.le)
      · exact absurd hj WithTop.top_ne_coe
  have hM' {p q : V} {e : G} (h : N.Step O a S θ p q e) : M p q ≤ e := by
    cases h with
    | ordinary h => exact (min_le_left _ _).trans h
    | @link j _ h =>
      exact (min_le_right _ _).trans <| (min_le_left _ _).trans <| (N.linkArc_le a j).trans h
    | @back j _ hj h =>
      exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| (N.linkArc_le _ j).trans
        (by simpa [hj] using WithTop.coe_le_coe.mpr h)
  have hM₀ (p q : V) : (g q : WithTop G) ≤ g p + M p q := by
    cases h : M p q with
    | top => exact le_top.trans_eq (WithTop.add_top _).symm
    | coe w => exact WithTop.coe_le_coe.mpr (hg (hM h))
  obtain ⟨D, hD⟩ := exists_isShortestDistanceMatrix_iff.mpr
    ⟨g, isFeasiblePotential_distanceGraph_iff.mpr hM₀⟩
  refine ⟨D, hD.self, fun {p q y e} h => (hD.tri p y q).trans
    (add_le_add_left ((hD.le p q).trans (hM' h)) _), fun {x y w} h => ?_⟩
  obtain ⟨l, hl, rfl⟩ := hD.walk x y w h
  suffices ∀ (l) {p r m}, N.Walk O a S θ x p r m → (distanceGraph M).IsWalk (fun _ => True) p y l →
      ∃ n, N.Walk O a S θ x y (r + (distanceGraph M).walkWeight l) n by
    simpa using this l (.nil (n := 0)) hl
  intro l
  induction l with
  | nil =>
    rintro p r m h' rfl
    exact ⟨m, by simpa using h'⟩
  | cons e l ih =>
    rintro p r m h' ⟨rfl, -, hl⟩
    obtain ⟨n, h'⟩ := ih (.snoc h' (hM (WithTop.coe_untop _ e.property).symm) le_rfl le_rfl) hl
    exact ⟨n, by rw [ArcGraph.walkWeight_cons, ← add_assoc]; exact h'⟩

/-- **Revealing a duration.** When the link `k` gets the duration `d`, some potential for the new
edges is not lower, and it agrees with the old one at every executable time-point that comes before
the least duration of the link has passed. -/
private theorem exists_reveal [Finite V] [Finite K] [DecidableEq K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hO : N.IsReduced O)
    (ha : ∀ j, (N.lower j : WithTop G) ≤ a j)
    (hθ : ∀ j ∈ S, N.lower j ≤ θ j ∧ θ j ≤ N.upper j ∧ (θ j : WithTop G) ≤ a j)
    (hg : ∀ {p q e}, N.Step O a S θ p q e → g q ≤ g p + e) {k : K}
    (hak : a k = N.lower k) {d : G} (hd : N.lower k ≤ d) (hd' : d ≤ N.upper k) :
    ∃ g' : V → G, (∀ {p q e}, N.Step O (Function.update a k d) (insert k S)
        (Function.update θ k d) p q e → g' q ≤ g' p + e) ∧ (∀ x, g x ≤ g' x) ∧
      ∀ x, ¬ N.IsContingent x → g x < g (N.act k) + N.lower k → g' x = g x := by
  have hlk := hN.lower_pos k
  have ha' : ∀ j, a j ≤ Function.update a k ⊤ j := fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hg₀ {p q e} (h : N.Step O (Function.update a k ⊤) S θ p q e) : g q ≤ g p + e :=
    hg (h.mono ha')
  obtain ⟨D, hD₀, hD, hW⟩ := exists_distance hg₀
  -- a walk to the end of `k` does not use the edge of the link
  have reach {x : V} {s : G} (hx : ¬ N.IsContingent x) (h : D x (N.tgt k) = s) :
      g (N.act k) ≤ g x + max (s - N.upper k) (-N.lower k) := by
    obtain ⟨n, h⟩ := hW h
    rcases h.reaches hN hA hO (fun j => (ha j).trans (ha' j))
      (fun j hj => ⟨(hθ j hj).1, (hθ j hj).2.1, (hθ j hj).2.2.trans (ha' j)⟩) hg₀ with
      ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨r, hr, h⟩
    · exact absurd ⟨k, rfl⟩ hx
    · simp at h
    · exact (h.le hg₀).trans (add_le_add_right hr _)
  let g' : V → G := fun x => match D x (N.tgt k) with
    | ⊤ => g x
    | (s : G) => max (g x) (g (N.act k) + d - s)
  have h₁ {x : V} {s : G} (h : D x (N.tgt k) = s) : g (N.act k) + d - s ≤ g' x := by
    simp only [g', h]; exact le_max_right _ _
  have h₂ (x : V) : g x ≤ g' x := by
    simp only [g']; split <;> simp
  have h₃ (x : V) : g' x = g x ∨ ∃ s : G, D x (N.tgt k) = s ∧ g' x = g (N.act k) + d - s := by
    cases h : D x (N.tgt k) with
    | top => left; simp only [g', h]
    | coe s =>
      simp only [g', h]
      exact (max_choice _ _).imp_right fun h => ⟨s, rfl, h⟩
  have hC : g (N.act k) + d ≤ g' (N.tgt k) := by simpa using h₁ (hD₀ (N.tgt k))
  refine ⟨g', fun {p q e} h => ?_, h₂, fun x hx hlt => ?_⟩
  · have old (h : N.Step O (Function.update a k ⊤) S θ p q e) : g' q ≤ g' p + e := by
      rcases h₃ q with hq | ⟨s, hs, hq⟩
      · have := hg₀ h
        have := h₂ p
        grind
      · have := hD (y := N.tgt k) h
        rw [hs] at this
        obtain ⟨s', hs'⟩ := WithTop.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top (this.trans_eq (WithTop.coe_add _ _).symm))
        rw [← hs'] at this
        have : s' ≤ e + s := by exact_mod_cast this
        have := h₁ hs'.symm
        grind
    cases h with
    | ordinary h => exact old (.ordinary h)
    | @link j _ h =>
      by_cases hj : j = k
      · subst hj
        have hde : d ≤ e := by simpa using h
        have := h₂ (N.act j)
        rcases h₃ (N.tgt j) with hq | ⟨s, hs, hq⟩
        · have := hg (.link (j := j) (hak.trans_le (WithTop.coe_le_coe.mpr (hd.trans hde))))
          grind
        · obtain rfl : s = 0 := by simpa [hD₀] using hs.symm
          grind
      · exact old (.link (by simpa [hj] using h))
    | @back j _ hj h =>
      by_cases hjk : j = k
      · subst hjk
        have hde : -d ≤ e := by simpa using h
        rcases h₃ (N.act j) with hq | ⟨s, hs, hq⟩
        · grind
        · have := reach (hA j) hs
          grind
      · exact old (.back (hj.resolve_left hjk) (by simpa [hjk] using h))
  · rcases h₃ x with h | ⟨s, hs, h⟩
    · exact h
    · have := reach hx hs
      have := h₂ x
      grind

/-- A strategy for the situations in which the links in `S` have the durations `θ`. It starts from
the potential `g`: nothing comes earlier than in `g`, and an executable time-point does not move if
it comes before the least duration of any link outside `S` has passed. -/
private structure IsPlan (N : STNU V K G) (O : V → V → WithTop G) (S : Finset K) (θ : K → G)
    (g : V → G) (σ : (K → G) → V → G) : Prop where
  meets {ω} : N.IsSituation ω → (∀ j ∈ S, ω j = θ j) → ∀ p q, (σ ω q : WithTop G) ≤ σ ω p + O p q
  follows {ω} : N.IsSituation ω → (∀ j ∈ S, ω j = θ j) → ∀ k,
    σ ω (N.tgt k) = σ ω (N.act k) + ω k
  le {ω} : N.IsSituation ω → (∀ j ∈ S, ω j = θ j) → ∀ x, g x ≤ σ ω x
  fixed {ω} : N.IsSituation ω → (∀ j ∈ S, ω j = θ j) → ∀ {x}, ¬ N.IsContingent x →
    (∀ j ∉ S, g x < g (N.act j) + N.lower j) → σ ω x = g x
  dynamic {ω₁ ω₂} : N.IsSituation ω₁ → N.IsSituation ω₂ → (∀ j ∈ S, ω₁ j = θ j) →
    (∀ j ∈ S, ω₂ j = θ j) → ∀ {x}, ¬ N.IsContingent x →
    N.revealedHistory (fun k _ => N.lower k) (σ ω₁) (σ ω₁ x) .instantaneous =
      N.revealedHistory (fun k _ => N.lower k) (σ ω₂) (σ ω₁ x) .instantaneous → σ ω₁ x = σ ω₂ x

/-- **The strategy.** Durations are revealed one after the other, that of the link with the least
time `g (act k) + lower k` first. -/
private theorem exists_isPlan [Finite V] [Fintype K] [DecidableEq K] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hO : N.IsReduced O) (n : ℕ) :
    ∀ (S : Finset K) (θ : K → G) (g : V → G), Sᶜ.card = n →
      (∀ j ∈ S, N.lower j ≤ θ j ∧ θ j ≤ N.upper j) →
      (∀ {p q e}, N.Step O (fun j => if j ∈ S then θ j else N.lower j) S θ p q e →
        g q ≤ g p + e) → ∃ σ, N.IsPlan O S θ g σ := by
  induction n with
  | zero =>
    intro S θ g hS hθ hg
    obtain rfl : S = Finset.univ := by simpa using hS
    refine ⟨fun _ => g, fun _ _ p q => ?_, fun _ h k => ?_, fun _ _ _ => le_rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    · cases h : O p q with
      | top => simp
      | coe w => exact_mod_cast hg (.ordinary h.le)
    · have h₁ := hg (.link (j := k) (e := θ k) (by simp))
      have h₂ := hg (.back (j := k) (e := -θ k) (by simp) le_rfl)
      rw [h k (Finset.mem_univ k)]
      grind
  | succ n ih =>
    intro S θ g hS hθ hg
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image Sᶜ (fun j => g (N.act j) + N.lower j)
      (Finset.card_pos.mp (by omega))
    rw [Finset.mem_compl] at hk
    have hlk := hN.lower_pos k
    have step (d : G) (hd : N.lower k ≤ d ∧ d ≤ N.upper k) : ∃ σ g', (∀ x, g x ≤ g' x) ∧
        (∀ x, ¬ N.IsContingent x → g x < g (N.act k) + N.lower k → g' x = g x) ∧
          N.IsPlan O (insert k S) (Function.update θ k d) g' σ := by
      obtain ⟨g', h₁, h₂, h₃⟩ := exists_reveal (S := (S : Set K)) hN hA hO
        (a := fun j => if j ∈ S then (θ j : WithTop G) else N.lower j)
        (fun j => by
          split_ifs with h
          exacts [WithTop.coe_le_coe.mpr (hθ j h).1, le_rfl])
        (fun j hj => ⟨(hθ j hj).1, (hθ j hj).2, by simp [Finset.mem_coe.mp hj]⟩) hg
        (by simp [hk]) hd.1 hd.2
      have hS' : (insert k S)ᶜ.card = n := by
        rw [Finset.card_compl, Finset.card_insert_of_notMem hk]
        rw [Finset.card_compl] at hS
        omega
      have e : (fun j => if j ∈ insert k S then ((Function.update θ k d j : G) : WithTop G)
          else N.lower j) =
          Function.update (fun j => if j ∈ S then (θ j : WithTop G) else N.lower j) k d := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      obtain ⟨σ, hσ⟩ := ih (insert k S) (Function.update θ k d) g' hS' (fun j hj => by
          by_cases h : j = k
          · subst h; simpa using hd
          · simpa [h] using hθ j (Finset.mem_of_mem_insert_of_ne hj h))
        (by rw [e, Finset.coe_insert]; exact h₁)
      exact ⟨σ, g', h₂, h₃, hσ⟩
    choose! σ g' h₂ h₃ h₄ using step
    have agree {ω : K → G} (h : ∀ j ∈ S, ω j = θ j) :
        ∀ j ∈ insert k S, ω j = Function.update θ k (ω k) j := fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp
      · simpa [hjk] using h j (Finset.mem_of_mem_insert_of_ne hj hjk)
    have fixed {ω : K → G} (hω : N.IsSituation ω) (h : ∀ j ∈ S, ω j = θ j) {x : V}
        (hx : ¬ N.IsContingent x) (hlt : ∀ j ∉ S, g x < g (N.act j) + N.lower j) :
        σ (ω k) ω x = g x := by
      have e := h₃ _ (hω k) x hx (hlt k hk)
      refine ((h₄ _ (hω k)).fixed hω (agree h) hx fun j hj => ?_).trans e
      rw [e]
      exact (hlt j fun h => hj (Finset.mem_insert_of_mem h)).trans_le
        (add_le_add_left (h₂ _ (hω k) _) _)
    refine ⟨fun ω => σ (ω k) ω, fun {ω} hω h => (h₄ _ (hω k)).meets hω (agree h),
      fun {ω} hω h => (h₄ _ (hω k)).follows hω (agree h),
      fun {ω} hω h x => (h₂ _ (hω k) x).trans ((h₄ _ (hω k)).le hω (agree h) x), fixed,
      fun {ω₁ ω₂} hω₁ hω₂ h₁ h₂' x hx hh => ?_⟩
    · by_cases hk' : ω₁ k = ω₂ k
      · have := (h₄ _ (hω₁ k)).dynamic hω₁ hω₂ (agree h₁) (hk' ▸ agree h₂') hx
        rw [← hk'] at hh ⊢
        exact this hh
      by_cases hlt : ∀ j ∉ S, g x < g (N.act j) + N.lower j
      · exact (fixed hω₁ h₁ hx hlt).trans (fixed hω₂ h₂' hx hlt).symm
      · exfalso
        push Not at hlt
        obtain ⟨j, hj, hle⟩ := hlt
        have hle := (hmin j (by simpa using hj)).trans hle
        have i₂ := (h₄ _ (hω₁ k)).follows hω₁ (agree h₁)
        have i₂' := (h₄ _ (hω₂ k)).follows hω₂ (agree h₂')
        have hak := fixed hω₁ h₁ (hA k) fun j hj =>
          (lt_add_of_pos_right _ hlk).trans_le (hmin j (by simpa using hj))
        have hx' := (h₂ _ (hω₁ k) x).trans ((h₄ _ (hω₁ k)).le hω₁ (agree h₁) x)
        have hmem : (k, ω₁ k) ∈ N.revealedHistory (fun k _ => N.lower k) (σ (ω₁ k) ω₁)
            (σ (ω₁ k) ω₁ x) .instantaneous :=
          ⟨by simpa [hak] using hle.trans (hx' : g x ≤ σ (ω₁ k) ω₁ x), by simp [i₂]⟩
        have := (hh ▸ hmem).2
        simp only [i₂', add_sub_cancel_left] at this
        exact hk' this.symm

/-- **Completeness of the three rules** ([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018],
Theorem 1): if ordinary edges that include the requirements are closed under the rules and have a
potential together with the lower-case edges, the network is dynamically controllable with
instantaneous reaction. -/
theorem IsReduced.isDynamicallyControllable [Finite V] (hN : N.WellFormed)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (hO : N.IsReduced O) (hr : ∀ p q, O p q ≤ N.req p q)
    {h : V → G} (hh : N.IsLowerPotential O h) : N.IsDynamicallyControllable .instantaneous := by
  classical
  have := Finite.of_injective N.tgt hN.tgt_injective
  have := Fintype.ofFinite K
  obtain ⟨σ, hσ⟩ := exists_isPlan hN hA hO _ ∅ N.lower h rfl (by simp) fun {p q e} h => by
    cases h with
    | ordinary h =>
      have := (hh.ordinary p q).trans (add_le_add_right h _)
      exact_mod_cast this
    | link h => exact (hh.lower _).trans (add_le_add_right (by simpa using h) _)
    | back h => simp at h
  refine (isDynamicallyControllable_instantaneous_iff hN).mpr fun hS =>
    not_isDynamicallyControllableRevealing_of_hasSRNLoop (ρ := fun k _ => N.lower k) hN
      isExtremalClosed_setOf_isSituation ⟨N.lower, fun k => ⟨le_rfl, hN.lower_le_upper k⟩⟩
      (fun _ _ _ => le_rfl) hS ⟨σ, ⟨fun ω hω => hσ.follows hω (by simp), fun ω hω p q =>
        (hσ.meets hω (by simp) p q).trans (add_le_add_right (hr p q) _)⟩, fun _ h₁ _ h₂ _ hx =>
          hσ.dynamic h₁ h₂ (by simp) (by simp) hx⟩

/-! ### Soundness -/

section Soundness

variable {σ : (K → G) → V → G}

open Classical in
/-- The links of `N` with `r ≤ p + w` as the only requirement. -/
private noncomputable def single (N : STNU V K G) (p r : V) (w : G) : STNU V K G :=
  { N with req := fun i j => if i = p ∧ j = r then w else ⊤ }

omit [IsOrderedAddMonoid G] in
private theorem wellFormed_single (hN : N.WellFormed) (p r : V) (w : G) :
    (N.single p r w).WellFormed :=
  ⟨hN.lower_pos, hN.lower_le_upper, hN.tgt_injective⟩

omit [IsOrderedAddMonoid G] in
private theorem isViable_single
    (hf : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k) {p r : V} {w : G}
    (h : ∀ ω, N.IsSituation ω → σ ω r ≤ σ ω p + w) : (N.single p r w).IsViable σ :=
  ⟨hf, fun ω hω i j => by
    dsimp only [single]
    split_ifs with hij
    · exact hij.1 ▸ hij.2 ▸ WithTop.coe_le_coe.mpr (h ω hω)
    · exact le_top.trans_eq (WithTop.add_top _).symm⟩

omit [IsOrderedAddMonoid G] in
private theorem generates_single (p r : V) (w : G) :
    (N.single p r w).Generates .instantaneous none p r w := .requirement (by simp [single])

variable [Finite V]

/-- **Soundness of the lower-case rule** ([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018],
Proposition 3). -/
theorem IsDynamic.le_of_lower (hd : N.IsDynamic σ .instantaneous) (hN : N.WellFormed)
    (hf : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k) {j k : K} (hjk : j ≠ k)
    {w : G} (hw : w < N.upper k - N.lower k)
    (h : ∀ ω, N.IsSituation ω → σ ω (N.tgt k) ≤ σ ω (N.tgt j) + w) {ω : K → G}
    (hω : N.IsSituation ω) : σ ω (N.tgt k) ≤ σ ω (N.act j) + (N.lower j + w) := by
  have hM := wellFormed_single hN (N.tgt j) (N.tgt k) w
  have hv := isViable_single hf h
  have hr := N.generates_single (N.tgt j) (N.tgt k) w
  rcases lt_or_ge w 0 with hw0 | hw0
  · exact IsDynamic.le_of_generates (N := N.single (N.tgt j) (N.tgt k) w) hd hM hv
      (hr.lower (k := j) hw0 (by simp) (by simp)) hω
  · have hlk := hN.lower_pos k
    have hlj := hN.lower_pos j
    have hu := hr.comp (.upper k) (by simp)
    rcases IsDynamic.wait_of_generates (N := N.single (N.tgt j) (N.tgt k) w) hd hM hv
      (hu.lower (k := j) (show w + -N.upper k < 0 by grind)
      (by rintro _ ⟨⟩ h; exact hjk (hN.tgt_injective h).symm) (by simp)) hω with h | h
    · have := hf ω hω k
      have := (hω k).2
      simp only [single] at h
      grind
    · simp only [single] at h
      grind

/-- **Soundness of the upper-case rule** ([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018],
Proposition 2). -/
theorem IsDynamic.le_of_upper (hd : N.IsDynamic σ .instantaneous) (hN : N.WellFormed)
    (hf : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k) {k : K} {p : V} {v : G}
    (h : ∀ ω, N.IsSituation ω → σ ω (N.tgt k) ≤ σ ω p + v) {ω : K → G} (hω : N.IsSituation ω) :
    σ ω (N.act k) ≤ σ ω p + max (v - N.upper k) (-N.lower k) := by
  rcases IsDynamic.wait_of_generates (N := N.single p (N.tgt k) v) hd (wellFormed_single hN ..)
    (isViable_single hf h) ((N.generates_single ..).comp (.upper k) (by simp)) hω with h | h
  · simp only [single] at h
    grind
  · have := hf ω hω k
    have := (hω k).1
    simp only [single] at h
    grind

/-- The ordinary edges that the three rules generate
([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018], Table 3). -/
inductive ReductionEdge (N : STNU V K G) : V → V → G → Prop
  | requirement {p q : V} {w : G} (h : N.req p q = w) : N.ReductionEdge p q w
  | relax {k : K} {p q : V} {v w : G} (hq : ¬ N.IsContingent q) (h : N.ReductionEdge p q v)
      (h' : N.ReductionEdge q (N.tgt k) w) (hw : w < N.upper k - N.lower k) :
      N.ReductionEdge p (N.tgt k) (v + w)
  | lower {j k : K} {w : G} (hjk : j ≠ k) (h : N.ReductionEdge (N.tgt j) (N.tgt k) w)
      (hw : w < N.upper k - N.lower k) : N.ReductionEdge (N.act j) (N.tgt k) (N.lower j + w)
  | upper {k : K} {p : V} {v : G} (h : N.ReductionEdge p (N.tgt k) v) :
      N.ReductionEdge p (N.act k) (max (v - N.upper k) (-N.lower k))

/-- **Soundness of the three rules**: every viable dynamic strategy meets the generated edges. -/
theorem IsDynamic.le_of_reductionEdge (hd : N.IsDynamic σ .instantaneous) (hN : N.WellFormed)
    (hv : N.IsViable σ) {p q : V} {w : G} (h : N.ReductionEdge p q w) {ω : K → G}
    (hω : N.IsSituation ω) : σ ω q ≤ σ ω p + w := by
  induction h generalizing ω with
  | requirement h => exact WithTop.coe_le_coe.mp ((hv.meets ω hω _ _).trans_eq (by rw [h]; rfl))
  | relax _ _ _ _ ih ih' => exact (ih' hω).trans (by grind [ih hω])
  | lower hjk _ hw ih => exact hd.le_of_lower hN hv.follows hjk hw (fun _ => ih) hω
  | upper _ ih => exact hd.le_of_upper hN hv.follows (fun _ => ih) hω

/-- A controllable network has a potential for all generated edges and the lower-case edges: its
schedule for the least durations. So these edges have no negative loop. -/
theorem IsDynamicallyControllable.exists_potential (h : N.IsDynamicallyControllable .instantaneous)
    (hN : N.WellFormed) : ∃ s : V → G, (∀ {p q w}, N.ReductionEdge p q w → s q ≤ s p + w) ∧
      ∀ k, s (N.tgt k) = s (N.act k) + N.lower k :=
  let ⟨σ, hv, hd⟩ := h
  have hl : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  ⟨σ N.lower, fun h => hd.le_of_reductionEdge hN hv h hl, hv.follows _ hl⟩

end Soundness

/-! ### Example -/

/-- Two links, each of which starts when the other ends. -/
private def cycle : STNU (Fin 2) (Fin 2) ℤ where
  req _ _ := ⊤
  act k := k
  tgt k := k + 1
  lower _ := 1
  upper _ := 1

/-- `IsReduced.isDynamicallyControllable` needs executable activations. -/
private example : cycle.WellFormed ∧ cycle.IsReduced cycle.req ∧
    cycle.IsLowerPotential cycle.req 0 ∧ ¬ cycle.IsDynamicallyControllable .instantaneous := by
  refine ⟨⟨by simp [cycle], by simp [cycle],
      by change Function.Injective fun k : Fin 2 => k + 1; decide⟩,
    ⟨by simp [cycle], by simp [cycle], by simp [cycle]⟩, ⟨by simp [cycle], by simp [cycle]⟩, ?_⟩
  rintro ⟨σ, hv, -⟩
  have h := hv.follows (fun _ => 1) (by simp [IsSituation, cycle])
  have h₀ : σ (fun _ => 1) 1 = σ (fun _ => 1) 0 + 1 := h 0
  have h₁ : σ (fun _ => 1) 0 = σ (fun _ => 1) 1 + 1 := h 1
  omega

end Cslib.Algorithms.TemporalNetworks.STNU
