/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen

/-!
# Refinements of total multivalued functions under Q and Q′

Consequences of Propositions Q and Q′ (`Cslib.Complexity.PropositionQ`,
`Cslib.Complexity.PropositionQ'`) for the classes of total multivalued functions of Fenner,
Fortnow, Naik and Rogers [FennerFortnowNaikRogers2003], relative to every oracle language `A`.

* Under Q′ every total single-valued `NPSV` function is computable in polynomial time
  (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`, [FennerFortnowNaikRogers2003], 1995
  version, Lemma 8). The `i`-th bit of the framed value is a total single-bit `NPbV` function of `x`
  and `i`, so Q′ computes it, and polynomially many such bits give the value
  (`Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`).
* Whether total `NPMV` functions have refinements in `TFNP`, i.e. with graph in `P`, lies between Q
  and Q′ ([FennerFortnowNaikRogers2003], 1995 version, Theorem 5): Q implies it
  (`Cslib.Complexity.PropositionQ.exists_TFNP_refinement`), and it implies Q′
  (`Cslib.Complexity.propositionQ'_of_exists_TFNP_refinement`).
* If every total `NPMV` function has its graph in `P`, then `P = NP`
  (`Cslib.Complexity.PWithOracle_eq_NPWithOracle_of_graph_mem_PWithOracle`,
  [FennerFortnowNaikRogers2003], 1995 version, Proposition 4).

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main definitions

* `Cslib.Complexity.NPSVWithOracle`: the single-valued functions in `NPMV` relative to `A`.

## Main results

* `Cslib.Complexity.PropositionQ'.exists_bit`: under Q′, a polynomial-time Boolean property of
  some value of a total `NPMV` function is computable in polynomial time.
* `Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`.
* `Cslib.Complexity.PropositionQ.exists_TFNP_refinement`,
  `Cslib.Complexity.propositionQ'_of_exists_TFNP_refinement`.
* `Cslib.Complexity.PWithOracle_eq_NPWithOracle_of_graph_mem_PWithOracle`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {A : Set (List Bool)}

/-- Selman's class `NPSV` relative to `A`: the functions in `NPMV` relative to `A` with at most one
value at each instance. -/
def NPSVWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ NPMVWithOracle A enc ∧ ∀ a w w', R a w → R a w' → w = w'}

/-- The first `N` entries of a word read with default `false` are the word padded with `false`. -/
private theorem map_range_getD (l : List Bool) {N : ℕ} (h : l.length ≤ N) :
    (List.range N).map (fun i => l.getD i false) = l ++ List.replicate (N - l.length) false := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem_append]
  split_ifs with hi
  · simp [List.getElem?_eq_getElem hi]
  · simp [List.getElem?_eq_none (show l.length ≤ i by omega)]

/-- **A bit of some value under Q′.** Under Q′, for a total `NPMV` function `R` and a Boolean
property `φ (y, w)` of a word `y` and a value `w`, computable in polynomial time, some function
computable in polynomial time relative to `A` answers at every `y` with `φ (y, w)` for some value
`w` of the instance `undelimit y`: the bit `φ (y, w)` is a total single-bit `NPbV` function of `y`.
The rest `dropDelimited y` of `y` is a free parameter of the question. -/
theorem PropositionQ'.exists_bit (hQ : PropositionQ' A) {R : List Bool → List Bool → Prop}
    (hR : R ∈ NPMVWithOracle A encBits) (htot : IsTotalSearch R)
    {φ : List Bool × List Bool → Bool}
    (hφ : ComputableInPolyTime φ (encProd encBits encBits) encBool) :
    ∃ b : List Bool → Bool, ComputableInPolyTimeWithOracle A b encBits encBool ∧
      ∀ y, ∃ w, R (undelimit y) w ∧ b y = φ (y, w) := by
  obtain ⟨T, hT, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hR
  obtain ⟨⟨q, hq⟩, VT, hVT, hTV⟩ := mem_FNPWithOracle.1 hT
  -- The single-bit function: a solution `z` of `T` at `undelimit y` gives the bit `φ (y, w)`.
  let G : List Bool × List Bool → List Bool → Prop := fun yu z =>
    T (undelimit yu.1) z ∧ yu.2 = [φ (yu.1, undelimit z)]
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine mem_FNPWithOracle.2 ⟨⟨q, fun yu z hz => (hq _ _ hz.1).trans (q.eval_mono ?_)⟩,
      fun yuz => VT (undelimit yuz.1.1, yuz.2) &&
        decide (yuz.1.2 = [φ (yuz.1.1, undelimit yuz.2)]), ?_, fun yu z => ?_⟩
    · have := Encoding.length_undelimit_le yu.1
      enc_len
    · exact (hVT.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun yuz : (List Bool × List Bool) × List Bool => (undelimit yuz.1.1, yuz.2))
        (by fun_prop)).map_with (output := encBool)
        (g := fun yuz b => b && decide (yuz.1.2 = [φ (yuz.1.1, undelimit yuz.2)])) (by fun_prop)
    · simp only [G, hTV, Bool.and_eq_true, decide_eq_true_eq]
  let B : List Bool → List Bool → Prop := fun y u => ∃ z, G (y, u) z
  have hB : B ∈ NPbVWithOracle A encBits := by
    refine ⟨mem_NPMVWithOracle.2 ⟨⟨1, fun y u ⟨z, hz⟩ => ?_⟩, searchDomain_mem_NPWithOracle hG⟩,
      fun y u ⟨z, hz⟩ => ?_⟩ <;> rw [show u = _ from hz.2]
    · simp
    · rfl
  have htotB : IsTotalSearch B := fun y => by
    obtain ⟨w, hw⟩ := htot (undelimit y)
    obtain ⟨z, hz, -⟩ := hRT _ w hw
    exact ⟨[φ (y, undelimit z)], z, hz, rfl⟩
  obtain ⟨h, hh, hhB⟩ := propositionQ'_iff_NPbV.1 hQ B hB htotB
  refine ⟨fun y => (h y).headD false, hh.map (g := fun u => u.headD false) (by fun_prop),
    fun y => ?_⟩
  obtain ⟨z, hz, hzu : h y = _⟩ := hhB y
  exact ⟨_, hTR _ _ hz, by simp only [hzu, List.headD_cons]⟩

/-- **Under Q′, total `NPSV` functions are computable in polynomial time**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Lemma 8). At the instance `delimit x ++ 1ⁱ`,
the bit `i` of the framed value of `x` is a total single-bit `NPMV` function, so Q′ computes it
(`Cslib.Complexity.PropositionQ'.exists_bit`); reading the first `2 p + 1` bits recovers the framed
value. -/
theorem PropositionQ'.polyTimeSelectable_of_NPSV (hQ : PropositionQ' A)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPSVWithOracle A encBits)
    (htot : IsTotalSearch R) : PolyTimeSelectableWithOracle A encBits R := by
  obtain ⟨hR, huniq⟩ := hR
  obtain ⟨p, hp⟩ := (mem_NPMVWithOracle.1 hR).1
  obtain ⟨b, hb, hbR⟩ := hQ.exists_bit hR htot
    (φ := fun yw => (delimit yw.2).getD (dropDelimited yw.1).length false) (by fun_prop)
  have hbits := ComputableInPolyTimeWithOracle.map_range (A := A) (input := encBits)
    (n := fun x => 2 * p.eval x.length + 1)
    (g := fun xi : List Bool × ℕ => b (delimit xi.1 ++ List.replicate xi.2 true))
    (hb.preprocess (input := encProd encBits encUnary)
      (g := fun xi : List Bool × ℕ => delimit xi.1 ++ List.replicate xi.2 true) (by fun_prop))
    (by fun_prop)
  refine ⟨_, hbits.map (g := undelimit) (by fun_prop), fun x => ?_⟩
  obtain ⟨w, hw⟩ := htot x
  have hbit (i : ℕ) : b (delimit x ++ List.replicate i true) = (delimit w).getD i false := by
    obtain ⟨z, hz, hzb⟩ := hbR (delimit x ++ List.replicate i true)
    rw [undelimit_delimit_append] at hz
    rw [hzb, huniq x _ _ hz hw, dropDelimited_delimit_append, List.length_replicate]
  have hlen := hp x w hw
  change R x (undelimit ((List.range (2 * p.eval x.length + 1)).map fun i =>
      b (delimit x ++ List.replicate i true)))
  simp only [hbit]
  rw [map_range_getD (delimit w) (by enc_len at hlen ⊢), undelimit_delimit_append]
  exact hw

/-- **Under Q, total `NPMV` functions have refinements in `TFNP`**, relative to every oracle
([FennerFortnowNaikRogers2003], 1995 version, Theorem 5 (i)): the graph of a polynomial-time
selector is in `P`. -/
theorem PropositionQ.exists_TFNP_refinement (hQ : PropositionQ A)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPMVWithOracle A encBits)
    (htot : IsTotalSearch R) :
    ∃ R' ∈ TFNPWithOracle A encBits, ∀ x w, R' x w → R x w := by
  obtain ⟨f, hf, hfR⟩ := propositionQ_iff_NPMV.1 hQ R hR htot
  obtain ⟨p, hp⟩ := (mem_NPMVWithOracle.1 hR).1
  refine ⟨fun x w => w = f x, ⟨mem_FNPWithOracle.2 ⟨⟨p, fun x w h => h ▸ hp x _ (hfR x)⟩,
    fun xw => decide (xw.2 = f xw.1), ?_, fun x w => by simp⟩, fun x => ⟨_, rfl⟩⟩,
    fun x w h => h ▸ hfR x⟩
  exact (hf.preprocess (input := encProd encBits encBits)
    (g := fun xw : List Bool × List Bool => xw.1) (by fun_prop)).map_with (output := encBool)
    (g := fun xw v => decide (xw.2 = v)) (by fun_prop)

/-- **If total `NPMV` functions have refinements in `TFNP`, then Q′ holds**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 5 (ii)): for a total `NPbV` function,
test whether the refinement's graph contains `(x, [false])`. -/
theorem propositionQ'_of_exists_TFNP_refinement
    (h : ∀ R ∈ NPMVWithOracle A encBits, IsTotalSearch R →
      ∃ R' ∈ TFNPWithOracle A encBits, ∀ x w, R' x w → R x w) :
    PropositionQ' A := by
  refine propositionQ'_iff_NPbV.2 fun R ⟨hR, hbit⟩ htot => ?_
  obtain ⟨R', ⟨hR'F, htot'⟩, hR'R⟩ := h R hR htot
  obtain ⟨-, V, hV, hRV⟩ := mem_FNPWithOracle.1 hR'F
  refine ⟨fun x => if V (x, [false]) then [false] else [true],
    (hV.preprocess (input := encBits) (g := fun x => (x, [false])) (by fun_prop)).map
      (g := fun b => if b then [false] else [true]) (by fun_prop), fun x => ?_⟩
  by_cases hx : R' x [false]
  · simpa [(hRV x [false]).1 hx] using hR'R x _ hx
  · have hV' : V (x, [false]) = false := by simpa [hRV] using hx
    simp only [hV', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w, hw⟩ := htot' x
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hbit x w (hR'R x w hw))
    cases b
    · exact absurd hw hx
    · exact hR'R x _ hw

/-- **If every total `NPMV` function has its graph in `P`, then `P = NP`**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Proposition 4). For `L ∈ NP`, the total
function with the value `[false]` everywhere and also `[true]` on `L` has `x ∈ L` exactly when `(x,
[true])` is in its graph. -/
theorem PWithOracle_eq_NPWithOracle_of_graph_mem_PWithOracle
    (h : ∀ R ∈ NPMVWithOracle A encBits, IsTotalSearch R →
      {xw : List Bool × List Bool | R xw.1 xw.2} ∈ PWithOracle A (encProd encBits encBits)) :
    PWithOracle A encBits = NPWithOracle A encBits := by
  refine Set.Subset.antisymm (PWithOracle_subset_NPWithOracle A _) fun L hL => ?_
  obtain ⟨RL, hRLF, hRL⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL
  obtain ⟨⟨p, hp⟩, VL, hVL, hRLV⟩ := mem_FNPWithOracle.1 hRLF
  let R : List Bool → List Bool → Prop := fun x w => w = [false] ∨ w = [true] ∧ x ∈ L
  let G : List Bool × List Bool → List Bool → Prop := fun xw c =>
    xw.2 = [false] ∧ c = [] ∨ xw.2 = [true] ∧ RL xw.1 c
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine mem_FNPWithOracle.2
        ⟨⟨p, fun xw c hc => ?_⟩, fun xwc => decide (xwc.1.2 = [false] ∧ xwc.2 = []) ||
      decide (xwc.1.2 = [true]) && VL (xwc.1.1, xwc.2), ?_, fun xw c => ?_⟩
    · rcases hc with ⟨-, rfl⟩ | ⟨-, hc⟩
      · simp
      · refine (hp _ _ hc).trans (p.eval_mono ?_)
        enc_len
    · exact (hVL.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun xwc : (List Bool × List Bool) × List Bool => (xwc.1.1, xwc.2))
        (by fun_prop)).map_with (output := encBool)
        (g := fun xwc b => decide (xwc.1.2 = [false] ∧ xwc.2 = []) ||
          decide (xwc.1.2 = [true]) && b) (by fun_prop)
    · simp only [G, hRLV, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hR : R ∈ NPMVWithOracle A encBits := by
    refine mem_NPMVWithOracle.2 ⟨⟨1, fun x w hw => by rcases hw with rfl | ⟨rfl, -⟩ <;> simp⟩, ?_⟩
    have : searchDomain G = searchGraph R := by
      ext ⟨x, w⟩
      simp only [mem_searchDomain, mem_searchGraph, G, R, ← hRL]
      constructor
      · rintro ⟨c, ⟨h1, -⟩ | ⟨h1, hc⟩⟩
        · exact .inl h1
        · exact .inr ⟨h1, c, hc⟩
      · rintro (h1 | ⟨h1, c, hc⟩)
        · exact ⟨[], .inl ⟨h1, rfl⟩⟩
        · exact ⟨c, .inr ⟨h1, hc⟩⟩
    exact this ▸ searchDomain_mem_NPWithOracle hG
  have hgraph := h R hR fun x => ⟨[false], .inl rfl⟩
  exact PolyTimeReducible.mem_PWithOracle ⟨fun x => (x, [true]), by fun_prop, fun x => by
    simp [R]⟩ hgraph

end Cslib.Complexity
