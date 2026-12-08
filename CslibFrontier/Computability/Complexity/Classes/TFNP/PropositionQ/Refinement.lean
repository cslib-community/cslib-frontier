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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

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

/-- **Under Q′, total `NPSV` functions are computable in polynomial time**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Lemma 8). At the instance `delimit x ++ 1ⁱ`,
the bit `i` of the framed value of `x` is a total single-bit `NPMV` function, so Q′ computes it;
reading the first `2 p + 1` bits recovers the framed value. -/
theorem PropositionQ'.polyTimeSelectable_of_NPSV (hQ : PropositionQ' A)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPSVWithOracle A encBits)
    (htot : IsTotalSearch R) : PolyTimeSelectableWithOracle A encBits R := by
  obtain ⟨hR, huniq⟩ := hR
  obtain ⟨p, hp⟩ := hR.1
  obtain ⟨T, ⟨⟨q, hq⟩, VT, hVT, hTV⟩, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hR
  -- The bit at the instance `y` read off the solution `z` of `T`.
  let bit : List Bool → List Bool → Bool := fun y z =>
    (delimit (undelimit z)).getD (dropDelimited y).length false
  let G : List Bool × List Bool → List Bool → Prop := fun yu z =>
    T (undelimit yu.1) z ∧ yu.2 = [bit yu.1 z]
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine ⟨⟨q, fun yu z hz => (hq _ _ hz.1).trans (q.eval_mono ?_)⟩,
      fun yuz => VT (undelimit yuz.1.1, yuz.2) && decide (yuz.1.2 = [bit yuz.1.1 yuz.2]), ?_,
      fun yu z => ?_⟩
    · have := Encoding.length_undelimit_le yu.1
      simp only [encBits, Function.Embedding.refl_apply, length_encProd]
      omega
    · exact (hVT.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun yuz : (List Bool × List Bool) × List Bool => (undelimit yuz.1.1, yuz.2))
        (by fun_prop)).map_with (output := encBool)
        (g := fun yuz b => b && decide (yuz.1.2 = [bit yuz.1.1 yuz.2])) (by fun_prop)
    · simp only [G, hTV, Bool.and_eq_true, decide_eq_true_eq]
  let B : List Bool → List Bool → Prop := fun y u => ∃ z, G (y, u) z
  have hB : B ∈ NPbVWithOracle A encBits := by
    refine ⟨⟨⟨1, fun y u ⟨z, hz⟩ => by
      rw [show u = [bit y z] from hz.2]
      simp only [List.length_singleton, Polynomial.eval_one, le_refl]⟩, ?_⟩, fun y u ⟨z, hz⟩ => by
      rw [show u = [bit y z] from hz.2]
      rfl⟩
    exact searchDomain_mem_NPWithOracle hG
  have htotB : IsTotalSearch B := fun y => by
    obtain ⟨w, hw⟩ := htot (undelimit y)
    obtain ⟨z, hz, -⟩ := hRT _ w hw
    exact ⟨[bit y z], z, hz, rfl⟩
  obtain ⟨h, hh, hhB⟩ := propositionQ'_iff_NPbV.1 hQ B hB htotB
  have hones : ComputableInPolyTime (fun xi : List Bool × ℕ => List.replicate xi.2 true)
      (encProd encBits encUnary) encBits :=
    (ComputableInPolyTime.snd encBits encUnary).of_enc_eq fun _ => rfl
  have hbits := ComputableInPolyTimeWithOracle.map_range (A := A) (input := encBits)
    (n := fun x => 2 * p.eval x.length + 1)
    (g := fun xi : List Bool × ℕ => (h (delimit xi.1 ++ List.replicate xi.2 true)).headD false)
    ((hh.preprocess (input := encProd encBits encUnary)
      (g := fun xi : List Bool × ℕ => delimit xi.1 ++ List.replicate xi.2 true)
      (by fun_prop)).map (g := fun w => w.headD false) (by fun_prop))
    (by fun_prop)
  refine ⟨_, hbits.map (g := undelimit) (by fun_prop), fun x => ?_⟩
  obtain ⟨w, hw⟩ := htot x
  have hbit : ∀ i, (h (delimit x ++ List.replicate i true)).headD false =
      (delimit w).getD i false := fun i => by
    obtain ⟨z, hz, hzu⟩ := hhB (delimit x ++ List.replicate i true)
    simp only [undelimit_delimit_append] at hz
    have hzw := huniq x _ _ (hTR _ _ hz) hw
    rw [show h (delimit x ++ List.replicate i true) =
      [bit (delimit x ++ List.replicate i true) z] from hzu]
    simp only [bit, dropDelimited_delimit_append, List.length_replicate, hzw, List.headD_cons]
  have hlen := hp x w hw
  simp only [encBits, Function.Embedding.refl_apply] at hlen
  have hmap : ((List.range (2 * p.eval x.length + 1)).map fun i =>
      (h (delimit x ++ List.replicate i true)).headD false) =
      (List.range (2 * p.eval x.length + 1)).map fun i => (delimit w).getD i false :=
    List.map_congr_left fun i _ => hbit i
  change R x (undelimit ((List.range (2 * p.eval x.length + 1)).map fun i =>
      (h (delimit x ++ List.replicate i true)).headD false))
  rw [hmap, map_range_getD (delimit w) (by rw [length_delimit]; omega), undelimit_delimit_append]
  exact hw

/-- **Under Q, total `NPMV` functions have refinements in `TFNP`**, relative to every oracle
([FennerFortnowNaikRogers2003], 1995 version, Theorem 5 (i)): the graph of a polynomial-time
selector is in `P`. -/
theorem PropositionQ.exists_TFNP_refinement (hQ : PropositionQ A)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPMVWithOracle A encBits)
    (htot : IsTotalSearch R) :
    ∃ R' ∈ TFNPWithOracle A encBits, ∀ x w, R' x w → R x w := by
  obtain ⟨f, hf, hfR⟩ := propositionQ_iff_NPMV.1 hQ R hR htot
  obtain ⟨p, hp⟩ := hR.1
  refine ⟨fun x w => w = f x, ⟨⟨⟨p, fun x w h => h ▸ hp x _ (hfR x)⟩,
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
  obtain ⟨R', ⟨⟨-, V, hV, hRV⟩, htot'⟩, hR'R⟩ := h R hR htot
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
  obtain ⟨RL, ⟨⟨p, hp⟩, VL, hVL, hRLV⟩, hRL⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL
  let R : List Bool → List Bool → Prop := fun x w => w = [false] ∨ w = [true] ∧ x ∈ L
  let G : List Bool × List Bool → List Bool → Prop := fun xw c =>
    xw.2 = [false] ∧ c = [] ∨ xw.2 = [true] ∧ RL xw.1 c
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine ⟨⟨p, fun xw c hc => ?_⟩, fun xwc => decide (xwc.1.2 = [false] ∧ xwc.2 = []) ||
      decide (xwc.1.2 = [true]) && VL (xwc.1.1, xwc.2), ?_, fun xw c => ?_⟩
    · rcases hc with ⟨-, rfl⟩ | ⟨-, hc⟩
      · simp
      · refine (hp _ _ hc).trans (p.eval_mono ?_)
        simp only [encBits, Function.Embedding.refl_apply, length_encProd]
        omega
    · exact (hVL.preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun xwc : (List Bool × List Bool) × List Bool => (xwc.1.1, xwc.2))
        (by fun_prop)).map_with (output := encBool)
        (g := fun xwc b => decide (xwc.1.2 = [false] ∧ xwc.2 = []) ||
          decide (xwc.1.2 = [true]) && b) (by fun_prop)
    · simp only [G, hRLV, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hR : R ∈ NPMVWithOracle A encBits := by
    refine ⟨⟨1, fun x w hw => by rcases hw with rfl | ⟨rfl, -⟩ <;> simp⟩, ?_⟩
    have : searchDomain G = {xw : List Bool × List Bool | R xw.1 xw.2} := by
      ext ⟨x, w⟩
      simp only [mem_searchDomain, G, R, Set.mem_ofPred_eq, ← hRL]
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
