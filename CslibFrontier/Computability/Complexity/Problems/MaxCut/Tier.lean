/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Weight tiers and fixed colors for a weighted cut

The CircuitFlip construction uses several groups of edges, with every
nonzero weight in one group dominating the total weight of all weaker
groups. The two reference vertices and fixed-zero circuit ports are pinned
above all ordinary edges.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- Add an edge group above an already weighted tail. The factor four also
leaves room to distinguish an exact core tie from strictly negative gain. -/
def pushTier (head tail : List WeightedEdge) : List WeightedEdge :=
  scaleWeights (4 * (tail.map WeightedEdge.weight).sum + 1) head ++ tail

/-- Tier gain is the scaled head gain plus the unchanged tail gain. -/
theorem vertexGain_pushTier (head tail : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) :
    vertexGain (pushTier head tail) side v =
      ((4 * (tail.map WeightedEdge.weight).sum + 1 : ℕ) : ℤ) * vertexGain head side v +
        vertexGain tail side v := by
  rw [pushTier, vertexGain_append, vertexGain_scaleWeights]

/-- A tier with no weaker edges is unchanged. -/
theorem pushTier_nil (head : List WeightedEdge) : pushTier head [] = head := by
  change scaleWeights 1 head ++ [] = head
  rw [List.append_nil]
  induction head with
  | nil => rfl
  | cons e head ih =>
    change { e with weight := 1 * e.weight } :: scaleWeights 1 head = e :: head
    simp only [one_mul, ih]

/-- At a vertex where the new tier contributes the entire higher-priority
gain, an improvement in that tier cannot be hidden by the weighted tail. -/
theorem vertexGain_nonpos_of_pushTier {head tail : List WeightedEdge}
    {side : ℕ → Bool} {v : ℕ} (h : vertexGain (pushTier head tail) side v ≤ 0) :
    vertexGain head side v ≤ 0 := by
  apply vertexGain_nonpos_of_scaled_append _ h
  have hh := (vertexGain_bounds tail side v).1
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  omega

/-- A tier with zero gain does not affect the gain of its weighted tail. -/
theorem vertexGain_pushTier_eq_of_zero {head tail : List WeightedEdge}
    {side : ℕ → Bool} {v : ℕ} (h : vertexGain head side v = 0) :
    vertexGain (pushTier head tail) side v = vertexGain tail side v := by
  rw [vertexGain_pushTier, h, mul_zero, zero_add]

/-- A higher-priority tier does not change the gain at vertices it does not touch. -/
theorem vertexGain_pushTier_eq_of_not_mem_endpoints {head tail : List WeightedEdge} {v : ℕ}
    (hv : v ∉ endpoints head) (side : ℕ → Bool) :
    vertexGain (pushTier head tail) side v = vertexGain tail side v := by
  exact vertexGain_pushTier_eq_of_zero (vertexGain_eq_zero_of_not_mem_endpoints hv side)

/-- At a vertex where each higher tier has zero gain, a stable cut has
nonpositive unscaled gain in the first remaining tier. -/
theorem vertexGain_nonpos_of_zero_prefix {tiers : List (List WeightedEdge)}
    {head tail : List WeightedEdge} {side : ℕ → Bool} {v : ℕ}
    (hz : ∀ tier ∈ tiers, vertexGain tier side v = 0)
    (hs : vertexGain (tiers.foldr pushTier (pushTier head tail)) side v ≤ 0) :
    vertexGain head side v ≤ 0 := by
  induction tiers with
  | nil => exact vertexGain_nonpos_of_pushTier hs
  | cons tier tiers ih =>
    change vertexGain (pushTier tier (tiers.foldr pushTier (pushTier head tail))) side v ≤ 0 at hs
    rw [vertexGain_pushTier_eq_of_zero (hz tier List.mem_cons_self)] at hs
    exact ih (fun t ht => hz t (List.mem_cons_of_mem _ ht)) hs

/-- Any stack of higher-priority tiers can be removed from the gain at a
vertex that none of those tiers touch. -/
theorem vertexGain_foldr_pushTier_eq_of_not_mem_endpoints
    {tiers : List (List WeightedEdge)} {tail : List WeightedEdge} {v : ℕ}
    (hv : v ∉ tiers.flatMap endpoints) (side : ℕ → Bool) :
    vertexGain (tiers.foldr pushTier tail) side v = vertexGain tail side v := by
  induction tiers with
  | nil => rfl
  | cons head tiers ih =>
    have hn : v ∉ endpoints head ∧ v ∉ tiers.flatMap endpoints := by
      simpa only [List.flatMap_cons, List.mem_append, not_or] using hv
    change vertexGain (pushTier head (tiers.foldr pushTier tail)) side v = _
    rw [vertexGain_pushTier_eq_of_not_mem_endpoints hn.1, ih hn.2]

private def pinEdges (one w : ℕ) (ports : List ℕ) : List WeightedEdge :=
  ports.map fun p => ⟨p, one, w⟩

/-- Add the reference edge and edges forcing every listed port to be opposite
to `one`, each above the total weight of the ordinary edges. -/
def pinnedEdges (zeroRef one : ℕ) (ports : List ℕ) (base : List WeightedEdge) :
    List WeightedEdge :=
  let lower := pinEdges one ((base.map WeightedEdge.weight).sum + 1) ports ++ base
  ⟨zeroRef, one, (lower.map WeightedEdge.weight).sum + 1⟩ :: lower

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Summing the binary weights of a framed edge list is polynomial-time. -/
theorem weightSum_polyTime {α : Type} {enc : α ↪ List Bool} {edges : α → List WeightedEdge}
    (he : ComputableInPolyTime edges enc (encList encWeightedEdge)) :
    ComputableInPolyTime (fun x => ((edges x).map WeightedEdge.weight).sum) enc encNat :=
  binary_sum.comp (mapWithInput he (encWeightedEdge_weight_polyTime (snd enc encWeightedEdge)))

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Scaling binary edge weights preserves polynomial-time computability. -/
theorem scaleWeights_polyTime {α : Type} {enc : α ↪ List Bool}
    {scale : α → ℕ} {edges : α → List WeightedEdge}
    (hs : ComputableInPolyTime scale enc encNat)
    (he : ComputableInPolyTime edges enc (encList encWeightedEdge)) :
    ComputableInPolyTime (fun x => scaleWeights (scale x) (edges x))
      enc (encList encWeightedEdge) := by
  let h := snd encNat encWeightedEdge
  exact mapWith
    (encWeightedEdge_mk_polyTime (encWeightedEdge_u_polyTime h) (encWeightedEdge_v_polyTime h)
      (binary_mul' (fst encNat encWeightedEdge) (encWeightedEdge_weight_polyTime h))) hs he

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The weights and ordered edges of a new priority tier can be emitted in polynomial time. -/
theorem pushTier_polyTime {α : Type} {enc : α ↪ List Bool} {head tail : α → List WeightedEdge}
    (hh : ComputableInPolyTime head enc (encList encWeightedEdge))
    (ht : ComputableInPolyTime tail enc (encList encWeightedEdge)) :
    ComputableInPolyTime (fun x => pushTier (head x) (tail x)) enc (encList encWeightedEdge) :=
  (listAppend encWeightedEdge).comp
    ((scaleWeights_polyTime (binary_add' (binary_mul' (const 4) (weightSum_polyTime ht))
      (const 1)) hh).prod ht)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Pinning references and a framed list of ports emits its exact weighted graph
in polynomial time, without ranging over the numerical labels. -/
theorem pinnedEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {zero one : α → ℕ} {ports : α → List ℕ} {base : α → List WeightedEdge}
    (hz : ComputableInPolyTime zero enc encNat) (ho : ComputableInPolyTime one enc encNat)
    (hp : ComputableInPolyTime ports enc (encList encNat))
    (hb : ComputableInPolyTime base enc (encList encWeightedEdge)) :
    ComputableInPolyTime (fun x => pinnedEdges (zero x) (one x) (ports x) (base x))
      enc (encList encWeightedEdge) := by
  have hw := binary_add' (weightSum_polyTime hb) (const 1)
  have hf := fst enc encNat
  have hpin := mapWithInput
    (f := fun x p => WeightedEdge.mk p (one x) (((base x).map WeightedEdge.weight).sum + 1)) hp
    (encWeightedEdge_mk_polyTime (snd enc encNat) (ho.comp hf) (hw.comp hf))
  have hlower := (listAppend encWeightedEdge).comp (hpin.prod hb)
  exact (cons encWeightedEdge).comp
    ((encWeightedEdge_mk_polyTime hz ho
      (binary_add' (weightSum_polyTime hlower) (const 1))).prod hlower)

private theorem singleton_gain_at_left (side : ℕ → Bool) (a b w : ℕ) (hab : a ≠ b) :
    vertexGain [⟨a, b, w⟩] side a = vote (side a) (side b) w := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp [edgeVote, hab.symm]

private theorem pin_gain {one p w : ℕ} (hp : p ≠ one) {side : ℕ → Bool}
    (hc : side p = side one) (ports : List ℕ) :
    0 ≤ vertexGain (pinEdges one w ports) side p ∧
      (p ∈ ports → (w : ℤ) ≤ vertexGain (pinEdges one w ports) side p) := by
  induction ports with
  | nil =>
    have hz : vertexGain [] side p = 0 := by simp [vertexGain, cutWeight]
    simp [pinEdges, hz]
  | cons q qs ih =>
    have hg :
        vertexGain (pinEdges one w (q :: qs)) side p =
          (if q = p then (w : ℤ) else 0) + vertexGain (pinEdges one w qs) side p := by
      change vertexGain ([⟨q, one, w⟩] ++ pinEdges one w qs) side p = _
      rw [vertexGain_append]
      congr 1
      unfold vertexGain
      rw [cutWeight_flip_sub_eq_edgeVotes]
      simp [edgeVote, hp.symm, vote, hc]
    rw [hg]
    refine ⟨?_, ?_⟩
    · split <;> omega
    · intro hm
      by_cases hq : q = p
      · simp only [hq, ↓reduceIte]
        omega
      · rw [ite_eq_right hq, zero_add]
        exact ih.2 (List.mem_cons.mp hm |>.resolve_left (Ne.symm hq))

/-- Every stable cut of the pinned graph separates the references and puts
all fixed-zero ports on the zero side. The statement is invariant under
interchanging the two names for cut sides. A port may be the zero reference
itself, but not the true reference. -/
theorem pinnedEdges_spec {zeroRef one : ℕ} (hzo : zeroRef ≠ one)
    (ports : List ℕ) (base : List WeightedEdge) (side : ℕ → Bool)
    (hports : ∀ p ∈ ports, p ≠ one)
    (hs : ∀ p, vertexGain (pinnedEdges zeroRef one ports base) side p ≤ 0) :
    side zeroRef ≠ side one ∧ ∀ p ∈ ports, side p ≠ side one := by
  let pins := pinEdges one ((base.map WeightedEdge.weight).sum + 1) ports
  let lower := pins ++ base
  let w := (lower.map WeightedEdge.weight).sum + 1
  let first : WeightedEdge := ⟨zeroRef, one, w⟩
  have ha : side zeroRef ≠ side one := by
    intro hc
    have h0 := hs zeroRef
    change vertexGain ([first] ++ lower) side zeroRef ≤ 0 at h0
    rw [vertexGain_append, singleton_gain_at_left side zeroRef one w hzo] at h0
    simp only [vote, hc, ↓reduceIte, w, Int.natCast_add, Int.natCast_one] at h0
    have hg := (vertexGain_bounds lower side zeroRef).1
    omega
  refine ⟨ha, ?_⟩
  intro p hp hc
  by_cases hz : p = zeroRef
  · exact ha (hz ▸ hc)
  have ho := hports p hp
  have hpins := (pin_gain (w := (base.map WeightedEdge.weight).sum + 1) ho hc ports).2 hp
  have hg := (vertexGain_bounds base side p).1
  have h0 := hs p
  have hfirst : vertexGain [first] side p = 0 := by
    unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
    simp [first, edgeVote, Ne.symm hz, ho.symm]
  change vertexGain ([first] ++ (pins ++ base)) side p ≤ 0 at h0
  rw [vertexGain_append, hfirst, zero_add, vertexGain_append] at h0
  change (((base.map WeightedEdge.weight).sum + 1 : ℕ) : ℤ) ≤ vertexGain pins side p at hpins
  simp only [Int.natCast_add, Int.natCast_one] at hpins
  omega

/-- Reference pins do not affect flips at any free vertex. -/
theorem vertexGain_pinnedEdges_eq {zeroRef one v : ℕ} {ports : List ℕ}
    (hz : v ≠ zeroRef) (ho : v ≠ one) (hp : v ∉ ports)
    (base : List WeightedEdge) (side : ℕ → Bool) :
    vertexGain (pinnedEdges zeroRef one ports base) side v = vertexGain base side v := by
  let pins := pinEdges one ((base.map WeightedEdge.weight).sum + 1) ports
  let a : WeightedEdge := ⟨zeroRef, one, ((pins ++ base).map WeightedEdge.weight).sum + 1⟩
  have hn : v ∉ endpoints pins := by
    intro hm
    obtain ⟨e, he, hEnds⟩ := List.mem_flatMap.mp hm
    change e ∈ ports.map (fun p => ⟨p, one, (base.map WeightedEdge.weight).sum + 1⟩) at he
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hEnds
    rcases hEnds with h | h
    · exact hp (h.symm ▸ hpm)
    · exact ho h
  have hfirst : vertexGain [a] side v = 0 := by
    unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
    simp [a, edgeVote, hz.symm, ho.symm]
  change vertexGain ([a] ++ (pins ++ base)) side v = _
  rw [vertexGain_append, hfirst, zero_add, vertexGain_append,
    vertexGain_eq_zero_of_not_mem_endpoints hn, zero_add]

private example :
    ∀ p ∈ ([0] : List ℕ), (p == 1) ≠ (1 == (1 : ℕ)) := by
  refine (pinnedEdges_spec (by decide : (0 : ℕ) ≠ 1) [0] [] (fun v => v == 1) ?_ ?_).2
  · simp
  · intro v
    by_cases hz : v = 0
    · subst v
      decide
    by_cases ho : v = 1
    · subst v
      decide
    rw [vertexGain_pinnedEdges_eq hz ho (by simpa using hz)]
    simp [vertexGain, cutWeight]

end Cslib.Complexity.MaxCut
