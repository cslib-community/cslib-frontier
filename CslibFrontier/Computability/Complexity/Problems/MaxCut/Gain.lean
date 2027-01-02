/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut

/-!
# Gain from a single-vertex cut flip

Only nonloop edges incident to the flipped vertex change their contribution to the cut.
Grouping them by their other endpoint's side gives the gain without examining any other edges.

## Main results

* `Cslib.Complexity.MaxCut.cutWeight_flip_sub`: the signed gain of flipping a vertex.
-/

public section

namespace Cslib.Complexity.MaxCut

private def neighborContribution (side : ℕ → Bool) (a : ℕ) (b : Bool) (e : WeightedEdge) : ℕ :=
  if e.u = a then
    if e.v ≠ a ∧ side e.v = b then e.weight else 0
  else if e.v = a ∧ side e.u = b then e.weight else 0

/-- Total weight of nonloop edges from `a` to vertices of side `b`.
Parallel edge occurrences contribute separately, regardless of endpoint order. -/
def neighborWeight (E : List WeightedEdge) (side : ℕ → Bool) (a : ℕ) (b : Bool) : ℕ :=
  (E.map (neighborContribution side a b)).sum

private theorem cutWeight_single_flip_balance (e : WeightedEdge) (side : ℕ → Bool) (a : ℕ) :
    cutWeight [e] (Function.update side a (!side a)) + neighborContribution side a (!side a) e =
      cutWeight [e] side + neighborContribution side a (side a) e := by
  rcases e with ⟨u, v, weight⟩
  by_cases hu : u = a
  · subst u
    by_cases hv : v = a
    · subst v
      simp [cutWeight, crosses, neighborContribution]
    · cases ha : side a <;> cases hb : side v <;>
        simp [cutWeight, crosses, neighborContribution, hv, ha, hb]
  · by_cases hv : v = a
    · subst v
      cases ha : side a <;> cases hb : side u <;>
        simp [cutWeight, crosses, neighborContribution, hu, ha, hb]
    · have hcut :
          cutWeight [⟨u, v, weight⟩] (Function.update side a (!side a)) =
            cutWeight [⟨u, v, weight⟩] side := by
        apply cutWeight_congr
        intro x hx
        have hx' : x = u ∨ x = v := by simpa [endpoints] using hx
        rcases hx' with rfl | rfl
        · exact Function.update_of_ne hu _ _
        · exact Function.update_of_ne hv _ _
      simpa [neighborContribution, hu, hv] using hcut

private theorem cutWeight_flip_balance (E : List WeightedEdge) (side : ℕ → Bool) (a : ℕ) :
    cutWeight E (Function.update side a (!side a)) + neighborWeight E side a (!side a) =
      cutWeight E side + neighborWeight E side a (side a) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change cutWeight ([e] ++ E) (Function.update side a (!side a)) +
        neighborWeight (e :: E) side a (!side a) =
      cutWeight ([e] ++ E) side + neighborWeight (e :: E) side a (side a)
    rw [cutWeight_append, cutWeight_append]
    simp only [neighborWeight, List.map_cons, List.sum_cons] at ih ⊢
    have he := cutWeight_single_flip_balance e side a
    omega

/-- Moving `a` across the cut gains the weight of its nonloop edges to vertices on its
current side and loses the weight of its nonloop edges to the opposite side. -/
theorem cutWeight_flip_sub (E : List WeightedEdge) (side : ℕ → Bool) (a : ℕ) :
    (cutWeight E (Function.update side a (!side a)) : ℤ) - cutWeight E side =
      (neighborWeight E side a (side a) : ℤ) - neighborWeight E side a (!side a) := by
  have h := cutWeight_flip_balance E side a
  omega

/-- The gain from flipping the first endpoint of a nonloop edge of weight `w`. -/
@[expose] def vote (a b : Bool) (w : ℤ) : ℤ := if a = b then w else -w

/-- Equal-weight votes from opposite endpoint colors cancel. -/
theorem vote_not_add (a b : Bool) (w : ℤ) :
    vote a (!b) w + vote a b w = 0 := by
  cases a <;> cases b <;> simp [vote]

/-- Stability against a bias too weak to change a nonzero core gain. -/
abbrev StableWithBias (gain : ℤ) (color preferred : Bool) : Prop :=
  gain < 0 ∨ (gain = 0 ∧ color = preferred)

/-- Nonpositive ordinary gain, followed on a tie by the unit preference
vote, suffices for stability with that preference. -/
theorem stableWithBias_of_nonpos {gain : ℤ} {color pref : Bool} (hg : gain ≤ 0)
    (ht : gain = 0 → vote color (!pref) 1 ≤ 0) :
    StableWithBias gain color pref := by
  rcases lt_or_eq_of_le hg with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have hv := ht h
    cases color <;> cases pref <;> simp [vote] at hv ⊢

/-- A positive scale changes neither a strict sign nor a bias-resolved tie. -/
theorem StableWithBias.of_scaled {gain scale : ℤ} {color pref : Bool} (hk : 0 < scale)
    (hs : StableWithBias (scale * gain) color pref) : StableWithBias gain color pref := by
  rcases hs with hs | ⟨hs, hc⟩
  · exact Or.inl (lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hk.le h)) hs)
  · exact Or.inr ⟨(mul_eq_zero.mp hs).resolve_left (ne_of_gt hk), hc⟩

/-- Equal nonnegative link weights and opposite relay biases force the preferred
relay colors when at least one endpoint differs from its neighboring relay's bias. -/
theorem stableWithBias_pathColors (p start finish u v : Bool) {w : ℤ} (hw : 0 ≤ w)
    (h : start ≠ p ∨ finish ≠ !p)
    (hu : StableWithBias (vote u start w + vote u v w) u p)
    (hv : StableWithBias (vote v u w + vote v finish w) v (!p)) : u = p ∧ v = !p := by
  cases p <;> cases start <;> cases finish <;> cases u <;> cases v <;>
    simp_all [StableWithBias, vote] <;> omega

/-- The contribution of an edge to the gain from flipping `a`. Nonincident edges
and loops contribute zero. -/
@[expose] def edgeVote (side : ℕ → Bool) (a : ℕ) (e : WeightedEdge) : ℤ :=
  if e.u = a then
    if e.v = a then 0 else vote (side a) (side e.v) e.weight
  else if e.v = a then vote (side a) (side e.u) e.weight else 0

/-- The signed cut gain is the sum of the votes of its incident nonloop edges. -/
theorem cutWeight_flip_sub_eq_edgeVotes (E : List WeightedEdge) (side : ℕ → Bool) (a : ℕ) :
    (cutWeight E (Function.update side a (!side a)) : ℤ) - cutWeight E side =
      (E.map (edgeVote side a)).sum := by
  rw [cutWeight_flip_sub]
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [neighborWeight, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hu : e.u = a <;> by_cases hv : e.v = a <;>
      cases ha : side a <;> cases hb : side e.u <;> cases hc : side e.v <;>
      simp_all [neighborContribution, edgeVote, vote] <;> omega

/-- The signed change in cut weight from switching one vertex's side. -/
@[expose] def vertexGain (E : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) : ℤ :=
  (cutWeight E (Function.update side v (!side v)) : ℤ) - cutWeight E side

/-- Edge-list contributions add, including when the lists share vertices or edges. -/
theorem vertexGain_append (E F : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) :
    vertexGain (E ++ F) side v = vertexGain E side v + vertexGain F side v := by
  simp only [vertexGain, cutWeight_append, Int.natCast_add]
  omega

/-- Gains add over a list of edge components. -/
theorem vertexGain_flatMap {α : Type*} (parts : List α) (edges : α → List WeightedEdge)
    (side : ℕ → Bool) (v : ℕ) :
    vertexGain (parts.flatMap edges) side v =
      (parts.map fun a => vertexGain (edges a) side v).sum := by
  induction parts with
  | nil => simp [vertexGain, cutWeight]
  | cons a as ih => simp [vertexGain_append, ih]

/-- If the other groups do not contribute, the gain of a list of distinct
groups is the gain from the unique contributing group. -/
theorem vertexGain_flatMap_eq_of_zero {α : Type*} {parts : List α}
    (edges : α → List WeightedEdge) (side : ℕ → Bool) (v : ℕ)
    (hp : parts.Nodup) {a : α} (ha : a ∈ parts)
    (hz : ∀ b ∈ parts, b ≠ a → vertexGain (edges b) side v = 0) :
    vertexGain (parts.flatMap edges) side v = vertexGain (edges a) side v := by
  induction parts with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.flatMap_cons, vertexGain_append]
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hp
    by_cases he : b = a
    · subst b
      rw [vertexGain_flatMap, List.map_congr_left
        (fun c hc => hz c (List.mem_cons_of_mem _ hc) (fun e => hb (e ▸ hc)))]
      simp
    · rw [hz b List.mem_cons_self he, zero_add]
      exact ih hbs ((List.mem_cons.mp ha).resolve_left (Ne.symm he))
        (fun c hc => hz c (List.mem_cons_of_mem _ hc))

/-- Multiply the weight of every edge occurrence by `k`. -/
@[expose] def scaleWeights (k : ℕ) (E : List WeightedEdge) : List WeightedEdge :=
  E.map fun e => { e with weight := k * e.weight }

/-- Scaling preserves every endpoint occurrence and its position. -/
theorem endpoints_scaleWeights (k : ℕ) (E : List WeightedEdge) :
    endpoints (scaleWeights k E) = endpoints E := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change e.u :: e.v :: endpoints (scaleWeights k E) = e.u :: e.v :: endpoints E
    rw [ih]

/-- Scaling each edge scales their total weight by the same factor. -/
theorem sum_weights_scaleWeights (k : ℕ) (E : List WeightedEdge) :
    ((scaleWeights k E).map WeightedEdge.weight).sum = k * (E.map WeightedEdge.weight).sum := by
  induction E with
  | nil => simp [scaleWeights]
  | cons e E ih =>
    change k * e.weight + ((scaleWeights k E).map WeightedEdge.weight).sum =
      k * (e.weight + (E.map WeightedEdge.weight).sum)
    rw [ih, Nat.mul_add]

private theorem cutWeight_scaleWeights (k : ℕ) (E : List WeightedEdge) (side : ℕ → Bool) :
    cutWeight (scaleWeights k E) side = k * cutWeight E side := by
  induction E with
  | nil => simp [scaleWeights, cutWeight]
  | cons e E ih =>
    change cutWeight ([{e with weight := k * e.weight}] ++ scaleWeights k E) side =
      k * cutWeight ([e] ++ E) side
    rw [cutWeight_append, cutWeight_append, ih, Nat.mul_add]
    have hc : crosses side {e with weight := k * e.weight} = crosses side e := rfl
    cases h : crosses side e <;> simp [cutWeight, h, hc]

/-- Scaling a gadget's weights multiplies each signed flip gain by the same factor. -/
theorem vertexGain_scaleWeights (k : ℕ) (E : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) :
    vertexGain (scaleWeights k E) side v = k * vertexGain E side v := by
  simp only [vertexGain, cutWeight_scaleWeights, Int.natCast_mul, mul_sub]

/-- No flip can lose or gain more than the total weight of the edge occurrences. -/
theorem vertexGain_bounds (E : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) :
    -((E.map WeightedEdge.weight).sum : ℤ) ≤ vertexGain E side v ∧
      vertexGain E side v ≤ ((E.map WeightedEdge.weight).sum : ℤ) := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  induction E with
  | nil => simp
  | cons e E ih =>
    have he : -(e.weight : ℤ) ≤ edgeVote side v e ∧ edgeVote side v e ≤ e.weight := by
      unfold edgeVote vote
      split <;> split <;> first | (split <;> omega) | omega
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

/-- Globally swapping the two sides preserves every single-vertex gain. -/
theorem vertexGain_complement (E : List WeightedEdge) (side : ℕ → Bool) (v : ℕ) :
    vertexGain E (fun a => !side a) v = vertexGain E side v := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes, cutWeight_flip_sub_eq_edgeVotes]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [edgeVote, vote, Bool.not_inj_iff]

/-- Flipping a label not present in the edge list has no effect on the cut. -/
theorem vertexGain_eq_zero_of_not_mem_endpoints {E : List WeightedEdge} {v : ℕ}
    (hv : v ∉ endpoints E) (side : ℕ → Bool) : vertexGain E side v = 0 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  have hh (e : WeightedEdge) (he : e ∈ E) : edgeVote side v e = 0 := by
    have hu : e.u ≠ v := by
      intro h
      apply hv
      rw [← h]
      exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
    have hw : e.v ≠ v := by
      intro h
      apply hv
      rw [← h]
      exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
    simp [edgeVote, hu, hw]
  rw [List.map_congr_left hh]
  simp

/-- External edges cannot hide an improving core flip if their gain is greater
than minus one unit of the core scale. The strict bound matters because ties are stable. -/
theorem vertexGain_nonpos_of_scaled_append {k : ℕ} {E F : List WeightedEdge}
    {side : ℕ → Bool} {v : ℕ}
    (hres : -(k : ℤ) < vertexGain F side v)
    (hstable : vertexGain (scaleWeights k E ++ F) side v ≤ 0) :
    vertexGain E side v ≤ 0 := by
  rw [vertexGain_append, vertexGain_scaleWeights] at hstable
  by_contra hgain
  have hone : (1 : ℤ) ≤ vertexGain E side v := by omega
  have hk : (k : ℤ) ≤ (k : ℤ) * vertexGain E side v := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hone (Int.natCast_nonneg k)
  omega

private example :
    let E : List WeightedEdge := [⟨1, 0, 5⟩, ⟨0, 1, 2⟩, ⟨0, 0, 40⟩, ⟨0, 2, 3⟩, ⟨1, 2, 81⟩]
    let side (a : ℕ) := a == 2
    neighborWeight E side 0 false = 7 ∧ neighborWeight E side 0 true = 3 ∧
      (cutWeight E (Function.update side 0 (!side 0)) : ℤ) - cutWeight E side = 4 := by
  decide

private example :
    let E : List WeightedEdge := [⟨0, 1, 1⟩]
    let F : List WeightedEdge := [⟨0, 2, 3⟩]
    let side (a : ℕ) := a == 2
    vertexGain E side 0 = 1 ∧ vertexGain F side 0 = -3 ∧
      vertexGain (scaleWeights 3 E ++ F) side 0 = 0 := by
  decide

end Cslib.Complexity.MaxCut
