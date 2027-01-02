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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# NOR gates in weighted cuts

Equal-weight edges from a gate to its two inputs and a true reference make the gate
take the opposite of their majority. Because there are three votes, lighter outgoing
edges cannot turn an incorrect gate into a stable one. If the reference is the gate
itself, its edge is a loop: the two input votes must agree to prevent a tie.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The three unit edges of a NOR gate. The inputs may coincide. -/
@[expose] def norEdges (gate left right one : ℕ) : List WeightedEdge :=
  [⟨gate, left, 1⟩, ⟨gate, right, 1⟩, ⟨gate, one, 1⟩]

/-- A stable gate computes NOR if the three incoming edges have scale `k` and
all remaining edges together can lose strictly less than `k` in a gate flip.
If the gate is the true reference itself, the reference edge is a loop.
The input colors must then agree: opposite colors could tie. -/
theorem side_eq_nor_of_scaled_append {gate left right one k : ℕ} {F : List WeightedEdge}
    {side : ℕ → Bool} (hl : left ≠ gate) (hr : right ≠ gate)
    (hsame : one = gate → side left = side right)
    (hone : side one = true) (hres : -(k : ℤ) < vertexGain F side gate)
    (hstable : vertexGain (scaleWeights k (norEdges gate left right one) ++ F) side gate ≤ 0) :
    side gate = !(side left || side right) := by
  have h := vertexGain_nonpos_of_scaled_append hres hstable
  unfold vertexGain at h
  rw [cutWeight_flip_sub_eq_edgeVotes] at h
  by_cases ho : one = gate
  · subst one
    simp only [norEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      edgeVote, ↓reduceIte, hl, hr, hone] at h
    rw [← hsame rfl] at h ⊢
    cases hleft : side left <;> simp_all [vote]
  · simp only [norEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      edgeVote, ↓reduceIte, hl, hr, ho, hone] at h
    cases hg : side gate <;> cases hleft : side left <;> cases hright : side right <;>
      simp_all [vote]

/-- Implement consecutive NOR rows, starting with output vertex `base`. Each row's
predecessor pair uses the same numbering as the output vertices. `one` is a shared
true reference, and `margin` is left over after accounting for all later edges. -/
def norNetworkEdges (one margin : ℕ) (base : ℕ) : List (ℕ × ℕ) → List WeightedEdge
  | [] => []
  | (left, right) :: rows =>
    scaleWeights (margin * 4 ^ rows.length) (norEdges base left right one) ++
      norNetworkEdges one margin (base + 1) rows

/-- Emit the same edges in row order using zero-based row indices. -/
theorem norNetworkEdges_eq_flatMap_zipIdx (one margin base : ℕ) (rows : List (ℕ × ℕ)) :
    norNetworkEdges one margin base rows =
      rows.zipIdx.flatMap (fun ((left, right), i) =>
        scaleWeights (margin * 4 ^ (rows.length - i - 1))
          (norEdges (base + i) left right one)) := by
  induction rows generalizing base with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨left, right⟩ := row
    rw [norNetworkEdges, List.zipIdx_cons, List.flatMap_cons, ih,
      List.zipIdx_succ (l := rows) (i := 0), List.flatMap_map]
    simp only [List.length_cons, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
    apply congrArg (List.append (scaleWeights (margin * 4 ^ rows.length)
      (norEdges base left right one)))
    apply congrArg (fun f => rows.zipIdx.flatMap f)
    funext p
    obtain ⟨⟨a, b⟩, i⟩ := p
    have hadd : base + (i + 1) = base + 1 + i := by omega
    simp only [hadd, Nat.add_sub_add_right]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The ordered NOR emitter is polynomial-time with binary labels, margin and weights.
Only row lengths, indices and exponents are computed in unary. -/
theorem norNetworkEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {one margin base : α → ℕ} {rows : α → List (ℕ × ℕ)}
    (hone : ComputableInPolyTime one enc encNat)
    (hmargin : ComputableInPolyTime margin enc encNat)
    (hbase : ComputableInPolyTime base enc encNat)
    (hrows : ComputableInPolyTime rows enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => norNetworkEdges (one x) (margin x) (base x) (rows x))
      enc (encList encWeightedEdge) := by
  let rowEnc := encProd encNat encNat
  let indexedEnc := encProd rowEnc encUnary
  let emit (x : α) : (ℕ × ℕ) × ℕ → List WeightedEdge := fun ((left, right), i) =>
    scaleWeights (margin x * 4 ^ ((rows x).length - i - 1))
      (norEdges (base x + i) left right (one x))
  have hx := fst enc indexedEnc
  have hentry := snd enc indexedEnc
  have hrow := (fst rowEnc encUnary).comp hentry
  have hi := (snd rowEnc encUnary).comp hentry
  have hlen := (length_list' hrows).comp hx
  have hgate := binary_add' (hbase.comp hx) (unary_to_binary.comp hi)
  have hpow := binary_pow' (const 4) (unary_sub' (unary_sub' hlen hi) (const 1))
  have hweight := binary_mul' (hmargin.comp hx) hpow
  have hleft := encWeightedEdge_mk_polyTime hgate ((fst encNat encNat).comp hrow) hweight
  have hright := encWeightedEdge_mk_polyTime hgate ((snd encNat encNat).comp hrow) hweight
  have href := encWeightedEdge_mk_polyTime hgate (hone.comp hx) hweight
  have hemit : ComputableInPolyTime (fun p : α × ((ℕ × ℕ) × ℕ) => emit p.1 p.2)
      (encProd enc indexedEnc) (encList encWeightedEdge) := by
    refine (hleft.cons' (hright.cons' (href.cons' (const [])))).of_enc_eq ?_
    rintro ⟨x, ⟨left, right⟩, i⟩
    simp only [emit, scaleWeights, norEdges, List.map_cons, List.map_nil, Nat.mul_one,
      Function.comp_apply]
  refine (flatMapWithInput (f := emit) ((zipIdx rowEnc).comp hrows) hemit).of_enc_eq ?_
  intro x
  exact congrArg (encList encWeightedEdge)
    (norNetworkEdges_eq_flatMap_zipIdx (one x) (margin x) (base x) (rows x))

/-- Below the row outputs, the network touches only its reference and
explicit operands. -/
theorem not_mem_endpoints_norNetworkEdges {one margin base v : ℕ}
    {rows : List (ℕ × ℕ)} (href : v ≠ one) (hv : v < base)
    (hrows : ∀ row ∈ rows, v ≠ row.1 ∧ v ≠ row.2) :
    v ∉ endpoints (norNetworkEdges one margin base rows) := by
  rw [norNetworkEdges_eq_flatMap_zipIdx]
  intro hm
  rw [endpoints, List.flatMap_assoc] at hm
  obtain ⟨⟨⟨left, right⟩, i⟩, hrow, he⟩ := List.mem_flatMap.mp hm
  have hn := hrows _ (List.fst_mem_of_mem_zipIdx hrow)
  have hout : v ≠ base + i := by omega
  change v ∈ endpoints (scaleWeights _ (norEdges (base + i) left right one)) at he
  rw [endpoints_scaleWeights] at he
  change v ∈ [base + i, left, base + i, right, base + i, one] at he
  simp only [List.mem_cons, List.not_mem_nil, hout, hn.1, hn.2, href,
    or_self] at he

/-- An ordered NOR network whose reference is below the next row address
has no endpoint beyond its last row. -/
theorem norNetworkEdges_endpoints_lt {one margin base : ℕ} {rows : List (ℕ × ℕ)}
    (hone : one < base + rows.length)
    (horder : ∀ i left right, rows[i]? = some (left, right) →
      left < base + i ∧ right < base + i)
    {v : ℕ} (hv : v ∈ endpoints (norNetworkEdges one margin base rows)) :
    v < base + rows.length := by
  induction rows generalizing base with
  | nil => cases hv
  | cons row rows ih =>
    obtain ⟨left, right⟩ := row
    have hab := horder 0 left right rfl
    simp only [Nat.add_zero] at hab
    change v ∈ endpoints
      (scaleWeights (margin * 4 ^ rows.length) (norEdges base left right one)) ++
        endpoints (norNetworkEdges one margin (base + 1) rows) at hv
    rw [endpoints_scaleWeights, List.mem_append] at hv
    rcases hv with hv | hv
    · simp only [endpoints, norEdges, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [List.length_cons] <;> omega
    · have hr (i l r : ℕ) (h : rows[i]? = some (l, r)) :
          l < base + 1 + i ∧ r < base + 1 + i := by
        have hi := horder (i + 1) l r (by simpa only [List.getElem?_cons_succ] using h)
        have heq : base + (i + 1) = base + 1 + i := by omega
        rwa [heq] at hi
      rw [List.length_cons] at hone
      have h := ih (by omega) hr hv
      rw [List.length_cons]
      omega

private theorem norNetworkEdges_weight (one margin base : ℕ) (rows : List (ℕ × ℕ)) :
    ((norNetworkEdges one margin base rows).map WeightedEdge.weight).sum + margin =
      margin * 4 ^ rows.length := by
  induction rows generalizing base with
  | nil => simp [norNetworkEdges]
  | cons row rows ih =>
    obtain ⟨left, right⟩ := row
    have hthree : ((norEdges base left right one).map WeightedEdge.weight).sum = 3 := rfl
    simp only [norNetworkEdges, List.map_append, List.sum_append, sum_weights_scaleWeights,
      hthree, List.length_cons,
      pow_succ, ← Nat.mul_assoc]
    have ht := ih (base + 1)
    omega

private theorem vertexGain_norEdges_of_lt {base left right one v : ℕ}
    (side : ℕ → Bool) (hbase : base < v) (hl : left < v) (hr : right < v) (ho : one < v) :
    vertexGain (norEdges base left right one) side v = 0 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp [norEdges, edgeVote, hbase.ne, hl.ne, hr.ne, ho.ne]

/-- Stability enforces the ordered NOR rows if external gain exceeds `-margin`.
The true reference may be the first output only if that row's input colors agree:
the reference edge is then a loop and the two input edges give the same vote. -/
theorem norNetworkEdges_spec {one margin base : ℕ} {rows : List (ℕ × ℕ)}
    {F : List WeightedEdge} {side : ℕ → Bool} (hone : side one = true) (honeBase : one ≤ base)
    (horder : ∀ i left right, rows[i]? = some (left, right) →
      left < base + i ∧ right < base + i)
    (hsame : ∀ left right, rows[0]? = some (left, right) → one = base → side left = side right)
    (hstable : ∀ i < rows.length, -(margin : ℤ) < vertexGain F side (base + i) ∧
      vertexGain (norNetworkEdges one margin base rows ++ F) side (base + i) ≤ 0) :
    ∀ i left right, rows[i]? = some (left, right) →
      side (base + i) = !(side left || side right) := by
  induction rows generalizing base with
  | nil =>
    intro i left right hi
    simp at hi
  | cons row rows ih =>
    obtain ⟨a, b⟩ := row
    let k := margin * 4 ^ rows.length
    let tail := norNetworkEdges one margin (base + 1) rows
    have hab := horder 0 a b rfl
    simp only [add_zero] at hab
    intro i left right hi
    cases i with
    | zero =>
      have hfirst := hsame a b rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have hs := hstable 0 (by simp)
      simp only [add_zero] at hs ⊢
      apply side_eq_nor_of_scaled_append hab.1.ne hab.2.ne hfirst hone
        (F := tail ++ F) (k := k)
      · have ht := norNetworkEdges_weight one margin (base + 1) rows
        have hg := (vertexGain_bounds tail side base).1
        rw [vertexGain_append]
        change ((tail.map WeightedEdge.weight).sum + margin = k) at ht
        omega
      · simpa only [norNetworkEdges, k, tail, List.append_assoc] using hs.2
    | succ i =>
      have haddr (j : ℕ) : base + (j + 1) = base + 1 + j := by omega
      have hTailOrder (j l r : ℕ) (hj : rows[j]? = some (l, r)) :
          l < base + 1 + j ∧ r < base + 1 + j := by
        rw [← haddr j]
        exact horder (j + 1) l r hj
      have hTailStable (j : ℕ) (hj : j < rows.length) :
          -(margin : ℤ) < vertexGain F side (base + 1 + j) ∧
            vertexGain (tail ++ F) side (base + 1 + j) ≤ 0 := by
        have hs := hstable (j + 1) (by simpa using hj)
        have hzero := vertexGain_norEdges_of_lt side
          (base := base) (left := a) (right := b) (one := one) (v := base + 1 + j)
          (by omega) (by omega) (by omega) (by omega)
        rw [haddr j] at hs
        change _ ∧ vertexGain ((scaleWeights k (norEdges base a b one) ++ tail) ++ F)
          side (base + 1 + j) ≤ 0 at hs
        rw [List.append_assoc, vertexGain_append, vertexGain_scaleWeights, hzero,
          mul_zero, zero_add] at hs
        exact hs
      rw [haddr i]
      exact ih (by omega) hTailOrder (fun _ _ _ heq => by omega) hTailStable i left right hi

end Cslib.Complexity.MaxCut
