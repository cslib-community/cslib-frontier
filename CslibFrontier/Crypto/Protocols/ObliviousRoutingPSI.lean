/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ObliviousRoutingPSI.Router
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal Routing-Hybrid Fuzzy Private Set Intersection

Original ideal routing-hybrid semi-honest fuzzy PSI protocol over any `ObliviousRouter`
(`CslibFrontier.Crypto.Protocols.ObliviousRoutingPSI.Router`), built as an abstract functionality
step toward `#14000` (motivated by [RichardsonRosulekXu2024], ePrint 2024/1642, whose Sections 4.1
and 4.4 study bucket hashing and garbled distance comparisons rather than this pairwise
`ObliviousRouter` protocol verbatim). All properties share one unified execution distribution
`ObliviousRouter.idealRoutedFuzzyPSI`.

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.RoutingPair`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ReceiverView`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ReceiverJoint`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.Transcript`: per-pair ideal-routing functionality
  coins `(key, pad)`, party view structures, and transcript record `(keys, answers, tags, output)`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.idealRoutedFuzzyPSI`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.fuzzyInter`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.matchPattern`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.senderView`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.receiverView`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.receiverJoint`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.simReceiverView`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.idealReceiverJoint`: ideal routing-hybrid protocol
  execution, target fuzzy intersection, pairwise match pattern, and real/simulated views.

## Main results

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.idealRoutedFuzzyPSI_correct`: zero
  false negatives (`fuzzyInter ⊆ output`) and false-positive probability at most
  `nS * nR * |ι| / |G|`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.idealRoutedFuzzyPSI_receiver_private`:
  exact uniformity (and hence receiver-set independence) of the sender's routed answers.
* `ObliviousRouter.receiverView_eq_sim`,
  `ObliviousRouter.idealRoutedFuzzyPSI_sender_private_of_matchPattern`:
  exact simulation of the receiver's view from the pairwise incidence `matchPattern` alone (hiding
  which probe slot hit) and joint view-plus-output bound `≤ nS * nR * |ι| / |G|`.

## Scope and limitations

* **Ideal routing functionality trust boundary**: `(key, pad)` coins are sampled by an ideal
  pairwise routing functionality; the receiver's view `receiverView` contains `⟨t.keys, t.tags⟩`
  and **not** the per-slot random pads `pad` (if `pad` were known to the receiver, a hit slot `l`
  with `pad l ≠ key` would drop `pad l` from `tags i j` and reveal the matching slot/dyadic scale).
* **Leakage & realization scope**: `simReceiverView` leaks the full `nS × nR` incidence matrix
  `matchPattern` (strictly finer than `fuzzyInter`, e.g., when multiple sender items hit different
  receiver items or the same `fuzzyInter` arises from distinct `R`-indices), and instantiating the
  routing step with OPRF, OKVS, or OT belongs to `#14000` (no [RichardsonRosulekXu2024] theorem is
  claimed here).

## References

* [D. Richardson, M. Rosulek, J. Xu, *Fuzzy PSI via Oblivious Protocol Routing*,
  Cryptology ePrint Archive, Paper 2024/1642][RichardsonRosulekXu2024]
-/

public section

noncomputable section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

namespace Cslib.Crypto.Protocols.ObliviousRoutingPSI

variable {X Y Addr ι G : Type*} [DecidableEq Addr] [Fintype ι] [DecidableEq ι]
  [Fintype G] [DecidableEq G] [Nonempty G] {nR nS : ℕ}

/-- Per-pair ideal-routing coins: receiver's routing key `key` and private per-slot random pads
`pad` (hidden from both parties' separate views so only `tags` and `answers` are released). -/
@[ext]
structure RoutingPair (ι G : Type*) where
  /-- Receiver's secret routing key for one `(sender, receiver)` pair. -/
  key : G
  /-- Ideal routing functionality's private per-slot random pads. -/
  pad : ι → G

private def routingPairEquiv (ι G : Type*) : RoutingPair ι G ≃ G × (ι → G) where
  toFun p := (p.key, p.pad)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (RoutingPair ι G) :=
  Fintype.ofEquiv (G × (ι → G))
    ⟨fun p => ⟨p.1, p.2⟩, fun p => (p.key, p.pad), fun _ => rfl, fun _ => rfl⟩

instance : Nonempty (RoutingPair ι G) :=
  ⟨⟨Classical.arbitrary G, fun _ => Classical.arbitrary G⟩⟩

/-- Matrix of per-pair ideal-routing coins across `nS` sender items and `nR` receiver items. -/
abbrev Coins (nS nR : ℕ) (ι G : Type*) : Type _ := Fin nS → Fin nR → RoutingPair ι G

/-- Receiver's view: its routing keys and the sender's tag sets (excluding private routing pads). -/
@[ext]
structure ReceiverView (nS nR : ℕ) (G : Type*) where
  /-- Receiver's routing keys per `(sender, receiver)` pair. -/
  keys : Fin nS → Fin nR → G
  /-- Unordered routed tag sets received from the sender. -/
  tags : Fin nS → Fin nR → Finset G

instance : Fintype (ReceiverView nS nR G) :=
  Fintype.ofEquiv ((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G))
    ⟨fun p => ⟨p.1, p.2⟩, fun v => (v.keys, v.tags), fun _ => rfl, fun _ => rfl⟩

/-- Joint receiver view together with the receiver's fuzzy PSI output set. -/
@[ext]
structure ReceiverJoint (nS nR : ℕ) (G : Type*) where
  /-- Receiver's view (`keys`, `tags`). -/
  view : ReceiverView nS nR G
  /-- Receiver's output subset of sender indices. -/
  output : Finset (Fin nS)

instance : Fintype (ReceiverJoint nS nR G) :=
  Fintype.ofEquiv (ReceiverView nS nR G × Finset (Fin nS))
    ⟨fun p => ⟨p.1, p.2⟩, fun j => (j.view, j.output), fun _ => rfl, fun _ => rfl⟩

/-- Full transcript of one ideal routing-hybrid fuzzy PSI execution. -/
@[ext]
structure Transcript (nS nR : ℕ) (ι G : Type*) where
  /-- Receiver's routing keys, one per `(sender slot, receiver item)` pair. -/
  keys : Fin nS → Fin nR → G
  /-- Sender's routed answers at every probe slot (the sender's view). -/
  answers : Fin nS → Fin nR → ι → G
  /-- Sender-to-receiver message: the unordered set of routed tags per pair. -/
  tags : Fin nS → Fin nR → Finset G
  /-- Receiver's output. -/
  output : Finset (Fin nS)

private def psiDecide (keys : Fin nS → Fin nR → G) (tags : Fin nS → Fin nR → Finset G) :
    Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j, keys i j ∈ tags i j

private def simSlot [Nonempty ι] (b : Bool) (k : G) (v : ι → G) : ι → G :=
  ObliviousRouter.routeSlot (if b then some (Classical.arbitrary ι) else none) k v

/-- Simulated receiver view from the pairwise match pattern `M` alone (fresh keys, planted tags). -/
@[expose] def simReceiverView [Nonempty ι] (M : Fin nS → Fin nR → Bool) :
    PMF (ReceiverView nS nR G) :=
  (uniformOfFintype (Coins nS nR ι G)).map fun ω =>
    ⟨fun i j => (ω i j).key,
      fun i j => Finset.univ.image
        (ObliviousRouter.routeSlot (if M i j then some (Classical.arbitrary ι) else none)
          (ω i j).key (ω i j).pad)⟩

/-- Ideal receiver joint distribution: simulated view together with the ideal output `out`. -/
@[expose] def idealReceiverJoint [Nonempty ι] (M : Fin nS → Fin nR → Bool) (out : Finset (Fin nS)) :
    PMF (ReceiverJoint nS nR G) :=
  (simReceiverView (ι := ι) M).map fun v => ⟨v, out⟩

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

private def transcript (R : Fin nR → Y) (S : Fin nS → X) (ω : Coins nS nR ι G) :
    Transcript nS nR ι G where
  keys i j := (ω i j).key
  answers i j := ρ.route (S i) (R j) (ω i j).key (ω i j).pad
  tags i j := Finset.univ.image (ρ.route (S i) (R j) (ω i j).key (ω i j).pad)
  output := Finset.univ.filter fun i =>
    ∃ j, (ω i j).key ∈ Finset.univ.image (ρ.route (S i) (R j) (ω i j).key (ω i j).pad)

/-- **Unified execution distribution** of ideal routing-hybrid fuzzy PSI, shared by correctness and
both privacy statements. -/
@[expose] def idealRoutedFuzzyPSI (R : Fin nR → Y) (S : Fin nS → X) : PMF (Transcript nS nR ι G) :=
  (uniformOfFintype (Coins nS nR ι G)).map fun ω =>
    { keys := fun i j => (ω i j).key
      answers := fun i j => ρ.route (S i) (R j) (ω i j).key (ω i j).pad
      tags := fun i j => Finset.univ.image (ρ.route (S i) (R j) (ω i j).key (ω i j).pad)
      output := Finset.univ.filter fun i =>
        ∃ j, (ω i j).key ∈ Finset.univ.image (ρ.route (S i) (R j) (ω i j).key (ω i j).pad) }

open Classical in
/-- Ideal fuzzy intersection: sender slots near some receiver item. -/
@[expose] def fuzzyInter (R : Fin nR → Y) (S : Fin nS → X) : Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j, ρ.near (S i) (R j)

open Classical in
/-- Honest pairwise match pattern (the leakage of the ideal routing-hybrid protocol). -/
@[expose] def matchPattern (R : Fin nR → Y) (S : Fin nS → X) : Fin nS → Fin nR → Bool :=
  fun i j => decide (ρ.near (S i) (R j))

/-- Sender's view: all routed answers. -/
@[expose] def senderView (R : Fin nR → Y) (S : Fin nS → X) : PMF (Fin nS → Fin nR → ι → G) :=
  (ρ.idealRoutedFuzzyPSI R S).map Transcript.answers

/-- Receiver's view: its keys and the sender's tag sets (excluding the routing pads). -/
@[expose] def receiverView (R : Fin nR → Y) (S : Fin nS → X) : PMF (ReceiverView nS nR G) :=
  (ρ.idealRoutedFuzzyPSI R S).map fun t => ⟨t.keys, t.tags⟩

/-- Receiver's real joint view and output. -/
@[expose] def receiverJoint (R : Fin nR → Y) (S : Fin nS → X) : PMF (ReceiverJoint nS nR G) :=
  (ρ.idealRoutedFuzzyPSI R S).map fun t => ⟨⟨t.keys, t.tags⟩, t.output⟩

omit [DecidableEq ι] in
/-- Pointwise specification of `matchPattern`. -/
@[simp] theorem matchPattern_eq_true_iff (R : Fin nR → Y) (S : Fin nS → X)
    (i : Fin nS) (j : Fin nR) :
    ρ.matchPattern R S i j = true ↔ ρ.near (S i) (R j) := by
  simp [matchPattern]

/-- Transcript invariants satisfied on the support of `idealRoutedFuzzyPSI`: each tag set equals
the image of the routed slot answers, and the receiver outputs `i` iff some key hits `tags i j`. -/
theorem idealRoutedFuzzyPSI_support_spec (R : Fin nR → Y) (S : Fin nS → X)
    {t : Transcript nS nR ι G} (ht : t ∈ (ρ.idealRoutedFuzzyPSI (G := G) R S).support) :
    (∀ i j, t.tags i j = Finset.univ.image (t.answers i j)) ∧
      t.output = Finset.univ.filter fun i => ∃ j, t.keys i j ∈ t.tags i j := by
  rw [idealRoutedFuzzyPSI, PMF.support_map] at ht
  obtain ⟨ω, -, rfl⟩ := ht
  exact ⟨fun _ _ => rfl, rfl⟩

omit [DecidableEq ι] in
/-- Membership in the ideal fuzzy intersection. -/
@[simp] theorem mem_fuzzyInter {R : Fin nR → Y} {S : Fin nS → X} {i : Fin nS} :
    i ∈ ρ.fuzzyInter R S ↔ ∃ j, ρ.near (S i) (R j) := by
  unfold fuzzyInter
  simp

omit [Fintype G] [Nonempty G] in
private theorem fuzzyInter_subset_transcript_output (R : Fin nR → Y) (S : Fin nS → X)
    (ω : Coins nS nR ι G) :
    ρ.fuzzyInter R S ⊆ (ρ.transcript R S ω).output := fun i hi => by
  obtain ⟨j, hj⟩ := ρ.mem_fuzzyInter.1 hi
  obtain ⟨l, ⟨-, hroute⟩, -⟩ := ρ.route_unique_hit (G := G) hj
  simp only [transcript, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, Finset.mem_image.2 ⟨l, Finset.mem_univ _, by simp [hroute]⟩⟩

omit [Fintype G] [Nonempty G] in
private theorem output_ne_subset (R : Fin nR → Y) (S : Fin nS → X) :
    {ω : Coins nS nR ι G | (ρ.transcript R S ω).output ≠ ρ.fuzzyInter R S} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin nS × Fin nR × ι)),
        (fun (i, j, l) => {ω | (ω i j).pad l = (ω i j).key}) p := by
  intro ω hne
  obtain ⟨i, hio, hif⟩ := Finset.not_subset.1 fun hcon =>
    hne (Finset.Subset.antisymm hcon (ρ.fuzzyInter_subset_transcript_output R S ω))
  simp only [transcript, Finset.mem_filter, Finset.mem_univ, true_and] at hio
  obtain ⟨j, hj⟩ := hio
  have hnear : ¬ ρ.near (S i) (R j) := fun h => hif (ρ.mem_fuzzyInter.2 ⟨j, h⟩)
  rw [ρ.route_of_not_near hnear] at hj
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hj
  exact Set.mem_iUnion₂.2 ⟨(i, j, l), Finset.mem_univ _, hl⟩

end ObliviousRouter

omit [DecidableEq G] in
private theorem prob_slot_collision (i : Fin nS) (j : Fin nR) (l : ι) :
    ((uniformOfFintype (Coins nS nR ι G)).toOuterMeasure
      {ω | (ω i j).pad l = (ω i j).key}).toReal = 1 / Fintype.card G := by
  classical
  have hmap : (uniformOfFintype (Coins nS nR ι G)).map (fun ω => ω i j) =
      uniformOfFintype (RoutingPair ι G) := by
    rw [show (fun ω : Coins nS nR ι G => ω i j) = (fun f => f j) ∘ (fun ω => ω i) from rfl,
      ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_pi_map_eval,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_eval]
  have hprod : (uniformOfFintype (RoutingPair ι G)).map (fun p => (p.pad, p.key)) =
      uniformOfFintype ((ι → G) × G) := by
    rw [← PMF.map_id (uniformOfFintype ((ι → G) × G))]
    relabel_uniform ((routingPairEquiv ι G).trans (Equiv.prodComm G (ι → G)))
  change ((uniformOfFintype (Coins nS nR ι G)).toOuterMeasure
    ((fun ω => ω i j) ⁻¹' ((fun p => (p.pad, p.key)) ⁻¹' {q : (ι → G) × G | q.1 l = q.2}))).toReal =
    _
  rw [← PMF.toOuterMeasure_map_apply, hmap, ← PMF.toOuterMeasure_map_apply, hprod,
    ← Cslib.Probability.PMF.bind_pure_decide_apply_true,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_apply]
  simp [one_div]

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

/-- **Correctness of ideal routing-hybrid fuzzy PSI**: zero false negatives
(`fuzzyInter ⊆ output` on every execution) and false-positive probability at most
`nS * nR * |ι| / |G|`. -/
theorem idealRoutedFuzzyPSI_correct (R : Fin nR → Y) (S : Fin nS → X) :
    (∀ t ∈ (ρ.idealRoutedFuzzyPSI (G := G) R S).support, ρ.fuzzyInter R S ⊆ t.output) ∧
      ((ρ.idealRoutedFuzzyPSI (G := G) R S).toOuterMeasure
          {t | t.output ≠ ρ.fuzzyInter R S}).toReal ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [idealRoutedFuzzyPSI, PMF.support_map] at ht
    obtain ⟨ω, -, rfl⟩ := ht
    exact ρ.fuzzyInter_subset_transcript_output R S ω
  · rw [idealRoutedFuzzyPSI, PMF.toOuterMeasure_map_apply]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ (ρ.output_ne_subset R S)).trans
      ((Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans (le_of_eq ?_))
    simp only [prob_slot_collision, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, mul_assoc]

/-- **Receiver privacy in the ideal routing-hybrid model**: the sender's routed answers are exact
independent uniform values `uniformOfFintype (Fin nS → Fin nR → ι → G)`, independent of `R`. -/
theorem idealRoutedFuzzyPSI_receiver_private (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.senderView (G := G) R S = uniformOfFintype (Fin nS → Fin nR → ι → G) := by
  let E : Coins nS nR ι G ≃ (Fin nS → Fin nR → (ι → G) × G) :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j =>
      (routingPairEquiv ι G).trans (slotEquiv (ρ.hitSlot (S i) (R j)))
  let F : (Fin nS → Fin nR → (ι → G) × G) ≃
      (Fin nS → Fin nR → ι → G) × (Fin nS → Fin nR → G) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have h : Transcript.answers ∘ ρ.transcript (G := G) R S = Prod.fst ∘ (E.trans F) := by
    funext ω i j
    exact (slotEquiv_fst _ ((ω i j).key, (ω i j).pad)).symm
  rw [senderView, idealRoutedFuzzyPSI, PMF.map_comp]
  change (PMF.map (Transcript.answers ∘ ρ.transcript (G := G) R S) (uniformOfFintype _)) = _
  rw [h, ← PMF.map_comp, uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

end ObliviousRouter

private def slotPerm [Nonempty ι] : Option ι → (RoutingPair ι G ≃ RoutingPair ι G)
  | none => Equiv.refl _
  | some l =>
    (routingPairEquiv ι G).trans
      ((Equiv.prodCongr (Equiv.refl G)
        ((Equiv.swap l (Classical.arbitrary ι)).arrowCongr (Equiv.refl G))).trans
        (routingPairEquiv ι G).symm)

omit [Fintype ι] [DecidableEq G] [Fintype G] [Nonempty G] in
private theorem slotPerm_key [Nonempty ι] (o : Option ι) (p : RoutingPair ι G) :
    (slotPerm o p).key = p.key := by
  cases o <;> rfl

omit [Fintype G] [Nonempty G] in
private theorem image_routeSlot_eq [Nonempty ι] (o : Option ι) (k : G) (u : ι → G) :
    Finset.univ.image (ObliviousRouter.routeSlot o k u) =
      Finset.univ.image (simSlot o.isSome k (slotPerm o ⟨k, u⟩).pad) := by
  cases o with
  | none => simp [simSlot, slotPerm]
  | some l =>
    set σ := Equiv.swap l (Classical.arbitrary ι) with hσ
    have hcomp : ObliviousRouter.routeSlot (some l) k u = simSlot true k (u ∘ σ) ∘ σ := by
      funext x
      by_cases hx : x = l
      · subst hx
        simp [simSlot, ObliviousRouter.routeSlot, σ]
      · have hne : σ x ≠ Classical.arbitrary ι := by
          rw [Ne, hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
          exact hx
        simp [simSlot, ObliviousRouter.routeSlot, Ne.symm hx, Ne.symm hne, σ]
    rw [hcomp, ← Finset.image_image, Finset.image_univ_equiv]
    simp only [slotPerm]
    rfl

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

omit [DecidableEq ι] in
private theorem matchPattern_eq_isSome (R : Fin nR → Y) (S : Fin nS → X) (i : Fin nS)
    (j : Fin nR) : ρ.matchPattern R S i j = (ρ.hitSlot (S i) (R j)).isSome := by
  unfold matchPattern
  cases h : ρ.hitSlot (S i) (R j) with
  | none => simp [ρ.hitSlot_eq_none_iff.1 h]
  | some l => simp [ρ.near_iff_exists_slot.2 ⟨l, ρ.hitSlot_eq_some_iff.1 h⟩]

/-- The receiver's real view equals the simulation from the honest pairwise match pattern alone
(hiding which dyadic node or probe slot matched). -/
theorem receiverView_eq_sim [Nonempty ι] (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.receiverView (G := G) R S = simReceiverView (ι := ι) (G := G) (ρ.matchPattern R S) := by
  let P : Coins nS nR ι G ≃ Coins nS nR ι G :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => slotPerm (ρ.hitSlot (S i) (R j))
  let simF : Coins nS nR ι G → ReceiverView nS nR G := fun ω =>
    ⟨fun i j => (ω i j).key,
      fun i j => Finset.univ.image (simSlot (ρ.matchPattern R S i j) (ω i j).key (ω i j).pad)⟩
  have h : (fun t : Transcript nS nR ι G => (⟨t.keys, t.tags⟩ : ReceiverView nS nR G)) ∘
      ρ.transcript R S = simF ∘ P := by
    funext ω
    refine ReceiverView.ext
      (funext fun i => funext fun j => (slotPerm_key _ (ω i j)).symm)
      (funext fun i => funext fun j => ?_)
    change Finset.univ.image (routeSlot (ρ.hitSlot (S i) (R j)) (ω i j).key (ω i j).pad) =
      Finset.univ.image (simSlot (ρ.matchPattern R S i j) (slotPerm _ (ω i j)).key
        (slotPerm _ (ω i j)).pad)
    rw [slotPerm_key, matchPattern_eq_isSome]
    exact image_routeSlot_eq _ _ _
  rw [receiverView, idealRoutedFuzzyPSI, simReceiverView, PMF.map_comp]
  change PMF.map ((fun t : Transcript nS nR ι G => (⟨t.keys, t.tags⟩ : ReceiverView nS nR G)) ∘
      ρ.transcript (G := G) R S) (uniformOfFintype _) =
    PMF.map simF (uniformOfFintype _)
  rw [h]
  relabel_uniform P

/-- **Sender privacy up to `matchPattern` in the ideal routing-hybrid model**: the receiver's joint
view and output is within `nS * nR * |ι| / |G|` of `idealReceiverJoint`, pairing `simReceiverView`
with `fuzzyInter`. -/
theorem idealRoutedFuzzyPSI_sender_private_of_matchPattern [Nonempty ι]
    (R : Fin nR → Y) (S : Fin nS → X) :
    dist (ρ.receiverJoint (G := G) R S)
        (idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S)) ≤
      ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  have hreal : ρ.receiverJoint (G := G) R S =
      (ρ.receiverView R S).map fun v => ⟨v, psiDecide v.keys v.tags⟩ := by
    rw [receiverJoint, receiverView, idealRoutedFuzzyPSI, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  have hideal : idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S) =
      (ρ.receiverView R S).map fun v => ⟨v, ρ.fuzzyInter R S⟩ := by
    rw [idealReceiverJoint, ρ.receiverView_eq_sim]
  rw [hreal, hideal]
  refine (Cslib.Probability.PMF.dist_map_map_le _ _ _).trans
    (le_trans (le_of_eq ?_) (ρ.idealRoutedFuzzyPSI_correct R S).2)
  rw [receiverView, idealRoutedFuzzyPSI, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, ReceiverJoint.ext_iff, true_and]
  rfl

end ObliviousRouter

/- Non-degenerate non-vacuity witness (`w = 4`, `R = ![7]`, `S = ![6, 12]`, `δ = 3`,
`G = Fin 29`): verifies `fuzzyInter = {0}` (`6` hits `7` while `12` misses), exact `matchPattern`
entries `(true, false)`, false-positive bound `≤ 10 / 29 < 1`, exact uniform sender view, and
joint receiver simulation distance `≤ 10 / 29`. -/
private example :
    let R : Fin 1 → ℕ := ![7]
    let S : Fin 2 → Fin (2 ^ 4) := ![(6 : Fin (2 ^ 4)), 12]
    let ρ := ballRouter 4 3
    (ρ.fuzzyInter R S = {0} ∧ ρ.matchPattern R S 0 0 = true ∧ ρ.matchPattern R S 1 0 = false) ∧
    ((ρ.idealRoutedFuzzyPSI (G := Fin 29) R S).toOuterMeasure
        {t | t.output ≠ ρ.fuzzyInter R S}).toReal ≤ 10 / 29 ∧
    ((10 / 29 : ℝ) < 1) ∧
    (ρ.senderView (G := Fin 29) R S = uniformOfFintype _) ∧
    dist (ρ.receiverJoint (G := Fin 29) R S)
        (idealReceiverJoint (ι := Fin 5) (G := Fin 29) (ρ.matchPattern R S) (ρ.fuzzyInter R S)) ≤
      10 / 29 := by
  intro R S ρ
  have hinter : ρ.fuzzyInter R S = {0} := by
    ext i
    simp only [ρ, ObliviousRouter.mem_fuzzyInter, Fin.exists_fin_one, Fin.isValue,
      Finset.mem_singleton]
    rw [ballRouter_near_iff]
    fin_cases i <;> decide
  have hm0 : ρ.matchPattern R S 0 0 = true := by
    rw [ObliviousRouter.matchPattern_eq_true_iff]
    exact ballRouter_near_iff.2 (by decide)
  have hm1 : ρ.matchPattern R S 1 0 = false := by
    refine Bool.eq_false_iff.2 (mt (ρ.matchPattern_eq_true_iff R S 1 0).1 ?_)
    rw [ballRouter_near_iff]
    decide
  have hcorr : ((ρ.idealRoutedFuzzyPSI (G := Fin 29) R S).toOuterMeasure
      {t | t.output ≠ ρ.fuzzyInter R S}).toReal ≤ 10 / 29 := by
    have := (ρ.idealRoutedFuzzyPSI_correct (G := Fin 29) R S).2
    simpa [Fintype.card_fin] using (this.trans_eq (by norm_num))
  have hsim := ρ.idealRoutedFuzzyPSI_sender_private_of_matchPattern (G := Fin 29) R S
  have hsim' : dist (ρ.receiverJoint (G := Fin 29) R S)
      (idealReceiverJoint (ι := Fin 5) (G := Fin 29) (ρ.matchPattern R S) (ρ.fuzzyInter R S)) ≤
      10 / 29 := by
    simpa [Fintype.card_fin] using (hsim.trans_eq (by norm_num))
  exact ⟨⟨hinter, hm0, hm1⟩, hcorr, by norm_num, ρ.idealRoutedFuzzyPSI_receiver_private R S, hsim'⟩

end Cslib.Crypto.Protocols.ObliviousRoutingPSI
