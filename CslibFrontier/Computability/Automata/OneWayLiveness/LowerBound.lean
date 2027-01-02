/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.OneWayLiveness.LinearCover
import Cslib.Computability.Automata.TwoWayDA.OfDA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two-way deterministic automata for one-way liveness need exponentially many states

Every two-way deterministic automaton that recognizes one-way liveness on `h ≥ 2` lanes, over any
alphabet that contains the four letters of `fourLetters h` (swap two lanes, rotate the lanes, add
an edge, break a lane), has `s` states with `2 ^ ⌊(h - 2) / 7⌋ ≤ 2 s`, while a one-way
nondeterministic automaton with `h` states recognizes it. The bound does not depend on the alphabet:
it holds for the four-letter alphabet and for the full alphabet of all `2 ^ (h * h)` relations on
`h` lanes alike. This is Theorem 1.1 of the short proof [AnthropicCryptoNotes2026SakodaSipser].

The long proof [OpenAI2026OneWayLiveness] states, for the full relation alphabet,
`4 (s + 2) ^ 2 ≥ 2 ^ ⌊(h - 2) / 31⌋` in its model with partial transitions and accepting states
(Theorem 1.1 there). Both statements are compared here against one statement: both models are
translated into `Cslib.Automata.TwoWayHaltingDA` without new states, and the short proof's bound
implies the long proof's. The long proof itself, through Brauer diagram monoids, is not formalized.

## The proof (Section 5 of the note)

In a linear cover, the *loss* of an edge `I + E_uv` at an idempotent lift `e` of `I` is the
number of independent equations that a vector fixed by `e` must satisfy to stay fixed after the
edge is inserted. Let `c(h)` bound the loss of every edge on at least `h` lanes. Choose four
sources, four targets and a hub. The eight edges at the hub cost at most `8 c(h + 7)` equations;
they make the sixteen edges from sources to targets, each of which costs at least `c(h)` more,
since ignoring the hub, three sources and three targets leaves one new edge among `h` straight
lanes. Equations cannot imply more independent equations than their number, so
`c(h + 7) ≥ 2 c(h)`, and the loss of an edge is at most the dimension `2 s`.

## Main definitions

* `Cslib.Automata.OneWayLiveness.EdgesLose`: every edge on at least `h` lanes loses at least `c`
  equations, in every linear cover on `V` (the note's `c(h) ≥ c`).

## Main results

* `Cslib.Automata.OneWayLiveness.edgesLose_two_pow`: on `2 + 7 j` lanes the loss of an edge is at
  least `2 ^ j` (Proposition 5.1 of the note).
* `Cslib.Automata.OneWayLiveness.LinearCover.two_pow_le_finrank`: a linear cover for `h ≥ 2` lanes
  has dimension at least `2 ^ ⌊(h - 2) / 7⌋` (Theorem 3.6 and Proposition 5.1 of the note).
* `Cslib.Automata.OneWayLiveness.two_pow_le_two_mul_card`: Theorem 1.1 of the note, for halting
  two-way automata over any alphabet containing the four letters.
* `Cslib.Automata.OneWayLiveness.two_pow_le_two_mul_card_of_twoWayDA`: the same for CSLib's
  `Cslib.Automata.TwoWayDA`.
* `Cslib.Automata.OneWayLiveness.two_pow_le_of_accepts_iff_live`: Theorem 1.1 of
  [OpenAI2026OneWayLiveness] for the full relation alphabet, under both acceptance conventions, in
  the source's form.
* `Cslib.Automata.OneWayLiveness.exists_language_eq_live`: `2 ^ #H` states suffice, so the premises
  of the lower bounds are satisfiable and the worst-case cost is `2 ^ Θ(h)`.

## References

* [Anthropic, *crypto-notes*, note 000166][AnthropicCryptoNotes2026SakodaSipser], Theorem 1.1,
  Theorem 3.6 and Section 5; ported from the note's files `Doubling.lean` and `Main.lean`.
* [OpenAI, *An exponential two-way deterministic state lower bound for one-way
  liveness*][OpenAI2026OneWayLiveness], Theorem 1.1.
-/

public section

namespace Cslib.Automata.OneWayLiveness

open BoolMatrix LinearAlgebra LinearAlgebra.LinearRelation Module Finset

variable {F V : Type*} {H : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]

variable (F V) in
/-- In every linear cover on `V` for at least `h` lanes, and for every choice of lifts, the loss
of an edge is at least `c`. This plays the part of the inequality `c(h) ≥ c` of the note. -/
@[expose] def EdgesLose (h c : ℕ) : Prop :=
  ∀ {H : Type} [Finite H] (C : LinearCover F V H) {e a : LinearRelation F V} {u v : H},
    h ≤ Nat.card H → C.IdempotentLift e 1 → u ≠ v → C.Lifts a (addEdge u v) → c ≤ loss e a

omit [Finite V] in
/-- An edge can complete a path, so it cannot be inserted unnoticed, and its loss is at least
one. -/
private theorem edgesLose_one [FiniteDimensional F V] (h : ℕ) : EdgesLose F V h 1 := by
  intro H _ C e a u v _ he huv ha
  refine Nat.pos_of_ne_zero fun zero => huv ?_
  have unnoticed :=
    C.reverses he.lifts (he.sandwich ha) (le_sandwich_of_loss_eq_zero he.idempotent zero)
  have : (u, v) ∈ (1 : BoolMatrix H) * addEdge u v * 1 := by
    simp only [mul_one, one_mul, mem_addEdge, and_self, or_true]
  exact BoolMatrix.mem_one.1 (unnoticed this)

/-! ## The hub -/

/-- `n` sources, `n` targets, and one more lane `z`. Doubling takes `n = 4`. -/
private structure Hub (H : Type*) (n : ℕ) where
  /-- The sources. -/
  sources : Finset H
  /-- The targets. -/
  targets : Finset H
  /-- The hub. -/
  z : H
  card_sources : #sources = n
  card_targets : #targets = n
  disjoint : ∀ u ∈ sources, u ∉ targets
  z_notMem_sources : z ∉ sources
  z_notMem_targets : z ∉ targets

namespace Hub

private theorem nonempty [Finite H] (h : 9 ≤ Nat.card H) : Nonempty (Hub H 4) := by
  classical
  let lane : Fin 9 ↪ H := (Fin.castLEEmb h).trans (Finite.equivFin H).symm.toEmbedding
  refine ⟨⟨map lane {0, 1, 2, 3}, map lane {4, 5, 6, 7}, lane 8, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [card_map, forall_mem_map, mem_map'] <;> decide

variable {n : ℕ} {P : Finset (H × H)} {u v : H}

/-- The edges from sources to targets. -/
private def edges (hub : Hub H n) : Finset (H × H) := hub.sources ×ˢ hub.targets

private theorem card_edges (hub : Hub H n) : #(Hub.edges hub) = n * n := by
  rw [edges, card_product, hub.card_sources, hub.card_targets]

/-- The hub's lane is broken, the others run straight, and the edges in `P` have been added. -/
private def stage (hub : Hub H n) (P : Finset (H × H)) : BoolMatrix H :=
  breakLane hub.z ∪ (P : Set (H × H))

private theorem mem_stage {hub : Hub H n} {x y : H} :
    (x, y) ∈ Hub.stage hub P ↔ (x = y ∧ x ≠ hub.z) ∨ (x, y) ∈ P := by
  simp only [stage, Set.mem_union, mem_breakLane, mem_coe]

/-- The lanes that remain when we ignore the hub, the sources other than `u` and the targets
other than `v`. -/
private def remaining (hub : Hub H n) (u v : H) : Set H :=
  {x | x = u ∨ x = v ∨ (x ≠ hub.z ∧ x ∉ hub.sources ∧ x ∉ hub.targets)}

private theorem separate (hub : Hub H n) :
    (∀ u ∈ hub.sources, u ∉ hub.targets) ∧ hub.z ∉ hub.sources ∧ hub.z ∉ hub.targets :=
  ⟨hub.disjoint, hub.z_notMem_sources, hub.z_notMem_targets⟩

private theorem ends_of_subset {hub : Hub H n} (hP : P ⊆ Hub.edges hub) (x y : H)
    (h : (x, y) ∈ P) :
    x ∈ hub.sources ∧ y ∈ hub.targets :=
  mem_product.1 (hP h)

private theorem stage_empty {hub : Hub H n} : Hub.stage hub ∅ = breakLane hub.z :=
  Set.ext fun ⟨x, y⟩ => by simp only [mem_stage, notMem_empty, or_false, mem_breakLane]

private theorem stage_mul_stage {hub : Hub H n} [DecidableEq H] {P' : Finset (H × H)}
    (hP : P ⊆ Hub.edges hub) (hP' : P' ⊆ Hub.edges hub) :
    Hub.stage hub P * Hub.stage hub P' = Hub.stage hub (P ∪ P') := by
  have := ends_of_subset hP
  have := ends_of_subset hP'
  have := (Hub.separate hub)
  refine Set.ext fun ⟨x, y⟩ => ?_
  simp only [BoolMatrix.mem_mul, mem_stage, mem_union]
  constructor
  · grind
  · rintro (h | h | h)
    exacts [⟨x, by grind⟩, ⟨y, by grind⟩, ⟨x, by grind⟩]

private theorem stage_idempotent {hub : Hub H n} (hP : P ⊆ Hub.edges hub) :
    IsIdempotentElem (Hub.stage hub P) := by
  classical
  rw [IsIdempotentElem, stage_mul_stage hP hP, union_self]

/-- A detour through the hub, between two copies of the current stage, adds exactly one edge
(equation (5.2) of the note). -/
private theorem detour {hub : Hub H n} [DecidableEq H] (hP : P ⊆ Hub.edges hub)
    (huv : (u, v) ∈ Hub.edges hub) :
    Hub.stage hub P * (addEdge u hub.z * addEdge hub.z v) * Hub.stage hub P =
      Hub.stage hub (insert (u, v) P) := by
  have ends := ends_of_subset hP
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  have := (Hub.separate hub)
  refine Set.ext fun ⟨x, y⟩ => ?_
  simp only [BoolMatrix.mem_mul, mem_addEdge, mem_stage, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_, _, _, _, _⟩, _⟩
    grind
  · rintro (h | h | h)
    · exact ⟨x, ⟨x, by grind, x, by simp only [and_self, true_or]⟩, by grind⟩
    · exact ⟨v, ⟨u, by grind, hub.z, by simp only [and_self, or_true]⟩, by grind⟩
    · exact ⟨y, ⟨y, by grind, y, by simp only [and_self, true_or]⟩, by grind⟩

private theorem stage_mem {hub : Hub H n} (hP : P ⊆ Hub.edges hub) :
    Hub.stage hub P ∈ elementary H := by
  classical
  induction P using Finset.induction with
  | empty => exact stage_empty (hub := hub) ▸ breakLane_mem_elementary _
  | insert p P _ ih =>
    obtain ⟨hp, hP⟩ := insert_subset_iff.1 hP
    obtain ⟨hu, hv⟩ := mem_product.1 hp
    rw [← detour (u := p.1) (v := p.2) hP hp]
    exact mul_mem (mul_mem (ih hP)
      (mul_mem (addEdge_mem_elementary (ne_of_mem_of_not_mem hu hub.z_notMem_sources))
        (addEdge_mem_elementary (ne_of_mem_of_not_mem hv hub.z_notMem_targets).symm))) (ih hP)

/-- Seven lanes are ignored. -/
private theorem card_remaining [Finite H] {hub : Hub H 4} (huv : (u, v) ∈ Hub.edges hub) :
    Nat.card H ≤ Nat.card (Hub.remaining hub u v) + 7 := by
  classical
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  let ignored := insert hub.z (hub.sources.erase u ∪ hub.targets.erase v)
  have seven : #ignored ≤ 7 :=
    (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_union_le _ _).trans <| by
      rw [card_erase_of_mem hu, card_erase_of_mem hv, hub.card_sources, hub.card_targets]
  have subset : (Hub.remaining hub u v)ᶜ ⊆ ignored := fun x hx => by
    simp only [remaining, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and, not_not] at hx
    simp only [ignored, coe_insert, coe_union, coe_erase, Set.mem_insert_iff, Set.mem_union,
      Set.mem_sdiff, mem_coe, Set.mem_singleton_iff]
    grind
  have := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at this
  rw [← Set.ncard_add_ncard_compl (Hub.remaining hub u v), Nat.card_coe_set_eq]
  omega

/-- Of these edges, only the one from `u` to `v` has both ends among the remaining lanes. -/
private theorem eq_of_mem_remaining {hub : Hub H n} (huv : (u, v) ∈ Hub.edges hub) {p : H × H}
    (hp : p ∈ Hub.edges hub) (source : p.1 ∈ Hub.remaining hub u v)
    (target : p.2 ∈ Hub.remaining hub u v) : p = (u, v) := by
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  obtain ⟨hx, hy⟩ := mem_product.1 hp
  have := (Hub.separate hub)
  simp only [remaining, Set.mem_ofPred_eq] at source target
  ext <;> grind

private theorem z_notMem_remaining {hub : Hub H n} (huv : (u, v) ∈ Hub.edges hub) :
    hub.z ∉ Hub.remaining hub u v := by
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  have := (Hub.separate hub)
  simp only [remaining, Set.mem_ofPred_eq]
  grind

end Hub

/-! ## The two counts -/

section

variable [FiniteDimensional F V] {C : LinearCover F V H} {n h c : ℕ}

/-- The loss of one step (Step 4 of Section 5 of the note). Keep a set `S` of lanes that has both
ends of the new edge, but neither the hub nor both ends of an earlier edge. On these lanes the step
adds the first edge to the identity. -/
private theorem EdgesLose.step [Finite H] [DecidableEq H] (ih : EdgesLose F V h c)
    {hub : Hub H n} {P : Finset (H × H)} {u v : H} (hP' : insert (u, v) P ⊆ Hub.edges hub)
    {S : Set H}
    (wide : h ≤ Nat.card S) (hu : u ∈ S) (hv : v ∈ S) (hz : hub.z ∉ S)
    (gone : ∀ p ∈ P, p.1 ∈ S → p.2 ∉ S) {q q' : LinearRelation F V}
    (hq : C.IdempotentLift q (Hub.stage hub P))
    (hq' : C.Lifts q' (Hub.stage hub (insert (u, v) P))) :
    c ≤ loss q q' := by
  obtain ⟨huv, hP⟩ := insert_subset_iff.1 hP'
  let u' : S := ⟨u, hu⟩
  let v' : S := ⟨v, hv⟩
  have distinct : u' ≠ v' := fun h =>
    hub.disjoint u (mem_product.1 huv).1
      ((show u = v from congrArg Subtype.val h) ▸ (mem_product.1 huv).2)
  have before : (Hub.stage hub P).restrict S = 1 := by
    refine Set.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ?_
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, BoolMatrix.mem_one, Subtype.mk.injEq]
    grind
  have after : (Hub.stage hub (insert (u, v) P)).restrict S = addEdge u' v' := by
    refine Set.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ?_
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, mem_addEdge, mem_insert, Prod.mk.injEq,
      Subtype.mk.injEq, u', v']
    grind
  have absorbs : Hub.stage hub P * Hub.stage hub (insert (u, v) P) * Hub.stage hub P =
      Hub.stage hub (insert (u, v) P) := by
    rw [Hub.stage_mul_stage hP hP', union_eq_right.2 (subset_insert _ _),
      Hub.stage_mul_stage hP' hP, union_eq_left.2 (subset_insert _ _)]
  obtain ⟨C', f, b, hf, hb, hloss⟩ :=
    hq.exists_restriction hq' (Hub.stage_mem hP) before absorbs
  exact (ih C' wide hf distinct (after ▸ hb)).trans hloss

/-- The total loss (Steps 2 and 3 of Section 5 of the note). Let each detour through the hub have
a lift that fixes the space `Z`. Add the edges in the order of `turn`. If the step that adds `p`
loses at least `cost p`, then the number of equations that `Z` imposes on `fix e` is at least the
sum of the costs. -/
private theorem Hub.sum_le_codim [DecidableEq H] (hub : Hub H n) {e : LinearRelation F V}
    (he : C.IdempotentLift e 1) {Z : Submodule F V}
    (detours : ∀ u ∈ hub.sources, ∀ v ∈ hub.targets,
      ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d)
    (turn cost : H × H → ℕ)
    (step : ∀ P p, insert p P ⊆ Hub.edges hub → p ∉ P → (∀ p' ∈ P, turn p' ≤ turn p) → ∀ q q',
      C.IdempotentLift q (Hub.stage hub P) → C.Lifts q' (Hub.stage hub (insert p P)) →
        cost p ≤ loss q q') :
    ∑ p ∈ (Hub.edges hub), cost p ≤ codim (fix e) Z := by
  obtain ⟨x, hx⟩ := C.exists_lift (Hub.stage_mem (empty_subset (Hub.edges hub)))
  obtain ⟨m₀, hq₀⟩ := LinearCover.Lifts.exists_idempotent
    (by simpa only [one_mul, mul_one] using he.sandwich hx)
    (Hub.stage_idempotent (hub := hub) (empty_subset _))
  let q₀ := (e * x * e) ^ (m₀ + 1)
  -- As the edges are added, each one costs its dimensions, but the vectors of `Z` stay fixed.
  have chain (P : Finset (H × H)) (hP : P ⊆ Hub.edges hub) :
      ∃ q, C.IdempotentLift q (Hub.stage hub P) ∧ fix q ≤ fix q₀ ∧ fix q₀ ⊓ Z ≤ fix q ∧
        ∑ p ∈ P, cost p ≤ loss q₀ q := by
    induction P using Finset.induction_on_max_value turn with
    | empty => exact ⟨q₀, hq₀, le_rfl, inf_le_left, by simp only [sum_empty, Nat.zero_le]⟩
    | insert p P new last ihP =>
      obtain ⟨u, v⟩ := p
      obtain ⟨huv, hsub⟩ := insert_subset_iff.1 hP
      obtain ⟨q, hq, below, keeps, lost⟩ := ihP hsub
      obtain ⟨d, hd, hZ⟩ := detours u (mem_product.1 huv).1 v (mem_product.1 huv).2
      obtain ⟨m, hq'⟩ := LinearCover.Lifts.exists_idempotent
        (Hub.detour hsub huv ▸ hq.sandwich hd) (Hub.stage_idempotent hP)
      have shrinks := fix_sandwich_pow_le hq.idempotent d m
      refine ⟨_, hq', shrinks.trans below, fun ξ hξ =>
        mem_fix_pow (mem_fix_mul (mem_fix_mul (keeps hξ) (hZ hξ.2)) (keeps hξ)) _, ?_⟩
      rw [sum_insert new, Nat.add_comm, loss, ← codim_add_codim below shrinks]
      exact Nat.add_le_add lost (step P _ hP new last _ _ hq hq'.lifts)
  obtain ⟨q, -, -, keeps, lost⟩ := chain (Hub.edges hub) Subset.rfl
  calc _ ≤ loss q₀ q := lost
    _ ≤ codim (fix q₀) Z := codim_anti_right keeps
    _ ≤ codim (fix e) Z := codim_mono_left (fix_sandwich_pow_le he.idempotent x m₀)

/-- Sixteen edges (Steps 2 to 4 of Section 5 of the note). Let each of the sixteen detours through
the hub have a lift that fixes the space `Z`. If an edge on `h` lanes loses at least `c`, then `Z`
imposes at least `16 c` equations on `fix e`. -/
private theorem EdgesLose.sixteen [Finite H] (ih : EdgesLose F V h c)
    (hH : h + 7 ≤ Nat.card H) {hub : Hub H 4} {e : LinearRelation F V}
    (he : C.IdempotentLift e 1) {Z : Submodule F V}
    (detours : ∀ u ∈ hub.sources, ∀ v ∈ hub.targets,
      ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d) :
    16 * c ≤ codim (fix e) Z := by
  classical
  refine le_trans
    (by simp only [sum_const, Hub.card_edges hub, smul_eq_mul, Nat.reduceMul, le_refl])
    ((Hub.sum_le_codim hub) he detours 0 (fun _ => c) ?_)
  -- With seven lanes ignored, each step adds the first edge to the identity.
  rintro P ⟨u, v⟩ hP' new - q q' hq hq'
  obtain ⟨huv, hP⟩ := insert_subset_iff.1 hP'
  exact EdgesLose.step ih hP' (Nat.le_of_add_le_add_right (hH.trans (Hub.card_remaining huv)))
    (.inl rfl) (.inr (.inl rfl)) (Hub.z_notMem_remaining huv)
    (fun p hp source target => new (Hub.eq_of_mem_remaining huv (hP hp) source target ▸ hp)) hq hq'

omit [Finite V] in
/-- The edges at the hub (Step 1 of Section 5 of the note). If every edge can be made with loss at
most `c`, then `2 n c` equations are enough for a vector to be fixed by all the detours through the
hub. -/
private theorem Hub.exists_detours (hub : Hub H n) {e : LinearRelation F V}
    (cheap : ∀ u v, u ≠ v → ∃ a, C.Lifts a (addEdge u v) ∧ loss e a ≤ c) :
    ∃ Z : Submodule F V, codim (fix e) Z ≤ 2 * n * c ∧
      ∀ u ∈ hub.sources, ∀ v ∈ hub.targets,
        ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d := by
  have : Nonempty (LinearRelation F V) := ⟨1⟩
  choose! into hinto cinto using fun u (hu : u ∈ hub.sources) =>
    cheap u hub.z (ne_of_mem_of_not_mem hu hub.z_notMem_sources)
  choose! out hout cout using fun v (hv : v ∈ hub.targets) =>
    cheap hub.z v (ne_of_mem_of_not_mem hv hub.z_notMem_targets).symm
  refine ⟨(hub.sources.inf fun u => fix (into u)) ⊓ hub.targets.inf fun v => fix (out v), ?_,
    fun u hu v hv => ?_⟩
  · calc _ ≤ #hub.sources * c + #hub.targets * c :=
          (codim_inf_le ..).trans (Nat.add_le_add (codim_finsetInf_le cinto)
            (codim_finsetInf_le cout))
      _ = 2 * n * c := by rw [hub.card_sources, hub.card_targets]; ring
  · exact ⟨into u * out v, (hinto u hu).mul (hout v hv), fun ξ hξ =>
      mem_fix_mul (inf_le (f := fun u => fix (into u)) hu hξ.1)
        (inf_le (f := fun v => fix (out v)) hv hξ.2)⟩

end

/-! ## The induction -/

variable [FiniteDimensional F V]

/-- `c(h + 7) ≥ 2 c(h)`: the equations of eight edges on `h + 7` lanes imply those of sixteen
edges on `h` lanes. -/
private theorem EdgesLose.double {h c : ℕ} (ih : EdgesLose F V h c) (hh : 2 ≤ h) :
    EdgesLose F V (h + 7) (2 * c) := by
  intro H _ C e₀ a u₀ v₀ hH he₀ huv ha
  obtain ⟨hub⟩ := Hub.nonempty (H := H) (by omega)
  obtain ⟨e, he, cheap⟩ := he₀.exists_all_edges huv ha
  obtain ⟨Z, atMost, detours⟩ := (Hub.exists_detours hub) cheap
  have : 16 * c ≤ 2 * 4 * loss e₀ a := (EdgesLose.sixteen ih hH he detours).trans atMost
  omega

/-- On `2 + 7 j` lanes, the loss of an edge is at least `2 ^ j` (Proposition 5.1 of the note). -/
theorem edgesLose_two_pow : ∀ j : ℕ, EdgesLose F V (2 + 7 * j) (2 ^ j)
  | 0 => edgesLose_one _
  | j + 1 => by
    rw [pow_succ', show 2 + 7 * (j + 1) = 2 + 7 * j + 7 by ring]
    exact EdgesLose.double (edgesLose_two_pow j) (Nat.le_add_right _ _)

/-- A linear cover for `h ≥ 2` lanes has dimension at least `2 ^ ⌊(h - 2) / 7⌋` (Theorem 3.6 of
the note): the loss of an edge is at most the dimension. -/
theorem LinearCover.two_pow_le_finrank {H : Type} [Finite H] (C : LinearCover F V H)
    (hH : 2 ≤ Nat.card H) : 2 ^ ((Nat.card H - 2) / 7) ≤ finrank F V := by
  obtain ⟨u, v, huv⟩ := Finite.one_lt_card_iff_nontrivial.1 hH
  obtain ⟨x, hx⟩ := C.exists_lift (one_mem _)
  obtain ⟨a, ha⟩ := C.exists_lift (addEdge_mem_elementary huv)
  obtain ⟨m, hxm⟩ := hx.exists_idempotent .one
  exact (edgesLose_two_pow _ C (by omega) hxm huv ha).trans (codim_le_finrank _ _)

/-! ## The state lower bound -/

/-- **The Sakoda–Sipser separation for one-way liveness** (Theorem 1.1 of
[AnthropicCryptoNotes2026SakodaSipser]). Let `h ≥ 2`, and let every letter `a` of an alphabet `α`
stand for the relation `layer a` on `h` lanes, every letter of `fourLetters h` being one of them.
A two-way deterministic automaton with state type `K` that recognizes one-way liveness has
`2 ^ ⌊(h - 2) / 7⌋ ≤ 2 * #K`, that is at least `2 ^ (⌊(h - 2) / 7⌋ - 1)` states. The automaton
is unrestricted: it may turn anywhere, stay in place, halt anywhere and reject by running forever.
The bound does not depend on `α`: it covers the four-letter alphabet (`layer = Subtype.val` on
`fourLetters h`) and the full relation alphabet (`layer = id`) alike, whereas `guessPath layer`
recognizes the language with `h` states (`accepts_guessPath`). -/
theorem two_pow_le_two_mul_card {α K : Type*} [Fintype K] {h : ℕ} [NeZero h] (hh : 2 ≤ h)
    (layer : α → BoolMatrix (Fin h)) (four : fourLetters h ⊆ Set.range layer)
    (M : TwoWayHaltingDA K α) (hM : Acceptor.language M = live layer) :
    2 ^ ((h - 2) / 7) ≤ 2 * Fintype.card K := by
  have solvable (w : List α) : M.equations.Solvable w ↔ (w.map layer).prod = ∅ := by
    rw [M.solvable_equations, hM, mem_live, not_not]
  have := (M.equations.cover layer (fun _ => exists_word hh layer four) solvable).two_pow_le_finrank
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hh)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, TwoWayHaltingDA.finrank_cut] using this

/-- The lower bound of `two_pow_le_two_mul_card` for CSLib's two-way automata
(`Cslib.Automata.TwoWayDA`: total transitions, no stay moves, acceptance by moving off `⊣`). -/
theorem two_pow_le_two_mul_card_of_twoWayDA {α K : Type*} [Fintype K] {h : ℕ} [NeZero h]
    (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h)) (four : fourLetters h ⊆ Set.range layer)
    (M : TwoWayDA K α) (hM : Acceptor.language M = live layer) :
    2 ^ ((h - 2) / 7) ≤ 2 * Fintype.card K :=
  two_pow_le_two_mul_card hh layer four (.ofTwoWayDA M)
    ((TwoWayHaltingDA.language_ofTwoWayDA M).trans hM)

/-- **The deterministic lower bound of Theorem 1.1 of [OpenAI2026OneWayLiveness]**, in the
source's form and model. Every two-way deterministic automaton with `s` states in the model of the
source (partial transitions, stay moves, accepting states; a missing transition or a nonaccepting
infinite computation rejects) that recognizes one-way liveness `OWL_h` over the full alphabet of
relations on `h ≥ 2` lanes satisfies `2 ^ ⌊(h - 2) / 31⌋ ≤ 4 (s + 2) ^ 2` under positive
acceptance, and `≤ 4 (s + 1) ^ 2` under time-zero acceptance.

The proof is not the source's: it translates the automaton without new states
(`TwoWayPartialDA.mem_language_toHalting`) and applies the stronger bound
`2 ^ ⌊(h - 2) / 7⌋ ≤ 2 s` of `two_pow_le_two_mul_card`. The nondeterministic half of the source's
theorem, a two-way automaton with `h + 3` states, one initial state and no left moves, is not
stated; `accepts_guessPath` gives instead Mathlib's one-way `NFA` with `h` states, all initial
and accepting. -/
theorem two_pow_le_of_accepts_iff_live {h : ℕ} (hh : 2 ≤ h) (positive : Bool) {s : ℕ}
    (D : TwoWayPartialDA (Fin s) (BoolMatrix (Fin h)))
    (hD : ∀ w, D.Accepts positive w ↔ w ∈ live id) :
    2 ^ ((h - 2) / 31) ≤ 4 * (s + if positive then 2 else 1) ^ 2 := by
  have : NeZero h := ⟨by omega⟩
  have bound := two_pow_le_two_mul_card hh id (by simp only [Set.range_id, Set.subset_univ])
    (D.toHalting positive) (Set.ext fun w => (D.mem_language_toHalting w positive).trans (hD w))
  rw [Fintype.card_fin] at bound
  have mono : 2 ^ ((h - 2) / 31) ≤ 2 ^ ((h - 2) / 7) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_left (by norm_num) (by norm_num))
  have square : 2 * s ≤ 4 * (s + if positive then 2 else 1) ^ 2 := by
    have : s ≤ s + if positive then 2 else 1 := Nat.le_add_right _ _
    nlinarith
  omega

/-- `2 ^ #H` states suffice: the subset automaton `reachableLanes`, run as a two-way automaton,
recognizes one-way liveness. So the premise of the lower bounds is satisfiable, and the worst-case
number of states is `2 ^ Θ(h)`. -/
theorem exists_language_eq_live {α : Type*} (layer : α → BoolMatrix H) :
    ∃ M : TwoWayHaltingDA (Set H) α, Acceptor.language M = live layer :=
  ⟨.ofTwoWayDA (reachableLanes layer).toTwoWayDA, by
    rw [TwoWayHaltingDA.language_ofTwoWayDA, TwoWayDA.language_toTwoWayDA,
      language_reachableLanes]⟩

/-- A concrete evaluation of the lower bound: on `72 = 2 + 7 * 10` lanes, an automaton for
liveness over the full relation alphabet has at least `512` states. -/
private example {K : Type*} [Fintype K] (M : TwoWayHaltingDA K (BoolMatrix (Fin 72)))
    (hM : Acceptor.language M = live id) : 512 ≤ Fintype.card K := by
  have := two_pow_le_two_mul_card (by norm_num) id (by simp only [Set.range_id, Set.subset_univ])
    M hM
  norm_num at this
  omega

end Cslib.Automata.OneWayLiveness
