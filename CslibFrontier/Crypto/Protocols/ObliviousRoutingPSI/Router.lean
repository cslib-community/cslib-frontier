/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DyadicCover
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Oblivious Protocol Routing and Binary Prefix/Ball Routers

Standalone abstract oblivious protocol routing cover family (`ObliviousRouter`) and its 1D binary
prefix and fuzzy-ball instantiations (`prefixRouter`, `ballRouter`) over `DyadicCover`
(`DyadicBlock`, `NatInterval`), built toward `#14000` (motivated by
[RichardsonRosulekXu2024], ePrint 2024/1642, whose Sections 4.1 and 4.4 study bucket hashing and
garbled distance comparisons rather than this prefix router verbatim).

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter`: abstract `(cover, probe)` cover
  family satisfying `(cover y ∩ Probe x).card ≤ 1`, with `hitSlot`, `route`, and `comap`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.NatInterval`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.prefixProbe`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.prefixRouter`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ballRouter`: 1D interval and `δ`-ball routers on
  `Fin (2 ^ w)` using canonical `DyadicBlock` addresses.

## Main results

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.hitSlot_eq_some_iff`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.hitSlot_eq_none_iff`: full
  specification of the unique hit slot.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.route_unique_hit`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.route_of_not_near`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ObliviousRouter.map_route_uniform`: exact key-masked
  slot routing and uniform routed slot distribution over independent key and pads `(k, u)`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ballRouter_near_iff`,
  `Cslib.Crypto.Protocols.ObliviousRoutingPSI.ballRouter_card_cover_le`: interval membership
  routing and `≤ 2 * (Nat.log 2 (2 * δ + 1) + 1)` receiver cover size.

## Scope and limitations

* Models the abstract ideal key-masked routing primitive `ObliviousRouter.route` over key-and-pad
  coins `(k, u)`; cryptographic instantiation via OPRF, OKVS, or two-party OT is deferred to
  `#14000`.

## References

* [D. Richardson, M. Rosulek, J. Xu, *Fuzzy PSI via Oblivious Protocol Routing*,
  Cryptology ePrint Archive, Paper 2024/1642][RichardsonRosulekXu2024]
-/

public section

noncomputable section

open Cslib.DyadicCover
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

namespace Cslib.Crypto.Protocols.ObliviousRoutingPSI

/-- **Oblivious protocol routing cover family**: a receiver item `y` publishes (obliviously) the
addresses `cover y`, a sender item `x` probes the addresses `probe x l` for slots `l : ι`, and at
most one probed address hits the cover. -/
structure ObliviousRouter (X Y Addr ι : Type*) [DecidableEq Addr] [Fintype ι] where
  /-- Receiver-side cover addresses of `y`. -/
  cover : Y → Finset Addr
  /-- Sender-side probe address of `x` at slot `l`. -/
  probe : X → ι → Addr
  /-- Distinct slots probe distinct addresses. -/
  probe_injective : ∀ x, Function.Injective (probe x)
  /-- `(cover y ∩ Probe x).card ≤ 1`. -/
  card_inter_le_one : ∀ x y, (cover y ∩ Finset.univ.image (probe x)).card ≤ 1

namespace ObliviousRouter

variable {X Y Addr ι : Type*} [DecidableEq Addr] [Fintype ι]

/-- Build an `ObliviousRouter` from slot-level hit uniqueness. -/
@[expose] def ofSlots (cover : Y → Finset Addr) (probe : X → ι → Addr)
    (hinj : ∀ x, Function.Injective (probe x))
    (huniq : ∀ x y l l', probe x l ∈ cover y → probe x l' ∈ cover y → l = l') :
    ObliviousRouter X Y Addr ι where
  cover := cover
  probe := probe
  probe_injective := hinj
  card_inter_le_one x y := Finset.card_le_one.2 fun a ha b hb => by
    obtain ⟨ha, hax⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb, hbx⟩ := Finset.mem_inter.1 hb
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hax
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hbx
    rw [huniq x y l l' ha hb]

variable (ρ : ObliviousRouter X Y Addr ι)

/-- The sender's probe set `Probe x`. -/
@[expose] def probeSet (x : X) : Finset Addr := Finset.univ.image (ρ.probe x)

/-- Routed closeness: `∃ a ∈ cover y, a ∈ probeSet x`. -/
@[expose] def near (x : X) (y : Y) : Prop := ∃ a ∈ ρ.cover y, a ∈ ρ.probeSet x

/-- Slot form of closeness. -/
theorem near_iff_exists_slot {x : X} {y : Y} : ρ.near x y ↔ ∃ l, ρ.probe x l ∈ ρ.cover y := by
  rw [near, probeSet]
  exact ⟨fun ⟨a, ha, hx⟩ => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨l, ha⟩,
    fun ⟨l, hl⟩ => ⟨_, hl, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩⟩

/-- At most one slot hits the cover. -/
theorem hit_unique {x : X} {y : Y} {l l' : ι} (h : ρ.probe x l ∈ ρ.cover y)
    (h' : ρ.probe x l' ∈ ρ.cover y) : l = l' :=
  ρ.probe_injective x <| Finset.card_le_one.1 (ρ.card_inter_le_one x y) _
    (Finset.mem_inter.2 ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩) _
    (Finset.mem_inter.2 ⟨h', Finset.mem_image_of_mem _ (Finset.mem_univ l')⟩)

open Classical in
/-- The unique slot (if any) at which the probes of `x` hit the cover of `y`. -/
def hitSlot (x : X) (y : Y) : Option ι :=
  if h : ∃ l, ρ.probe x l ∈ ρ.cover y then some h.choose else none

/-- `hitSlot` returns exactly the slot whose probe hits the cover. -/
theorem hitSlot_eq_some_iff {x : X} {y : Y} {l : ι} :
    ρ.hitSlot x y = some l ↔ ρ.probe x l ∈ ρ.cover y := by
  unfold hitSlot
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun hl => ρ.hit_unique h.choose_spec hl⟩
  · exact ⟨fun e => by simp at e, fun hl => (h ⟨l, hl⟩).elim⟩

/-- `hitSlot` is empty exactly when `x` is not near `y`. -/
theorem hitSlot_eq_none_iff {x : X} {y : Y} : ρ.hitSlot x y = none ↔ ¬ ρ.near x y := by
  rw [near_iff_exists_slot, Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, hitSlot_eq_some_iff, not_exists]

variable [DecidableEq ι] {G : Type*}

/-- Key-masked slot routing: slot `l` returns the routing key `k` if `l` is the hit slot `o`, and
the mask `u l` otherwise. -/
@[expose] def routeSlot (o : Option ι) (k : G) (u : ι → G) : ι → G :=
  fun l => if o = some l then k else u l

/-- **Oblivious routing functionality**: the sender item `x` obtains, at each probe slot, the
receiver's routing key `k` for `y` exactly at the unique hit slot and an independent mask
elsewhere. -/
@[expose] def route (x : X) (y : Y) (k : G) (u : ι → G) : ι → G := routeSlot (ρ.hitSlot x y) k u

/-- Unique hit: if `x` is near `y`, exactly one slot hits, and routing returns the key there and
the masks elsewhere. -/
theorem route_unique_hit {x : X} {y : Y} (h : ρ.near x y) :
    ∃! l, ρ.probe x l ∈ ρ.cover y ∧ ∀ (k : G) u, ρ.route x y k u = Function.update u l k := by
  obtain ⟨l, hl⟩ := ρ.near_iff_exists_slot.1 h
  refine ⟨l, ⟨hl, fun k u => funext fun l' => ?_⟩, fun l' hl' => ρ.hit_unique hl'.1 hl⟩
  simp only [route, routeSlot, ρ.hitSlot_eq_some_iff.2 hl, Option.some_inj,
    Function.update_apply, eq_comm]

/-- No hit: if `x` is not near `y`, every slot returns its mask. -/
theorem route_of_not_near {x : X} {y : Y} (h : ¬ ρ.near x y) (k : G) (u : ι → G) :
    ρ.route x y k u = u := by
  funext l
  simp [route, routeSlot, ρ.hitSlot_eq_none_iff.2 h]

/-- Re-parametrization equivalence of coin pairs `(k, u)` exposing `routeSlot o k u`. -/
@[expose] def slotEquiv : Option ι → (G × (ι → G) ≃ (ι → G) × G)
  | none => Equiv.prodComm _ _
  | some l =>
    { toFun := fun p => (Function.update p.2 l p.1, p.2 l)
      invFun := fun q => (q.1 l, Function.update q.1 l q.2)
      left_inv := fun ⟨k, u⟩ => by simp
      right_inv := fun ⟨v, g⟩ => by simp }

omit [Fintype ι] in
/-- First projection of `slotEquiv o (k, u)` equals `routeSlot o k u`. -/
theorem slotEquiv_fst (o : Option ι) (p : G × (ι → G)) :
    (slotEquiv o p).1 = routeSlot o p.1 p.2 := by
  cases o with
  | none =>
    funext l
    simp [slotEquiv, routeSlot]
  | some l =>
    funext l'
    simp only [slotEquiv, Equiv.coe_fn_mk, routeSlot, Option.some_inj, Function.update_apply,
      eq_comm]

/-- Uniformity of the routing functionality for any sender/receiver pair. -/
theorem map_route_uniform [Fintype G] [Nonempty G] (x : X) (y : Y) :
    (uniformOfFintype (G × (ι → G))).map (fun p => ρ.route x y p.1 p.2) =
      uniformOfFintype (ι → G) := by
  have h : (fun p : G × (ι → G) => ρ.route x y p.1 p.2) =
      Prod.fst ∘ slotEquiv (ρ.hitSlot x y) :=
    funext fun p => (slotEquiv_fst (ρ.hitSlot x y) p).symm
  rw [h, ← PMF.map_comp, uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

/-- Pull back a router along a map of receiver items. -/
@[expose] def comap {Y' : Type*} (f : Y' → Y) : ObliviousRouter X Y' Addr ι where
  cover y := ρ.cover (f y)
  probe := ρ.probe
  probe_injective := ρ.probe_injective
  card_inter_le_one x y := ρ.card_inter_le_one x (f y)

end ObliviousRouter

/-- Closed natural-number interval `[lo, hi]` for `prefixRouter`. -/
@[ext]
structure NatInterval where
  /-- Lower endpoint `lo`. -/
  lo : ℕ
  /-- Upper endpoint `hi`. -/
  hi : ℕ
  deriving Repr

instance : DecidableEq NatInterval := fun a b =>
  decidable_of_iff (a.lo = b.lo ∧ a.hi = b.hi)
    ⟨fun h => NatInterval.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- The `w + 1` binary ancestor prefixes `⟨level, x / 2 ^ level⟩` of `x`. -/
@[expose] def prefixProbe (w x : ℕ) (l : Fin (w + 1)) : DyadicBlock :=
  ⟨(l : ℕ), x / 2 ^ (l : ℕ)⟩

private theorem prefix_near_iff (w : ℕ) (x : Fin (2 ^ w)) (I : NatInterval) :
    (I.lo ≤ x ∧ (x : ℕ) ≤ I.hi) ↔
      ∃ l, prefixProbe w x l ∈ dyadicCover I.lo (min I.hi (2 ^ w - 1)) := by
  have hx := x.isLt
  have hiff : (I.lo ≤ x ∧ (x : ℕ) ≤ I.hi) ↔
      (I.lo ≤ x ∧ (x : ℕ) ≤ min I.hi (2 ^ w - 1)) := by
    omega
  rw [hiff]
  constructor
  · intro h
    obtain ⟨J, ⟨hJ, hin⟩, -⟩ := (dyadicCover_partition _ _ _).1 h
    have hp := pow_le_of_mem_dyadicCover hJ
    have hw : J.step ≤ w := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 (by omega)
    refine ⟨⟨J.step, by omega⟩, ?_⟩
    have : prefixProbe w x ⟨J.step, by omega⟩ = J := DyadicBlock.ext rfl hin
    rw [this]
    exact hJ
  · rintro ⟨l, hl⟩
    exact mem_Icc_of_mem_dyadicCover hl rfl

/-- **Binary prefix router** on `Fin (2 ^ w)`: receiver intervals `[lo, hi]` publish their
canonical dyadic cover (clipped to the domain), sender points probe their `w + 1` ancestor
prefixes. -/
@[expose] def prefixRouter (w : ℕ) :
    ObliviousRouter (Fin (2 ^ w)) NatInterval DyadicBlock (Fin (w + 1)) :=
  ObliviousRouter.ofSlots (fun I => dyadicCover I.lo (min I.hi (2 ^ w - 1)))
    (fun x => prefixProbe w x) (fun _ _ _ h => Fin.ext (congrArg DyadicBlock.step h))
    (fun x I l l' h h' => by
      have hx := mem_Icc_of_mem_dyadicCover h rfl
      have huniq := ((dyadicCover_partition _ _ _).1 hx).unique ⟨h, rfl⟩ ⟨h', rfl⟩
      exact Fin.ext (congrArg DyadicBlock.step huniq))

/-- The prefix router routes exactly interval membership `x ∈ [lo, hi]`. -/
theorem prefixRouter_near_iff {w : ℕ} {x : Fin (2 ^ w)} {I : NatInterval} :
    (prefixRouter w).near x I ↔ I.lo ≤ x ∧ (x : ℕ) ≤ I.hi :=
  (prefixRouter w).near_iff_exists_slot.trans (prefix_near_iff w x I).symm

/-- **1D fuzzy ball router**: receiver centers `y` with radius `δ`, routed as the interval
`[y - δ, y + δ]` through `prefixRouter`. -/
@[expose] def ballRouter (w δ : ℕ) : ObliviousRouter (Fin (2 ^ w)) ℕ DyadicBlock (Fin (w + 1)) :=
  (prefixRouter w).comap fun y => ⟨y - δ, y + δ⟩

/-- `ballRouter w δ` routes exactly the pairs at distance at most `δ`. -/
theorem ballRouter_near_iff {w δ : ℕ} {x : Fin (2 ^ w)} {y : ℕ} :
    (ballRouter w δ).near x y ↔ (x : ℕ) ≤ y + δ ∧ y ≤ x + δ := by
  change (prefixRouter w).near x ⟨y - δ, y + δ⟩ ↔ _
  rw [prefixRouter_near_iff]
  dsimp only
  omega

/-- **`O(log δ)` receiver cover**: each ball publishes at most `2 * (Nat.log 2 (2 * δ + 1) + 1)`
dyadic addresses. -/
theorem ballRouter_card_cover_le (w δ y : ℕ) :
    ((ballRouter w δ).cover y).card ≤ 2 * (Nat.log 2 (2 * δ + 1) + 1) := by
  change (dyadicCover (y - δ) (min (y + δ) (2 ^ w - 1))).card ≤ _
  refine (card_dyadicCover_le_log _ _).trans ?_
  have : min (y + δ) (2 ^ w - 1) - (y - δ) + 1 ≤ 2 * δ + 1 := by omega
  have := Nat.log_mono_right (b := 2) this
  omega

/-- Concrete cover and hit-slot witness (`w = 4, y = 7, δ = 3`). -/
private example :
    (ballRouter 4 3).cover 7 = {⟨0, 10⟩, ⟨1, 4⟩, ⟨2, 1⟩} ∧
      (ballRouter 4 3).cover 7 = dyadicCover 4 10 ∧
      (ballRouter 4 3).hitSlot (6 : Fin (2 ^ 4)) 7 = some 2 ∧
      (ballRouter 4 3).hitSlot (12 : Fin (2 ^ 4)) 7 = none := by
  have hcov : dyadicCover 4 10 = {⟨0, 10⟩, ⟨1, 4⟩, ⟨2, 1⟩} := by decide
  have hcov7 : (ballRouter 4 3).cover 7 = dyadicCover 4 10 := rfl
  refine ⟨hcov7.trans hcov, hcov7, ?_, ?_⟩
  · refine (ballRouter 4 3).hitSlot_eq_some_iff.2 ?_
    rw [hcov7, hcov]
    decide
  · refine (ballRouter 4 3).hitSlot_eq_none_iff.2 ?_
    rw [ballRouter_near_iff]
    decide

end Cslib.Crypto.Protocols.ObliviousRoutingPSI
