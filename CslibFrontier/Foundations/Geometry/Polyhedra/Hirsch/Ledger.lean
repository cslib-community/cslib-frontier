/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Endpoints

/-!
# Hirsch construction: `Ledger`

Formalizes the `Ledger` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Depths`, `low`, `near`, `limit`, `band`, `max`, and 7 further entries.

## Main results

* `order`, `serves`, `make`, `mem`, `sub`, `positive`, and 4 further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Ledger` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

variable {I Ω : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} (gate : Trial.Gates pins w.place K gamma alpha)

open Classical in
/-- `Depths` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
structure Depths (K : ℕ) where
  /-- Field `step` of `Depths`. -/
  step : ℕ
  /-- Field `pos` of `Depths`. -/
  pos : 1 ≤ step

namespace Depths

variable (D : Depths K)

open Classical in
/-- Definition `low` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def low := (K + 2) * D.step
open Classical in
/-- Definition `near` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def near := D.low + 1
open Classical in
/-- Definition `limit` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def limit := (3 * K + 6) * D.near
open Classical in
/-- Definition `band` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def band := D.limit + (K + 2) * D.step
open Classical in
/-- Definition `max` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def max := D.band + 1 + (K + 2) * D.step

open Classical in
/-- Theorem `order` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem order : D.step ≤ D.low ∧ 1 ≤ D.near ∧ 4 * D.near ≤ D.limit ∧ D.limit ≤ D.band ∧
    D.band < D.max := by
  have h := Nat.mul_le_mul_right D.step (by omega : 1 ≤ K + 2)
  have h' := Nat.mul_le_mul_right D.near (by omega : 4 ≤ 3 * K + 6)
  simp only [low, near, limit, band, max] at *
  omega

end Depths

open Classical in
/-- `Ledger` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
structure Ledger (old : w.Round) (area : Set ℕ) (d : Bool) (D : Depths K) (M A : ℝ) : Prop where
  /-- Field `link` of `Ledger`. -/
  link : 0 ≤ A
  /-- Field `mass` of `Ledger`. -/
  mass : 0 ≤ M
  /-- Field `available` of `Ledger`. -/
  available : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
    ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g
  /-- Field `bounds` of `Ledger`. -/
  bounds : ∀ r : w.Round, r.Finer old → ∀ i, w.place i ∈ area → ∀ a b : Budget,
    a ≤ flat D.max → a + flat D.step ≤ b →
    gate.Bounds (gate.cuts (r.test area (!d) a i) (r.test area (!d) b i)) M A

namespace Ledger

variable {gate} {old r q : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}

open Classical in
/-- Definition `tests` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def tests (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max)
    (hb : a + flat D.step ≤ b) :
    Trial.Tests w.place D.max D.step :=
  { r.tests area (!d) i a b _ _ he hb with
    next := fun g => if w.place g ∈ area then old.test area (!d) (flat D.step) g else {[]}
    transfer := by
      rintro pre g rest ⟨j, _, ht⟩ s hc hn hg
      have hi := (ht.member (by simp : g ∈ pre ++ g :: rest)).1
      simp only [ite_eq_left hi]
      exact hr.test le_rfl _ (Round.transfers _ hb pre g rest ⟨j, ht⟩ s hc hn hg)
    nextBound := by
      intro g
      split
      · exact fun l ⟨_, _, ht⟩ x => ht.bound x
      · rintro l rfl x
        simp [Trial.keysAt] }

open Classical in
omit [Fintype I] in
/-- Theorem `serves` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem serves (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max)
    (hb : a + flat D.step ≤ b)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g) :
    gate.Serves (tests (area := area) (d := d) hr i a b he hb) := by
  intro x g hh
  simp only [tests]
  split
  · exact hav x g ‹_› hh
  · exact ⟨[], rfl, by simp⟩

open Classical in
/-- Theorem `make` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem make {U : ℝ} (hg : 0 < gamma) (ha : 0 ≤ alpha) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (change : ∀ z, Nonempty (gate.Resample z))
    (hm : (Trial.Tests.capacity K D.max D.step : ℝ) * U ≤ gamma * M)
    (hl : (Trial.Tests.capacity K D.max D.step : ℝ) *
      (alpha + (K * D.max + D.step + 1) * pins.rate) ≤ gamma * A)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g)
    (cap : ∀ i, w.place i ∈ area →
      p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (gate.pass x)) ≤ U) :
    Ledger gate old area d D M A := by
  refine ⟨hA, hM, hav, fun r hr i hi a b he hb => ?_⟩
  apply Trial.Gates.bounds (serves hr i a b he hb hav) hg ha change _ hm hl
  exact (p.mono fun x h => hr.test (le_add_self.trans hb) _ h).trans (cap i hi)

variable (L : Ledger gate old area d D M A) {i : I} {f : ℕ} {b : Budget} {s : Finset I}

open Classical in
/-- Definition `book` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def book (_L : Ledger gate old area d D M A) (r : w.Round) (i : I) (b : Budget) :=
  gate.cuts (r.test area (!d) (flat D.near) i) (r.test area (!d) b i)

open Classical in
/-- Theorem `mem` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem mem : s ∈ L.book r i b ↔ s.card ≤ K ∧ (r.test area (!d) b i).Covers s ∧
    (r.test area (!d) (flat D.near) i).Minimal s ∧ gate.Possible s := gate.mem_cuts

open Classical in
/-- Theorem `sub` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem sub {a : Budget} (h : a ≤ b) : L.book r i b ⊆ L.book r i a := by
  intro s hs
  obtain ⟨hk, hc, hm, hp⟩ := L.mem.mp hs
  exact L.mem.mpr ⟨hk, Round.test_mono _ _ _ _ h _ hc, hm, hp⟩

open Classical in
/-- Definition `loss` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def loss (_L : Ledger gate old area d D M A) := (K + 1) * A * M
open Classical in
/-- Definition `key` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def key (_L : Ledger gate old area d D M A) := (1 + A) * pins.rate
open Classical in
/-- Definition `beta` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def beta := 2 * M * (K * (L.key + L.loss))

open Classical in
/-- Theorem `positive` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem positive : 0 ≤ L.loss ∧ 0 ≤ L.key ∧ 0 ≤ L.beta := by
  have := L.link
  have := L.mass
  have := pins.pos
  unfold beta key loss
  constructor
  · positivity
  constructor <;> positivity

open Classical in
/-- Theorem `bound` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem bound (hr : r.Finer old) (hi : w.place i ∈ area) (hb : flat (2 * D.near) ≤ b) :
    gate.Bounds (L.book r i b) M A := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.order
  apply L.bounds r hr i hi
  · exact fun _ => show D.near ≤ D.max by omega
  · apply le_trans _ hb
    intro x
    simp only [Pi.add_apply, flat, Depths.near]
    omega

open Classical in
/-- Theorem `discard` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem discard {B : Finset (Finset I)} (hb : gate.Bounds B M A) (hr : r.Finer old)
    (hi : w.place i ∈ area) (hf : D.low ≤ f) :
    pins.mass (B.filter fun t => ¬(r.test area (!d) (flat f) i).Minimal t) ≤ L.loss := by
  let paths := fun j => r.test area (!d) (flat ((j + 1) * D.step)) i
  apply le_trans _ (hb.loss L.link paths (by
    intro j hj
    apply Trial.Gates.Bounds.mass (L.bounds r hr i hi _ _ ?_ ?_)
    · have := Nat.mul_le_mul_right D.step (by omega : j + 1 ≤ K + 2)
      exact fun _ => show (j + 1) * D.step ≤ D.max by unfold Depths.max; omega
    · intro x
      simp only [Pi.add_apply, flat, add_mul, one_mul]
      omega))
  apply pins.mass_mono
  intro s hs
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs, fun hm => hn fun t ht hc =>
    hm _ ht (Round.test_mono _ _ _ _ (fun _ => hf) _ hc)⟩

open Classical in
/-- Definition `core` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
def core (_L : Ledger gate old area d D M A) (r : w.Round) (hi : w.place i ∈ area)
    (hf : 2 * D.near ≤ f) := r.core area d D.near f i hi D.order.2.1 hf

open Classical in
/-- Theorem `cut` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem cut (hi : w.place i ∈ area) (hf : 2 * D.near ≤ f) (hs : s ∈ L.book r i (flat f)) :
    (L.core r hi hf).Cut s := ⟨(L.mem.mp hs).2.1, (L.mem.mp hs).2.2.1⟩

open Classical in
/-- Theorem `bad` in the `Ledger` stage of [OpenAI2026Hirsch]. -/
theorem bad (hr : r.Finer old) (hi : w.place i ∈ area) (hf : 2 * D.near ≤ f)
    {B C : Finset (Finset I)} (hB : B ⊆ L.book r i (flat f)) (hC : C ⊆ L.book r i (flat f)) :
    pins.pairMass B C (fun s t => ¬(L.core r hi hf).Good s t) ≤ L.beta := by
  let c := L.core r hi hf
  let list := L.book r i (flat f)
  have hb := L.bound hr hi (show flat (2 * D.near) ≤ flat f from fun _ => hf)
  have hs : ∀ s ∈ list, ∀ g ∈ s, w.place g ∈ area := fun _ h _ hg =>
    Round.keys_inside (c.refines _ (L.cut hi hf h).1) (L.cut hi hf h).2 hg
  have hbad := c.bad_pairs pins list L.positive.2.1 L.positive.1
    (fun _ h => (L.mem.mp h).1) hb.key
    (fun g hg => L.discard hb hr (by obtain ⟨s, h, hg⟩ := hg; exact hs s h g hg) (Nat.le_succ _))
  refine ((pins.pair_mono hB hC (fun _ _ _ _ h => h)).trans hbad).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.mass (by norm_num))
    (mul_nonneg (by positivity) (add_nonneg L.positive.2.1 L.positive.1))

end Ledger
end Cslib.Polyhedra.Hirsch.Layer.Board
