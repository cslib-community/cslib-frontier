/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
# Reply size for independent approvals with additive reconstruction

A trustee's reply to a coordinate query must let the reader extract that coordinate of
its additive piece for each minimal authorized coalition containing it. The dealer can
correlate these splittings arbitrarily. We use only support privacy: if the record changes
by a vector that splits inside the local masks in every minimal coalition, every possible
deal has a matching deal with unchanged projections. The masks are the kernels of the
approved observations. This condition compares supports, without asserting equality of laws.

## Main definitions

* `AccessStructure.Splits` specifies additive reconstruction in every minimal coalition.
* `AccessStructure.HasMaskedSupport` expresses simultaneous matching across those coalitions.

## Main results

* `AccessStructure.pow_card_le_of_maskedSupport` bounds the reply alphabet from below.
* `AccessStructure.threshold_pow_choose_le_of_maskedSupport` counts the selected coalitions.
  For a threshold of `k`, select the quorums through one trustee and a fixed core of
  `k - h` other trustees. With at least `h` coordinates, the exponent is the number
  of ways to choose the remaining `h - 1` trustees.

## References

Independent formulation of the support argument for independent linear approvals.
The proof concerns local extraction of additive pieces, not unrestricted joint decoding.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.AccessStructure

variable {ι κ K : Type*} [Field K]

/-- One vector piece per coalition and participant. Nonmembers' entries are ignored. -/
abbrev Pieces (ι κ K : Type*) := Finset ι → ι → κ → K

/-- Each minimal authorized coalition's pieces sum coordinatewise to the record. -/
@[expose] def Splits (P : AccessStructure ι) (x : κ → K) (z : Pieces ι κ K) : Prop :=
  ∀ A, P.IsMinimalAuthorized A → ∀ r, ∑ j ∈ A, z A j r = x r

/-- A record shift invisible to each coalition separately can be realized simultaneously
on a supported deal, preserving each trustee's observations modulo its mask. -/
@[expose] def HasMaskedSupport (P : AccessStructure ι)
    (allowed : (κ → K) → Pieces ι κ K → Prop) : Prop :=
  ∀ x z, allowed x z → ∀ (M : ι → Submodule K (κ → K)) δ (w : Pieces ι κ K),
    P.Splits δ w → (∀ A, P.IsMinimalAuthorized A → ∀ j ∈ A, w A j ∈ M j) →
    ∃ z', allowed (x + δ) z' ∧
      ∀ A, P.IsMinimalAuthorized A → ∀ j ∈ A, z' A j - z A j ∈ M j

/-- Allowing all additive splittings gives a nonempty model of support privacy:
the zero deal is possible and one may add the witnessing shift itself. -/
theorem splits_hasMaskedSupport (P : AccessStructure ι) :
    P.HasMaskedSupport (P.Splits (κ := κ) (K := K)) := by
  intro x z hz M δ w hw hm
  refine ⟨z + w, ?_, ?_⟩
  · intro A hA r
    simp only [Pi.add_apply, Finset.sum_add_distrib, hz A hA r, hw A hA r]
  · intro A hA j hj
    simpa only [Pi.add_apply, add_sub_cancel_left] using hm A hA j hj

/- Inside A, only an active member can move its piece, in its own slot. Outside A,
all active slots must move together. -/
private def mask (A T : Finset ι) (slot : ι → κ) (r : κ) (j : ι) :
    Submodule K (κ → K) where
  carrier := {v |
    (j ∈ A → ∀ t, ¬ (j ∈ T ∧ slot j = t) → v t = 0) ∧
    (j ∉ A → ∀ l ∈ T, v r = v (slot l))}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro v u hv hu
    refine ⟨?_, ?_⟩
    · intro hj t ht
      rw [Pi.add_apply, hv.1 hj t ht, hu.1 hj t ht, add_zero]
    · intro hj l hl
      rw [Pi.add_apply, Pi.add_apply, hv.2 hj l hl, hu.2 hj l hl]
  smul_mem' := by
    intro c v hv
    refine ⟨?_, ?_⟩
    · intro hj t ht
      rw [Pi.smul_apply, hv.1 hj t ht, smul_zero]
    · intro hj l hl
      rw [Pi.smul_apply, Pi.smul_apply, hv.2 hj l hl]

variable {P : AccessStructure ι} {A T : Finset ι} {slot : ι → κ} {i : ι}

/-- A shift along all active slots can be split in every minimal coalition.
Outside the target coalition a single outsider carries the entire shift. -/
private theorem splitShift (hA : P.IsMinimalAuthorized A) (hT : T ⊆ A) (hi : i ∈ T)
    (hs : Set.InjOn slot ↑T) (c : K) :
    ∃ (δ : κ → K) (w : Pieces ι κ K), P.Splits δ w ∧
      (∀ B, P.IsMinimalAuthorized B → ∀ j ∈ B, w B j ∈ mask (K := K) A T slot (slot i) j) ∧
      ∀ l ∈ T, δ (slot l) = c := by
  classical
  let f (j : ι) (t : κ) := if j ∈ T ∧ slot j = t then c else 0
  let δ (t : κ) := ∑ j ∈ A, f j t
  have hc (l : ι) (hl : l ∈ T) : δ (slot l) = c := by
    unfold δ
    rw [Finset.sum_eq_single_of_mem l (hT hl)]
    · simp [f, hl]
    · intro j _ hj
      have hn : ¬ (j ∈ T ∧ slot j = slot l) := fun h => hj (hs h.1 hl h.2)
      simp [f, hn]
  have hex (B : Finset ι) : ∃ g : ι → κ → K, P.IsMinimalAuthorized B →
      (∀ t, ∑ j ∈ B, g j t = δ t) ∧
      ∀ j ∈ B, g j ∈ mask (K := K) A T slot (slot i) j := by
    by_cases h : B ⊆ A
    · refine ⟨f, fun hB => ?_⟩
      have he : B = A := by
        by_contra hne
        exact hA.2 B (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩) hB.1
      subst B
      refine ⟨fun _ => rfl, fun j hj => ?_⟩
      exact ⟨fun _ _ ht => ite_eq_right ht, fun hn => (hn hj).elim⟩
    · obtain ⟨j, hj, hout⟩ := Finset.not_subset.mp h
      refine ⟨fun l => if l = j then δ else 0, fun _ => ⟨?_, ?_⟩⟩
      · intro t
        rw [Finset.sum_eq_single_of_mem j hj]
        · simp
        · intro l _ hl
          simp [hl]
      · intro l _
        change (if l = j then δ else 0) ∈ mask A T slot (slot i) l
        by_cases hl : l = j
        · subst l
          rw [ite_eq_left (rfl : j = j)]
          exact ⟨fun hin => (hout hin).elim, fun _ a ha => (hc i hi).trans (hc a ha).symm⟩
        · rw [ite_eq_right hl]
          exact Submodule.zero_mem _
  exact ⟨δ, fun B => (hex B).choose, fun B hB => ((hex B).choose_spec hB).1,
    fun B hB => ((hex B).choose_spec hB).2, hc⟩

/-- In a competing quorum, compare the distinguished slot to a missing active slot.
Every member except the distinguished trustee contributes equally at those slots. -/
private theorem isolateShift {B : Finset ι} {δ : κ → K} {v : ι → κ → K}
    (hi : i ∈ T) (hiA : i ∈ A) (hs : Set.InjOn slot ↑T) (hiB : i ∈ B)
    (hv : ∀ j ∈ B, v j ∈ mask (K := K) A T slot (slot i) j)
    (hsum : ∀ t, ∑ j ∈ B, v j t = δ t) {c : K} (hc : ∀ l ∈ T, δ (slot l) = c)
    (h : B = A ∨ ¬ T ⊆ B) :
    (B = A → v i (slot i) = c) ∧ (B ≠ A → v i (slot i) = 0) := by
  have hin (j : ι) (hj : j ∈ B) (hjA : j ∈ A) (l : ι) (hl : l ∈ T)
      (hne : j ≠ l) : v j (slot l) = 0 :=
    (hv j hj).1 hjA _ fun he => hne (hs he.1 hl he.2)
  constructor
  · intro he
    subst B
    have eq := hsum (slot i)
    rw [Finset.sum_eq_single_of_mem (f := fun j => v j (slot i)) i hiB
      (fun j hj => hin j hj hj i hi)] at eq
    exact eq.trans (hc i hi)
  · intro hne
    obtain ⟨l, hl, hlB⟩ := Finset.not_subset.mp (h.resolve_left hne)
    have hdiff : ∑ j ∈ B, (v j (slot i) - v j (slot l)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, hsum, hc i hi, hc l hl, sub_self]
    have same (j : ι) (hj : j ∈ B) (hne' : j ≠ i) : v j (slot i) - v j (slot l) = 0 := by
      apply sub_eq_zero.mpr
      by_cases hjA : j ∈ A
      · rw [hin j hj hjA i hi hne', hin j hj hjA l hl (fun e => hlB (e ▸ hj))]
      · exact (hv j hj).2 hjA l hl
    rw [Finset.sum_eq_single_of_mem (f := fun j => v j (slot i) - v j (slot l))
      i hiB same] at hdiff
    exact (sub_eq_zero.mp hdiff).trans (hin i hiB hiA l hl (fun e => hlB (e ▸ hiB)))

variable {allowed : (κ → K) → Pieces ι κ K → Prop}

/-- Prescribe the tested coordinate in every selected coalition by updating one at a time. -/
private theorem prescribe (hvalid : ∀ x z, allowed x z → P.Splits x z)
    (hpriv : P.HasMaskedSupport allowed) (hne : ∃ x z, allowed x z)
    (r : κ) (goals : Finset (Finset ι)) (target : Finset ι → K)
    (hmin : ∀ B ∈ goals, P.IsMinimalAuthorized B)
    (hslots : ∀ B ∈ goals, ∃ (T : Finset ι) (slot : ι → κ), T ⊆ B ∧ i ∈ T ∧
      slot i = r ∧ Set.InjOn slot ↑T ∧ ∀ C ∈ goals, C ≠ B → ¬ T ⊆ C) :
    ∃ x z, allowed x z ∧ ∀ B ∈ goals, z B i r = target B := by
  classical
  induction goals using Finset.induction_on with
  | empty =>
    obtain ⟨x, z, h⟩ := hne
    exact ⟨x, z, h, by simp⟩
  | insert A s _ ih =>
    obtain ⟨x, z, hz, hold⟩ := ih (fun B hb => hmin B (Finset.mem_insert_of_mem hb))
      (by
        intro B hb
        obtain ⟨T, f, hT, hi, hr, hf, hall⟩ := hslots B (Finset.mem_insert_of_mem hb)
        exact ⟨T, f, hT, hi, hr, hf, fun C hc => hall C (Finset.mem_insert_of_mem hc)⟩)
    obtain ⟨T, f, hT, hi, hr, hf, hmiss⟩ := hslots A (Finset.mem_insert_self A s)
    have hA := hmin A (Finset.mem_insert_self A s)
    obtain ⟨δ, w, hw, hm, hc⟩ := splitShift hA hT hi hf (target A - z A i r)
    obtain ⟨z', hz', hshift⟩ := hpriv x z hz (mask A T f (f i)) δ w hw hm
    refine ⟨x + δ, z', hz', ?_⟩
    intro B hb
    have hB := hmin B hb
    obtain ⟨_, _, hsub, hmem, _⟩ := hslots B hb
    have hiB := hsub hmem
    let v := fun j => z' B j - z B j
    have hsum (t : κ) : ∑ j ∈ B, v j t = δ t := by
      simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, hvalid _ _ hz' B hB,
        hvalid _ _ hz B hB, Pi.add_apply, add_sub_cancel_left]
    have h := isolateShift (A := A) (v := v) hi (hT hi) hf hiB (hshift B hB) hsum hc
      (by
        by_cases h : B = A
        · exact Or.inl h
        · exact Or.inr (hmiss B hb h))
    by_cases he : B = A
    · have eq := h.1 he
      subst B
      rw [hr] at eq
      change z' A i r - z A i r = target A - z A i r at eq
      exact sub_left_inj.mp eq
    · have eq := h.2 he
      rw [hr] at eq
      change z' B i r - z B i r = 0 at eq
      exact (sub_eq_zero.mp eq).trans (hold B ((Finset.mem_insert.mp hb).resolve_left he))

/-- Support lower bound for a trustee's coordinate reply under local additive extraction.
For each selected minimal coalition, its active subset must contain the trustee, fit in
the coordinate slots and be absent as a whole from every other selected coalition.
A common core of already opened trustees can thus be omitted from the slot assignments. -/
theorem pow_card_le_of_maskedSupport [Fintype K] {Reply : Type*} [Fintype Reply]
    (hvalid : ∀ x z, allowed x z → P.Splits x z) (hpriv : P.HasMaskedSupport allowed)
    (hne : ∃ x z, allowed x z) (r : κ) (goals : Finset (Finset ι))
    (hmin : ∀ B ∈ goals, P.IsMinimalAuthorized B)
    (hslots : ∀ B ∈ goals, ∃ (T : Finset ι) (slot : ι → κ), T ⊆ B ∧ i ∈ T ∧
      slot i = r ∧ Set.InjOn slot ↑T ∧ ∀ C ∈ goals, C ≠ B → ¬ T ⊆ C)
    (extract : Reply → goals → K)
    (hreply : ∀ x z, allowed x z → ∃ m, ∀ B : goals, extract m B = z B.val i r) :
    Fintype.card K ^ goals.card ≤ Fintype.card Reply := by
  classical
  have hsurj : Function.Surjective extract := by
    intro y
    let target (B : Finset ι) := if h : B ∈ goals then y ⟨B, h⟩ else 0
    obtain ⟨x, z, hz, hy⟩ := prescribe hvalid hpriv hne r goals target hmin hslots
    obtain ⟨m, hm⟩ := hreply x z hz
    refine ⟨m, ?_⟩
    funext B
    rw [hm B, hy B.val B.property]
    simp [target]
  simpa only [Fintype.card_fun, Fintype.card_coe] using
    Fintype.card_le_of_surjective extract hsurj

/-- Assign distinct coordinates to the active trustees with one prescribed assignment. -/
private theorem existsSlot [Fintype κ] (r : κ) (hi : i ∈ T) (ht : T.card ≤ Fintype.card κ) :
    ∃ slot : ι → κ, slot i = r ∧ Set.InjOn slot ↑T := by
  classical
  have hle : Fintype.card T ≤ Fintype.card κ := by
    rw [Fintype.card_coe]
    exact ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let f : ι → κ := fun j => if hj : j ∈ T then e ⟨j, hj⟩ else r
  let p := Equiv.swap (f i) r
  refine ⟨fun j => p (f j), Equiv.swap_apply_left (f i) r, ?_⟩
  intro a ha b hb he
  have h : f a = f b := p.injective he
  have hab : e ⟨a, ha⟩ = e ⟨b, hb⟩ := by
    simpa only [f, dite_eq_left (show a ∈ T from ha), dite_eq_left (show b ∈ T from hb)] using h
  exact congrArg Subtype.val (e.injective hab)

/-- In a threshold policy, every quorum extending a fixed core through the queried
trustee contributes one scalar to the reply bound. Here `h` can be any positive
integer up to both the threshold and the record dimension. -/
theorem threshold_pow_choose_le_of_maskedSupport [Fintype ι] [Fintype κ] [Fintype K]
    {Reply : Type*} [Fintype Reply] {k h : ℕ} (hh : 1 ≤ h) (hk : h ≤ k)
    (hd : h ≤ Fintype.card κ) (S : Finset ι) (hi : i ∈ S) (hs : S.card = k - h + 1)
    (hvalid : ∀ x z, allowed x z → (threshold ι k).Splits x z)
    (hpriv : (threshold ι k).HasMaskedSupport allowed)
    (hne : ∃ x z, allowed x z) (r : κ) (extract : Reply → Finset ι → K)
    (hreply : ∀ x z, allowed x z → ∃ m, ∀ B : Finset ι,
      B.card = k → S ⊆ B → extract m B = z B i r) :
    Fintype.card K ^ Nat.choose (Fintype.card ι - (k - h + 1)) (h - 1) ≤
      Fintype.card Reply := by
  classical
  let goals := ((Finset.univ : Finset ι).powersetCard k).filter (S ⊆ ·)
  have hgoals : goals.card = Nat.choose (Fintype.card ι - (k - h + 1)) (h - 1) := by
    unfold goals
    rw [Finset.card_filter_powersetCard_subset S _ k (Finset.subset_univ S) (by omega),
      Finset.card_univ, hs, show k - (k - h + 1) = h - 1 by omega]
  have spec (B : Finset ι) (hb : B ∈ goals) : B.card = k ∧ S ⊆ B := by
    obtain ⟨hc, hsub⟩ := Finset.mem_filter.mp hb
    exact ⟨(Finset.mem_powersetCard.mp hc).2, hsub⟩
  rw [← hgoals]
  refine pow_card_le_of_maskedSupport (i := i) (Reply := Reply) hvalid hpriv hne r goals ?_ ?_
    (fun m B => extract m B.val) ?_
  · intro B hb
    have hB := (spec B hb).1
    refine ⟨hB.ge, fun C hC => ?_⟩
    exact Nat.not_le.mpr ((Finset.card_lt_card hC).trans_eq hB)
  · intro B hb
    obtain ⟨hB, hSB⟩ := spec B hb
    let U := insert i (B \ S)
    have hiU : i ∈ U := Finset.mem_insert_self _ _
    have hU : U.card ≤ Fintype.card κ := by
      refine (Finset.card_insert_le i (B \ S)).trans ?_
      rw [Finset.card_sdiff_of_subset hSB, hB, hs]
      omega
    obtain ⟨f, hf, hinj⟩ := existsSlot r hiU hU
    refine ⟨U, f, Finset.insert_subset (hSB hi) Finset.sdiff_subset, hiU, hf, hinj, ?_⟩
    intro C hc hne' hsub
    obtain ⟨hC, hSC⟩ := spec C hc
    have hBC : B ⊆ C := by
      rw [← Finset.sdiff_union_of_subset hSB]
      exact Finset.union_subset ((Finset.subset_insert i _).trans hsub) hSC
    exact hne' (Finset.eq_of_subset_of_card_le hBC (hC.trans hB.symm).le).symm
  · intro x z hz
    obtain ⟨m, hm⟩ := hreply x z hz
    exact ⟨m, fun B => hm B.val (spec B.val B.property).1 (spec B.val B.property).2⟩

-- Both pairs through trustee zero in a two-of-three policy, with all splittings allowed.
private example [Fintype K] :
    let s : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
    Fintype.card K ^ 2 ≤ Fintype.card (s → K) := by
  intro s
  let P := threshold (Fin 3) 2
  have hs : ∀ B ∈ s, B.card = 2 ∧ (0 : Fin 3) ∈ B := by
    intro B hb
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide
  have hcard : s.card = 2 := by
    change ({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))).card = 2
    decide
  rw [← hcard]
  refine pow_card_le_of_maskedSupport (P := P) (i := 0)
    (allowed := P.Splits (κ := Fin 3) (K := K)) (fun _ _ h => h)
    (P.splits_hasMaskedSupport (κ := Fin 3) (K := K)) ?_ 0 s ?_ ?_ id ?_
  · exact ⟨0, 0, fun _ _ _ => by simp⟩
  · intro B hb
    refine ⟨(hs B hb).1.ge, ?_⟩
    intro C hC
    exact Nat.not_le.mpr ((Finset.card_lt_card hC).trans_eq (hs B hb).1)
  · intro B hb
    refine ⟨B, id, Finset.Subset.rfl, (hs B hb).2, rfl, ?_, ?_⟩
    · exact fun _ _ _ _ e => e
    · intro C hc hne hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        ((hs C hc).1.trans (hs B hb).1.symm).le).symm
  · exact fun _ z _ => ⟨fun B => z B.val 0 0, fun _ => rfl⟩

end Cslib.Crypto.Protocols.SecretSharing.AccessStructure
