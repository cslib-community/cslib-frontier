/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-!
# Sharp degree bounds for chains of monotone Boolean functions

Consider a finite family of monotone Boolean functions, totally ordered pointwise.
Assign a relevant variable of local degree `d` weight `2⁻ᵈ`. Here local degree at
most `d` means that the difference across this variable has degree at most `d - 1`
in every member. A common zero certificate of size `a` leaves at least `2⁻ᵃ` of
a unit of total weight unspent. These are original bounds over any nontrivial
commutative ring, including fields of characteristic two.

The proof charges one variable of maximum degree in a minimum certificate, then
inducts on both restrictions. The zero branch shortens the certificate. In the
other branch, even a one-unit deficit suffices because the weights, scaled by
two to the maximum degree, are integral.

## Main results

* `Cslib.BitString.sum_pow_le_of_isChain` gives the certificate-sensitive bound.
* `Cslib.BitString.card_le_of_isChain_lowDegree` bounds the number of relevant
  variables across the family by `2 ^ K - 1` for degree at most `K`.
* `Cslib.BitString.exists_isChain_lowDegree` constructs a matching family.
-/

public section

namespace Cslib.BitString

open Finset Function

variable {ι R : Type*} [CommRing R] [DecidableEq ι]
  {s C : Finset ι} {F : Finset ((ι → Bool) → Bool)} {f : (ι → Bool) → Bool}
  {u i : ι} {K : ℕ}

namespace OrderedFamily

private structure Nested (s : Finset ι) (F : Finset ((ι → Bool) → Bool)) : Prop where
  mono : ∀ f ∈ F, Monotone f
  dep : ∀ f ∈ F, DependsOn f s
  chain : IsChain (· ≤ ·) (F : Set ((ι → Bool) → Bool))

private def Kills (C : Finset ι) (F : Finset ((ι → Bool) → Bool)) : Prop :=
  ∀ f ∈ F, f ⊥ = false → ∀ x, (∀ i ∈ C, x i = false) → f x = false

open Classical in
private noncomputable def branch (F : Finset ((ι → Bool) → Bool)) (u : ι) (b : Bool) :=
  F.image fun f x => f (update x u b)

private def Bound (R : Type*) [CommRing R] (F : Finset ((ι → Bool) → Bool)) (K : ℕ) :=
  ∀ f ∈ F, bitVal R ∘ f ∈ lowDegree R ι K

private def Cap (R : Type*) [CommRing R] (F : Finset ((ι → Bool) → Bool)) (i : ι) (k : ℕ) :=
  ∀ f ∈ F, coordDiff i (bitVal R ∘ f) ∈ lowDegree R ι k

private def Active (R : Type*) [CommRing R] (F : Finset ((ι → Bool) → Bool)) (i : ι) :=
  ∃ f ∈ F, ∃ x, coordDiff i (bitVal R ∘ f) x ≠ 0

omit [DecidableEq ι] in
private theorem Nested.kills (o : Nested s F) : Kills s F :=
  fun f hf he x hx => (o.dep f hf (x := x) (y := ⊥) hx).trans he

private theorem Nested.branch (o : Nested s F) (u : ι) (b : Bool) :
    Nested (s.erase u) (OrderedFamily.branch F u b) := by
  classical
  constructor
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    intro x y h
    apply o.mono f hf
    intro i
    by_cases hi : i = u
    · simp [hi]
    · simpa [hi] using h i
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    intro x y h
    apply o.dep f hf
    intro i hi
    by_cases he : i = u
    · simp [he]
    · simpa [he] using h i (mem_erase.mpr ⟨he, hi⟩)
  · intro g hg k hk _
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    rcases o.chain.total (x := f) (y := l) hf hl with h|h
    · exact .inl (fun x => h _)
    · exact .inr (fun x => h _)

private theorem Kills.left (h : Kills C F) (u : ι) :
    Kills (C.erase u) (branch F u false) := by
  classical
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  intro hz x hx
  have h0 : update (⊥ : ι → Bool) u false = ⊥ := update_eq_self u _
  change f (update ⊥ u false) = false at hz
  rw [h0] at hz
  apply h f hf hz
  intro i hi
  by_cases he : i = u
  · simp [he]
  · exact (update_of_ne he _ _).trans (hx i (mem_erase.mpr ⟨he, hi⟩))

private theorem Bound.branch (h : Bound R F K) (u : ι) (b : Bool) :
    Bound R (OrderedFamily.branch F u b) K := by
  classical
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  exact update_mem_lowDegree (h f hf) u b

private theorem diff_branch (h : i ≠ u) (b : Bool) (f : (ι → Bool) → Bool) :
    coordDiff i (bitVal R ∘ fun x => f (update x u b)) =
      fun x => coordDiff i (bitVal R ∘ f) (update x u b) := by
  funext x
  simp only [coordDiff, comp_apply, update_comm h]

omit [DecidableEq ι] in
private theorem shorten (h : Kills C F) :
    ∃ c ⊆ C, Kills c F ∧ ∀ t ⊆ c, Kills t F → c.card ≤ t.card := by
  classical
  let A := C.powerset.filter (fun t => Kills t F)
  have hm : C ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩
  obtain ⟨c, hc, hl⟩ := exists_min_image A Finset.card ⟨C, hm⟩
  obtain ⟨hs, hk⟩ := mem_filter.mp hc
  have hs' := mem_powerset.mp hs
  exact ⟨c, hs', hk, fun t ht hh =>
    hl t (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hs'), hh⟩)⟩

omit [DecidableEq ι] in
private theorem small [Nontrivial R] (o : Nested s F) (hb : Bound R F K)
    (h : Kills C F) (hm : ∀ t ⊆ C, Kills t F → C.card ≤ t.card) : C.card ≤ K := by
  classical
  let A := F.filter (fun f => f ⊥ = false)
  by_cases hn : A.Nonempty
  · obtain ⟨f, hf, mf⟩ := exists_maximal hn
    obtain ⟨hF, hf0⟩ := mem_filter.mp hf
    let T : (ι → Bool) → ι → Bool := fun x i => if i ∈ C then x i else true
    have ht : ∀ i, (∃ c, ∀ x, T x i = c) ∨ (∃ j, ∀ x, T x i = x j) := by
      intro i
      by_cases hi : i ∈ C
      · exact .inr ⟨i, fun x => by simp [T, hi]⟩
      · exact .inl ⟨true, fun x => by simp [T, hi]⟩
    let g := fun x => 1 - bitVal R (f (T x))
    have hg : g ∈ lowDegree R ι K :=
      (lowDegree R ι K).sub_mem (const_mem_lowDegree K 1) (subst_mem_lowDegree (hb f hF) T ht)
    have hz : f (T (fun _ => false)) = false := h f hF hf0 _ (fun i hi => by simp [T, hi])
    rw [← length_toList C]
    apply length_le_of_unique_support C.nodup_toList hg
      (x := fun _ => false) ⟨by simp, by simp [g, hz]⟩
    intro y hy
    funext u
    cases hu : y u with
    | false => rfl
    | true =>
      have huC := mem_toList.mp (hy.1 u hu)
      have hfy : f (T y) = false := by
        cases he : f (T y) with
        | false => rfl
        | true => exact False.elim (hy.2 (by simp [g, he]))
      have hk : Kills (C.erase u) F := by
        intro w hw h0 x hx
        have hwf : w ≤ f := by
          rcases o.chain.total (x := w) (y := f) hw hF with a|a
          · exact a
          · exact mf (mem_filter.mpr ⟨hw, h0⟩) a
        have hxy : x ≤ T y := by
          intro i
          by_cases hi : i ∈ C
          · by_cases e : i = u
            · simp [T, e, hu, huC]
            · simp [T, hi, hx i (mem_erase.mpr ⟨e, hi⟩)]
          · simp [T, hi]
        exact le_antisymm (((hwf x).trans (o.mono f hF hxy)).trans hfy.le) (by simp)
      exact False.elim ((card_erase_lt_of_mem huC).not_ge (hm _ (erase_subset _ _) hk))
  · have hz := hm ∅ (empty_subset _) fun f hf h0 =>
      False.elim (hn ⟨f, mem_filter.mpr ⟨hf, h0⟩⟩)
    exact hz.trans (by simp)

/-! If all first differences on the certificate have degree strictly below `K`,
reconstruct each function from its zero section and one literal at a time. -/

private theorem telescope (o : Nested s F) (h : Kills C F)
    (hh : ∀ u ∈ C, ∃ t, t < K ∧ Cap R F u t) : Bound R F K := by
  classical
  induction C using Finset.induction_on generalizing s F with
  | empty =>
    intro f hf
    have hc : bitVal R ∘ f = fun _ => bitVal R (f ⊥) := by
      funext x
      apply congrArg (bitVal R)
      cases e : f ⊥ with
      | false => exact h f hf e x (by simp)
      | true => exact le_antisymm (by simp) (e.ge.trans (o.mono f hf bot_le))
    rw [hc]
    exact const_mem_lowDegree _ _
  | @insert i t hi ih =>
    have hz : Kills t (branch F i false) := by
      simpa only [erase_insert hi] using h.left i
    have hw : Bound R (branch F i false) K := by
      apply ih (o.branch i false) hz
      intro u hu
      have hne : u ≠ i := fun e => hi (e ▸ hu)
      obtain ⟨a, ha, hc⟩ := hh u (mem_insert_of_mem hu)
      refine ⟨a, ha, ?_⟩
      intro g hg
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
      rw [diff_branch hne]
      exact update_mem_lowDegree (hc f hf) i false
    intro f hf
    obtain ⟨a, ha, pa⟩ := hh i (mem_insert_self _ _)
    have p0 : (fun x => bitVal R (f (update x i false))) ∈ lowDegree R ι K :=
      hw _ (mem_image.mpr ⟨f, hf, rfl⟩)
    have pg := lowDegree_mono ha (literal_mul_mem_lowDegree (pa f hf) i true)
    have e : bitVal R ∘ f = (fun x => bitVal R (f (update x i false))) +
        (fun x => if x i = true then coordDiff i (bitVal R ∘ f) x else 0) := by
      funext x
      have own := update_eq_self i x
      cases hxi : x i <;> rw [hxi] at own <;> simp [coordDiff, own, hxi]
    rw [e]
    exact (lowDegree R ι K).add_mem p0 pg

/-- A demand of `w` integer units out of `2^K` at a single coordinate. -/
private def Pay (R : Type*) [CommRing R] (F : Finset ((ι → Bool) → Bool)) (K : ℕ)
    (i : ι) (w : ℕ) :=
  w = 0 ∨ (Active R F i ∧ ∃ t, t < K ∧ w ≤ 2 ^ (K - 1 - t) ∧ Cap R F i t)

private theorem Pay.halve {w : ℕ} (hb : Bound R F K) (h : Pay R F (K + 1) i w) :
    Pay R F K i ((w + 1) / 2) := by
  rcases h with rfl | ⟨ha, t, ht, hw, hp⟩
  · exact .inl rfl
  have hpos : 0 < K := by
    obtain ⟨f, hf, x, hx⟩ := ha
    exact Nat.pos_of_ne_zero (fun e => hx ((coordDiff_mem_lowDegree (hb f hf) i).1 e x))
  right
  refine ⟨ha, ?_⟩
  rcases Nat.lt_or_ge t K with hlt | hge
  · have e : K + 1 - 1 - t = (K - 1 - t) + 1 := by omega
    rw [e, pow_succ] at hw
    exact ⟨t, hlt, by omega, hp⟩
  · rw [show K + 1 - 1 - t = 0 by omega, pow_zero] at hw
    refine ⟨K - 1, by omega, ?_, fun f hf => (coordDiff_mem_lowDegree (hb f hf) i).2⟩
    rw [Nat.sub_self, pow_zero]
    omega

private theorem Pay.small_bit {w : ι → ℕ} (o : Nested s F)
    (hc : Kills C F) (hs : C ⊆ s) (hp : ∀ i ∈ s, Pay R F (K + 1) i (w i))
    (h : ¬Bound R F K) : ∃ u ∈ C, w u ≤ 1 := by
  by_contra no
  apply h
  apply telescope o hc
  intro u hu
  have gt : 1 < w u := Nat.lt_of_not_ge (fun q => no ⟨u, hu, q⟩)
  rcases hp u (hs hu) with z | ⟨_, k, _, hw, hcap⟩
  · omega
  have lt : k < K := by
    by_contra ge
    rw [show K + 1 - 1 - k = 0 by omega, pow_zero] at hw
    omega
  exact ⟨k, lt, hcap⟩

private theorem Cap.branch {k : ℕ} (h : Cap R F i k) (hne : i ≠ u) (b : Bool) :
    Cap R (OrderedFamily.branch F u b) i k := by
  classical
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  rw [diff_branch hne]
  exact update_mem_lowDegree (h f hf) u b

private theorem Active.either (h : Active R F i) (hne : i ≠ u) :
    Active R (branch F u false) i ∨ Active R (branch F u true) i := by
  classical
  obtain ⟨f, hf, x, hx⟩ := h
  have ha : Active R (branch F u (x u)) i := by
    refine ⟨_, mem_image.mpr ⟨f, hf, rfl⟩, x, ?_⟩
    simpa only [diff_branch hne, update_eq_self] using hx
  cases hh : x u with
  | false =>
    rw [hh] at ha
    exact .inl ha
  | true =>
    rw [hh] at ha
    exact .inr ha

private theorem inactive {b : Bool} (hne : i ≠ u)
    (h : ¬Active R (branch F u b) i) (hf : f ∈ F) (x : ι → Bool) :
    coordDiff i (bitVal R ∘ f) (update x u b) = 0 := by
  classical
  by_contra nh
  apply h
  refine ⟨_, mem_image.mpr ⟨f, hf, rfl⟩, x, ?_⟩
  rw [diff_branch hne]
  exact nh

private theorem Pay.double {w : ℕ} {b : Bool} (hne : i ≠ u)
    (h : Pay R F K i w) (ho : ¬Active R (branch F u (!b)) i) :
    Pay R (branch F u b) K i (2 * w) := by
  classical
  rcases h with rfl | ⟨ha, t, ht, hw, hc⟩
  · exact .inl rfl
  have hb : Active R (branch F u b) i := by
    cases b with
    | false => exact (ha.either hne).resolve_right ho
    | true => exact (ha.either hne).resolve_left ho
  have eqn (g : (ι → Bool) → Bool) (hg : g ∈ F) :
      coordDiff i (bitVal R ∘ fun x => g (update x u b)) =
      if b then coordDiff u (coordDiff i (bitVal R ∘ g))
      else -coordDiff u (coordDiff i (bitVal R ∘ g)) := by
    rw [diff_branch hne]
    have hz := inactive hne ho hg
    funext x
    cases b with
    | true =>
      change ∀ y, coordDiff i (bitVal R ∘ g) (update y u false) = 0 at hz
      change _ = coordDiff i (bitVal R ∘ g) (update x u true) -
        coordDiff i (bitVal R ∘ g) (update x u false)
      rw [hz x, sub_zero]
    | false =>
      change ∀ y, coordDiff i (bitVal R ∘ g) (update y u true) = 0 at hz
      change _ = -(coordDiff i (bitVal R ∘ g) (update x u true) -
        coordDiff i (bitVal R ∘ g) (update x u false))
      rw [hz x, zero_sub, neg_neg]
  have hpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨g, hg, x, hx⟩ := hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    have hd := (coordDiff_mem_lowDegree (hc f hf) u).1 he x
    apply hx
    rw [eqn f hf]
    cases b <;> simp [hd]
  refine .inr ⟨hb, t - 1, by omega, ?_, ?_⟩
  · rw [show K - 1 - (t - 1) = (K - 1 - t) + 1 by omega, pow_succ]
    omega
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    have hd := (coordDiff_mem_lowDegree (hc f hf) u).2
    rw [eqn f hf]
    cases b with
    | true => exact hd
    | false => exact (lowDegree R ι _).neg_mem hd

private theorem distribute {w : ℕ} (hne : i ≠ u) (h : Pay R F K i w) :
    ∃ a b, Pay R (branch F u false) K i a ∧ Pay R (branch F u true) K i b ∧
      2 * w ≤ a + b := by
  by_cases hf : Active R (branch F u false) i
  · by_cases ht : Active R (branch F u true) i
    · rcases h with rfl | ⟨_, t, hk, hw, hc⟩
      · exact ⟨0, 0, .inl rfl, .inl rfl, by decide⟩
      · exact ⟨w, w, .inr ⟨hf, t, hk, hw, hc.branch hne _⟩,
          .inr ⟨ht, t, hk, hw, hc.branch hne _⟩, by omega⟩
    · exact ⟨2 * w, 0, h.double (b := false) hne ht, .inl rfl, by omega⟩
  · exact ⟨0, 2 * w, .inl rfl, h.double (b := true) hne hf, by omega⟩

private theorem allocation {w : ι → ℕ} (h : ∀ i ∈ s, Pay R F K i (w i)) (u : ι) :
    ∃ a b : ι → ℕ, (∀ i ∈ s.erase u, Pay R (branch F u false) K i (a i)) ∧
      (∀ i ∈ s.erase u, Pay R (branch F u true) K i (b i)) ∧
      2 * ∑ i ∈ s.erase u, w i ≤ (∑ i ∈ s.erase u, a i) + ∑ i ∈ s.erase u, b i := by
  have aux (i : ι) : ∃ a b, Pay R (branch F u false) K i a ∧
      Pay R (branch F u true) K i b ∧ (i ∈ s.erase u → 2 * w i ≤ a + b) := by
    by_cases hi : i ∈ s.erase u
    · obtain ⟨hne, hs⟩ := mem_erase.mp hi
      obtain ⟨a, b, ha, hb, hl⟩ := distribute hne (h i hs)
      exact ⟨a, b, ha, hb, fun _ => hl⟩
    · exact ⟨0, 0, .inl rfl, .inl rfl, fun he => False.elim (hi he)⟩
  choose a b ha hb hl using aux
  refine ⟨a, b, fun i _ => ha i, fun i _ => hb i, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum hl

private theorem upper [Nontrivial R] (o : Nested s F) (hb : Bound R F K)
    (hcs : C ⊆ s) (hk : Kills C F) (w : ι → ℕ) (hp : ∀ i ∈ s, Pay R F K i (w i)) :
    (∑ i ∈ s, w i) + 2 ^ (K - C.card) ≤ 2 ^ K := by
  generalize hn : s.card + K = n
  induction n using Nat.strongRecOn generalizing s K C F w with
  | ind n ih =>
    cases K with
    | zero =>
      have hz (i : ι) (hi : i ∈ s) : w i = 0 := by
        rcases hp i hi with z | ⟨_, k, hlt, _⟩
        · exact z
        · omega
      rw [sum_eq_zero hz]
      simp
    | succ K =>
      by_cases low : Bound R F K
      · let v := fun i => (w i + 1) / 2
        have aux := ih (s.card + K) (by omega) o low hcs hk v
          (fun i hi => (hp i hi).halve low) rfl
        have hv : (∑ i ∈ s, w i) ≤ 2 * ∑ i ∈ s, v i := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro i _
          unfold v
          omega
        have hd : 2 ^ (K + 1 - C.card) ≤ 2 ^ ((K - C.card) + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hd ⊢
        omega
      · obtain ⟨c, cs, ck, cm⟩ := shorten hk
        have cle := small o hb ck cm
        have csub := cs.trans hcs
        obtain ⟨u, hu, hu1⟩ := Pay.small_bit o ck csub hp low
        have huS := csub hu
        have lt := card_erase_lt_of_mem huS
        obtain ⟨a, d, ha, hd, hjoin⟩ := allocation hp u
        have o0 := o.branch u false
        have o1 := o.branch u true
        have h0 := ih ((s.erase u).card + (K + 1)) (by omega) o0 (hb.branch _ _)
          (erase_subset_erase u csub) (ck.left u) a ha rfl
        have h1 := ih ((s.erase u).card + (K + 1)) (by omega) o1 (hb.branch _ _)
          Subset.rfl o1.kills d hd rfl
        have pos : 0 < 2 ^ (K + 1 - (s.erase u).card) := Nat.pow_pos (by decide)
        have cp : 2 ^ (K + 1 - C.card) ≤ 2 ^ (K + 1 - c.card) :=
          Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (card_le_card cs) _)
        have eq := card_erase_add_one hu
        rw [show K + 1 - (c.erase u).card = (K + 1 - c.card) + 1 by omega, pow_succ] at h0
        rw [← sum_erase_add _ _ huS]
        omega

omit [DecidableEq ι] in
private theorem commonSupport [Nontrivial R] (hb : Bound R F K) (t : Finset ι) :
    ∃ s : Finset ι, t ⊆ s ∧ ∀ f ∈ F, DependsOn f s := by
  obtain ⟨s, hs, ds⟩ := exists_finset_dependsOn_lowDegree (A := F)
    (P := fun f => bitVal R ∘ f) (k := fun _ => K) hb t
  refine ⟨s, hs, ?_⟩
  intro g hg x y hxy
  have eq := ds g hg hxy
  cases ex : g x <;> cases ey : g y <;> simp [ex, ey] at eq ⊢

end OrderedFamily

open OrderedFamily

/-- For a chain of monotone Boolean functions, give each relevant variable `i` of
local degree at most `d i` the integer weight `2 ^ (K - d i)`. If fixing `C` to
zero kills every member taking zero to zero, at least `2 ^ (K - C.card)` units
remain. Even if `C.card > K` this leaves one unit. The set `t` may be any subset
of the active variables. -/
theorem sum_pow_le_of_isChain [Nontrivial R]
    (hF : IsChain (· ≤ ·) (F : Set ((ι → Bool) → Bool))) (hm : ∀ f ∈ F, Monotone f)
    (hb : ∀ f ∈ F, bitVal R ∘ f ∈ lowDegree R ι K)
    (hk : ∀ f ∈ F, f ⊥ = false → ∀ x, (∀ i ∈ C, x i = false) → f x = false)
    {t : Finset ι}
    (ha : ∀ i ∈ t, ∃ f ∈ F, ∃ x, f (update x i true) ≠ f (update x i false))
    (d : ι → ℕ) (hd : ∀ i ∈ t, 0 < d i ∧ d i ≤ K ∧
      ∀ f ∈ F, coordDiff i (bitVal R ∘ f) ∈ lowDegree R ι (d i - 1)) :
    (∑ i ∈ t, 2 ^ (K - d i)) + 2 ^ (K - C.card) ≤ 2 ^ K := by
  obtain ⟨s, hs, dep⟩ := commonSupport (R := R) (F := F) (K := K) hb (C ∪ t)
  have ht : t ⊆ s := subset_union_right.trans hs
  have hcs : C ⊆ s := subset_union_left.trans hs
  let w := fun i => if i ∈ t then 2 ^ (K - d i) else 0
  have hp (i : ι) (_ : i ∈ s) : Pay R F K i (w i) := by
    by_cases hi : i ∈ t
    · obtain ⟨h0, h1, hcap⟩ := hd i hi
      obtain ⟨f, hf, x, hx⟩ := ha i hi
      refine .inr ⟨⟨f, hf, x, ?_⟩, d i - 1, by omega, ?_, hcap⟩
      · exact coordDiff_bitVal_ne_zero_iff.mpr hx
      · simp [w, hi, show K - 1 - (d i - 1) = K - d i by omega]
    · exact .inl (by simp [w, hi])
  have h := upper ⟨hm, dep, hF⟩ hb hcs hk w hp
  have he : s.filter (· ∈ t) = t := by
    ext i
    exact mem_filter.trans ⟨fun hl => hl.2, fun hi => ⟨ht hi, hi⟩⟩
  simpa only [w, ← sum_filter, he] using h

/-- Any set of coordinates each relevant to at least one member of a pointwise
chain of monotone Boolean functions of degree at most `K` has size at most
`2 ^ K - 1`. For sharpness see `exists_isChain_lowDegree`. -/
theorem card_le_of_isChain_lowDegree [Nontrivial R]
    (hF : IsChain (· ≤ ·) (F : Set ((ι → Bool) → Bool))) (hm : ∀ f ∈ F, Monotone f)
    (hb : ∀ f ∈ F, bitVal R ∘ f ∈ lowDegree R ι K)
    {t : Finset ι}
    (ha : ∀ i ∈ t, ∃ f ∈ F, ∃ x, f (update x i true) ≠ f (update x i false)) :
    t.card + 1 ≤ 2 ^ K := by
  obtain ⟨s, _, dep⟩ := commonSupport (R := R) (F := F) (K := K) hb ∅
  have o : Nested s F := ⟨hm, dep, hF⟩
  have hd (i : ι) (hi : i ∈ t) : 0 < K ∧ K ≤ K ∧
      ∀ f ∈ F, coordDiff i (bitVal R ∘ f) ∈ lowDegree R ι (K - 1) := by
    obtain ⟨f, hf, x, hx⟩ := ha i hi
    refine ⟨Nat.pos_of_ne_zero fun e => ?_, le_rfl,
      fun g hg => (coordDiff_mem_lowDegree (hb g hg) i).2⟩
    have he := (coordDiff_mem_lowDegree (hb f hf) i).1 e x
    exact (coordDiff_bitVal_ne_zero_iff.mpr hx) he
  have h := sum_pow_le_of_isChain hF hm hb (C := s) o.kills ha (fun _ => K) hd
  have pos : 0 < 2 ^ (K - s.card) := Nat.pow_pos (by decide)
  simp only [Nat.sub_self, pow_zero, sum_const, smul_eq_mul, mul_one] at h
  omega

namespace OrderedFamily

/-- Place a branch below or above the new root bit. -/
private def liftFn (u : ι) (b : Bool) (f : (ι → Bool) → Bool) (x : ι → Bool) :=
  if x u = b then f x else !b

omit [DecidableEq ι] in
open Classical in
private theorem Nested.lift {t : Finset ι} (o : Nested s F) (hs : s ⊆ t) (hu : u ∈ t)
    (b : Bool) : Nested t (F.image (liftFn u b)) := by
  constructor
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    intro x y hxy
    have aux : ∀ a b c d e : Bool, a ≤ b → c ≤ d →
        (if a = e then c else !e) ≤ (if b = e then d else !e) := by decide
    exact aux _ _ _ _ b (hxy u) (o.mono f hf hxy)
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    intro x y hxy
    have eq := o.dep f hf (x := x) (y := y) fun i hi => hxy i (hs hi)
    simp [liftFn, eq, hxy u hu]
  · intro g hg k hk _
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    have aux (p q : (ι → Bool) → Bool) (h : p ≤ q) : liftFn u b p ≤ liftFn u b q := by
      intro x
      by_cases he : x u = b
      · simpa [liftFn, he] using h x
      · simp [liftFn, he]
    exact Or.imp (aux _ _) (aux _ _) (o.chain.total (x := f) (y := l) hf hl)

omit [DecidableEq ι] in
open Classical in
private theorem Nested.join {G : Finset ((ι → Bool) → Bool)} (o : Nested s F)
    (p : Nested s G) (h : ∀ f ∈ F, ∀ g ∈ G, f ≤ g) : Nested s (F ∪ G) := by
  constructor
  · intro f hf
    exact (mem_union.mp hf).elim (o.mono f) (p.mono f)
  · intro f hf
    exact (mem_union.mp hf).elim (o.dep f) (p.dep f)
  · intro f hf g hg ne
    rcases mem_union.mp hf with a | a <;> rcases mem_union.mp hg with c | c
    · exact o.chain a c ne
    · exact .inl (h f a g c)
    · exact .inr (h g c f a)
    · exact p.chain a c ne

omit [DecidableEq ι] in
private theorem lift_bound (p : bitVal R ∘ f ∈ lowDegree R ι K) (u : ι) (b : Bool) :
    bitVal R ∘ liftFn u b f ∈ lowDegree R ι (K + 1) := by
  cases b with
  | true =>
    have he : bitVal R ∘ liftFn u true f =
        fun x => if x u = true then bitVal R (f x) else 0 := by
      funext x
      cases hx : x u <;> simp [liftFn, hx]
    rw [he]
    exact literal_mul_mem_lowDegree p u true
  | false =>
    have he : bitVal R ∘ liftFn u false f =
        1 - fun x => if x u = false then (1 - bitVal R (f x)) else 0 := by
      funext x
      cases hx : x u <;> simp [liftFn, hx]
    rw [he]
    exact one_sub_mem_lowDegree (literal_mul_mem_lowDegree (one_sub_mem_lowDegree p) u false)

open Classical in
private theorem lift_relevant (o : Nested s F) (hn : u ∉ s) (hi : i ∈ s)
    (ha : ∃ f ∈ F, ∃ x, f (update x i true) ≠ f (update x i false)) (b : Bool) :
    ∃ f ∈ F.image (liftFn u b), ∃ x, f (update x i true) ≠ f (update x i false) := by
  obtain ⟨f, hf, x, hx⟩ := ha
  have he : u ≠ i := fun e => hn (e.symm ▸ hi)
  have eq : ∀ c, liftFn u b f (update (update x u b) i c) = f (update x i c) := by
    intro c
    have h : update (update x u b) i c u = b := by simp [he]
    simp only [liftFn, h, ite_true]
    apply o.dep f hf
    intro j hj
    have ne : j ≠ u := fun e => hn (e ▸ hj)
    rw [update_comm he, update_of_ne ne]
  exact ⟨_, mem_image.mpr ⟨f, hf, rfl⟩, update x u b, by simpa only [eq] using hx⟩

private theorem full (R : Type*) [CommRing R] (hsize : s.card + 1 = 2 ^ K) :
    ∃ F : Finset ((ι → Bool) → Bool), Nested s F ∧ Bound R F K ∧
      (∀ i ∈ s, ∃ f ∈ F, ∃ x, f (update x i true) ≠ f (update x i false)) ∧
      (fun _ => true) ∈ F := by
  classical
  induction K generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (by
      rw [pow_zero] at hsize
      omega)
    subst s
    refine ⟨{fun _ => true}, ?_, ?_, by simp, by simp⟩
    · constructor
      · simp [monotone_const]
      · simp [DependsOn]
      · simp
    · intro f hf
      rw [mem_singleton.mp hf]
      exact const_mem_lowDegree _ _
  | succ K ih =>
    rw [pow_succ] at hsize
    have pow : 0 < 2 ^ K := Nat.pow_pos (by decide)
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < s.card by omega)
    have hv := card_erase_add_one hu
    obtain ⟨p, hp, pe⟩ := exists_subset_card_eq (s := s.erase u) (n := 2 ^ K - 1) (by omega)
    let q := s.erase u \ p
    have hq : q ⊆ s.erase u := sdiff_subset
    have qe : q.card = (s.erase u).card - p.card := card_sdiff_of_subset hp
    obtain ⟨P, op, bp, ap, cp⟩ := ih (s := p) (by omega)
    obtain ⟨Q, oq, bq, aq, cq⟩ := ih (s := q) (by omega)
    let A := P.image (liftFn u true)
    let B := Q.image (liftFn u false)
    have root : liftFn u true (fun _ => true) ∈ A := mem_image.mpr ⟨_, cp, rfl⟩
    have oa : Nested s A := op.lift (hp.trans (erase_subset _ _)) hu true
    have ob : Nested s B := oq.lift (hq.trans (erase_subset _ _)) hu false
    refine ⟨A ∪ B, oa.join ob ?_, ?_, ?_, ?_⟩
    · intro f hf g hg x
      obtain ⟨a, _, rfl⟩ := mem_image.mp hf
      obtain ⟨b, _, rfl⟩ := mem_image.mp hg
      cases hx : x u <;> simp [liftFn, hx]
    · intro g hg
      rcases mem_union.mp hg with ha | hb
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
        exact lift_bound (bp f hf) _ _
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
        exact lift_bound (bq f hf) _ _
    · intro i hi
      rcases eq_or_ne i u with rfl | ne
      · exact ⟨_, mem_union.mpr (.inl root), ⊥, by simp [liftFn]⟩
      · by_cases h : i ∈ p
        · have np : u ∉ p := fun hu' => notMem_erase _ _ (hp hu')
          obtain ⟨f, hf, hx⟩ := lift_relevant op np h (ap i h) true
          exact ⟨f, mem_union.mpr (.inl hf), hx⟩
        · have nq : u ∉ q := fun hu' => notMem_erase _ _ (hq hu')
          have h' : i ∈ q := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne, hi⟩, h⟩
          obtain ⟨f, hf, hx⟩ := lift_relevant oq nq h' (aq i h') false
          exact ⟨f, mem_union.mpr (.inr hf), hx⟩
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_, cq, by
        funext x
        simp [liftFn]⟩))

end OrderedFamily

/-- The bound `2 ^ K - 1` on the union of relevant sets is attained on any
coordinate set of that size. At every internal node put the functions of
one subtree below the root bit and those of the other subtree above it. -/
theorem exists_isChain_lowDegree (R : Type*) [CommRing R] (hsize : s.card + 1 = 2 ^ K) :
    ∃ F : Finset ((ι → Bool) → Bool), IsChain (· ≤ ·) (F : Set ((ι → Bool) → Bool)) ∧
      (∀ f ∈ F, Monotone f) ∧ (∀ f ∈ F, DependsOn f s) ∧
      (∀ f ∈ F, bitVal R ∘ f ∈ lowDegree R ι K) ∧
      ∀ i ∈ s, ∃ f ∈ F, ∃ x, f (update x i true) ≠ f (update x i false) := by
  obtain ⟨F, o, hb, ha, _⟩ := full R hsize
  exact ⟨F, o.chain, o.mono, o.dep, hb, ha⟩

end Cslib.BitString
