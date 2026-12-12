/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Misses against a partial transversal in a cyclic group of square order

For a positive radix `D`, digits are representatives modulo `D` in the integers
modulo `D * D`. A sum produces a nonzero carry exactly when it falls outside
the chosen representatives.

## Main results

* `Cslib.digit_sum_misses` is an original inequality bounding the number of pairs
  whose sum misses a target. Only the first summand and the target must have
  distinct residues modulo the radix. The second summand is unrestricted.
* `Cslib.carry_count_lower_bound` gives at least `D ^ 2 / 4` ordered pairs with
  nonzero carry in every complete system, with natural number division.

The proof uses a union and intersection transform. Two different translates
in one residue class meet the first set. The larger intersection forces misses
in the union formed using the smaller one.
-/

open Finset
open scoped Pointwise

namespace Cslib.DigitSums

variable {G : Type} [AddCommGroup G]

private theorem mem_shift [DecidableEq G] {x v : G} {A : Finset G} :
    x ∈ v +ᵥ A ↔ x - v ∈ A := by
  rw [← neg_vadd_mem_iff, vadd_eq_add, sub_eq_add_neg, add_comm]

variable [Fintype G]

private theorem coset_size {H : AddSubgroup G} {D p : ℕ} (hp : 1 < p)
    (hc : Fintype.card G = p * D) (hh : Nat.card H = p) (A : Finset G)
    (h : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ H → a = b) : #A ≤ D := by
  classical
  let f : H × ↥A → G := fun z => z.1.val + z.2.val
  have hi : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    change x.val + a.val = y.val + b.val at he
    have e : a.val - b.val = y.val - x.val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm a.val, he]
    have ha : a = b :=
      Subtype.ext (h _ a.property _ b.property (e ▸ H.sub_mem y.property x.property))
    subst b
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  have hle := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card, hh, hc] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private def separated (H : AddSubgroup G) (A C : Finset G) :=
  ∀ a ∈ A, ∀ c ∈ C, ∀ x ∈ A, ∀ y ∈ C, (a + c) - (x + y) ∈ H → a + c = x + y

-- A sumset with distinct residues cannot contain a nontrivial period.
private theorem separated_size {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 1 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A C : Finset G) (ha : A.Nonempty) (hc' : C.Nonempty) (h : separated H A C) :
    #A + #C ≤ D + 1 := by
  classical
  generalize hC : #C = n
  induction n using Nat.strong_induction_on generalizing A C with
  | _ n ih =>
    subst n
    obtain ⟨c, hcm⟩ := hc'
    have hs : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ H → a = b := by
      intro a ha b hb he
      exact add_right_cancel (h a ha c hcm b hb c hcm (by simpa using he))
    by_cases ht : 1 < #C
    · obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp ht
      have hx : ∃ x ∈ A, x + (z - y) ∉ A := by
        obtain ⟨w, hw, hw0, k, hk⟩ := gen _ (sub_ne_zero.mpr hyz.symm)
        obtain ⟨x, hx⟩ := ha
        by_contra! hp'
        have hm (m : ℕ) : x + m • (z - y) ∈ A := by
          induction m with
          | zero => simpa
          | succ m ih => rw [succ_nsmul, ← add_assoc]; exact hp' _ ih
        have he := hs _ (hm k) _ hx (by simpa [hk] using hw)
        exact hw0 (by simpa [hk] using he)
      obtain ⟨x, hx, hn⟩ := hx
      let e := x - y
      have hp' : (A ∩ (e +ᵥ C)).Nonempty :=
        ⟨x, mem_inter.mpr ⟨hx, by rwa [mem_shift, show x - e = y by exact sub_sub_cancel x y]⟩⟩
      have hl : #(A ∩ (e +ᵥ C)) < #C := by
        conv_rhs => rw [← card_vadd_finset e C]
        apply card_lt_card
        refine ⟨inter_subset_right, fun hg => hn ?_⟩
        apply (mem_inter.mp (hg (x := x + (z - y)) ?_)).1
        rwa [mem_shift, show x + (z - y) - e = z by unfold e; abel]
      have rep (a) (ha : a ∈ A ∪ (e +ᵥ C)) (b) (hb : b ∈ A ∩ (e +ᵥ C)) :
          ∃ u ∈ A, ∃ v ∈ C, a + b = u + v + e := by
        obtain ⟨hb, hv⟩ := mem_inter.mp hb
        rcases mem_union.mp ha with h₁ | h₂
        · exact ⟨a, h₁, b - e, mem_shift.mp hv, by abel⟩
        · exact ⟨b, hb, a - e, mem_shift.mp h₂, by abel⟩
      have hnew : separated H (A ∪ (e +ᵥ C)) (A ∩ (e +ᵥ C)) := by
        intro a ha b hb a' ha' b' hb' hsub
        obtain ⟨u, hu, v, hv, he⟩ := rep a ha b hb
        obtain ⟨u', hu', v', hv', he'⟩ := rep a' ha' b' hb'
        rw [he, he', add_sub_add_right_eq_sub] at hsub
        rw [he, he', h u hu v hv u' hu' v' hv' hsub]
      have hi := ih _ hl _ _ (ha.mono subset_union_left) hp' hnew rfl
      rwa [card_union_add_card_inter, card_vadd_finset] at hi
    · have := coset_size hp hc hh A hs
      omega

variable [DecidableEq G]

-- Apply the preceding bound to the difference set and order two lifts by multiplicity.
private theorem multi {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 1 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) (hs : D + 1 < #A + #B) :
    ∃ e v : G, v ∈ H ∧ v ≠ 0 ∧ 0 < #(A ∩ (e +ᵥ B)) ∧
      #(A ∩ (e +ᵥ B)) ≤ #(A ∩ (v +ᵥ (e +ᵥ B))) := by
  let C := B.map (Equiv.neg G).toEmbedding
  have hn : ¬separated H A C := by
    intro h
    have hi := separated_size gen hp hc hh A C ha hb.map h
    rw [show #C = #B from card_map _] at hi
    omega
  unfold separated at hn
  push Not at hn
  obtain ⟨a, ha, c, hc', x, hx, y, hy, hv, hne⟩ := hn
  have hit (z : G) (hz : z ∈ A) (w : G) (hw : w ∈ C) : 0 < #(A ∩ ((z + w) +ᵥ B)) := by
    apply card_pos.mpr
    refine ⟨z, mem_inter.mpr ⟨hz, ?_⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    simpa [mem_shift] using hb
  have ht (u v : G) : (u - v) +ᵥ (v +ᵥ B) = u +ᵥ B := by rw [← add_vadd, sub_add_cancel]
  rcases le_total #(A ∩ ((x + y) +ᵥ B)) #(A ∩ ((a + c) +ᵥ B)) with hl | hl
  · exact ⟨_, _, hv, sub_ne_zero.mpr hne, hit x hx y hy, by rwa [ht]⟩
  · exact ⟨_, _, (show x + y - (a + c) ∈ H by simpa using H.neg_mem hv),
      sub_ne_zero.mpr hne.symm, hit a ha c hc', by rwa [ht]⟩

section

omit [Fintype G]

private def miss (T A B : Finset G) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, if x + y ∈ T then (0 : ℤ) else 1

private theorem comm (T A B : Finset G) : miss T A B = miss T B A := by
  unfold miss
  rw [sum_comm]
  simp only [add_comm]

private theorem nonneg (T A B : Finset G) : 0 ≤ miss T A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide

private theorem cut (T A B F : Finset G) (h : F ⊆ A) :
    miss T A B = miss T F B + miss T (A \ F) B := by
  unfold miss
  rw [add_comm, sum_sdiff h]

private theorem dyson (T A B : Finset G) :
    miss T A B = miss T (A ∪ B) (A ∩ B) + miss T (A \ B) (B \ A) := by
  have he : A ∪ B = A ∪ (B \ A) := by ext; simp
  have hd : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hu : miss T (A ∪ B) (A ∩ B) =
      miss T A (A ∩ B) + miss T (B \ A) (A ∩ B) := by
    rw [he]
    exact sum_union hd
  rw [hu, comm T A B, cut T B A (A ∩ B) inter_subset_right, comm T (A ∩ B) A,
    show B \ (A ∩ B) = B \ A by ext; simp, comm T (B \ A) A,
    cut T A (B \ A) (A ∩ B) inter_subset_left, comm T (A ∩ B) (B \ A),
    show A \ (A ∩ B) = A \ B by ext; simp, add_assoc]

private theorem shifted (e : G) (T A B : Finset G) :
    miss (e +ᵥ T) A (e +ᵥ B) = miss T A B := by
  unfold miss
  refine sum_congr rfl fun x _ => ?_
  rw [vadd_finset_def (s := B)]
  simp only [vadd_eq_add]
  rw [sum_image (add_right_injective e).injOn]
  simp only [mem_shift, show ∀ y, x + (e + y) - e = x + y from fun y => by abel]

private theorem row_bound {T U : Finset G} {b : ℕ} (h : ∀ x : G, b ≤ #(U \ (x +ᵥ T)))
    (I : Finset G) : (b : ℤ) * #I ≤ miss T U I := by
  rw [comm, mul_comm]
  have he (x : G) : (b : ℤ) ≤ ∑ y ∈ U, if x + y ∈ T then (0 : ℤ) else 1 := by
    have ht (y : G) : y ∈ (-x) +ᵥ T ↔ x + y ∈ T := by rw [mem_shift, sub_neg_eq_add, add_comm]
    have eq : U \ ((-x) +ᵥ T) = U.filter (fun y => x + y ∉ T) := by ext; simp [ht]
    have hh := h (-x)
    rw [eq] at hh
    simpa only [← sum_boole, ite_not] using (Int.ofNat_le.mpr hh : (b : ℤ) ≤
      ((U.filter fun y => x + y ∉ T).card : ℤ))
  simpa only [sum_const, nsmul_eq_mul, miss] using sum_le_sum (s := I) fun x _ => he x

private theorem degree (T U I : Finset G) (D : ℕ) (ht : #T ≤ D) :
    ((#U : ℤ) - D) * #I ≤ miss T U I := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _))
    (row_bound (T := T) (U := U) (b := #U - D) ?_ I)
  · omega
  intro x
  have := le_card_sdiff (x +ᵥ T) U
  rw [card_vadd_finset] at this
  omega

private def thin (H : AddSubgroup G) (T : Finset G) :=
  ∀ x ∈ T, ∀ w ∈ H, x + w ∈ T → w = 0

private theorem thin_tr {H : AddSubgroup G} {T : Finset G} (ht : thin H T) (e : G) :
    thin H (e +ᵥ T) := by
  intro x hx w hw hy
  rw [mem_shift] at hx hy
  exact ht _ hx w hw (by rwa [show x - e + w = x + w - e by abel])

-- Each second match gives two different points of the union in one coset.
-- At least one misses the target, and different matches use different cosets.
private theorem collision {A B T : Finset G} {H : AddSubgroup G} {v : G}
    (hv : v ∈ H) (hne : v ≠ 0)
    (ha : ∀ x ∈ A, ∀ w ∈ H, x + w ∈ A → w = 0)
    (ht : ∀ x ∈ T, ∀ w ∈ H, x + w ∈ T → w = 0) :
    #(A ∩ (v +ᵥ B)) ≤ #((A ∪ B) \ T) := by
  let w := fun x => if x ∈ T then -v else 0
  have hw (x) : w x ∈ H := by
    unfold w
    split
    · exact H.neg_mem hv
    · exact H.zero_mem
  refine card_le_card_of_injOn (fun x => x + w x) ?_ ?_
  · intro x hx
    obtain ⟨h, h'⟩ := mem_inter.mp hx
    by_cases he : x ∈ T
    · have hb : x + -v ∈ B := by simpa [mem_shift, sub_eq_add_neg] using h'
      simp only [w, ite_eq_left he]
      exact mem_sdiff.mpr ⟨mem_union_right A hb, fun h₁ =>
        (neg_ne_zero.mpr hne) (ht x he _ (H.neg_mem hv) h₁)⟩
    · simp only [w, ite_eq_right he, add_zero]
      exact mem_sdiff.mpr ⟨mem_union_left B h, he⟩
  · intro x hx y hy eq
    change x + w x = y + w y at eq
    have e : x + (w x - w y) = y := by rw [← add_sub_assoc, eq, add_sub_cancel_right]
    have h := ha x (mem_inter.mp hx).1 _ (H.sub_mem (hw x) (hw y))
      (by rw [e]; exact (mem_inter.mp hy).1)
    rwa [h, add_zero] at e

end

-- For i ≤ t use the residual problem with parameter t - i. Otherwise the
-- larger of the two lower bounds on the union term is enough on its own.
private theorem payment (a b i D t m n : ℤ)
    (hi : 0 ≤ i) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (h₁ : (a + b - i - D) * i ≤ m) (h₂ : i * i ≤ m)
    (h₃ : i ≤ t → (t - i) * (a + b - 2 * i - D - (t - i)) ≤ n) :
    t * (a + b - D - t) ≤ m + n := by
  rcases le_total i t with h | h
  · linarith only [h₁, h₃ h]
  by_cases hs : a + b - D ≤ i + t
  · nlinarith only [h₂, hn, mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_right h hi]
  · nlinarith only [h₁, hn, mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (le_of_not_ge hs))]

omit [DecidableEq G] in
private theorem thin_size {H : AddSubgroup G} {T : Finset G}
    {D p : ℕ} (hp : 1 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (ht : thin H T) : #T ≤ D := by
  apply coset_size hp hc hh
  intro a ha b hb h
  exact sub_eq_zero.mp (ht b hb (a - b) h (by simpa))

private theorem miss_bound {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 1 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A B T : Finset G) (ha : thin H A) (ht : thin H T) (t : ℕ) (h : t ≤ #A) :
    (t : ℤ) * ((#A : ℤ) + #B - D - t) ≤ miss T A B := by
  generalize hB : #B = b
  induction b using Nat.strong_induction_on generalizing A B T t with
  | _ b ih =>
    subst b
    by_cases hz : t = 0
    · simpa [hz] using nonneg T A B
    by_cases hs : #A + #B ≤ D + t
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (nonneg T A B)
    have hA := thin_size hp hc hh ha
    obtain ⟨e, v, hv, hne, hi, hj⟩ :=
      multi gen hp hc hh A B (card_pos.mp (by omega)) (card_pos.mp (by omega)) (by omega)
    let C := e +ᵥ B
    let I := A ∩ C
    let U := A ∪ C
    have hC : #C = #B := card_vadd_finset _ _
    have hu : #U + #I = #A + #B := (card_union_add_card_inter A C).trans (by rw [hC])
    have hl : #I ≤ #A := card_le_card inter_subset_left
    have hr : #I ≤ #C := card_le_card inter_subset_right
    change 0 < #I at hi
    rw [← shifted e, dyson]
    refine payment #A #B #I D t _ _ (by omega) (by omega) (nonneg _ _ _) ?_ ?_ ?_
    · rw [show (#A : ℤ) + #B - #I = #U by omega]
      exact degree _ U I D (thin_size hp hc hh (thin_tr ht e))
    · exact row_bound (U := U) (b := #I) (fun x =>
        hj.trans (collision hv hne ha (thin_tr (thin_tr ht e) x))) I
    · intro ht'
      have hx : #(A \ C) + #I = #A := card_sdiff_add_card_inter A C
      have hy : #(C \ A) + #I = #C := by
        unfold I
        rw [inter_comm, card_sdiff_add_card_inter]
      have hx' : thin H (A \ C) :=
        fun x h₁ w hw h₂ => ha x (mem_sdiff.mp h₁).1 w hw (mem_sdiff.mp h₂).1
      have recBound := ih _ (by omega : #(C \ A) < #B) _ _ _ hx' (thin_tr ht e)
        (t - #I) (by omega) rfl
      rwa [show (t : ℤ) - #I = ↑(t - #I : ℕ) by omega,
        show (#A : ℤ) + #B - 2 * #I = (#(A \ C) : ℤ) + #(C \ A) by omega]

private theorem radix_subgroup (D : ℕ) [NeZero D] :
    ∃ H : AddSubgroup (ZMod (D * D)), Nat.card H = D ∧
      (∀ x : ZMod (D * D), x ∈ H ↔ D • x = 0) ∧
      ∀ x : ZMod (D * D), x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w := by
  let H := AddSubgroup.zmultiples (D : ZMod (D * D))
  have hem (x : ZMod (D * D)) : x ∈ H ↔ D • x = 0 := by
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      rw [smul_comm, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self, smul_zero]
    · intro hx
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (NeZero.pos D)).mp hx
      change x ∈ AddSubgroup.zmultiples _
      rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
      refine ⟨k, ?_⟩
      rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm k D, ← hk, ZMod.natCast_zmod_val]
  refine ⟨H, ?_, hem, ?_⟩
  · unfold H
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _),
      Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (NeZero.pos _)]
  intro x hx
  by_cases h : D • x = 0
  · exact ⟨x, (hem x).mpr h, hx, 1, one_smul _ _⟩
  · exact ⟨D • x, (hem _).mpr (by rw [← mul_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]),
      h, D, rfl⟩

private theorem thin_of_inj {D : ℕ} {H : AddSubgroup (ZMod (D * D))}
    (he : ∀ x : ZMod (D * D), x ∈ H ↔ D • x = 0)
    {A : Finset (ZMod (D * D))} (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A) :
    thin H A := by
  intro x hx w hw hwx
  have eq := ha hwx hx (by simp only [smul_add, (he w).mp hw, add_zero])
  exact add_left_cancel (eq.trans (add_zero x).symm)

end Cslib.DigitSums

namespace Cslib

open DigitSums

/-- In a cyclic group of square order, count the pairs whose sum misses a target.
The first set and the target contain at most one representative per residue modulo
the radix. The second set is arbitrary. Multiplication by the radix tests equality
of residues without choosing representatives. -/
public theorem digit_sum_misses {D : ℕ} [NeZero D] (A B T : Finset (ZMod (D * D)))
    (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A)
    (ht : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑T)
    (t : ℕ) (h : t ≤ #A) :
    t * (#A + #B - (D + t)) ≤ #{z ∈ A ×ˢ B | z.1 + z.2 ∉ T} := by
  by_cases hs : #A + #B ≤ D + t
  · simp [Nat.sub_eq_zero_of_le hs]
  by_cases hz : t = 0
  · simp [hz]
  have hD : 1 < D := by
    have ha' := card_le_univ A
    have hb' := card_le_univ B
    rw [ZMod.card] at ha' hb'
    by_contra! hl
    have he : D = 1 := by have := NeZero.pos D; omega
    have he' : D * D = 1 := by rw [he]
    omega
  obtain ⟨H, hh, he, gen⟩ := radix_subgroup D
  have hb := miss_bound gen hD (ZMod.card _) hh A B T (thin_of_inj he ha)
    (thin_of_inj he ht) t h
  have heq : (#{z ∈ A ×ˢ B | z.1 + z.2 ∉ T} : ℤ) = miss T A B := by
    rw [← sum_boole, sum_product]
    simp only [ite_not, miss]
  apply Int.ofNat_le.mp
  rw [heq, Nat.cast_mul, Nat.cast_sub (by omega : D + t ≤ #A + #B), Nat.cast_add,
    Nat.cast_add, ← sub_sub]
  exact hb

/-- Two independent uniform digits from a complete system of representatives
modulo the radix produce at least this many ordered pairs with nonzero carry. -/
public theorem carry_count_lower_bound {D : ℕ} [NeZero D] (A : Finset (ZMod (D * D)))
    (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A) (hc : #A = D) :
    D ^ 2 / 4 ≤ #{z ∈ A ×ˢ A | z.1 + z.2 ∉ A} := by
  refine le_trans ?_ (digit_sum_misses A A A ha ha (D / 2) (by omega))
  rw [hc, Nat.add_sub_add_left]
  have h : D = 2 * (D / 2) ∨ D = 2 * (D / 2) + 1 := by omega
  rcases h with h | h
  · have he : D ^ 2 = 4 * (D / 2 * (D - D / 2)) := by
      rw [show D - D / 2 = D / 2 by omega]
      nlinarith
    omega
  · have he : D ^ 2 = 4 * (D / 2 * (D - D / 2)) + 1 := by
      rw [show D - D / 2 = D / 2 + 1 by omega]
      nlinarith
    omega

end Cslib
