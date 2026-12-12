/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Three-probe coverings of the Boolean cube

Each coordinate is the exclusive or of at most three fixed seed bits. In one block
a round saves one extra bit. It splits each coordinate that still has a spare read
into a pair, and threads a parity chain through those pairs. A single error can be
moved between the two members of its pair to adjust the terminal parity bit.

## Main results

* `Cslib.BitString.exists_threeProbe_near_missing` gives one map for all forbidden
  families below the stated cardinality. This is an original finite bound.
-/

public section

namespace Cslib.BitString

open Finset Function

/-- A chain of accumulated parities, with the empty prefix represented by no address.
Given the desired differences one can fill in every intermediate state. -/
private def HasChain (ι : Type) [Fintype ι] : Prop :=
    ∃ (prev : ι → Option ι) (last : Option ι), ∀ d : ι → Bool, ∃ w : ι → Bool,
      (∀ i, (w i ^^ (prev i).elim false w) = d i) ∧ last.elim false w = ∑ i, d i

private theorem parityChain (ι : Type) [Fintype ι] : HasChain ι := by
  refine Fintype.induction_empty_option (P := fun I _ => HasChain I) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ := Fintype.ofEquiv β e.symm
    obtain ⟨p, l, hp⟩ := ih
    refine ⟨fun i => (p (e.symm i)).map e, l.map e, fun d => ?_⟩
    obtain ⟨w, hw, hl⟩ := hp (d ∘ e)
    refine ⟨w ∘ e.symm, fun i => ?_, ?_⟩
    · simpa [Option.elim_map, Function.comp_def] using hw (e.symm i)
    · rw [← Equiv.sum_comp e d]
      simpa [Option.elim_map, Function.comp_def] using hl
  · exact ⟨PEmpty.elim, none, fun _ => ⟨PEmpty.elim, fun i => i.elim, by simp [Bool.zero_eq_false]⟩⟩
  · intro α _ ih
    obtain ⟨p, l, hp⟩ := ih
    refine ⟨fun i => (i.elim l p).map some, some none, fun d => ?_⟩
    obtain ⟨w, hw, hl⟩ := hp (fun i => d (some i))
    refine ⟨fun i => i.elim (d none ^^ l.elim false w) w, fun i => ?_, ?_⟩
    · cases i with
      | none => simp [Option.elim_map, Function.comp_def]
      | some i => simpa [Option.elim_map, Function.comp_def] using hw i
    · simp [Fintype.sum_option, hl, Bool.add_eq_xor]

/-- Flipping one bit toggles the final state of the chain. -/
private theorem sum_ne_of_single_error {ι : Type} [Fintype ι] (x y : ι → Bool) (i : ι)
    (hi : x i ≠ y i) (heq : ∀ j, j ≠ i → x j = y j) : ∑ j, x j ≠ ∑ j, y j := by
  classical
  have h : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => heq j (mem_erase.mp hj).1
  rw [← sum_erase_add _ x (mem_univ i), ← sum_erase_add _ y (mem_univ i), h]
  exact fun e => hi (add_left_cancel e)

/-- Error positions are restricted to the second set of coordinates. -/
private def Covers {S R I : Type} (f : (S → Bool) → R → Bool) (g : (S → Bool) → I → Bool) :
    Prop :=
  ∀ (r : R → Bool) (y : I → Bool), ∃ x, f x = r ∧
    ∀ i j, g x i ≠ y i → g x j ≠ y j → i = j

private abbrev Seed (S I : Type) := S ⊕ I ⊕ I ⊕ I

private def fixedPart {S R I : Type} (f : (S → Bool) → R → Bool)
    (g : (S → Bool) → I → Bool) (p : I → Option I) (x : Seed S I → Bool) :
    R ⊕ I ⊕ I → Bool :=
  Sum.elim (f (x ∘ Sum.inl)) (Sum.elim
    (fun i => g (x ∘ Sum.inl) i ^^ x (.inr (.inl i)))
    (fun i => x (.inr (.inr (.inl i))) ^^ x (.inr (.inr (.inr i))) ^^
      (p i).elim false (fun j => x (.inr (.inr (.inr j))))))

private def freePart {S I : Type} (l : Option I) (x : Seed S I → Bool) :
    Option (I ⊕ I) → Bool :=
  fun i => i.elim (l.elim false fun j => x (.inr (.inr (.inr j)))) (Sum.elim
    (fun j => x (.inr (.inl j)) ^^ x (.inr (.inr (.inl j))))
    (fun j => x (.inr (.inr (.inl j)))))

/-- Two possible values for the new data bits. Either all pairs agree, or their two
choices for the mismatched pair force opposite terminal parity bits. -/
private theorem choosePairedBits {I : Type} [Fintype I] (u d : I → Bool)
    (y : Option (I ⊕ I) → Bool)
    (h : ∀ i j, (u i ^^ y (some (.inr i))) ≠ y (some (.inl i)) →
      (u j ^^ y (some (.inr j))) ≠ y (some (.inl j)) → i = j) :
    ∃ v : I → Bool, ∀ i j : Option (I ⊕ I),
      i.elim (∑ k, (d k ^^ v k)) (Sum.elim (fun k => u k ^^ v k) v) ≠ y i →
      j.elim (∑ k, (d k ^^ v k)) (Sum.elim (fun k => u k ^^ v k) v) ≠ y j → i = j := by
  let c := fun i => y (some (.inr i))
  let z := fun i => u i ^^ y (some (.inl i))
  have hc (i : I) : y (some (.inr i)) = c i := rfl
  by_cases hp : (∑ k, (d k ^^ c k)) = y none
  · refine ⟨c, ?_⟩
    rintro (_ | (i | i)) (_ | (j | j)) <;>
      simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, hp, hc,
        ne_eq, not_true_eq_false, false_implies, implies_true, Option.some.injEq, Sum.inl.injEq]
    exact h i j
  by_cases he : ∀ i, (u i ^^ c i) = y (some (.inl i))
  · refine ⟨c, ?_⟩
    rintro (_ | (i | i)) (_ | (j | j)) <;> simp [he, hc]
  obtain ⟨i, hi⟩ := not_forall.mp he
  have same (j : I) (hj : j ≠ i) : z j = c j := by
    have heq : (u j ^^ c j) = y (some (.inl j)) := by
      by_contra hne
      exact hj (h j i hne hi)
    simp [z, ← heq]
  have hne : (∑ k, (d k ^^ c k)) ≠ ∑ k, (d k ^^ z k) := by
    refine sum_ne_of_single_error _ _ i ?_ fun j hj => by rw [same j hj]
    change (d i ^^ c i) ≠ (d i ^^ (u i ^^ y (some (.inl i))))
    intro e
    apply hi
    rw [Bool.xor_right_inj] at e
    rw [e]
    simp
  have hp' : (∑ k, (d k ^^ z k)) = y none :=
    (Bool.eq_not_of_ne hne.symm).trans (Bool.eq_not_of_ne (Ne.symm hp)).symm
  have hz (j : I) : (u j ^^ z j) = y (some (.inl j)) := by simp [z]
  refine ⟨z, ?_⟩
  rintro (_ | (j | j)) (_ | (k | k)) <;>
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, hp', hz,
      ne_eq, not_true_eq_false, false_implies, implies_true, Option.some.injEq, Sum.inr.injEq]
  exact fun hj hk => (show j = i from Classical.byContradiction fun hji => hj (same j hji)).trans
    (show k = i from Classical.byContradiction fun hki => hk (same k hki)).symm

/-- A round increases the redundancy by one. The chain stores auxiliary parity differences
in the fixed coordinates so only a single terminal bit needs to be left free. -/
private theorem covers_step {S R I : Type} [Finite I]
    {f : (S → Bool) → R → Bool} {g : (S → Bool) → I → Bool} (H : Covers f g) :
    ∃ (p : I → Option I) (l : Option I), Covers (fixedPart f g p) (freePart l) := by
  let _ := Fintype.ofFinite I
  obtain ⟨p, l, hp⟩ := parityChain I
  refine ⟨p, l, fun r y => ?_⟩
  let a := fun i => r (.inr (.inl i))
  let d := fun i => r (.inr (.inr i))
  let b := fun i => y (some (.inl i))
  let c := fun i => y (some (.inr i))
  obtain ⟨s, hs, hg⟩ := H (r ∘ Sum.inl) fun i => (a i ^^ b i ^^ c i)
  let u := fun i => g s i ^^ a i
  have err (i : I) (h : (u i ^^ c i) ≠ b i) : g s i ≠ (a i ^^ b i ^^ c i) := by
    intro e
    apply h
    simp only [u, e]
    cases a i <;> cases b i <;> cases c i <;> decide
  obtain ⟨v, hv⟩ := choosePairedBits u d y fun i j hi hj => hg i j (err i hi) (err j hj)
  obtain ⟨w, hw, hl⟩ := hp (fun i => d i ^^ v i)
  refine ⟨Sum.elim s (Sum.elim u (Sum.elim v w)), ?_, ?_⟩
  · funext i
    rcases i with i | (i | i)
    · exact congrFun hs i
    · change (g s i ^^ (g s i ^^ a i)) = a i
      simp
    · change (v i ^^ w i ^^ (p i).elim false w) = d i
      rw [Bool.xor_assoc, hw, Bool.xor_comm (d i)]
      simp
  · change ∀ i j : Option (I ⊕ I),
      i.elim (l.elim false w) (Sum.elim (fun k => u k ^^ v k) v) ≠ y i →
      j.elim (l.elim false w) (Sum.elim (fun k => u k ^^ v k) v) ≠ y j → i = j
    rw [hl]
    exact hv

/-- The second group has one spare read per output. In the next round these positions
become fixed and a new pair of flexible positions is created for each of them. -/
private theorem splitCover (b : ℕ) :
    ∃ (S R I : Type) (_ : Fintype S) (_ : Fintype R) (_ : Fintype I)
      (f : (S → Bool) → R → Bool) (g : (S → Bool) → I → Bool),
      Fintype.card I + 1 = 2 ^ b ∧ Fintype.card S + 3 * (b + 1) = 3 * 2 ^ b ∧
      Fintype.card R + Fintype.card I = Fintype.card S + b ∧ Covers f g ∧
      (∀ i, ∃ p q r : Option S, ∀ x, f x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ i, ∃ p q : Option S, ∀ x, g x i = (p.elim false x ^^ q.elim false x) := by
  induction b with
  | zero =>
    refine ⟨Empty, Empty, Empty, inferInstance, inferInstance, inferInstance,
      fun _ => Empty.elim, fun _ => Empty.elim, by simp, by simp, by simp, ?_,
      fun i => i.elim, fun i => i.elim⟩
    exact fun _ _ => ⟨Empty.elim, funext fun i => i.elim, fun i => i.elim⟩
  | succ b ih =>
    obtain ⟨S, R, I, hS, hR, hI, f, g, hi, hs, hr, h, hf, hg⟩ := ih
    obtain ⟨p, l, hstep⟩ := covers_step h
    refine ⟨Seed S I, R ⊕ I ⊕ I, Option (I ⊕ I), inferInstance, inferInstance, inferInstance,
      fixedPart f g p, freePart l, ?_, ?_, ?_, hstep, ?_, ?_⟩
    · simp only [Fintype.card_option, Fintype.card_sum, pow_succ]
      omega
    · simp only [Seed, Fintype.card_sum, pow_succ]
      omega
    · simp only [Seed, Fintype.card_sum, Fintype.card_option]
      omega
    · rintro (j | (i | i))
      · obtain ⟨a, b, c, ha⟩ := hf j
        refine ⟨a.map .inl, b.map .inl, c.map .inl, fun x => ?_⟩
        simpa [fixedPart, Option.elim_map] using ha (x ∘ Sum.inl)
      · obtain ⟨a, b, ha⟩ := hg i
        refine ⟨a.map .inl, b.map .inl, some (.inr (.inl i)), fun x => ?_⟩
        simp [fixedPart, ha, Option.elim_map]
      · refine ⟨some (.inr (.inr (.inl i))), some (.inr (.inr (.inr i))),
          (p i).map (fun j => .inr (.inr (.inr j))), fun x => ?_⟩
        rw [Option.elim_map]
        rfl
    · rintro (_ | (i | i))
      · refine ⟨l.map (fun j => .inr (.inr (.inr j))), none, fun x => ?_⟩
        simp [freePart, Option.elim_map, Function.comp_def]
      · exact ⟨some (.inr (.inl i)), some (.inr (.inr (.inl i))), fun _ => rfl⟩
      · exact ⟨some (.inr (.inr (.inl i))), none, fun _ => by simp [freePart]⟩

/-- One block saves exactly one bit per round. -/
private theorem oneBlock (b : ℕ) :
    ∃ (S J : Type) (_ : Fintype S) (_ : Fintype J) (E : (S → Bool) → J → Bool),
      Fintype.card S + 3 * (b + 1) = 3 * 2 ^ b ∧ Fintype.card J = Fintype.card S + b ∧
      (∀ i, ∃ p q r : Option S, ∀ x, E x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ y : J → Bool, ∃ x, ∀ i j, E x i ≠ y i → E x j ≠ y j → i = j := by
  obtain ⟨S, R, I, hS, hR, hI, f, g, _, hs, hr, h, hf, hg⟩ := splitCover b
  refine ⟨S, R ⊕ I, hS, inferInstance, fun x => Sum.elim (f x) (g x),
    hs, (Fintype.card_sum.trans hr), ?_, fun y => ?_⟩
  · rintro (i | i)
    · exact hf i
    · obtain ⟨p, q, hp⟩ := hg i
      exact ⟨p, q, none, fun x => by simp [hp]⟩
  · obtain ⟨x, hx, hy⟩ := h (y ∘ Sum.inl) (y ∘ Sum.inr)
    refine ⟨x, ?_⟩
    rintro (i | i) (j | j) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hx, Function.comp_apply, ne_eq, not_true_eq_false,
        false_implies, implies_true, Sum.inr.injEq]
    exact hy i j

/-- Independent blocks with identity coordinates for any surplus seed. Disagreements
inject into the block indices, including when there are no blocks. -/
private theorem manyBlocks (a b t : ℕ) (h : t * (3 * (2 ^ b - (b + 1))) ≤ a) :
    ∃ (S J : Type) (_ : Fintype S) (_ : Fintype J) (E : (S → Bool) → J → Bool),
      Fintype.card S = a ∧ Fintype.card J = a + t * b ∧
      (∀ i, ∃ p q r : Option S, ∀ x, E x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ y, ∃ x, hammingDist (E x) y ≤ t := by
  classical
  obtain ⟨S, J, hS, hJ, E, hs, hj, reads, cover⟩ := oneBlock b
  have hs' : Fintype.card S = 3 * (2 ^ b - (b + 1)) := by omega
  rw [← hs'] at h
  let A := Fin (a - t * Fintype.card S)
  let F : (A ⊕ Fin t × S → Bool) → A ⊕ Fin t × J → Bool :=
    fun x => Sum.elim (x ∘ Sum.inl) (fun ij => E (fun s => x (.inr (ij.1, s))) ij.2)
  refine ⟨A ⊕ Fin t × S, A ⊕ Fin t × J, inferInstance, inferInstance, F, ?_, ?_, ?_, ?_⟩
  · simp [A, Nat.sub_add_cancel h]
  · simp only [A, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hj, Nat.mul_add]
    omega
  · rintro (i | ⟨i, j⟩)
    · exact ⟨some (.inl i), none, none, fun _ => by simp [F]⟩
    · obtain ⟨p, q, r, hp⟩ := reads j
      let e : S → A ⊕ Fin t × S := fun s => .inr (i, s)
      refine ⟨p.map e, q.map e, r.map e, fun x => ?_⟩
      simpa [F, e, Option.elim_map, Function.comp_def] using hp (x ∘ e)
  · intro y
    choose w hw using fun i : Fin t => cover fun j => y (.inr (i, j))
    let x := Sum.elim (y ∘ Sum.inl) (fun ks : Fin t × S => w ks.1 ks.2)
    let label : A ⊕ Fin t × J → Option (Fin t) :=
      Sum.elim (fun _ => none) (fun ij => some ij.1)
    have bad (i) (hi : i ∈ univ.filter fun j => F x j ≠ y j) :
        ∃ k j, i = Sum.inr (k, j) ∧ E (w k) j ≠ y (.inr (k, j)) := by
      rcases i with i | ⟨k, j⟩
      · exact ((mem_filter.mp hi).2 rfl).elim
      · exact ⟨k, j, rfl, (mem_filter.mp hi).2⟩
    refine ⟨x, ?_⟩
    have bound : #(univ.image (some : Fin t → Option (Fin t))) ≤ t :=
      card_image_le.trans (by simp)
    refine le_trans (card_le_card_of_injOn label ?_ ?_) bound
    · intro i hi
      obtain ⟨k, j, rfl, _⟩ := bad i hi
      exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
    · intro i hi i' hi' heq
      obtain ⟨k, j, rfl, hj⟩ := bad i hi
      obtain ⟨k', j', rfl, hj'⟩ := bad i' hi'
      have hkk : k = k' := Option.some.inj heq
      subst k'
      rw [hw k j j' hj hj']

/-- A fixed three-read XOR map whose radius-`t` neighborhood contains at least
`2 ^ (card α + t * b)` distinct words. In particular it reaches outside every smaller
forbidden set up to `t` changes. The first inequality pays for the blocks, the second
leaves room for all the active coordinates. The absent address contributes zero. -/
theorem exists_threeProbe_near_missing {α β : Type} [Fintype α] [Fintype β]
    (b t : ℕ) (hseed : t * (3 * (2 ^ b - (b + 1))) ≤ Fintype.card α)
    (hspace : Fintype.card α + t * b ≤ Fintype.card β) :
    ∃ F : (α → Bool) → β → Bool,
      (∀ i, ∃ p q r : Option α, ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ B : Finset (β → Bool), #B < 2 ^ (Fintype.card α + t * b) →
        ∃ x y, y ∉ B ∧ hammingDist (F x) y ≤ t := by
  classical
  obtain ⟨S, J, hS, hJ, E, hs, hj, reads, cover⟩ := manyBlocks _ b t hseed
  let e := Fintype.equivOfCardEq hs
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le (hj.le.trans hspace)
  let pad : (J → Bool) → β → Bool := fun y => Function.extend u y (fun _ => false)
  have hit (y : J → Bool) (i : J) : pad y (u i) = y i := u.injective.extend_apply _ _ _
  have padInj : Injective pad := fun x y h => funext fun j =>
    (hit x j).symm.trans ((congrFun h _).trans (hit y j))
  refine ⟨fun x => pad (E (x ∘ e)), ?_, fun B hB => ?_⟩
  · intro i
    by_cases hi : ∃ j, u j = i
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨p, q, r, hp⟩ := reads j
      refine ⟨p.map e, q.map e, r.map e, fun x => ?_⟩
      simp only [hit, hp, Option.elim_map]
    · exact ⟨none, none, none, fun _ => Function.extend_apply' _ _ _ hi⟩
  have notall : ¬∀ y, pad y ∈ B := by
    intro hall
    have hsub : univ.image pad ⊆ B := image_subset_iff.mpr fun y _ => hall y
    have : #(univ.image pad) ≤ #B := card_le_card hsub
    rw [card_image_of_injective _ padInj, card_univ, Fintype.card_fun,
      Fintype.card_bool, hj] at this
    exact hB.not_ge this
  obtain ⟨y, hy⟩ := not_forall.mp notall
  obtain ⟨x, hx⟩ := cover y
  refine ⟨x ∘ e.symm, pad y, hy, ?_⟩
  have he : (x ∘ e.symm) ∘ e = x := funext fun i => by simp
  simp only [he]
  have hsub : univ.filter (fun i => pad (E x) i ≠ pad y i) ⊆
      (univ.filter fun j => E x j ≠ y j).image u := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    by_cases hu : ∃ j, u j = i
    · obtain ⟨j, rfl⟩ := hu
      rw [hit, hit] at hne
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩
    · exact (hne (by simp [pad, Function.extend_apply', hu])).elim
  exact (card_le_card hsub).trans (card_image_le.trans hx)

end Cslib.BitString
