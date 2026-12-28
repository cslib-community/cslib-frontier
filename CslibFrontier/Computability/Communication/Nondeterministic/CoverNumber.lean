/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Cover numbers

The *`z`-cover number* `Nondeterministic.coverNumber z R A B` of a relation
`R : X → Y → Bool → Prop` on `A × B` is the least number of rectangles in a `z`-cover of `R` on
`A × B` (`Nondeterministic.IsCover`), or `⊤` if there is none. For a function `f : X → Y → Bool`,
`Nondeterministic.coverNumberFun z f A B` is the cover number of the relation `f x y = b`; on all of
`X × Y` this is `C^z(f)` of [Kushilevitz and Nisan, Definition 2.1(4), p. 17][KushilevitzNisan1997],
and for `z = true` it is the *rectangle covering bound* of the Boolean matrix `f`
[FioriniMassarPokuttaTiwaryDeWolf2015, footnote 2].

Nondeterministic communication complexity is the base-`2` logarithm of the cover number, rounded up:
`ecomplexity z R A B ≤ k` exactly when `coverNumber z R A B ≤ 2 ^ k`
(`Nondeterministic.ecomplexity_le_iff_coverNumber_le`), so
`ecomplexity z R A B = ⌈log₂ (coverNumber z R A B)⌉` when the cover number is finite
(`Nondeterministic.ecomplexity_eq_clog_coverNumber`). A fooling set bounds the cover number from
below by its size (`Nondeterministic.card_le_coverNumberFun_of_isFoolingSet`), not only its
complexity by the logarithm of its size.

## Main definitions

* `Cslib.Communication.Nondeterministic.coverNumber`,
  `Cslib.Communication.Nondeterministic.coverNumberFun`: the least number of rectangles in a cover.

## Main results

* `Cslib.Communication.Nondeterministic.IsCover.coverNumber_le`,
  `Cslib.Communication.Nondeterministic.coverNumber_le_iff`,
  `Cslib.Communication.Nondeterministic.le_coverNumber_iff`: bounds through covers.
* `Cslib.Communication.Nondeterministic.hasCover_iff_coverNumber_le`,
  `Cslib.Communication.Nondeterministic.ecomplexity_le_iff_coverNumber_le`,
  `Cslib.Communication.Nondeterministic.ecomplexity_le_clog`,
  `Cslib.Communication.Nondeterministic.ecomplexity_eq_clog_coverNumber`: nondeterministic
  complexity is `⌈log₂⌉` of the cover number.
* `Cslib.Communication.Nondeterministic.card_le_coverNumberFun_of_isFoolingSet`: the fooling-set
  bound on cover numbers.
* `Cslib.Communication.Nondeterministic.clog_card_le_coverNumberFun_ne`: nondeterministic
  cover-number lower bound `⌈log₂ |X|⌉ ≤ C¹(NE_X)` for non-equality on a finite type `X`.
* `Cslib.Communication.Nondeterministic.isCover_of_rectangularFibers`,
  `Cslib.Communication.Nondeterministic.coverNumber_le_encard_of_rectangularFibers`,
  `Cslib.Communication.Nondeterministic.coverNumberFun_le_card_of_rectangularFibers`: cover bounds
  from feasible-state families with rectangular fibers.

## References

* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 1
-/

public section

namespace Cslib.Communication

namespace Nondeterministic

variable {X Y : Type*}

/-- The `z`-cover number of `R` on `A × B`: the least number of rectangles in a `z`-cover of `R` on
`A × B`, or `⊤` if there is none. -/
noncomputable def coverNumber (z : Bool) (R : X → Y → Bool → Prop) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsCover z R A B C}, (r.val : ℕ∞)

/-- The `z`-cover number of `f` on `A × B`: `coverNumber` of the relation `f x y = b`. For
`z = true` on all of `X × Y` this is the rectangle covering bound of the Boolean matrix `f`. -/
@[expose] noncomputable def coverNumberFun (z : Bool) (f : X → Y → Bool) (A : Set X) (B : Set Y) :
    ℕ∞ :=
  coverNumber z (fun x y b => f x y = b) A B

variable {R : X → Y → Bool → Prop} {f : X → Y → Bool} {z : Bool} {A : Set X} {B : Set Y}
  {κ κ' : Type*}

/-- A cover can be reindexed along an embedding of index types, using empty rectangles for the new
indices. -/
theorem IsCover.of_embedding {C : κ → Set X × Set Y} (hC : IsCover z R A B C) (e : κ ↪ κ') :
    IsCover z R A B (Function.extend e C fun _ => (∅, ∅)) := by
  obtain ⟨hmem, hcov⟩ := hC
  refine ⟨fun w' x hx hxC y hy hyC => ?_, fun x hx y hy hR => ?_⟩
  · by_cases hw' : ∃ w, e w = w'
    · obtain ⟨w, rfl⟩ := hw'
      rw [e.injective.extend_apply] at hxC hyC
      exact hmem w x hx hxC y hy hyC
    · rw [Function.extend_apply' _ _ _ hw'] at hxC
      exact absurd hxC (Set.notMem_empty x)
  · obtain ⟨w, hw⟩ := hcov x hx y hy hR
    exact ⟨e w, by rwa [e.injective.extend_apply]⟩

/-- A cover by rectangles indexed by a finite type `κ` bounds the cover number by `|κ|`. -/
theorem IsCover.coverNumber_le [Fintype κ] {C : κ → Set X × Set Y} (hC : IsCover z R A B C) :
    coverNumber z R A B ≤ Fintype.card κ := by
  classical
  exact ENat.iInf_subtype_natCast_le (d := id)
    ⟨_, hC.of_embedding (Fintype.equivFin κ).toEmbedding⟩

/-- Lower bounds on the cover number are lower bounds on the size of every cover. -/
theorem le_coverNumber_iff {c : ℕ∞} :
    c ≤ coverNumber z R A B ↔ ∀ r (C : Fin r → Set X × Set Y), IsCover z R A B C → c ≤ r :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h r C hC => h r ⟨C, hC⟩, fun h r ⟨C, hC⟩ => h r C hC⟩

/-- `R` has `z`-cover number at most `r` exactly when it has a `z`-cover by `r` rectangles. -/
theorem coverNumber_le_iff {r : ℕ} :
    coverNumber z R A B ≤ r ↔ ∃ C : Fin r → Set X × Set Y, IsCover z R A B C := by
  classical
  exact (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, ⟨C, hC⟩, hsr⟩ => ⟨_, hC.of_embedding (Fin.castLEEmb hsr)⟩,
      fun ⟨C, hC⟩ => ⟨r, ⟨C, hC⟩, le_rfl⟩⟩

/-- A cover by `2 ^ k` rectangles indexed by `k`-bit guesses is a cover by at most `2 ^ k`
rectangles. -/
theorem hasCover_iff_coverNumber_le {k : ℕ} :
    HasCover z R A B k ↔ coverNumber z R A B ≤ (2 ^ k : ℕ) := by
  rw [coverNumber_le_iff]
  refine ⟨fun ⟨C, hC⟩ => ⟨C ∘ (BitString.equivFin k).symm, ?_⟩,
    fun ⟨C, hC⟩ => ⟨C ∘ BitString.equivFin k, ?_⟩⟩
  · obtain ⟨hmem, hcov⟩ := hC
    refine ⟨fun w => hmem _, fun x hx y hy hR => ?_⟩
    obtain ⟨w, hw⟩ := hcov x hx y hy hR
    exact ⟨BitString.equivFin k w, by simpa using hw⟩
  · obtain ⟨hmem, hcov⟩ := hC
    refine ⟨fun w => hmem _, fun x hx y hy hR => ?_⟩
    obtain ⟨w, hw⟩ := hcov x hx y hy hR
    exact ⟨(BitString.equivFin k).symm w, by simpa using hw⟩

/-- Nondeterministic complexity is at most `k` exactly when the cover number is at most `2 ^ k`. -/
theorem ecomplexity_le_iff_coverNumber_le {k : ℕ} :
    ecomplexity z R A B ≤ k ↔ coverNumber z R A B ≤ (2 ^ k : ℕ) :=
  ecomplexity_le_iff.trans hasCover_iff_coverNumber_le

/-- A cover by at most `r` rectangles bounds the nondeterministic complexity by `⌈log₂ r⌉`. -/
theorem ecomplexity_le_clog {r : ℕ} (h : coverNumber z R A B ≤ r) :
    ecomplexity z R A B ≤ Nat.clog 2 r :=
  ecomplexity_le_iff_coverNumber_le.2 <| h.trans <| by exact_mod_cast Nat.le_pow_clog one_lt_two r

/-- **Nondeterministic complexity is `⌈log₂⌉` of the cover number**, when the cover number is
finite. -/
theorem ecomplexity_eq_clog_coverNumber {r : ℕ} (h : coverNumber z R A B = r) :
    ecomplexity z R A B = Nat.clog 2 r := by
  refine le_antisymm (ecomplexity_le_clog h.le) (le_ecomplexity_iff.2 fun k hk => ?_)
  rw [hasCover_iff_coverNumber_le, h, Nat.cast_le] at hk
  exact_mod_cast Nat.clog_le_of_le_pow hk

/-- The nondeterministic complexity is infinite exactly when the cover number is. -/
theorem ecomplexity_eq_top_iff_coverNumber_eq_top :
    ecomplexity z R A B = ⊤ ↔ coverNumber z R A B = ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hne
    exact ENat.natCast_ne_top _ <| top_le_iff.1 <| h ▸ ecomplexity_le_clog hr.symm.le
  · by_contra hne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    exact ENat.natCast_ne_top _ <| top_le_iff.1 <|
      h ▸ ecomplexity_le_iff_coverNumber_le.1 hk.symm.le

/-- `IsCover.coverNumber_le` for functions. -/
theorem IsCover.coverNumberFun_le [Fintype κ] {C : κ → Set X × Set Y}
    (hC : IsCover z (fun x y b => f x y = b) A B C) :
    coverNumberFun z f A B ≤ Fintype.card κ :=
  hC.coverNumber_le

/-- `le_coverNumber_iff` for functions. -/
theorem le_coverNumberFun_iff {c : ℕ∞} :
    c ≤ coverNumberFun z f A B ↔
      ∀ r (C : Fin r → Set X × Set Y), IsCover z (fun x y b => f x y = b) A B C → c ≤ r :=
  le_coverNumber_iff

/-- `coverNumber_le_iff` for functions. -/
theorem coverNumberFun_le_iff {r : ℕ} :
    coverNumberFun z f A B ≤ r ↔
      ∃ C : Fin r → Set X × Set Y, IsCover z (fun x y b => f x y = b) A B C :=
  coverNumber_le_iff

/-- **The fooling-set bound on cover numbers.** A fooling set for `f` with value `z` inside `A × B`
has at most as many pairs as a `z`-cover of `f` on `A × B` has rectangles. -/
theorem card_le_coverNumberFun_of_isFoolingSet {S : Finset (X × Y)} (hS : IsFoolingSet f z S)
    (hSAB : ∀ q ∈ S, q.1 ∈ A ∧ q.2 ∈ B) :
    (S.card : ℕ∞) ≤ coverNumberFun z f A B :=
  le_coverNumberFun_iff.2 fun r _ hC => by
    simpa using (Nat.cast_le (α := ℕ∞)).2 (hC.card_le hS hSAB)

/-- **Nondeterministic cover-number lower bound for non-equality** (`⌈log₂ |X|⌉ ≤ C¹(NE_X)`):
any `true`-cover of `decide (x ≠ y)` on a finite type `X` has at least `⌈log₂ |X|⌉` rectangles,
since the `r`-bit signature `x ↦ (i ↦ decide (x ∈ (C i).1))` is injective on `X`. -/
theorem clog_card_le_coverNumberFun_ne [Fintype X] [DecidableEq X] :
    (Nat.clog 2 (Fintype.card X) : ℕ∞) ≤
      coverNumberFun true (fun x y : X => decide (x ≠ y)) Set.univ Set.univ := by
  classical
  refine le_coverNumberFun_iff.mpr fun r C hC => Nat.cast_le.mpr ?_
  obtain ⟨hmono, hcov⟩ := isCover_fun_iff.mp hC
  let sig (x : X) : BitString r := fun i => decide (x ∈ (C i).1)
  have hinj : Function.Injective sig := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hxC, hyC⟩ := hcov x (Set.mem_univ _) y (Set.mem_univ _) (decide_eq_true hne)
    have hnot : y ∉ (C i).1 := fun hy1 => by
      have hbad := hmono i y (Set.mem_univ _) hy1 y (Set.mem_univ _) hyC
      simp at hbad
    have hi := congrFun hxy i
    simp only [sig, hxC, hnot, decide_true, decide_false] at hi
    exact Bool.noConfusion hi
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact Nat.clog_le_of_le_pow hcard

/-- **Feasible-state cover from rectangular fibers.** If every state `s : S` has a rectangular
feasibility fiber on `A × B` (closed under splicing), every feasible state witnesses `R x y z`,
and every pair of `A × B` where `!z` is unacceptable has a feasible state, then the realized
states `{s : S | ∃ x ∈ A, ∃ y ∈ B, Feas x y s}` index a `z`-cover of `R` on `A × B`. Multiple
witnesses sharing the same state collapse into one rectangle. -/
theorem isCover_of_rectangularFibers {S : Type*} (Feas : X → Y → S → Prop)
    (hsplice : ∀ s, ∀ x₁ ∈ A, ∀ y₁ ∈ B, ∀ x₂ ∈ A, ∀ y₂ ∈ B,
      Feas x₁ y₁ s → Feas x₂ y₂ s → Feas x₁ y₂ s)
    (hsound : ∀ x ∈ A, ∀ y ∈ B, (∃ s, Feas x y s) → R x y z)
    (hcomplete : ∀ x ∈ A, ∀ y ∈ B, ¬R x y (!z) → ∃ s, Feas x y s) :
    IsCover z R A B fun s : ({s : S | ∃ x ∈ A, ∃ y ∈ B, Feas x y s} : Set S) =>
      ({x ∈ A | ∃ y ∈ B, Feas x y s.val}, {y ∈ B | ∃ x ∈ A, Feas x y s.val}) :=
  ⟨fun s x hxA ⟨_, y₁, hy₁B, h₁⟩ y hyB ⟨_, x₂, hx₂A, h₂⟩ =>
      hsound x hxA y hyB ⟨s.val, hsplice s.val x hxA y₁ hy₁B x₂ hx₂A y hyB h₁ h₂⟩,
    fun x hxA y hyB hR =>
      let ⟨s, hs⟩ := hcomplete x hxA y hyB hR
      ⟨⟨s, x, hxA, y, hyB, hs⟩, ⟨hxA, y, hyB, hs⟩, ⟨hyB, x, hxA, hs⟩⟩⟩

/-- **Rectangular-fiber cover bound by realized states.** Under the rectangular-fiber hypotheses
of `isCover_of_rectangularFibers`, `coverNumber z R A B` is at most the extended cardinality
(`Set.encard`) of the realized states `{s : S | ∃ x ∈ A, ∃ y ∈ B, Feas x y s}`, with no
finiteness assumption on the ambient state type `S`. -/
theorem coverNumber_le_encard_of_rectangularFibers {S : Type*} (Feas : X → Y → S → Prop)
    (hsplice : ∀ s, ∀ x₁ ∈ A, ∀ y₁ ∈ B, ∀ x₂ ∈ A, ∀ y₂ ∈ B,
      Feas x₁ y₁ s → Feas x₂ y₂ s → Feas x₁ y₂ s)
    (hsound : ∀ x ∈ A, ∀ y ∈ B, (∃ s, Feas x y s) → R x y z)
    (hcomplete : ∀ x ∈ A, ∀ y ∈ B, ¬R x y (!z) → ∃ s, Feas x y s) :
    coverNumber z R A B ≤ {s : S | ∃ x ∈ A, ∃ y ∈ B, Feas x y s}.encard := by
  by_cases hfin : {s : S | ∃ x ∈ A, ∃ y ∈ B, Feas x y s}.Finite
  · have := hfin.fintype
    simpa only [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] using
      (isCover_of_rectangularFibers Feas hsplice hsound hcomplete).coverNumber_le
  · rw [Set.encard_eq_top_iff.mpr hfin]
    exact le_top

/-- **Rectangular-fiber cover bound for a Boolean function over a finite state space `S`.**
If `f x y = z ↔ ∃ s : S, Feas x y s` on `A × B` and every state's feasibility fiber is a
rectangle on `A × B`, then `coverNumberFun z f A B ≤ Fintype.card S`. A singleton state type
(such as assignments to an empty crossing-wire tuple) gives cover number at most `1`, and
multiple witnesses with the same state count once. -/
theorem coverNumberFun_le_card_of_rectangularFibers {S : Type*} [Fintype S]
    (Feas : X → Y → S → Prop)
    (hrect : ∀ s, ∃ (U : Set X) (V : Set Y), ∀ x ∈ A, ∀ y ∈ B, Feas x y s ↔ x ∈ U ∧ y ∈ V)
    (hiff : ∀ x ∈ A, ∀ y ∈ B, f x y = z ↔ ∃ s, Feas x y s) :
    coverNumberFun z f A B ≤ Fintype.card S := by
  refine (coverNumber_le_encard_of_rectangularFibers Feas
    (fun s x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h₁ h₂ =>
      let ⟨U, V, huv⟩ := hrect s
      (huv x₁ hx₁ y₂ hy₂).2 ⟨((huv x₁ hx₁ y₁ hy₁).1 h₁).1, ((huv x₂ hx₂ y₂ hy₂).1 h₂).2⟩)
    (fun x hx y hy hs => (hiff x hx y hy).2 hs)
    (fun x hx y hy hne => (hiff x hx y hy).1 (by simpa [Bool.eq_not] using hne))).trans ?_
  exact (Set.encard_le_encard (Set.subset_univ _)).trans_eq (by simp)

end Nondeterministic

end Cslib.Communication
