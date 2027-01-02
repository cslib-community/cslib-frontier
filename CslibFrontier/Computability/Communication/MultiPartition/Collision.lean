/-
Copyright (c) 2027 James W. E. Kavanagh, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James W. E. Kavanagh, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.MultiPartition
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Collisions of separated words in rectangles with varying partitions

Identify a word `x : ι → Bool` on `D = |ι|` positions with the unit vector with entries
`(-1) ^ xᵢ / √D`. The inner product of two such vectors is the *correlation*
`(D - 2 d(x, y)) / D`, where `d` is the Hamming distance. A family of words is *separated*
(`MultiPartition.IsSeparated`) when distinct members have correlation at most `1 / 64` in absolute
value.

**The collision lemma** [Kavanagh, Lemma 2][Kavanagh2026Readers]. Let a separated family `X`
lie in a set `A` of words. Assign each member of `X` to one of `w` classes, each with its own set of
positions `S` such that `S` and its complement both have at least `D / 4` elements, and suppose
that for two members `x, y` of the same class the word that copies `x` on `S` and `y` elsewhere lies
in `A`. Then `|X| ^ 2 ≤ 882 w |A|`
(`MultiPartition.sq_card_le_of_forall_piecewise_mem`).

The proof counts, for each word `z` of `A`, the ordered pairs of the same class whose hybrid is
`z`, across all classes at once. Few words of a separated family correlate well with a vector of
norm at most one: at most `21` reach correlation `1 / 4`, by Cauchy–Schwarz against their sum. One
of the two sources of `z` is among the `21` words that correlate well with `z`. Knowing it and its
role fixes the class, hence the side on which the other source agrees with `z`, and the other
source is among the `21` words that correlate well with `z` restricted to that side. So each `z`
arises from at most `2 · 21 ^ 2 = 882` pairs, and Cauchy–Schwarz over the class sizes gives the
bound. Bounding each class separately would only give `w ≥ |X| / √(882 |A|)`.

A family of `w` balanced rectangles inside `A` that together contain `X` induces such an
assignment, whatever their partitions and even when they overlap
(`MultiPartition.sq_card_le_of_isBalancedRectangle`); the balance of
`MultiPartition.IsBalanced` (a third on each side) is stronger than the quarter needed here.

The proofs adapt the modules `Research.Crossing`, `Research.HybridList` and `Research.HybridCover`
of the source's Lean verification package (commit `d91e755a9035025c6e59170a80fc57663a7dd5cd`,
Apache License 2.0; see `NOTICE`), restated for Frontier's words, Hamming distance and rectangles.

## Main definitions

* `Cslib.Communication.MultiPartition.IsSeparated`: pairwise correlation at most `1 / 64`.

## Main results

* `Cslib.Communication.MultiPartition.sq_card_le_of_forall_piecewise_mem`: the collision lemma for
  an assignment to classes with quarter-balanced cuts.
* `Cslib.Communication.MultiPartition.sq_card_le_of_isBalancedRectangle`: the collision lemma for
  balanced rectangles.

## References

* [J. W. E. Kavanagh, *Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic
  Branching Programs*][Kavanagh2026Readers]
-/

public section

namespace Cslib.Communication.MultiPartition

open Finset Fintype

variable {ι X : Type*} [Fintype ι]

/-- A family of words is **separated** when any two distinct members have correlation at most
`1 / 64` in absolute value: `64 |D - 2 d(x, y)| ≤ D`, where `D` is the number of positions and `d`
the Hamming distance [Kavanagh, Section 2][Kavanagh2026Readers]. -/
@[expose] def IsSeparated (v : X → ι → Bool) : Prop :=
  ∀ x y, x ≠ y → 64 * |(card ι : ℤ) - 2 * hammingDist (v x) (v y)| ≤ card ι

/-! ### Signs and correlations

A bit is the sign `± 8`, so that correlations at the thresholds `1 / 64`, `1 / 4` and `1` are
integers. -/

/-- The sign `8` or `-8` of a bit. -/
private def sign (b : Bool) : ℤ := if b then 8 else -8

/-- The correlation of two words, scaled by `64 D`. -/
private def dot (x y : ι → Bool) : ℤ := ∑ i, sign (x i) * sign (y i)

private theorem dot_eq (x y : ι → Bool) :
    dot x y = 64 * ((card ι : ℤ) - 2 * hammingDist x y) := by
  classical
  have h (i : ι) : sign (x i) * sign (y i) = 64 - 128 * (if x i ≠ y i then 1 else 0) := by
    cases x i <;> cases y i <;> decide
  simp only [dot, h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, hammingDist,
    nsmul_eq_mul]
  ring

private theorem IsSeparated.dot_le {v : X → ι → Bool} (h : IsSeparated v) {x y : X}
    (hxy : x ≠ y) : -(card ι : ℤ) ≤ dot (v x) (v y) ∧ dot (v x) (v y) ≤ card ι := by
  rw [dot_eq]
  exact abs_le.mp ((abs_mul (64 : ℤ) _).trans_le (by simpa using h x y hxy))

/-! ### Counting pairs -/

/-- Cauchy–Schwarz over the classes of `code`: if every pair in a class is the image of some
`a : A` under `left` and `right`, then `|X| ^ 2 ≤ |T| |A|`. -/
private theorem pairs {T A : Type*} [Fintype X] [Fintype T] [Fintype A]
    (code : X → T) (left right : A → X)
    (mix : ∀ x y, code x = code y → ∃ a, left a = x ∧ right a = y) :
    card X ^ 2 ≤ card T * card A := by
  classical
  let F := fun t => {x // code x = t}
  let P := Σ t, F t × F t
  have existsPair (p : P) : ∃ a, left a = p.2.1.val ∧ right a = p.2.2.val :=
    mix _ _ (p.2.1.property.trans p.2.2.property.symm)
  choose f hf using existsPair
  have inj : Function.Injective f := by
    rintro ⟨t, ⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨u, ⟨z, hz⟩, ⟨w, hw⟩⟩ eq
    have h1 := hf ⟨t, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have h2 := hf ⟨u, ⟨z, hz⟩, ⟨w, hw⟩⟩
    have ex : x = z := h1.1.symm.trans ((congrArg left eq).trans h2.1)
    have ey : y = w := h1.2.symm.trans ((congrArg right eq).trans h2.2)
    subst z w
    obtain rfl : t = u := hx.symm.trans hz
    rfl
  have bound : (∑ t, card (F t) ^ 2) ≤ card A := by
    simpa only [P, Fintype.card_sigma, Fintype.card_prod, pow_two] using card_le_of_injective f inj
  have sum : (∑ t, card (F t)) = card X := by
    rw [← Fintype.card_sigma]
    exact card_congr (Equiv.sigmaFiberEquiv code)
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : T => 1 : T → ℕ) (fun t => card (F t))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sum] at cs
  exact cs.trans (Nat.mul_le_mul_left _ bound)

/-- Pairs through short lists: if every pair `x, y` of a class has an `a : A` and positions in two
lists of lengths `l` and `k`, the second list chosen from the class and the role of the first
entry, that name `x` and `y`, then `|X| ^ 2 ≤ |T| |A| 2 l k`. -/
private theorem local_lists {T A : Type*} [Fintype X] [Fintype T] [Fintype A]
    (code : X → T) (l k : ℕ) (near : A → Fin l → X) (other : A → T → Bool → Fin k → X)
    (mix : ∀ x y, code x = code y → ∃ a i j,
      (near a i = x ∧ other a (code x) false j = y) ∨
      (near a i = y ∧ other a (code y) true j = x)) :
    card X ^ 2 ≤ card T * (card A * (2 * (l * k))) := by
  let out (p : A × Bool × Fin l × Fin k) := other p.1 (code (near p.1 p.2.2.1)) p.2.1 p.2.2.2
  let left := fun p : A × Bool × Fin l × Fin k => if p.2.1 then out p else near p.1 p.2.2.1
  let right := fun p : A × Bool × Fin l × Fin k => if p.2.1 then near p.1 p.2.2.1 else out p
  have hit : ∀ x y, code x = code y → ∃ p, left p = x ∧ right p = y := by
    intro x y eq
    obtain ⟨a, i, j, h⟩ := mix x y eq
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨(a, false, i, j), hx, by simpa [right, out, hx] using hy⟩
    · exact ⟨(a, true, i, j), by simpa [left, out, hy] using hx, hy⟩
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
    pairs code left right hit

/-- A list of sign vectors with large inner product `a` against a vector `w` of squared norm at
most `d` is short when distinct vectors have inner product at most `b`. -/
private theorem list_energy {I : Type*} [Fintype I] [Fintype X]
    (v : X → I → ℤ) (w : I → ℤ) (a b d : ℤ) (pos : 0 ≤ a) (mass : ∑ i, w i ^ 2 ≤ d)
    (hit : ∀ x, a ≤ ∑ i, w i * v x i) (diag : ∀ x, ∑ i, v x i * v x i ≤ d + b)
    (sep : ∀ x y, x ≠ y → ∑ i, v x i * v y i ≤ b) :
    ((card X : ℤ) * a) ^ 2 ≤ d * ((card X : ℤ) * (d + card X * b)) := by
  classical
  let u := fun i => ∑ x, v x i
  have lo : (card X : ℤ) * a ≤ ∑ i, w i * u i := by
    simp only [u, mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun x _ => hit x)
  have row (x : X) : ∑ y, ∑ i, v x i * v y i ≤ d + card X * b := by
    calc
      _ ≤ ∑ y, ((if x = y then d else 0) + b) := by
        refine sum_le_sum fun y _ => ?_
        by_cases h : x = y
        · subst y; simpa using diag x
        · simpa [h] using sep x y h
      _ = _ := by simp [sum_add_distrib]
  have hi : ∑ i, u i ^ 2 ≤ (card X : ℤ) * (d + card X * b) := by
    simp only [u, sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => (sum_comm (s := univ) (t := univ)
        (f := fun i y => v x i * v y i)).trans_le (row x))
  have nonneg : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact (pow_le_pow_left₀ (mul_nonneg (Int.natCast_nonneg _) pos) lo 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ w u).trans
      (mul_le_mul mass hi (sum_nonneg fun _ _ => sq_nonneg _) (nonneg.trans mass)))

/-- At most `21` members of a separated family have correlation at least `1 / 4` with a vector of
norm at most one. -/
private theorem short_list [Finite X] [Nonempty X] (d : 0 < (card ι : ℤ)) {v : X → ι → Bool}
    (hsep : IsSeparated v) (w : ι → ℤ) (mass : ∀ i, w i ^ 2 ≤ 64) :
    ∃ f : Fin 21 → X, ∀ x, 16 * (card ι : ℤ) ≤ ∑ i, w i * sign (v x i) → ∃ j, f j = x := by
  classical
  have := Fintype.ofFinite X
  let P := fun x => 16 * (card ι : ℤ) ≤ ∑ i, w i * sign (v x i)
  have energy := list_energy (X := {x // P x}) (fun x i => sign (v x.val i)) w (16 * card ι)
    (card ι) (64 * card ι) (by omega)
    (by simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => mass i))
    (fun x => x.property)
    (by
      intro x
      have e (i : ι) : sign (v x.val i) * sign (v x.val i) = 64 := by
        cases v x.val i <;> decide
      simp only [e, sum_const, card_univ, nsmul_eq_mul]
      linarith)
    (fun x y h => (hsep.dot_le (fun e => h (Subtype.ext e))).2)
  have size : card {x // P x} ≤ 21 := by
    by_contra! h
    have hh : 22 ≤ (card {x // P x} : ℤ) := by omega
    have key := mul_pos (mul_pos (show 0 < (card {x // P x} : ℤ) by omega)
      (show 0 < 3 * (card {x // P x} : ℤ) - 64 by omega)) (mul_pos d d)
    linarith only [energy, key]
  let e := (equivFin {x // P x}).toEmbedding.trans (Fin.castLEEmb size)
  refine ⟨Function.extend e Subtype.val (fun _ => Classical.arbitrary X), fun x hx => ?_⟩
  exact ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ _⟩

/-- The sign of `z` on the positions where `p` equals `b`, and `0` elsewhere. -/
private def mask (p z : ι → Bool) (b : Bool) (i : ι) : ℤ :=
  if p i = b then sign (z i) else 0

/-- The collision lemma with the cuts given as Boolean masks and the accepted words as a type. -/
private theorem bound {A T : Type*} [Fintype X] [Fintype A] [Fintype T]
    (d : 0 < (card ι : ℤ)) (v : X → ι → Bool) (hsep : IsSeparated v)
    (a : A → ι → Bool) (code : X → T) (cut : T → ι → Bool)
    (bal : ∀ t b, card ι ≤ 4 * (univ.filter fun i => cut t i = b).card)
    (mix : ∀ x y, code x = code y → ∃ z, ∀ i,
      a z i = if cut (code x) i then v x i else v y i) :
    card X ^ 2 ≤ card T * (card A * 882) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    have full (z : A) := short_list d hsep (fun i => sign (a z i))
      (by intro i; cases a z i <;> decide)
    choose near hn using full
    have part (z : A) (t : T) (b : Bool) := short_list d hsep (mask (cut t) (a z) b)
      (by intro i; unfold mask; split <;> cases a z i <;> decide)
    choose other ho using part
    apply local_lists code 21 21 near other
    intro x y eq
    obtain ⟨z, hz⟩ := mix x y eq
    have side (u : X) (b : Bool) (hu : ∀ i, cut (code x) i = b → a z i = v u i) :
        ∃ j, other z (code x) b j = u := by
      apply ho
      have e (i : ι) : mask (cut (code x)) (a z) b i * sign (v u i) =
          if cut (code x) i = b then (64 : ℤ) else 0 := by
        unfold mask
        split
        · rename_i he
          rw [hu i he]
          cases v u i <;> decide
        · simp
      simp only [e, ← sum_filter, sum_const, nsmul_eq_mul]
      have hb := bal (code x) b
      omega
    have close : 16 * (card ι : ℤ) ≤ dot (a z) (v x) ∨
        16 * (card ι : ℤ) ≤ dot (a z) (v y) := by
      have e : dot (a z) (v x) + dot (a z) (v y) = 64 * (card ι : ℤ) + dot (v x) (v y) := by
        unfold dot
        rw [← sum_add_distrib, show 64 * (card ι : ℤ) = ∑ _i : ι, (64 : ℤ) by
          simp [mul_comm], ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [hz]
        cases cut (code x) i <;> cases v x i <;> cases v y i <;> decide
      by_cases he : x = y
      · subst y
        have hpos : 0 ≤ dot (v x) (v x) := sum_nonneg fun i _ => mul_self_nonneg _
        omega
      · have hl := (hsep.dot_le he).1
        omega
    rcases close with hx | hy
    · obtain ⟨i, hi⟩ := hn z x hx
      obtain ⟨j, hj⟩ := side y false (by intro i h; simp [hz, h])
      exact ⟨z, i, j, Or.inl ⟨hi, hj⟩⟩
    · obtain ⟨i, hi⟩ := hn z y hy
      obtain ⟨j, hj⟩ := side x true (by intro i h; simp [hz, h])
      rw [eq] at hj
      exact ⟨z, i, j, Or.inr ⟨hi, hj⟩⟩

/-! ### The collision lemma -/

variable [DecidableEq ι] {C : Type*}

/-- **The collision lemma** [Kavanagh, Lemma 2][Kavanagh2026Readers]. Let `v` be a separated
family of words and `A` a set of words. Assign each member of the family to one of the classes `C`,
each class `c` with a set of positions `cut c` such that `cut c` and its complement both contain at
least a quarter of the positions. If for any two members `x, y` of the same class the word that
copies `v x` on `cut` and `v y` elsewhere lies in `A` (in particular every member lies in `A`),
then `|X| ^ 2 ≤ 882 |C| |A|`. -/
theorem sq_card_le_of_forall_piecewise_mem [Nonempty ι] [Fintype X] [Fintype C]
    {A : Finset (ι → Bool)} {v : X → ι → Bool} (hsep : IsSeparated v)
    (cls : X → C) (cut : C → Finset ι)
    (hbal : ∀ c, card ι ≤ 4 * (cut c).card ∧ card ι ≤ 4 * (cut c)ᶜ.card)
    (hmix : ∀ x y, cls x = cls y → (cut (cls x)).piecewise (v x) (v y) ∈ A) :
    card X ^ 2 ≤ 882 * card C * A.card := by
  classical
  have h := bound (A := ↥A)
    (by exact_mod_cast (Fintype.card_pos : 0 < card ι)) v hsep Subtype.val cls
    (fun c i => decide (i ∈ cut c)) (fun c b => by
      cases b
      · simpa [filter_not, compl_eq_univ_sdiff] using (hbal c).2
      · simpa using (hbal c).1)
    (fun x y e => ⟨⟨_, hmix x y e⟩, fun i => by
      by_cases hi : i ∈ cut (cls x) <;> simp [hi]⟩)
  rw [Fintype.card_coe] at h
  linarith

/-- **The collision lemma for balanced rectangles** [Kavanagh, Lemma 2][Kavanagh2026Readers].
If `k` balanced rectangles, each for its own balanced partition and possibly overlapping, lie in a
set `A` of words and together contain every member of a separated family, the family has at most
`√(882 k |A|)` members. -/
theorem sq_card_le_of_isBalancedRectangle [Nonempty ι] [Fintype X] {A : Finset (ι → Bool)}
    {v : X → ι → Bool} (hsep : IsSeparated v) {k : ℕ} {R : Fin k → Set (ι → Bool)}
    (hR : ∀ j, IsBalancedRectangle (R j)) (hsub : ∀ j, R j ⊆ ↑A)
    (hcov : ∀ x, ∃ j, v x ∈ R j) :
    card X ^ 2 ≤ 882 * k * A.card := by
  choose cls hcls using hcov
  choose cut hcut B₁ B₂ hB using hR
  have h := sq_card_le_of_forall_piecewise_mem hsep cls cut
    (fun j => ⟨by have := (hcut j).1; omega, by have := (hcut j).2; omega⟩)
    (fun x y e => by
      refine hsub (cls x) ?_
      have hx := hcls x
      have hy := hcls y
      rw [← e] at hy
      rw [hB] at hx hy ⊢
      refine ⟨?_, ?_⟩
      · convert hx.1 using 1
        funext i
        exact Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_coe.mp i.property)
      · convert hy.2 using 1
        funext i
        exact Finset.piecewise_eq_of_notMem _ _ _ (fun h => i.property (Finset.mem_coe.mpr h)))
  simpa using h

end Cslib.Communication.MultiPartition
