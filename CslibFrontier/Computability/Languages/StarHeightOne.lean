/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.DensityStarChain
public import CslibFrontier.Computability.Languages.LanguageHom
public import CslibFrontier.Computability.Languages.StarHeight
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring

/-!
# Star height one and polynomial densities

A language has an expression of star height at most one iff it is the image of a regular
language of polynomial density under a finite substitution [Yu1997, §3.5, Theorem 3.9]. Yu says
"of star height one"; the theorem holds for star height at most one, since a finite language,
of star height zero, is the image of a one-letter language under a finite substitution.

For the "if" part, a regular language of polynomial density is a finite union of star chains
`x y₁* z₁ ⋯ yₘ* zₘ` (`Language.IsRegular.density_polynomial_iff_exists_eq_sum_starChain`). A finite
substitution maps it to a finite union of languages `X Y₁* Z₁ ⋯ Yₘ* Zₘ` with finite `X`, `Yᵢ`, `Zᵢ`,
and finite languages have expressions of star height zero. For the "only if" part, Yu replaces each
starred subexpression `e*` by `ē*` for a new letter `ē`. Here the images of regular languages of
polynomial density under finite substitutions are shown to contain the finite languages and the
stars of finite languages and to be closed under union and concatenation; an expression of star
height at most one is built from these, since the expression under a star has star height zero
and denotes a finite language.

## Main results

* `Language.exists_starHeight_le_one_iff`: a language has an expression of star height at most one
  iff it is the image of a regular language of polynomial density under a finite substitution.
* `Cslib.Language.IsRegular.starHeight_le_one_iff`: the same for the star height of a regular
  language over a finite alphabet.
* `Language.starHeight_eq_one_and_not_density_polynomial`: `(ab + b)* (a + ε)` has star height one
  and exponential density, so the finite substitution cannot be dropped [Yu1997, §3.5, p. 82].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Language

open scoped Computability

variable {α : Type*}

/-- The number of words of length at most `n` in `L`. -/
private noncomputable def cnt (L : Language α) (n : ℕ) : ℕ :=
  {w | w ∈ L ∧ w.length ≤ n}.ncard

private theorem finite_cnt [Finite α] (L : Language α) (n : ℕ) :
    {w | w ∈ L ∧ w.length ≤ n}.Finite :=
  (List.finite_length_le α n).subset fun _ hw => hw.2

/-- `L` has polynomially many words of length at most `n`. -/
private def PolyCount (L : Language α) : Prop :=
  ∃ c k : ℕ, ∀ n, cnt L n ≤ c * (n + 1) ^ k

private theorem polyCount_iff [Finite α] {L : Language α} :
    PolyCount L ↔ ∃ c k : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k := by
  constructor
  · rintro ⟨c, k, h⟩
    exact ⟨c, k, fun n => (Set.ncard_le_ncard (s := {w | w ∈ L ∧ w.length = n})
      (t := {w | w ∈ L ∧ w.length ≤ n}) (fun _ hw => ⟨hw.1, hw.2.le⟩) (finite_cnt L n)).trans
        (h n)⟩
  · rintro ⟨c, k, h⟩
    refine ⟨c, k + 1, fun n => ?_⟩
    have hsub : {w | w ∈ L ∧ w.length ≤ n} ⊆
        ⋃ i ∈ Finset.range (n + 1), {w | w ∈ L ∧ w.length = i} := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨w.length, by have := hw.2; omega, hw.1, rfl⟩
    unfold cnt
    calc _ ≤ _ := Set.ncard_le_ncard hsub ((Finset.range (n + 1)).finite_toSet.biUnion
          fun i _ => (List.finite_length_eq α i).subset fun _ hw => hw.2)
      _ ≤ ∑ i ∈ Finset.range (n + 1), L.density i := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), c * (n + 1) ^ k := Finset.sum_le_sum fun i hi =>
          (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            simp only [Finset.mem_range] at hi; omega) _))
      _ = c * (n + 1) ^ (k + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private theorem one_le_pow (n k : ℕ) : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)

private theorem PolyCount.add [Finite α] {A B : Language α} (hA : PolyCount A)
    (hB : PolyCount B) : PolyCount (A + B) := by
  obtain ⟨c, k, hc⟩ := hA
  obtain ⟨d, l, hd⟩ := hB
  refine ⟨c + d, k + l, fun n => ?_⟩
  have hsub : {w | w ∈ A + B ∧ w.length ≤ n} ⊆
      {w | w ∈ A ∧ w.length ≤ n} ∪ {w | w ∈ B ∧ w.length ≤ n} := by
    rintro w ⟨hw | hw, hlen⟩
    · exact Or.inl ⟨hw, hlen⟩
    · exact Or.inr ⟨hw, hlen⟩
  have h1 : (n + 1) ^ k ≤ (n + 1) ^ (k + l) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h2 : (n + 1) ^ l ≤ (n + 1) ^ (k + l) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  unfold cnt at hc hd ⊢
  calc _ ≤ _ := Set.ncard_le_ncard hsub ((finite_cnt A n).union (finite_cnt B n))
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ c * (n + 1) ^ k + d * (n + 1) ^ l := Nat.add_le_add (hc n) (hd n)
    _ ≤ c * (n + 1) ^ (k + l) + d * (n + 1) ^ (k + l) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c + d) * (n + 1) ^ (k + l) := by ring

private theorem PolyCount.mul [Finite α] {A B : Language α} (hA : PolyCount A)
    (hB : PolyCount B) : PolyCount (A * B) := by
  obtain ⟨c, k, hc⟩ := hA
  obtain ⟨d, l, hd⟩ := hB
  refine ⟨c * d, k + l, fun n => ?_⟩
  have hsub : {w | w ∈ A * B ∧ w.length ≤ n} ⊆ (fun p : List α × List α => p.1 ++ p.2) ''
      ({w | w ∈ A ∧ w.length ≤ n} ×ˢ {w | w ∈ B ∧ w.length ≤ n}) := by
    rintro _ ⟨hw, hlen⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hw
    simp only [List.length_append] at hlen
    exact ⟨(a, b), ⟨⟨ha, (by omega : a.length ≤ n)⟩, ⟨hb, (by omega : b.length ≤ n)⟩⟩, rfl⟩
  unfold cnt at hc hd ⊢
  calc _ ≤ _ := Set.ncard_le_ncard hsub (((finite_cnt A n).prod (finite_cnt B n)).image _)
    _ ≤ _ := Set.ncard_image_le ((finite_cnt A n).prod (finite_cnt B n))
    _ = _ := Set.ncard_prod
    _ ≤ c * (n + 1) ^ k * (d * (n + 1) ^ l) := Nat.mul_le_mul (hc n) (hd n)
    _ = c * d * (n + 1) ^ (k + l) := by ring

private theorem PolyCount.map {β : Type*} [Finite α] (f : α → β) {A : Language α}
    (hA : PolyCount A) : PolyCount (Language.map f A) := by
  obtain ⟨c, k, hc⟩ := hA
  refine ⟨c, k, fun n => (le_trans ?_ (hc n))⟩
  have hsub : {w | w ∈ Language.map f A ∧ w.length ≤ n} ⊆
      List.map f '' {w | w ∈ A ∧ w.length ≤ n} := by
    rintro _ ⟨⟨v, hv, rfl⟩, hlen⟩
    exact ⟨v, ⟨hv, by simpa using hlen⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub ((finite_cnt A n).image _)).trans
    (Set.ncard_image_le (finite_cnt A n))

/-- `L` is the image of a regular language of polynomial density under a finite substitution. -/
private def IsSubstImage (L : Language α) : Prop :=
  ∃ (Δ : Type) (_ : Finite Δ) (R : Language Δ) (π : Δ → Language α), R.IsRegular ∧
    PolyCount R ∧ (∀ d, (π d : Set (List α)).Finite) ∧ subst π R = L

private theorem substWord_map {Δ Δ' : Type*} (τ : Δ' → Language α) (f : Δ → Δ') (u : List Δ) :
    substWord τ (u.map f) = substWord (τ ∘ f) u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, substWord_cons, substWord_cons, ih]; rfl

private theorem subst_map {Δ Δ' : Type*} (τ : Δ' → Language α) (f : Δ → Δ') (R : Language Δ) :
    subst τ (Language.map f R) = subst (τ ∘ f) R := by
  ext v
  simp only [mem_subst]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hv⟩
    exact ⟨u, hu, by rwa [← substWord_map]⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u.map f, ⟨u, hu, rfl⟩, by rwa [substWord_map]⟩

namespace IsSubstImage

private theorem of_finite {F : Language α} (hF : (F : Set (List α)).Finite) :
    IsSubstImage F :=
  ⟨Unit, inferInstance, {[()]}, fun _ => F, Cslib.Language.IsRegular.singleton _,
    ⟨1, 0, fun n => by
      unfold cnt
      simpa using Set.ncard_le_ncard (s := {w | w ∈ ({[()]} : Language Unit) ∧ w.length ≤ n})
        (t := {[()]}) (fun w hw => hw.1) (Set.finite_singleton _)⟩,
    fun _ => hF, by rw [subst_singleton, substWord_singleton]⟩

private theorem kstar_of_finite {F : Language α} (hF : (F : Set (List α)).Finite) :
    IsSubstImage (F∗) := by
  refine ⟨Unit, inferInstance, {[()]}∗, fun _ => F,
    Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _), ?_, fun _ => hF,
    by rw [subst_kstar, subst_singleton, substWord_singleton]⟩
  refine polyCount_iff.mpr ⟨1, 0, fun n => ?_⟩
  have h := density_starChain_le [] [([()], [])] n
  have heq : starChain [] [([()], [])] = ({[()]} : Language Unit)∗ := by
    rw [starChain_cons, starChain_nil]
    change (1 : Language Unit) * {[()]}∗ * 1 = _
    rw [one_mul, mul_one]
  rw [heq] at h
  simpa using h

private theorem add {L K : Language α} (hL : IsSubstImage L) (hK : IsSubstImage K) :
    IsSubstImage (L + K) := by
  obtain ⟨Δ, _, R, π, hR, hRc, hπ, rfl⟩ := hL
  obtain ⟨Δ', _, R', π', hR', hRc', hπ', rfl⟩ := hK
  refine ⟨Δ ⊕ Δ', inferInstance, Language.map Sum.inl R + Language.map Sum.inr R',
    Sum.elim π π', Cslib.Language.IsRegular.add (Cslib.Language.IsRegular.map _ hR)
      (Cslib.Language.IsRegular.map _ hR'),
    (hRc.map _).add (hRc'.map _), fun d => ?_, ?_⟩
  · cases d
    · exact hπ _
    · exact hπ' _
  · rw [map_add, subst_map, subst_map]
    rfl

private theorem mul {L K : Language α} (hL : IsSubstImage L) (hK : IsSubstImage K) :
    IsSubstImage (L * K) := by
  obtain ⟨Δ, _, R, π, hR, hRc, hπ, rfl⟩ := hL
  obtain ⟨Δ', _, R', π', hR', hRc', hπ', rfl⟩ := hK
  refine ⟨Δ ⊕ Δ', inferInstance, Language.map Sum.inl R * Language.map Sum.inr R',
    Sum.elim π π', Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.map _ hR)
      (Cslib.Language.IsRegular.map _ hR'),
    (hRc.map _).mul (hRc'.map _), fun d => ?_, ?_⟩
  · cases d
    · exact hπ _
    · exact hπ' _
  · rw [map_mul, subst_map, subst_map]
    rfl

end IsSubstImage

private theorem isSubstImage_of_starHeight_le_one (E : RegularExpression α)
    (hE : E.starHeight ≤ 1) : IsSubstImage E.matches' := by
  induction E with
  | zero => exact IsSubstImage.of_finite Set.finite_empty
  | epsilon => exact IsSubstImage.of_finite (Set.finite_singleton _)
  | char a => exact IsSubstImage.of_finite (Set.finite_singleton _)
  | plus r s hr hs =>
    simp only [RegularExpression.starHeight, max_le_iff] at hE
    change IsSubstImage (r.matches' + s.matches')
    exact (hr hE.1).add (hs hE.2)
  | comp r s hr hs =>
    simp only [RegularExpression.starHeight, max_le_iff] at hE
    change IsSubstImage (r.matches' * s.matches')
    exact (hr hE.1).mul (hs hE.2)
  | star r =>
    simp only [RegularExpression.starHeight] at hE
    rw [RegularExpression.matches'_star]
    exact IsSubstImage.kstar_of_finite
      (RegularExpression.finite_matches'_of_starHeight_eq_zero r (by omega))

private theorem finite_substWord {Δ : Type*} {π : Δ → Language α}
    (hπ : ∀ d, (π d : Set (List α)).Finite) (u : List Δ) :
    (substWord π u : Set (List α)).Finite := by
  induction u with
  | nil => exact Set.finite_singleton _
  | cons a u ih =>
    rw [substWord_cons, mul_def]
    exact (hπ a).image2 _ ih

private theorem exists_starHeight_subst_starChain {Δ : Type*} {π : Δ → Language α}
    (hπ : ∀ d, (π d : Set (List α)).Finite) (yz : List (List Δ × List Δ)) :
    ∀ x, ∃ E : RegularExpression α, E.starHeight ≤ 1 ∧ E.matches' = subst π (starChain x yz) := by
  induction yz with
  | nil =>
    intro x
    obtain ⟨E, hE, hEL⟩ := Cslib.Language.exists_starHeight_zero_of_finite (finite_substWord hπ x)
    exact ⟨E, by omega, by rw [hEL, starChain_nil]; exact (subst_singleton π x).symm⟩
  | cons p yz ih =>
    intro x
    obtain ⟨Ex, hEx, hExL⟩ :=
      Cslib.Language.exists_starHeight_zero_of_finite (finite_substWord hπ x)
    obtain ⟨Ey, hEy, hEyL⟩ :=
      Cslib.Language.exists_starHeight_zero_of_finite (finite_substWord hπ p.fst)
    obtain ⟨Ez, hEz, hEzL⟩ := ih p.snd
    refine ⟨Ex * Ey.star * Ez, ?_, ?_⟩
    · change max (max Ex.starHeight (Ey.starHeight + 1)) Ez.starHeight ≤ 1
      omega
    · rw [RegularExpression.matches'_mul, RegularExpression.matches'_mul,
        RegularExpression.matches'_star, hExL, hEyL, hEzL]
      rw [starChain_cons, map_mul, map_mul, subst_kstar, subst_singleton, subst_singleton]

/-- **Star height one** [Yu1997, §3.5, Theorem 3.9]: a language has an expression of star height
at most one iff it is the image of a regular language of polynomial density under a finite
substitution. -/
theorem exists_starHeight_le_one_iff {L : Language α} :
    (∃ E : RegularExpression α, E.starHeight ≤ 1 ∧ E.matches' = L) ↔
      ∃ (Δ : Type) (_ : Finite Δ) (R : Language Δ) (π : Δ → Language α), R.IsRegular ∧
        (∃ c k : ℕ, ∀ n, R.density n ≤ c * (n + 1) ^ k) ∧
          (∀ d, (π d : Set (List α)).Finite) ∧ subst π R = L := by
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨Δ, _, R, π, hR, hRc, hπ, hL⟩ := isSubstImage_of_starHeight_le_one E hE
    exact ⟨Δ, inferInstance, R, π, hR, polyCount_iff.mp hRc, hπ, hL⟩
  · rintro ⟨Δ, _, R, π, hR, hRd, hπ, rfl⟩
    obtain ⟨ts, rfl⟩ := hR.density_polynomial_iff_exists_eq_sum_starChain.mp hRd
    clear hR hRd
    rw [map_list_sum, List.map_map]
    induction ts with
    | nil => exact ⟨0, by simp [RegularExpression.starHeight], rfl⟩
    | cons t ts ih =>
      obtain ⟨E, hE, hEL⟩ := exists_starHeight_subst_starChain hπ t.snd t.fst
      obtain ⟨E', hE', hE'L⟩ := ih
      refine ⟨E + E', ?_, ?_⟩
      · change max E.starHeight E'.starHeight ≤ 1
        omega
      · rw [RegularExpression.matches'_add, hEL, hE'L, List.map_cons, List.sum_cons]
        rfl

/-- **Star height one does not imply polynomial density** [Yu1997, §3.5, p. 82]: for letters
`a ≠ b`, the expression `(ab + b)* (a + ε)` has star height one, but its language has at least `2^j`
words of length `2 j` (the words of `{ab, bb}^j`), so its density is not polynomial. -/
theorem starHeight_eq_one_and_not_density_polynomial [Finite α] {a b : α} (hab : a ≠ b) :
    ((RegularExpression.char a * .char b + .char b).star * (.char a + 1)).starHeight = 1 ∧
      ¬ ∃ c k : ℕ, ∀ n, ((RegularExpression.char a * .char b + .char b).star *
        (.char a + 1)).matches'.density n ≤ c * (n + 1) ^ k := by
  refine ⟨rfl, fun ⟨c, k, h⟩ => not_density_polynomial_and_exponential (c' := 0) (m := 2) h ?_⟩
  intro j
  let g : List Bool → List α := fun l => l.flatMap fun x => if x then [a, b] else [b, b]
  have hg : ∀ l l' : List Bool, g l = g l' → l = l' := by
    intro l
    induction l with
    | nil => rintro (_ | ⟨y, l'⟩) h <;> [rfl; cases y <;> simp [g] at h]
    | cons x l ih =>
      rintro (_ | ⟨y, l'⟩) h
      · cases x <;> simp [g] at h
      · have key : ∀ (x y : Bool) (u v : List α),
            (if x then [a, b] else [b, b]) ++ u = (if y then [a, b] else [b, b]) ++ v →
              x = y ∧ u = v := by
          intro x y u v h
          cases x <;> cases y <;> simp_all [Ne.symm hab]
        obtain ⟨rfl, h'⟩ := key x y _ _ h
        rw [ih _ h']
  have hlen : ∀ l, (g l).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => cases x <;> simp [g] at ih ⊢ <;> omega
  have hmem : ∀ l, g l ∈ ({[a]} * {[b]} + {[b]} : Language α)∗ := by
    intro l
    induction l with
    | nil => exact mem_kstar.mpr ⟨[], rfl, by simp⟩
    | cons x l ih =>
      obtain ⟨S, hS, hS'⟩ := mem_kstar.mp ih
      refine mem_kstar.mpr ⟨(if x then [[a, b]] else [[b], [b]]) ++ S, ?_, ?_⟩
      · cases x <;> simp [g, ← hS]
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · cases x
          · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false,
              or_self] at hy
            subst hy
            exact Or.inr rfl
          · simp only [ite_true, List.mem_singleton] at hy
            subst hy
            exact Or.inl (mem_mul.mpr ⟨[a], rfl, [b], rfl, rfl⟩)
        · exact hS' y hy
  have hcard : (Set.univ : Set (Fin j → Bool)).ncard = 2 ^ j := by simp
  rw [← hcard, Nat.zero_add]
  refine Set.ncard_le_ncard_of_injOn (fun f => g (List.ofFn f)) (fun f _ => ⟨?_, ?_⟩)
    (fun f _ f' _ h => List.ofFn_injective (hg _ _ h))
    ((List.finite_length_eq α _).subset fun _ hw => hw.2)
  · simp only [RegularExpression.matches'_mul, RegularExpression.matches'_star,
      RegularExpression.matches'_add, RegularExpression.matches'_char,
      RegularExpression.matches'_epsilon]
    exact mem_mul.mpr ⟨_, hmem _, [], Or.inr rfl, List.append_nil _⟩
  · rw [hlen, List.length_ofFn, Nat.mul_comm]

end Language

namespace Cslib.Language

variable {α : Type*}

/-- **Star height one** [Yu1997, §3.5, Theorem 3.9]: a regular language over a finite alphabet has
star height at most one iff it is the image of a regular language of polynomial density under a
finite substitution. -/
theorem IsRegular.starHeight_le_one_iff [Finite α] {L : _root_.Language α}
    (h : L.IsRegular) :
    IsRegular.starHeight h ≤ 1 ↔
      ∃ (Δ : Type) (_ : Finite Δ) (R : _root_.Language Δ) (π : Δ → _root_.Language α),
        R.IsRegular ∧ (∃ c k : ℕ, ∀ n, R.density n ≤ c * (n + 1) ^ k) ∧
          (∀ d, (π d : Set (List α)).Finite) ∧ _root_.Language.subst π R = L := by
  rw [IsRegular.starHeight_le_iff h, ← _root_.Language.exists_starHeight_le_one_iff]
  exact ⟨fun ⟨E, hE, hE'⟩ => ⟨E, hE', hE⟩, fun ⟨E, hE, hE'⟩ => ⟨E, hE', hE⟩⟩

end Cslib.Language
