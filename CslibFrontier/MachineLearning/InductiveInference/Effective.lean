/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.InductiveInference.Basic
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Effective identification of indexed families

Angluin's effective version of Gold's model [Angluin1980]. The languages to be learned form a
*uniformly decidable indexed family* `L : ℕ → Set α`: membership `x ∈ L i` is decidable uniformly
in `i` and `x`. A learner is a partial computable function from finite sequences of presentations
to indices, and it identifies `L i` when on every text for `L i` it is defined on every initial
segment and its conjectures are eventually one index `j` with `L j = L i`.

Angluin's condition asks for *uniformly computably enumerable telltales*: finite sets `T i ⊆ L i`
such that no `L j` with `T i ⊆ L j` is a proper subset of `L i`, with `x ∈ T i` r.e. in `(i, x)`.
The enumeration need not reveal when `T i` is complete. This file proves, after [Angluin1980],
that the condition yields a total computable learner. A family has *finite thickness* when each
string lies in only finitely many of its languages; a uniformly decidable family of finite
thickness satisfies the condition, so it has such a learner.

## Main definitions

* `Cslib.MachineLearning.InductiveInference.UniformlyDecidable`: membership in `L i` is decidable
  uniformly in `i`.
* `Cslib.MachineLearning.InductiveInference.IdentifiesIndex`: a partial learner identifies a
  language from text by an index into a family.
* `Cslib.MachineLearning.InductiveInference.EffectivelyIdentifiable`: one partial computable
  learner identifies every language of the family by an index into it.
* `Cslib.MachineLearning.InductiveInference.FiniteThickness`: every string lies in finitely many
  languages of a class.

## Main results

* `Cslib.MachineLearning.InductiveInference.EffectivelyIdentifiable.identifiable`: effective
  identification of a family implies (ineffective) identification of its range.
* `Cslib.MachineLearning.InductiveInference.exists_computable_identifiesIndex_of_isTelltale`: a
  uniformly decidable family with uniformly r.e. telltales is identified by a total computable
  learner (a step towards Angluin's characterization).
* `Cslib.MachineLearning.InductiveInference.exists_computable_identifiesIndex_of_finiteThickness`:
  so is a uniformly decidable family of finite thickness.

## Implementation notes

Strings form a `Primcodable` type, so that words over a finite alphabet and natural numbers are
both instances. Conjectures are indices into the family itself (class-preserving
identification). `EffectivelyIdentifiable` admits partial learners, as long as they are defined on
every initial segment of a text for a language they identify; the sufficiency results produce
total ones, so they hold under either convention. Telltales are stated with
`IsTelltale (Set.range L)`, the notion of the ineffective characterization `identifiable_iff`, so
the effective condition adds exactly the uniform enumerability of the telltales.

The results here are not presented as verified formalizations of [Angluin1980]: its theorem and
condition numbers, its learner and convergence conventions and its definition of finite thickness
have not been checked at the source. That check, the converse direction (an effectively
identifiable family has uniformly r.e. telltales) and Angluin's example separating the effective
from the ineffective condition are tracked in #8452.

## References

* [Angluin1980]
* [Gold1967]
-/

public section

open Filter Set Encodable

namespace Cslib.MachineLearning.InductiveInference

variable {α : Type*}

/-- `M` **identifies** `A` **by an index into** `L`: on every text for `A`, `M` is defined on every
initial segment, and its conjectures are eventually one index `j` with `L j = A`. -/
@[expose] def IdentifiesIndex (L : ℕ → Set α) (M : List (Option α) →. ℕ) (A : Set α) : Prop :=
  ∀ t : Text α, t.content = A →
    (∀ n, (M (t.take n)).Dom) ∧ ∃ j, L j = A ∧ ∀ᶠ n in atTop, j ∈ M (t.take n)

/-- Every string lies in only finitely many languages of `𝓛` (counted as languages, not as
indices of a family). -/
@[expose] def FiniteThickness (𝓛 : Set (Set α)) : Prop :=
  ∀ x, {A ∈ 𝓛 | x ∈ A}.Finite

variable [Primcodable α]

/-- The indexed family `L` is **uniformly decidable**: `x ∈ L i` is decidable in `(i, x)`. -/
@[expose] def UniformlyDecidable (L : ℕ → Set α) : Prop :=
  ComputablePred fun p : ℕ × α => p.2 ∈ L p.1

/-- The indexed family `L` is **effectively identifiable** (from text): one partial computable
learner identifies each `L i` by an index into `L`. -/
@[expose] def EffectivelyIdentifiable (L : ℕ → Set α) : Prop :=
  ∃ M : List (Option α) →. ℕ, Partrec M ∧ ∀ i, IdentifiesIndex L M (L i)

/-- Effective identification of a family gives identification of its range in the ineffective
sense: conjecture the language named by the index. -/
theorem EffectivelyIdentifiable.identifiable {L : ℕ → Set α} (h : EffectivelyIdentifiable L) :
    Identifiable (range L) := by
  obtain ⟨M, -, hM⟩ := h
  refine ⟨fun σ ↦ {x | ∃ j ∈ M σ, x ∈ L j}, ?_⟩
  rintro _ ⟨i, rfl⟩ t ht
  obtain ⟨-, j, hj, hev⟩ := hM i t ht
  filter_upwards [hev] with n hn
  ext x
  exact ⟨fun ⟨j', hj', hx⟩ ↦ hj ▸ Part.mem_unique hj' hn ▸ hx, fun hx ↦ ⟨j, hn, hj ▸ hx⟩⟩

/-! ### Sufficiency of uniformly r.e. telltales -/

/-- The check made by Angluin's learner on `σ` for the index `i`, with the computable relation
`R` enumerating the telltales: every string with code below `σ.length` enumerated into the
telltale of `i` within `σ.length` steps has been presented, and every presented string lies in
`L i`. -/
private def AngluinCheck (L : ℕ → Set α) (R : ℕ × α → ℕ → Prop) (σ : List (Option α)) (i : ℕ) :
    Prop :=
  (∀ x : α, encode x < σ.length → (∃ k < σ.length, R (i, x) k) → some x ∈ σ) ∧
    ∀ o ∈ σ, ∀ x ∈ o, x ∈ L i

private theorem computablePred_angluinCheck {L : ℕ → Set α} (hL : UniformlyDecidable L)
    {R : ℕ × α → ℕ → Prop} (hR : ComputablePred (Function.uncurry R)) :
    ComputablePred fun p : List (Option α) × ℕ => AngluinCheck L R p.1 p.2 := by
  classical
  have hmem : ComputablePred fun q : (List (Option α) × ℕ) × α => some q.2 ∈ q.1.1 :=
    (ComputablePred.exists_mem_list (p := fun q (o : Option α) => o = some q.2)
      (Primrec.eq.decide.to_comp.comp Computable.snd
        (Computable.option_some.comp (Computable.snd.comp Computable.fst))).computablePred
      (Computable.fst.comp Computable.fst)).of_eq fun q => by simp
  have h₁ : ComputablePred fun p : List (Option α) × ℕ =>
      ∀ x : α, encode x < p.1.length → (∃ k < p.1.length, R (p.2, x) k) → some x ∈ p.1 :=
    ComputablePred.forall_encode_lt (p := fun p x => (∃ k < p.1.length, R (p.2, x) k) →
        some x ∈ p.1)
      ((ComputablePred.exists_lt (p := fun q k => R (q.1.2, q.2) k)
        (hR.comp (Computable.pair (Computable.pair (Computable.snd.comp (Computable.fst.comp
          Computable.fst)) (Computable.snd.comp Computable.fst)) Computable.snd))
        (Computable.list_length.comp (Computable.fst.comp Computable.fst))).imp hmem)
      (Computable.list_length.comp Computable.fst)
  have h₂ : ComputablePred fun p : List (Option α) × ℕ => ∀ o ∈ p.1, ∀ x ∈ o, x ∈ L p.2 := by
    have hbad : ComputablePred fun q : (List (Option α) × ℕ) × Option α =>
        ∃ x ∈ q.2, x ∉ L q.1.2 := by
      obtain ⟨_, hL⟩ := hL
      refine Computable.computablePred <| (Computable.option_getD (Computable.option_map
        Computable.snd ((Primrec.not.to_comp.comp (hL.comp (Computable.pair
          (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd))).to₂))
        (Computable.const false)).of_eq fun q => ?_
      cases q.2 <;> simp
    exact ((ComputablePred.exists_mem_list (p := fun p (o : Option α) => ∃ x ∈ o, x ∉ L p.2)
      hbad Computable.fst).not).of_eq fun p => by
        simp only [Option.mem_def, not_exists, not_and, not_not]
  exact (h₁.and h₂).of_eq fun _ => Iff.rfl

/-- A step towards Angluin's characterization, not presented as a verified formalization of
[Angluin1980] (primary source not checked, tracked in #8452): a uniformly decidable family whose
languages have uniformly r.e. telltales is identified by a total computable learner, so it is
`EffectivelyIdentifiable` under either learner convention. The learner, after [Angluin1980],
conjectures on `σ` the least index `i < σ.length` whose telltale, as enumerated so far, has been
presented and whose language contains the data; it falls back on `σ.length`. On a text for `L z`,
with `z` the least index of that language, every smaller index is eventually rejected, either
because the data leave `L i` or because `L z ⊂ L i` and the telltale of `i` contains a string
outside `L z`; and `z` is eventually accepted because its telltale is finite. -/
theorem exists_computable_identifiesIndex_of_isTelltale {L : ℕ → Set α}
    (hL : UniformlyDecidable L) {T : ℕ → Set α} (hT : REPred fun p : ℕ × α => p.2 ∈ T p.1)
    (htell : ∀ i, IsTelltale (range L) (L i) (T i)) :
    ∃ M : List (Option α) → ℕ, Computable M ∧
      ∀ i, IdentifiesIndex L (fun σ ↦ Part.some (M σ)) (L i) := by
  classical
  obtain ⟨R, hR, hRT⟩ := hT.exists_computablePred
  have hex : ∀ σ : List (Option α), ∃ i, AngluinCheck L R σ i ∨ i = σ.length :=
    fun σ ↦ ⟨_, Or.inr rfl⟩
  have hcomp : Computable fun σ ↦ Nat.find (hex σ) := Computable.find
    ((computablePred_angluinCheck hL hR).or ((ComputablePred.nat_le
      (Computable.list_length.comp Computable.fst) Computable.snd).and (ComputablePred.nat_le
      Computable.snd (Computable.list_length.comp Computable.fst))) |>.of_eq fun _ ↦ by
        rw [le_antisymm_iff, and_comm]) hex
  refine ⟨fun σ ↦ Nat.find (hex σ), hcomp, ?_⟩
  intro z' t ht
  refine ⟨fun _ ↦ trivial, ?_⟩
  have hz : ∃ z, L z = L z' := ⟨z', rfl⟩
  set z := Nat.find hz
  have hLz : L z = L z' := Nat.find_spec hz
  -- the presented data always lie in `L z`
  have hsub : ∀ n, ∀ o ∈ t.take n, ∀ x ∈ o, x ∈ L z := fun n o ho x hx ↦ by
    rw [Option.mem_def] at hx
    subst hx
    exact hLz ▸ ht ▸ Text.content_take_subset t n (mem_content.mpr ho)
  -- the index `z` is eventually accepted
  have h₁ : ∀ᶠ n in atTop, AngluinCheck L R (t.take n) z := by
    filter_upwards [Text.eventually_subset_content_take (htell z).1
      ((htell z).2.1.trans (hLz.trans ht.symm).subset)] with n hn
    refine ⟨fun x _ ⟨k, _, hk⟩ ↦ mem_content.mp (hn ((hRT (z, x)).mpr ⟨k, hk⟩)), hsub n⟩
  -- every smaller index is eventually rejected
  have h₂ : ∀ᶠ n in atTop, ∀ i ∈ Finset.range z, ¬AngluinCheck L R (t.take n) i := by
    refine (Finset.eventually_all _).mpr fun i hi ↦ ?_
    have hne : L i ≠ L z' := Nat.find_min hz (Finset.mem_range.mp hi)
    by_cases hzi : L z' ⊆ L i
    · obtain ⟨x, hxT, hxz⟩ : ∃ x ∈ T i, x ∉ L z' := by
        by_contra! hall
        exact (htell i).2.2 _ (mem_range_self z') hall (hzi.ssubset_of_ne (Ne.symm hne))
      obtain ⟨k, hk⟩ := (hRT (i, x)).mp hxT
      filter_upwards [eventually_gt_atTop (encode x), eventually_gt_atTop k] with n hx hk'
      rintro ⟨hcheck, -⟩
      rw [ωSequence.length_take] at hcheck
      exact hxz (ht ▸ Text.content_take_subset t n (mem_content.mpr (hcheck x hx ⟨k, hk', hk⟩)))
    · obtain ⟨x, hx, hxi⟩ := not_subset.mp hzi
      filter_upwards [Text.eventually_subset_content_take (finite_singleton x)
        (singleton_subset_iff.mpr (ht ▸ hx))] with n hn ⟨_, hdata⟩
      exact hxi (hdata _ (mem_content.mp (hn rfl)) x rfl)
  refine ⟨z, hLz, ?_⟩
  filter_upwards [h₁, h₂, eventually_gt_atTop z] with n hn₁ hn₂ hnz
  rw [Part.mem_some_iff, eq_comm, Nat.find_eq_iff]
  refine ⟨Or.inl hn₁, fun i hi ↦ not_or.mpr ⟨hn₂ i (Finset.mem_range.mpr hi), ?_⟩⟩
  rw [ωSequence.length_take]
  omega

/-! ### Finite thickness -/

/-- `x` is the element of `S` with the least code. -/
private def IsLeastCode (S : Set α) (x : α) : Prop :=
  x ∈ S ∧ ∀ y, encode y < encode x → y ∉ S

private theorem exists_isLeastCode {S : Set α} (h : S.Nonempty) : ∃ x, IsLeastCode S x := by
  classical
  have hn : ∃ n, ∃ x ∈ S, encode x = n := let ⟨x, hx⟩ := h; ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hn
  exact ⟨x, hx, fun y hy hyS ↦ Nat.find_min hn (hxn ▸ hy) ⟨y, hyS, rfl⟩⟩

private theorem IsLeastCode.eq {S : Set α} {x y : α} (hx : IsLeastCode S x)
    (hy : IsLeastCode S y) : x = y :=
  encode_injective <| le_antisymm (not_lt.mp fun h ↦ hx.2 y h hy.1)
    (not_lt.mp fun h ↦ hy.2 x h hx.1)

private theorem computablePred_isLeastCode {β : Type*} [Primcodable β] {S : β → Set α}
    (hS : ComputablePred fun p : β × α => p.2 ∈ S p.1) :
    ComputablePred fun p : β × α => IsLeastCode (S p.1) p.2 :=
  hS.and (ComputablePred.forall_encode_lt (p := fun p y => y ∉ S p.1)
    (hS.not.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
    (Computable.encode.comp Computable.snd))

/-- Finite thickness gives Angluin's condition (after [Angluin1980]): if each string lies in
finitely many languages of a uniformly decidable family, each `L i` has a uniformly r.e.
telltale. It consists of the string `w` of `L i` with the least code and, for each `L j`
containing `w` and not containing `L i`, the string of `L i \ L j` with the least code; finite
thickness leaves finitely many such `L j`. -/
private theorem exists_rePred_isTelltale_of_finiteThickness {L : ℕ → Set α}
    (hL : UniformlyDecidable L)
    (hthick : FiniteThickness (range L)) :
    ∃ T : ℕ → Set α, (REPred fun p : ℕ × α => p.2 ∈ T p.1) ∧
      ∀ i, IsTelltale (range L) (L i) (T i) := by
  classical
  let T : ℕ → Set α := fun i ↦ {x | ∃ q : α × ℕ, IsLeastCode (L i) q.1 ∧
    (x = q.1 ∨ q.1 ∈ L q.2 ∧ IsLeastCode (L i \ L q.2) x)}
  refine ⟨T, ComputablePred.rePred_exists ?_, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · -- decidability of the condition on `((i, x), (w, j))`
    have hw : ComputablePred fun p : (ℕ × α) × α × ℕ => IsLeastCode (L p.1.1) p.2.1 :=
      (computablePred_isLeastCode (S := L) hL).comp
      (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
    have heq : ComputablePred fun p : (ℕ × α) × α × ℕ => p.1.2 = p.2.1 :=
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)).computablePred
    have hwj : ComputablePred fun p : (ℕ × α) × α × ℕ => p.2.1 ∈ L p.2.2 :=
      hL.comp (Computable.pair (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd))
    have hdiff : ComputablePred fun p : (ℕ × ℕ) × α => p.2 ∈ L p.1.1 \ L p.1.2 :=
      (hL.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).and
        (hL.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).not
    have hx : ComputablePred fun p : (ℕ × α) × α × ℕ =>
        IsLeastCode (L p.1.1 \ L p.2.2) p.1.2 :=
      (computablePred_isLeastCode (S := fun q : ℕ × ℕ => L q.1 \ L q.2) hdiff).comp
        (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.snd)) (Computable.snd.comp Computable.fst))
    exact (hw.and (heq.or (hwj.and hx))).of_eq fun _ ↦ Iff.rfl
  · -- finiteness
    rcases (L i).eq_empty_or_nonempty with h | h
    · refine (finite_empty).subset fun x ⟨q, hq, _⟩ ↦ ?_
      exact (h ▸ hq.1 : q.1 ∈ (∅ : Set α))
    obtain ⟨w, hw⟩ := exists_isLeastCode h
    refine ((finite_singleton w).union ((hthick w).biUnion fun A _ ↦
      Set.Subsingleton.finite (s := {x | IsLeastCode (L i \ A) x})
        fun x hx y hy ↦ hx.eq hy)).subset ?_
    rintro x ⟨⟨w', j⟩, hw', hx | ⟨hwj, hx⟩⟩
    · exact .inl (hx.trans (hw'.eq hw))
    · exact .inr (mem_biUnion (x := L j) ⟨mem_range_self j, hw'.eq hw ▸ hwj⟩ hx)
  · rintro x ⟨q, hq, hx | ⟨-, hx⟩⟩
    · exact hx ▸ hq.1
    · exact hx.1.1
  · rintro _ ⟨j, rfl⟩ hTj hss
    obtain ⟨x, hx⟩ := exists_isLeastCode (nonempty_of_ssubset hss)
    obtain ⟨w, hw⟩ := exists_isLeastCode ((nonempty_of_ssubset hss).mono sdiff_subset)
    exact hx.1.2 (hTj ⟨(w, j), hw, .inr ⟨hTj ⟨(w, j), hw, .inl rfl⟩, hx⟩⟩)

/-- A step towards Angluin's corollaries, not presented as a verified formalization of
[Angluin1980] (primary source not checked, tracked in #8452): a uniformly decidable family of
**finite thickness** is identified by a total computable learner. -/
theorem exists_computable_identifiesIndex_of_finiteThickness {L : ℕ → Set α}
    (hL : UniformlyDecidable L) (hthick : FiniteThickness (range L)) :
    ∃ M : List (Option α) → ℕ, Computable M ∧
      ∀ i, IdentifiesIndex L (fun σ ↦ Part.some (M σ)) (L i) :=
  let ⟨_, hT, htell⟩ := exists_rePred_isTelltale_of_finiteThickness hL hthick
  exists_computable_identifiesIndex_of_isTelltale hL hT htell

end Cslib.MachineLearning.InductiveInference
