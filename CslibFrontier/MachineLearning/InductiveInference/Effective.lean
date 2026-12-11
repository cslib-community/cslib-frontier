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
that a uniformly decidable family is effectively identifiable exactly when the condition holds,
and that the condition even yields a total computable learner. A family has *finite thickness*
when each string lies in only finitely many of its languages; a uniformly decidable family of
finite thickness satisfies the condition, so it has such a learner.

For the forward direction, the telltale of `L i` is the content of a locking sequence found by a
uniform search in stages. Each stage extends the previous one by a sequence inside `L i` on which
the learner changes its conjecture, followed by the string with code `s` if it lies in `L i` and a
pause otherwise. If every search succeeded, the stages would form a text for `L i` on which the
learner never converges, so some search fails, and the learner is locked on the last stage.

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
* `Cslib.MachineLearning.InductiveInference.effectivelyIdentifiable_iff`: a uniformly decidable
  family is effectively identifiable iff its languages have uniformly r.e. telltales (a step
  towards Angluin's characterization).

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
have not been checked at the source. The forward direction uses pauses, so its hypothesis is a
learner that succeeds on texts with pauses. A learner for texts without pauses is made
pause-tolerant by repeating the last string, in the module
`CslibFrontier.MachineLearning.InductiveInference.Pauses`. The source check is tracked in #8452.
An original family separating the effective from the ineffective condition is in
`CslibFrontier.MachineLearning.InductiveInference.Diagonal`; Angluin's own example was not
checked.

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

/-- Whether a finite sequence presents a given string is computable. -/
private theorem computablePred_some_mem :
    ComputablePred fun q : List (Option α) × α => some q.2 ∈ q.1 := by
  classical
  exact (ComputablePred.exists_mem_list (p := fun q (o : Option α) => o = some q.2)
    (Primrec.eq.decide.to_comp.comp Computable.snd
      (Computable.option_some.comp (Computable.snd.comp Computable.fst))).computablePred
    Computable.fst).of_eq fun q => by simp

/-- Whether the strings presented by a finite sequence lie in `L i` is computable. -/
private theorem computablePred_content_subset {L : ℕ → Set α} (hL : UniformlyDecidable L) :
    ComputablePred fun p : List (Option α) × ℕ => content p.1 ⊆ L p.2 := by
  have hbad : ComputablePred fun q : (List (Option α) × ℕ) × Option α =>
      ∃ x ∈ q.2, x ∉ L q.1.2 :=
    ComputablePred.exists_mem_option
      (p := fun (q : (List (Option α) × ℕ) × Option α) x => x ∉ L q.1.2)
      (hL.not.comp (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
        Computable.snd)) Computable.snd
  refine ((ComputablePred.exists_mem_list (p := fun p (o : Option α) => ∃ x ∈ o, x ∉ L p.2)
    hbad Computable.fst).not).of_eq fun p => ?_
  simp only [Option.mem_def, not_exists, not_and, not_not]
  exact ⟨fun h x hx ↦ h _ (mem_content.mp hx) x rfl,
    fun h o ho x hx ↦ h (mem_content.mpr (hx ▸ ho))⟩

/-! ### Sufficiency of uniformly r.e. telltales -/

/-- The check made by Angluin's learner on `σ` for the index `i`, with the computable relation
`R` enumerating the telltales: every string with code below `σ.length` enumerated into the
telltale of `i` at an enumeration stage below `σ.length` has been presented, and every presented
string lies in `L i`. -/
private def AngluinCheck (L : ℕ → Set α) (R : ℕ × α → ℕ → Prop) (σ : List (Option α)) (i : ℕ) :
    Prop :=
  (∀ x : α, encode x < σ.length → (∃ k < σ.length, R (i, x) k) → some x ∈ σ) ∧
    content σ ⊆ L i

private theorem computablePred_angluinCheck {L : ℕ → Set α} (hL : UniformlyDecidable L)
    {R : ℕ × α → ℕ → Prop} (hR : ComputablePred (Function.uncurry R)) :
    ComputablePred fun p : List (Option α) × ℕ => AngluinCheck L R p.1 p.2 := by
  have hmem : ComputablePred fun q : (List (Option α) × ℕ) × α => some q.2 ∈ q.1.1 :=
    computablePred_some_mem.comp (Computable.pair (Computable.fst.comp Computable.fst)
      Computable.snd)
  have h₁ : ComputablePred fun p : List (Option α) × ℕ =>
      ∀ x : α, encode x < p.1.length → (∃ k < p.1.length, R (p.2, x) k) → some x ∈ p.1 :=
    ComputablePred.forall_encode_lt (p := fun p x => (∃ k < p.1.length, R (p.2, x) k) →
        some x ∈ p.1)
      ((ForMathlib.ComputablePred.exists_lt (p := fun q k => R (q.1.2, q.2) k)
        (hR.comp (Computable.pair (Computable.pair (Computable.snd.comp (Computable.fst.comp
          Computable.fst)) (Computable.snd.comp Computable.fst)) Computable.snd))
        (Computable.list_length.comp (Computable.fst.comp Computable.fst))).imp hmem)
      (Computable.list_length.comp Computable.fst)
  exact (ForMathlib.ComputablePred.and h₁ (computablePred_content_subset hL)).of_eq fun _ => Iff.rfl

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
    ((computablePred_angluinCheck hL hR).or (ForMathlib.ComputablePred.and
      (ComputablePred.nat_le (Computable.list_length.comp Computable.fst) Computable.snd)
      (ComputablePred.nat_le Computable.snd (Computable.list_length.comp Computable.fst))) |>.of_eq
        fun _ ↦ by rw [le_antisymm_iff, and_comm]) hex
  refine ⟨fun σ ↦ Nat.find (hex σ), hcomp, ?_⟩
  intro z' t ht
  refine ⟨fun _ ↦ trivial, ?_⟩
  have hz : ∃ z, L z = L z' := ⟨z', rfl⟩
  set z := Nat.find hz
  have hLz : L z = L z' := Nat.find_spec hz
  -- the presented data always lie in `L z`
  have hsub : ∀ n, content (t.take n) ⊆ L z := fun n ↦ hLz ▸ ht ▸ Text.content_take_subset t n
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
      exact hxi (hdata (hn rfl))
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
  ForMathlib.ComputablePred.and hS
    (ComputablePred.forall_encode_lt (p := fun p y => y ∉ S p.1)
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
  refine ⟨T, ForMathlib.ComputablePred.rePred_exists ?_, fun i ↦ ⟨?_, ?_, ?_⟩⟩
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
      ForMathlib.ComputablePred.and
        (hL.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (hL.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).not
    have hx : ComputablePred fun p : (ℕ × α) × α × ℕ =>
        IsLeastCode (L p.1.1 \ L p.2.2) p.1.2 :=
      (computablePred_isLeastCode (S := fun q : ℕ × ℕ => L q.1 \ L q.2) hdiff).comp
        (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.snd)) (Computable.snd.comp Computable.fst))
    exact (ForMathlib.ComputablePred.and hw
      (heq.or (ForMathlib.ComputablePred.and hwj hx))).of_eq fun _ ↦ Iff.rfl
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

/-! ### Necessity of uniformly r.e. telltales -/

/-- A learner identifying `A` by an index is defined on every finite sequence inside `A`. -/
private theorem IdentifiesIndex.dom {L : ℕ → Set α} {M : List (Option α) →. ℕ} {A : Set α}
    (h : IdentifiesIndex L M A) {σ : List (Option α)} (hσ : content σ ⊆ A) : (M σ).Dom := by
  obtain ⟨e, he⟩ := Text.exists_content_eq A
  have ht : Text.content (σ ++ω e) = A := by
    rw [Text.content_append, he, union_eq_right.mpr hσ]
  have := (h _ ht).1 (σ.length + 0)
  rwa [← ωSequence.append_take, ωSequence.take_zero, List.append_nil] at this

/-- If a learner identifying `A` by an index keeps the conjecture `a` on every extension inside `A`
of a finite sequence inside `A`, then `a` is an index of `A`. -/
private theorem IdentifiesIndex.eq_of_lock {L : ℕ → Set α} {M : List (Option α) →. ℕ}
    {A : Set α} (h : IdentifiesIndex L M A) {σ : List (Option α)} (hσ : content σ ⊆ A) {a : ℕ}
    (hlock : ∀ τ, content τ ⊆ A → a ∈ M (σ ++ τ)) : L a = A := by
  obtain ⟨e, he⟩ := Text.exists_content_eq A
  have ht : Text.content (σ ++ω e) = A := by
    rw [Text.content_append, he, union_eq_right.mpr hσ]
  obtain ⟨-, j, hj, hev⟩ := h _ ht
  obtain ⟨n, hn, hlen⟩ := (hev.and (eventually_ge_atTop σ.length)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlen
  rw [← ωSequence.append_take] at hn
  exact Part.mem_unique (hlock _ ((Text.content_take_subset e m).trans he.subset)) hn ▸ hj

section Search

variable (L : ℕ → Set α) (G : List (Option α) × ℕ → ℕ → Prop)

open Classical in
/-- The presentation added at stage `y` of the search for `L i`: the string with code `y` if it
lies in `L i`, and a pause otherwise. -/
private noncomputable def pres (i y : ℕ) : Option α :=
  (decode y).bind fun x ↦ cond (decide (x ∈ L i)) (some x) none

omit [Primcodable α] in
/-- A witness for one step of the search after a sequence `σ`: an extension on which the learner
changes its conjecture, with the two conjectures and the enumeration stages showing them. -/
private structure SearchWitness (α : Type*) where
  /-- The extension of `σ`. -/
  ext : List (Option α)
  /-- The conjecture on `σ`. -/
  conjBefore : ℕ
  /-- The conjecture on `σ ++ ext`. -/
  conjAfter : ℕ
  /-- The enumeration stage witnessing `conjBefore`. -/
  stageBefore : ℕ
  /-- The enumeration stage witnessing `conjAfter`. -/
  stageAfter : ℕ

omit [Primcodable α] in
/-- A search witness as the tuple of its fields. -/
private def SearchWitness.equivTuple : SearchWitness α ≃ List (Option α) × ℕ × ℕ × ℕ × ℕ where
  toFun w := (w.ext, w.conjBefore, w.conjAfter, w.stageBefore, w.stageAfter)
  invFun := fun (τ, a, b, k₁, k₂) => ⟨τ, a, b, k₁, k₂⟩
  left_inv w := by cases w; rfl
  right_inv := fun (_, _, _, _, _) => rfl

private instance : Primcodable (SearchWitness α) :=
  Primcodable.ofEquiv _ SearchWitness.equivTuple

/-- The condition searched for after `σ`: the extension stays inside `L i`, and `G` witnesses
distinct conjectures on `σ` and on `σ` followed by the extension, of the learner whose graph `G`
enumerates. -/
private def NextCond (i : ℕ) (σ : List (Option α)) (w : SearchWitness α) : Prop :=
  content w.ext ⊆ L i ∧ G (σ, w.conjBefore) w.stageBefore ∧
    G (σ ++ w.ext, w.conjAfter) w.stageAfter ∧ w.conjBefore ≠ w.conjAfter

open Classical in
/-- The extension found by the search after `σ`, if any. -/
private noncomputable def next (i : ℕ) (σ : List (Option α)) : Part (List (Option α)) :=
  Nat.rfindOpt fun n ↦ (decode (α := SearchWitness α) n).bind fun w ↦
    cond (decide (NextCond L G i σ w)) (some w.ext) none

/-- The stages of the search for a locking sequence of `L i`: each stage extends the previous one
by an extension on which the learner changes its conjecture, followed by the next string of
`L i`. A stage is undefined once a search fails. -/
private noncomputable def stage (q : ℕ × ℕ) : Part (List (Option α)) :=
  q.2.rec (Part.some []) fun y IH ↦ IH.bind fun σ ↦
    (next L G q.1 σ).map fun τ ↦ σ ++ τ ++ [pres L q.1 y]

variable {L G}

private theorem exists_of_mem_next {i : ℕ} {σ τ : List (Option α)}
    (h : τ ∈ next L G i σ) : ∃ w, NextCond L G i σ w ∧ w.ext = τ := by
  classical
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  cases hd : decode (α := SearchWitness α) n with
  | none => simp [hd] at hn
  | some w =>
    by_cases hc : NextCond L G i σ w
    · exact ⟨w, hc, by simpa [hd, hc] using hn⟩
    · simp [hd, hc] at hn

private theorem next_dom_of {i : ℕ} {σ : List (Option α)} {w}
    (hw : NextCond L G i σ w) : (next L G i σ).Dom := by
  classical
  exact Nat.rfindOpt_dom.mpr ⟨encode w, w.ext, by simp [encodek, hw]⟩

private theorem mem_of_pres_eq_some {i y : ℕ} {x : α} (h : pres L i y = some x) : x ∈ L i := by
  unfold pres at h
  cases hd : decode (α := α) y with
  | none => simp [hd] at h
  | some z =>
    by_cases hz : z ∈ L i
    · simp only [hd, hz, decide_true, Bool.cond_true, Option.bind_some, Option.some.injEq] at h
      exact h ▸ hz
    · simp [hd, hz] at h

private theorem content_subset_of_mem_stage {i s : ℕ} {σ : List (Option α)}
    (h : σ ∈ stage L G (i, s)) : content σ ⊆ L i := by
  classical
  induction s generalizing σ with
  | zero => exact (Part.mem_some_iff.mp h) ▸ by simp
  | succ s ih =>
    obtain ⟨σ₀, h₀, h₁⟩ := Part.mem_bind_iff.mp h
    obtain ⟨τ, hτ, rfl⟩ := Part.mem_map_iff _ |>.mp h₁
    obtain ⟨w, ⟨hsub, -⟩, rfl⟩ := exists_of_mem_next hτ
    simp only [content_append]
    exact union_subset (union_subset (ih h₀) hsub) fun x hx ↦
      mem_of_pres_eq_some (List.mem_singleton.mp (mem_content.mp hx)).symm

private theorem stage_dom_of_le {i s s' : ℕ} (hs : s ≤ s') (h : (stage L G (i, s')).Dom) :
    (stage L G (i, s)).Dom := by
  induction s', hs using Nat.le_induction with
  | base => exact h
  | succ s' _ ih => exact ih (Part.Dom.of_bind h)

private theorem prefix_of_mem_stage {i s s' : ℕ} (hs : s ≤ s') {σ σ' : List (Option α)}
    (h : σ ∈ stage L G (i, s)) (h' : σ' ∈ stage L G (i, s')) : σ <+: σ' := by
  induction s', hs using Nat.le_induction generalizing σ' with
  | base => exact (Part.mem_unique h h') ▸ List.prefix_rfl
  | succ s' _ ih =>
    obtain ⟨σ₀, h₀, h₁⟩ := Part.mem_bind_iff.mp h'
    obtain ⟨τ, -, rfl⟩ := Part.mem_map_iff _ |>.mp h₁
    exact (ih h₀).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

/-- The search ends: some stage `σ` is defined and the search after it fails. Otherwise the stages
converge to a text for `L i` on which the learner changes its conjecture at every stage. -/
private theorem exists_stage_not_dom_next {i : ℕ} {M : List (Option α) →. ℕ}
    (hG : ∀ q, q.2 ∈ M q.1 ↔ ∃ k, G q k) (hM : IdentifiesIndex L M (L i)) :
    ∃ s, ∃ σ ∈ stage L G (i, s), ¬(next L G i σ).Dom := by
  by_contra! H
  have hdom : ∀ s, (stage L G (i, s)).Dom := fun s ↦ by
    induction s with
    | zero => trivial
    | succ s ih => exact ⟨ih, H _ _ (Part.get_mem ih)⟩
  let σs : ℕ → List (Option α) := fun s ↦ (stage L G (i, s)).get (hdom s)
  let τs : ℕ → List (Option α) := fun s ↦ (next L G i (σs s)).get (H _ _ (Part.get_mem _))
  have hsucc : ∀ s, σs (s + 1) = σs s ++ τs s ++ [pres L i s] := fun s ↦
    Part.mem_unique (Part.get_mem _)
      (Part.mem_bind (Part.get_mem _) (Part.mem_map _ (Part.get_mem _)))
  have hpre : ∀ s, σs s ++ τs s <+: σs (s + 1) := fun s ↦ hsucc s ▸ List.prefix_append _ _
  have hlen : ∀ s, s ≤ (σs s).length := fun s ↦ by
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih => rw [hsucc s]; simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨t, ht⟩ := Text.exists_take_eq σs
    (fun s ↦ (List.prefix_append _ _).trans (hpre s)) hlen
  have htake : ∀ s, σs s ++ τs s = t.take (σs s ++ τs s).length := fun s ↦ by
    have := List.prefix_iff_eq_take.mp (hpre s)
    rwa [← ht (s + 1), ωSequence.take_take, min_eq_right (hpre s).length_le] at this
  have hcontent : t.content = L i := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨n, hn⟩ := Text.mem_content.mp hx
      have hlt : n < (σs (n + 1)).length := hlen (n + 1)
      have := ωSequence.getElem?_take (s := t) hlt
      rw [ht (n + 1), hn] at this
      exact content_subset_of_mem_stage (Part.get_mem (hdom (n + 1)))
        (mem_content.mpr (List.mem_of_getElem? this))
    · have hpres : pres L i (encode x) = some x := by simp [pres, encodek, hx]
      have hmem : some x ∈ σs (encode x + 1) := by rw [hsucc, hpres]; simp
      rw [← ht] at hmem
      exact Text.content_take_subset t _ (mem_content.mpr hmem)
  obtain ⟨-, j, -, hev⟩ := hM t hcontent
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨w, ⟨-, ha, hb, hab⟩, hτ⟩ :=
    exists_of_mem_next (Part.get_mem (H _ _ (Part.get_mem (hdom N))))
  have ha : w.conjBefore ∈ M (σs N) := (hG (σs N, w.conjBefore)).mpr ⟨_, ha⟩
  have hτ' : w.ext = τs N := hτ
  have hb : w.conjAfter ∈ M (σs N ++ τs N) := hτ' ▸ (hG (σs N ++ w.ext, w.conjAfter)).mpr ⟨_, hb⟩
  rw [← ht N] at ha
  rw [htake N] at hb
  exact hab ((Part.mem_unique ha (hN _ (hlen N))).trans
    (Part.mem_unique (hN _ ((hlen N).trans (by simp))) hb))

/-- At a stage after which the search fails, the learner is locked on one conjecture for every
extension inside `L i`. -/
private theorem exists_lock_of_not_dom_next {i s : ℕ} {σ : List (Option α)}
    {M : List (Option α) →. ℕ} (hG : ∀ q, q.2 ∈ M q.1 ↔ ∃ k, G q k)
    (hM : IdentifiesIndex L M (L i)) (hσ : σ ∈ stage L G (i, s)) (hnext : ¬(next L G i σ).Dom) :
    ∃ a, ∀ τ, content τ ⊆ L i → a ∈ M (σ ++ τ) := by
  have hσL := content_subset_of_mem_stage hσ
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp (hM.dom hσL)
  refine ⟨a, fun τ hτ ↦ ?_⟩
  have hστ : content (σ ++ τ) ⊆ L i := by rw [content_append]; exact union_subset hσL hτ
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (hM.dom hστ)
  obtain ⟨k₁, hk₁⟩ := (hG (σ, a)).mp ha
  obtain ⟨k₂, hk₂⟩ := (hG (σ ++ τ, b)).mp hb
  by_cases hab : a = b
  · exact hab ▸ hb
  · exact absurd (next_dom_of (w := ⟨τ, a, b, k₁, k₂⟩) ⟨hτ, hk₁, hk₂, hab⟩) hnext

/-- The search is partial computable: each step is an unbounded search for a witness, which a
uniformly decidable family and a computable enumeration of the learner's graph make decidable. -/
private theorem partrec_stage (hL : UniformlyDecidable L)
    (hGc : ComputablePred (Function.uncurry G)) : Partrec (stage L G) := by
  classical
  have hw : Primrec (SearchWitness.equivTuple (α := α)) := Primrec.of_equiv
  have hext : Computable fun w : SearchWitness α ↦ w.ext :=
    (Primrec.fst.comp hw).to_comp.of_eq fun _ ↦ rfl
  have hconjBefore : Computable fun w : SearchWitness α ↦ w.conjBefore :=
    (Primrec.fst.comp (Primrec.snd.comp hw)).to_comp.of_eq fun _ ↦ rfl
  have hconjAfter : Computable fun w : SearchWitness α ↦ w.conjAfter :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw))).to_comp.of_eq fun _ ↦ rfl
  have hstageBefore : Computable fun w : SearchWitness α ↦ w.stageBefore :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw)))).to_comp.of_eq
      fun _ ↦ rfl
  have hstageAfter : Computable fun w : SearchWitness α ↦ w.stageAfter :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw)))).to_comp.of_eq
      fun _ ↦ rfl
  have hpres : Computable fun q : ℕ × ℕ => pres L q.1 q.2 :=
    Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond (hL.decide.comp (Computable.pair (Computable.fst.comp Computable.fst)
        Computable.snd)) (Computable.option_some.comp Computable.snd)
        (Computable.const none)).to₂
  have hcond : ComputablePred fun q : (ℕ × List (Option α)) × SearchWitness α =>
      NextCond L G q.1.1 q.1.2 q.2 := by
    have hσ : Computable fun q : (ℕ × List (Option α)) × SearchWitness α ↦ q.1.2 :=
      Computable.snd.comp Computable.fst
    have hτ := hext.comp (Computable.snd (α := ℕ × List (Option α)))
    have ha := hconjBefore.comp (Computable.snd (α := ℕ × List (Option α)))
    have hb := hconjAfter.comp (Computable.snd (α := ℕ × List (Option α)))
    have c₁ := (computablePred_content_subset hL).comp
      (Computable.pair hτ (Computable.fst.comp Computable.fst))
    have c₂ := hGc.comp (Computable.pair (Computable.pair hσ ha)
      (hstageBefore.comp Computable.snd))
    have c₃ := hGc.comp (Computable.pair (Computable.pair (Computable.list_append.comp hσ hτ) hb)
      (hstageAfter.comp Computable.snd))
    have c₄ := (Primrec.eq.decide.to_comp.comp ha hb).computablePred.not
    exact (ForMathlib.ComputablePred.and c₁
      (ForMathlib.ComputablePred.and c₂
        (ForMathlib.ComputablePred.and c₃ c₄))).of_eq fun _ ↦ Iff.rfl
  have hnext : Partrec fun q : ℕ × List (Option α) => next L G q.1 q.2 :=
    (Partrec.rfindOpt (Computable.option_bind
      ((Computable.decode (α := SearchWitness α)).comp Computable.snd)
      (Computable.cond (hcond.decide.comp (Computable.pair (Computable.fst.comp Computable.fst)
        Computable.snd)) (Computable.option_some.comp (hext.comp Computable.snd))
        (Computable.const none)).to₂).to₂).of_eq fun _ ↦ rfl
  have hstep : Computable fun q : ((ℕ × ℕ) × ℕ × List (Option α)) × List (Option α) =>
      q.1.2.2 ++ q.2 ++ [pres L q.1.1.1 q.1.2.1] := by
    have harg : Computable fun q : ((ℕ × ℕ) × ℕ × List (Option α)) × List (Option α) =>
        (q.1.1.1, q.1.2.1) :=
      (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have hp := hpres.comp harg
    exact Computable.list_append.comp (Computable.list_append.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
      (Computable.list_cons.comp hp (Computable.const []))
  have hh : Partrec₂ fun (q : ℕ × ℕ) (p : ℕ × List (Option α)) ↦
      (next L G q.1 p.2).map fun τ ↦ p.2 ++ τ ++ [pres L q.1 p.1] := by
    have harg : Computable fun q : (ℕ × ℕ) × ℕ × List (Option α) => (q.1.1, q.2.2) :=
      (Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)
    have hn : Partrec fun q : (ℕ × ℕ) × ℕ × List (Option α) => next L G q.1.1 q.2.2 :=
      (hnext.comp harg).of_eq fun _ ↦ rfl
    exact Partrec.map hn hstep.to₂
  exact (Partrec.nat_rec (f := fun q : ℕ × ℕ ↦ q.2) (g := fun _ ↦ Part.some [])
    Computable.snd (Partrec.const' _) hh).of_eq fun _ ↦ rfl

end Search

/-- A step towards Angluin's characterization, not presented as a verified formalization of
[Angluin1980] (primary source not checked, tracked in #8452): the languages of an effectively
identifiable, uniformly decidable family have uniformly r.e. telltales. After [Angluin1980], the
telltale of `L i` is the content of a locking sequence found by search: starting from the empty
sequence, extend by any sequence inside `L i` on which the learner changes its conjecture, then by
the string with code `s` if it lies in `L i` (a pause otherwise). If the search never failed, the
stages would form a text for `L i` on which the learner never converges. -/
private theorem exists_rePred_isTelltale_of_effectivelyIdentifiable {L : ℕ → Set α}
    (hL : UniformlyDecidable L) (h : EffectivelyIdentifiable L) :
    ∃ T : ℕ → Set α, (REPred fun p : ℕ × α => p.2 ∈ T p.1) ∧
      ∀ i, IsTelltale (range L) (L i) (T i) := by
  classical
  obtain ⟨M, hMp, hM⟩ := h
  obtain ⟨G, hGc, hG⟩ := hMp.rePred_mem.exists_computablePred
  let T : ℕ → Set α := fun i ↦ {x | ∃ s, ∃ σ ∈ stage L G (i, s), some x ∈ σ}
  refine ⟨T, ?_, fun i ↦ ?_⟩
  · have hfind : Partrec fun p : ℕ × α =>
        Nat.rfind fun s ↦ (stage L G (p.1, s)).map fun σ ↦ decide (some p.2 ∈ σ) :=
      Partrec.rfind (Partrec.map ((partrec_stage hL hGc).comp (Computable.pair
        (Computable.fst.comp Computable.fst) Computable.snd))
        (computablePred_some_mem.decide.comp (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))).to₂)
    refine hfind.dom_re.of_eq fun p ↦ ?_
    refine Nat.rfind_dom.trans ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun ⟨s, σ, hσ, hx⟩ ↦ ⟨s, ?_, fun hm ↦ ?_⟩⟩
    · obtain ⟨σ, hσ, hx⟩ := (Part.mem_map_iff _).mp hn
      exact ⟨n, σ, hσ, of_decide_eq_true hx⟩
    · exact (Part.mem_map_iff _).mpr ⟨σ, hσ, decide_eq_true hx⟩
    · exact stage_dom_of_le hm.le (Part.dom_iff_mem.mpr ⟨σ, hσ⟩)
  · obtain ⟨S, σ, hσ, hnext⟩ := exists_stage_not_dom_next hG (hM i)
    have hTσ : T i = content σ := by
      refine Subset.antisymm (fun x ⟨s, σ', hσ', hx⟩ ↦ ?_) fun x hx ↦ ⟨S, σ, hσ, mem_content.mp hx⟩
      rcases le_or_gt s S with hs | hs
      · exact mem_content.mpr ((prefix_of_mem_stage hs hσ' hσ).subset hx)
      · have hd : (stage L G (i, S + 1)).Dom :=
          stage_dom_of_le hs (Part.dom_iff_mem.mpr ⟨_, hσ'⟩)
        obtain ⟨hdS, hdn⟩ := hd
        exact absurd (Part.get_eq_of_mem hσ hdS ▸ hdn) hnext
    obtain ⟨a, hlock⟩ := exists_lock_of_not_dom_next hG (hM i) hσ hnext
    have hσL := content_subset_of_mem_stage hσ
    refine ⟨hTσ ▸ content_finite σ, hTσ ▸ hσL, ?_⟩
    rintro _ ⟨j, rfl⟩ hTj hss
    have hj : L a = L j := (hM j).eq_of_lock (hTσ ▸ hTj) fun τ hτ ↦ hlock τ (hτ.trans hss.subset)
    exact hss.ne (hj.symm.trans ((hM i).eq_of_lock hσL hlock))

/-- A step towards Angluin's characterization, not presented as a verified formalization of
[Angluin1980] (primary source not checked, tracked in #8452): a uniformly decidable family is
effectively identifiable exactly when its languages have uniformly r.e. telltales, after
[Angluin1980]. The forward direction takes as telltale the content of a locking sequence found by
search; the backward one is `exists_computable_identifiesIndex_of_isTelltale`, which even gives a
total learner.

Model differences that may separate this from the source: texts may contain pauses and the
empty language is allowed. The forward direction uses pauses (a string outside `L i` is replaced
by one), so it assumes a learner that succeeds on texts with pauses. A learner for texts without
pauses is made pause-tolerant by repeating the last string (module
`CslibFrontier.MachineLearning.InductiveInference.Pauses`). -/
theorem effectivelyIdentifiable_iff {L : ℕ → Set α} (hL : UniformlyDecidable L) :
    EffectivelyIdentifiable L ↔ ∃ T : ℕ → Set α, (REPred fun p : ℕ × α => p.2 ∈ T p.1) ∧
      ∀ i, IsTelltale (range L) (L i) (T i) :=
  ⟨exists_rePred_isTelltale_of_effectivelyIdentifiable hL, fun ⟨_, hT, htell⟩ ↦
    let ⟨_, hM, h⟩ := exists_computable_identifiesIndex_of_isTelltale hL hT htell
    ⟨_, hM.partrec, h⟩⟩

end Cslib.MachineLearning.InductiveInference
