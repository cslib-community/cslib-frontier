/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.InductiveInference.Patterns
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Effective identification of pattern languages

Membership in a pattern language is decidable uniformly in the pattern, so the pattern languages,
indexed by the codes of their patterns, form a uniformly decidable family. With their finite
thickness (`Pattern.finiteThickness_range_language`) this makes them identifiable from text by a
total computable learner. This is a step towards Angluin's theorem that the pattern languages are
identifiable from text [Angluin1980Patterns], milestone 5 of #8452. The proof goes through finite
thickness, not through Angluin's algorithm, and the source was not checked.

Membership is decided by a bounded search. A string `w` lies in the language of `p` exactly when
some list of `|p|` nonempty substrings of `w`, used as the values of the variables `0, …, |p| - 1`
of the canonical renaming of `p`, turns it into `w`.

## Main definitions

- `Pattern.family`: the pattern languages indexed by the codes of their patterns.

## Main statements

- `Pattern.computablePred_mem_language`: membership is computable in the pattern and the string.
- `Pattern.uniformlyDecidable_family`: the indexed family is uniformly decidable.
- `Pattern.exists_computable_identifiesIndex_family`: a total computable learner identifies every
  pattern language by an index.
-/

public section

open Set Encodable

namespace Cslib.MachineLearning.InductiveInference

namespace Pattern

variable {α : Type*}

/-! ### The bounded search -/

/-- The lists of length `n` with entries from `C`. -/
private def assignments {β : Type*} (C : List β) (n : ℕ) : List (List β) :=
  (fun acc ↦ C.flatMap fun u ↦ acc.map (u :: ·))^[n] [[]]

private theorem assignments_succ {β : Type*} (C : List β) (n : ℕ) :
    assignments C (n + 1) = C.flatMap fun u ↦ (assignments C n).map (u :: ·) :=
  Function.iterate_succ_apply' _ _ _

private theorem mem_assignments {β : Type*} {C : List β} {n : ℕ} {g : List β} :
    g ∈ assignments C n ↔ g.length = n ∧ ∀ u ∈ g, u ∈ C := by
  induction n generalizing g with
  | zero => cases g <;> simp [assignments]
  | succ n ih =>
    rw [assignments_succ]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, g', hg', rfl⟩
      obtain ⟨hl, hm⟩ := ih.mp hg'
      exact ⟨by simp [hl], List.forall_mem_cons.mpr ⟨hu, hm⟩⟩
    · rintro ⟨hl, hm⟩
      cases g with
      | nil => simp at hl
      | cons u g' =>
        exact ⟨u, hm u List.mem_cons_self, g',
          ih.mpr ⟨by simpa using hl, fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- The substrings (infixes) of `w`, with repetitions. -/
private def infixes (w : List α) : List (List α) :=
  (List.range (w.length + 1)).flatMap fun i ↦
    (List.range (w.length + 1)).map fun j ↦ (w.drop i).take j

private theorem mem_infixes_of_isInfix {u w : List α} (h : u <:+: w) : u ∈ infixes w := by
  obtain ⟨s, t, rfl⟩ := h
  simp only [infixes, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨s.length, by simp; omega, u.length, by simp; omega, ?_⟩
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- An assignment `g` of strings to the variables `0, …, |g| - 1` **matches** `w` against `p`:
its strings are nonempty, and substituting them into the canonical renaming of `p` gives `w`. -/
private def MatchesWith (p : Pattern α) (w : List α) (g : List (List α)) : Prop :=
  (∀ u ∈ g, u ≠ []) ∧ p.canonical.subst (fun v ↦ g.getD v []) = w

/-- The bounded search for membership: `w` lies in the language of `p` exactly when an assignment
of `|p|` substrings of `w` matches it against `p`. -/
private theorem mem_language_iff_exists {p : Pattern α} {w : List α} :
    w ∈ p.language ↔ ∃ g ∈ assignments (infixes w) p.length, MatchesWith p w g := by
  constructor
  · intro hw
    have hlen := length_le_of_mem_language hw
    rw [← language_canonical] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    classical
    let g : List (List α) := (List.range p.length).map fun v ↦
      if (.inr v : α ⊕ ℕ) ∈ p.canonical then f v else p.canonical.subst f
    have hg : ∀ v < p.length, g.getD v [] =
        if (.inr v : α ⊕ ℕ) ∈ p.canonical then f v else p.canonical.subst f := fun v hv ↦ by
      simp [g, List.getD_eq_getElem?_getD, hv]
    refine ⟨g, mem_assignments.mpr ⟨by simp [g], fun u hu ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
      split_ifs with hv
      · refine mem_infixes_of_isInfix (List.infix_of_mem_flatten ?_)
        exact List.mem_map.mpr ⟨.inr v, hv, rfl⟩
      · exact mem_infixes_of_isInfix (List.infix_refl _)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      split_ifs with hvar
      · exact hf v hvar
      · rw [List.mem_range] at hv
        exact List.ne_nil_of_length_pos (by omega)
    · exact subst_congr fun v hv ↦ by
        simp only [hg v (lt_length_of_mem_canonical hv), hv, ↓reduceIte]
  · rintro ⟨g, hg, hne, rfl⟩
    obtain ⟨hl, -⟩ := mem_assignments.mp hg
    rw [← language_canonical]
    refine ⟨_, fun v hv ↦ ?_, rfl⟩
    have hvg : v < g.length := hl ▸ lt_length_of_mem_canonical hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvg, Option.getD_some]
    exact hne _ (List.getElem_mem hvg)

/-! ### Computability -/

variable [Primcodable α]

private theorem primrec_assignments {β : Type*} [Primcodable β] :
    Primrec₂ (assignments : List β → ℕ → List (List β)) :=
  (Primrec.nat_iterate (h := fun (q : List β × ℕ) acc ↦ q.1.flatMap fun u ↦ acc.map (u :: ·))
    Primrec.snd (Primrec.const [[]])
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).of_eq
    fun _ ↦ rfl

private theorem primrec_infixes : Primrec (infixes : List α → List (List α)) :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp Primrec.fst)))
      (Primrec.list_take.comp Primrec.snd
        (Primrec.list_drop.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp Primrec.fst))).to₂).to₂

private theorem primrec_subst :
    Primrec₂ fun (g : List (List α)) (p : Pattern α) ↦ p.subst fun v ↦ g.getD v [] := by
  have helim : Primrec fun r : (List (List α) × Pattern α) × (α ⊕ ℕ) ↦
      r.2.elim (fun a ↦ [a]) fun v ↦ r.1.1.getD v [] :=
    (Primrec.sumCasesOn Primrec.snd
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂
      ((Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂).of_eq fun r ↦ by cases r.2 <;> rfl
  exact Primrec.list_flatMap (g := fun (q : List (List α) × Pattern α) (s : α ⊕ ℕ) ↦
    s.elim (fun a ↦ [a]) fun v ↦ q.1.getD v [])
    Primrec.snd helim.to₂

private theorem primrec_canonical : Primrec (canonical : Pattern α → Pattern α) := by
  have hvars : Primrec (vars : Pattern α → List ℕ) :=
    (Primrec.list_flatMap Primrec.id
      ((Primrec.sumCasesOn Primrec.snd (Primrec.const []).to₂
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂)).to₂).of_eq fun p ↦ by
      induction p with
      | nil => rfl
      | cons s p ih => cases s <;> simp_all [vars, List.filterMap_cons]
  have hsym : Primrec₂ fun (p : Pattern α) (s : α ⊕ ℕ) ↦ Sum.map id (p.vars.idxOf ·) s :=
    (Primrec.sumCasesOn Primrec.snd (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.sumInr.comp (Primrec.list_idxOf.comp Primrec.snd
        (hvars.comp (Primrec.fst.comp Primrec.fst)))).to₂).of_eq fun q ↦ by cases q.2 <;> rfl
  exact Primrec.list_map Primrec.id hsym

/-- Membership in a pattern language is computable in the pattern and the string. -/
theorem computablePred_mem_language :
    ComputablePred fun q : Pattern α × List α ↦ q.2 ∈ q.1.language := by
  classical
  have hne : ComputablePred fun r : (Pattern α × List α) × List (List α) ↦ ∀ u ∈ r.2, u ≠ [] :=
    Computable.computablePred ((Primrec.list_all Primrec.snd
      (Primrec.nat_lt.decide.comp (Primrec.const 0)
        (Primrec.list_length.comp Primrec.snd)).to₂).to_comp.of_eq fun r ↦ by
      rw [Bool.eq_iff_iff]
      simp [List.length_pos_iff_ne_nil])
  have heq : ComputablePred fun r : (Pattern α × List α) × List (List α) ↦
      r.1.1.canonical.subst (fun v ↦ r.2.getD v []) = r.1.2 :=
    ComputablePred.eq (primrec_subst.comp Primrec.snd
      (primrec_canonical.comp (Primrec.fst.comp Primrec.fst))).to_comp
      (Primrec.snd.comp Primrec.fst).to_comp
  refine (ComputablePred.exists_mem_list (p := fun q g ↦ MatchesWith q.1 q.2 g)
    (hne.and heq) (primrec_assignments.comp (primrec_infixes.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).to_comp).of_eq fun q ↦ ?_
  exact mem_language_iff_exists.symm

/-! ### The indexed family -/

/-- The pattern languages indexed by the codes of their patterns; an index that codes no pattern
names the language `{[]}` of the empty pattern. -/
@[expose] def family (i : ℕ) : Set (List α) :=
  ((decode i : Option (Pattern α)).getD []).language

@[simp] theorem family_encode (p : Pattern α) : family (encode p) = p.language := by
  simp [family]

theorem range_family : range (family (α := α)) = range language := by
  ext A
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨encode p, family_encode p⟩

theorem uniformlyDecidable_family : UniformlyDecidable (family (α := α)) :=
  computablePred_mem_language.comp
    (((Primrec.option_getD.comp (Primrec.decode (α := Pattern α))
      (Primrec.const [])).comp Primrec.fst).pair
      Primrec.snd).to_comp

/-- A step towards [Angluin1980Patterns] (source not checked, tracked in #8452): a total
computable learner identifies every pattern language by an index into `family`. The proof goes
through finite thickness, not through Angluin's algorithm. -/
theorem exists_computable_identifiesIndex_family :
    ∃ M : List (Option (List α)) → ℕ, Computable M ∧
      ∀ i, IdentifiesIndex family (fun σ ↦ Part.some (M σ)) (family (α := α) i) :=
  exists_computable_identifiesIndex_of_finiteThickness (uniformlyDecidable_family (α := α))
    (range_family (α := α) ▸ finiteThickness_range_language)

theorem effectivelyIdentifiable_family : EffectivelyIdentifiable (family (α := α)) :=
  let ⟨_, hM, h⟩ := exists_computable_identifiesIndex_family (α := α)
  ⟨_, hM.partrec, h⟩

end Pattern

end Cslib.MachineLearning.InductiveInference
