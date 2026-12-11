/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Trace.DependenceOrder
public import Mathlib.Data.Finset.NoncommProd

/-!
# Cartier–Foata normal form for Mazurkiewicz traces

Every trace `t : Cslib.Language.Trace I` over an independence alphabet `(α, I)` admits a unique
factorization as a product of nonempty cliques of pairwise independent letters—called **steps**
(`Trace.Step I`)—such that every letter in each step depends on at least one letter in the
preceding step (`Trace.IsFoataNormalForm`). This is the **Cartier–Foata normal form**
(Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8 [DiekertMetivier1997]).

The normal form agrees layer by layer with the dependence order `Trace.Occ t`: the `k`-th Foata
step consists precisely of the letters carried by occurrences of dependence height `k`
(`Trace.mem_foataStep_iff_exists_depHeight`), layer `0` consists of the minimal occurrences
(`Trace.mem_foataStep_zero_iff_exists_isMin`), and the number of Foata steps equals the height
(maximum chain cardinality) of the dependence poset (`Trace.foataLength_eq_iff_depHeight`).

## Main definitions

* `Cslib.Language.Trace.Step`: a nonempty finite set of pairwise `I`-independent letters.
* `Cslib.Language.Trace.Step.toTrace`: the trace denoted by a step via `Finset.noncommProd`.
* `Cslib.Language.Trace.Step.FoataLinked`: every letter in the second step depends on some letter
  in the first step.
* `Cslib.Language.Trace.IsFoataNormalForm`: consecutive steps are `Step.FoataLinked`.
* `Cslib.Language.Trace.FoataNormalForm`: bundled Cartier–Foata normal form.
* `Cslib.Language.Trace.foataNormalForm`, `Trace.foataEquiv`: canonical map and equivalence
  `Trace I ≃ FoataNormalForm I`.

## Main results

* `Cslib.Language.Trace.existsUnique_foataNormalForm`: existence and uniqueness of the
  Cartier–Foata normal form [DiekertMetivier1997].
* `Cslib.Language.Trace.mem_foataStep_iff_exists_depHeight`: the `k`-th Foata step consists
  exactly of the letters of occurrences at dependence height `k`.
* `Cslib.Language.Trace.mem_foataStep_zero_iff_exists_isMin`: layer `0` consists of the letters
  of minimal elements of the dependence order.
* `Cslib.Language.Trace.foataLength_eq_iff_depHeight`: the number of Foata layers equals the
  height (maximum chain cardinality) of the dependence order.

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
-/

public section

universe u

namespace Cslib.Language.Trace

variable {α : Type u} {I : SimpleGraph α}

/-- A **step** (nonempty clique of pairwise independent letters) over an independence graph `I`
[DiekertMetivier1997]. -/
@[ext]
structure Step (I : SimpleGraph α) where
  /-- The finite set of letters executed concurrently in this step. -/
  letters : Finset α
  /-- Every step contains at least one letter. -/
  nonempty : letters.Nonempty
  /-- Distinct letters in a step are independent. -/
  indep : (letters : Set α).Pairwise I.Adj

namespace Step

private theorem commute_of_pairwise {s : Finset α} (hs : (s : Set α).Pairwise I.Adj) :
    (s : Set α).Pairwise (Function.onFun Commute (Trace.of I)) :=
  fun _ ha _ hb h => Trace.commute_of I (hs ha hb h)

/-- Product of a finite set of pairwise independent letters in `Trace I`. -/
private def prodIndep (s : Finset α) (hs : (s : Set α).Pairwise I.Adj) : Trace I :=
  s.noncommProd (Trace.of I) (commute_of_pairwise hs)

private theorem prodIndep_insert [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (hs : ((insert a s : Finset α) : Set α).Pairwise I.Adj) :
    prodIndep (insert a s) hs =
      Trace.of I a * prodIndep s (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) :=
  Finset.noncommProd_insert_of_notMem s a (Trace.of I) (commute_of_pairwise hs) ha

private theorem length_prodIndep (s : Finset α) (hs : (s : Set α).Pairwise I.Adj) :
    (prodIndep s hs).length = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prodIndep, Finset.noncommProd_empty, length_one, Finset.card_empty]
  | @insert a s ha ih =>
    have hs' : (s : Set α).Pairwise I.Adj :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    rw [prodIndep_insert ha hs, length_mul, length_of, ih hs', Finset.card_insert_of_notMem ha,
      Nat.add_comm]

private theorem count_prodIndep [DecidableEq α] (s : Finset α) (hs : (s : Set α).Pairwise I.Adj)
    (a : α) : (prodIndep s hs).count a = if a ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prodIndep, Finset.noncommProd_empty, count_one, Finset.notMem_empty, ↓reduceIte]
  | @insert b s hb ih =>
    have hs' : (s : Set α).Pairwise I.Adj :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    rw [prodIndep_insert hb hs, count_mul, count_of, ih hs']
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, hb, Finset.mem_insert_self, Nat.add_zero]
    · simp only [hba, Ne.symm hba, ↓reduceIte, Finset.mem_insert, false_or, Nat.zero_add]

private theorem mem_prodIndep_iff (s : Finset α) (hs : (s : Set α).Pairwise I.Adj) (a : α) :
    a ∈ prodIndep s hs ↔ a ∈ s := by
  classical
  rw [mem_iff_count_pos, count_prodIndep]
  by_cases ha : a ∈ s
  · simp only [ha, ↓reduceIte, Nat.zero_lt_one]
  · simp only [ha, ↓reduceIte, lt_self_iff_false]

private theorem prodIndep_dvd_iff {s : Finset α} (hs : (s : Set α).Pairwise I.Adj) {t : Trace I} :
    prodIndep s hs ∣ t ↔ ∀ a ∈ s, Trace.of I a ∣ t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [prodIndep, Finset.noncommProd_empty, one_dvd, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true]
  | @insert a s ha ih =>
    have hs' : (s : Set α).Pairwise I.Adj :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    constructor
    · intro hdvd b hb
      rw [prodIndep_insert ha hs] at hdvd
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact dvd_trans (dvd_mul_right _ _) hdvd
      · have hcomm : Commute (Trace.of I a) (prodIndep s hs') :=
          Finset.noncommProd_commute s (Trace.of I) (commute_of_pairwise hs') (Trace.of I a)
            fun x hx => Trace.commute_of I (hs (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx)))
        have hdvd' : prodIndep s hs' ∣ t := by
          rw [hcomm.eq] at hdvd
          exact dvd_trans (dvd_mul_right _ _) hdvd
        exact (ih hs').mp hdvd' b hbs
    · intro hall
      obtain ⟨t', ht'⟩ := hall a (Finset.mem_insert_self a s)
      have hall' : ∀ b ∈ s, Trace.of I b ∣ t' := by
        intro b hb
        have hba : I.Adj a b := hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun h => ha (h ▸ hb))
        have hdvd_b : Trace.of I b ∣ Trace.of I a * t' := ht' ▸ hall b (Finset.mem_insert_of_mem hb)
        exact of_dvd_mul_of_forall_adj hdvd_b fun c hc => by
          rw [mem_of.mp hc]
          exact hba
      obtain ⟨t'', ht''⟩ := (ih hs').mpr hall'
      refine ⟨t'', ?_⟩
      rw [prodIndep_insert ha hs, mul_assoc, ← ht'', ht']

/-- The trace denoted by a step `s`, formed as the noncommutative product of its pairwise
commuting letters. -/
def toTrace (s : Step I) : Trace I :=
  prodIndep s.letters s.indep

@[simp] theorem length_toTrace (s : Step I) : s.toTrace.length = s.letters.card :=
  length_prodIndep s.letters s.indep

@[simp] theorem count_toTrace [DecidableEq α] (s : Step I) (a : α) :
    s.toTrace.count a = if a ∈ s.letters then 1 else 0 :=
  count_prodIndep s.letters s.indep a

@[simp] theorem mem_toTrace_iff (s : Step I) (a : α) : a ∈ s.toTrace ↔ a ∈ s.letters :=
  mem_prodIndep_iff s.letters s.indep a

theorem toTrace_dvd_iff (s : Step I) {t : Trace I} :
    s.toTrace ∣ t ↔ ∀ a ∈ s.letters, Trace.of I a ∣ t :=
  prodIndep_dvd_iff s.indep

theorem of_dvd_toTrace_iff (s : Step I) (a : α) : Trace.of I a ∣ s.toTrace ↔ a ∈ s.letters := by
  constructor
  · rintro ⟨u, hu⟩
    have hm : a ∈ s.toTrace := by
      rw [hu, mem_mul]
      exact Or.inl (mem_of.mpr rfl)
    exact (s.mem_toTrace_iff a).mp hm
  · intro ha
    exact (s.toTrace_dvd_iff.mp dvd_rfl) a ha

theorem toTrace_ne_one (s : Step I) : s.toTrace ≠ 1 := by
  intro h
  have hlen := congrArg Trace.length h
  rw [length_toTrace, length_one, Finset.card_eq_zero] at hlen
  exact s.nonempty.ne_empty hlen

/-- A step commutes with any letter independent of all letters in the step. -/
theorem commute_of (s : Step I) {b : α} (h : ∀ a ∈ s.letters, I.Adj a b) :
    Commute s.toTrace (Trace.of I b) :=
  (Finset.noncommProd_commute s.letters (Trace.of I) (commute_of_pairwise s.indep) (Trace.of I b)
    fun a ha => (Trace.commute_of I (h a ha)).symm).symm

/-- A step admits a duplicate-free representative word whose elements are exactly `s.letters`. -/
theorem exists_nodup_word (s : Step I) :
    ∃ w : List α, w.Nodup ∧ (∀ a, a ∈ w ↔ a ∈ s.letters) ∧ Trace.ofList I w = s.toTrace := by
  classical
  refine ⟨s.letters.toList, Finset.nodup_toList s.letters, fun a => Finset.mem_toList, ?_⟩
  have htoFinset : s.letters.toList.toFinset = s.letters := by
    ext a
    exact List.mem_toFinset.trans Finset.mem_toList
  have hprod : (s.letters.toList.map (Trace.of I)).prod = Trace.ofList I s.letters.toList := by
    induction s.letters.toList with
    | nil => simp only [List.map_nil, List.prod_nil, ofList_nil]
    | cons a as ih => simp only [List.map_cons, List.prod_cons, ofList_cons, ih]
  rw [← hprod, toTrace, prodIndep]
  have hcomm :
      (s.letters.toList.toFinset : Set α).Pairwise (Function.onFun Commute (Trace.of I)) := by
    rw [htoFinset]
    exact commute_of_pairwise s.indep
  have hnc := Finset.noncommProd_toFinset s.letters.toList (Trace.of I) hcomm
    (Finset.nodup_toList s.letters)
  rw [← hnc]
  exact (Finset.noncommProd_congr htoFinset.symm (fun _ _ => rfl)
    (commute_of_pairwise s.indep)).symm

/-- Two consecutive steps `s₁, s₂` satisfy the Cartier–Foata linking condition: every letter in
`s₂` depends on at least one letter in `s₁`. -/
@[expose] def FoataLinked (s₁ s₂ : Step I) : Prop :=
  ∀ b ∈ s₂.letters, ∃ a ∈ s₁.letters, ¬ I.Adj a b

end Step

/-- A list of steps is in **Cartier–Foata normal form** if every pair of consecutive steps
satisfies `Step.FoataLinked` [DiekertMetivier1997]. -/
@[expose] def IsFoataNormalForm (steps : List (Step I)) : Prop :=
  steps.IsChain Step.FoataLinked

@[simp] theorem isFoataNormalForm_nil : IsFoataNormalForm ([] : List (Step I)) :=
  List.IsChain.nil

@[simp] theorem isFoataNormalForm_singleton (s : Step I) : IsFoataNormalForm [s] :=
  List.isChain_singleton s

theorem isFoataNormalForm_cons_cons {s₁ s₂ : Step I} {rest : List (Step I)} :
    IsFoataNormalForm (s₁ :: s₂ :: rest) ↔
      Step.FoataLinked s₁ s₂ ∧ IsFoataNormalForm (s₂ :: rest) :=
  List.isChain_cons_cons

/-- The first step of any Cartier–Foata normal form consists precisely of the letters that
left-divide the product trace. -/
theorem IsFoataNormalForm.mem_head_iff_of_dvd {s : Step I} {rest : List (Step I)}
    (h : IsFoataNormalForm (s :: rest)) (a : α) :
    a ∈ s.letters ↔ Trace.of I a ∣ ((s :: rest).map Step.toTrace).prod := by
  induction rest generalizing s with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (s.of_dvd_toTrace_iff a).symm
  | cons s₂ rest' ih =>
    rw [isFoataNormalForm_cons_cons] at h
    rcases h with ⟨hlink, htail⟩
    constructor
    · intro ha
      simp only [List.map_cons, List.prod_cons]
      exact dvd_trans ((s.of_dvd_toTrace_iff a).mpr ha) (dvd_mul_right _ _)
    · intro hdvd
      by_contra hnot
      have hadj : ∀ b ∈ s.letters, I.Adj b a := by
        intro b hb
        have hb_dvd : Trace.of I b ∣ ((s :: s₂ :: rest').map Step.toTrace).prod := by
          simp only [List.map_cons, List.prod_cons]
          exact dvd_trans ((s.of_dvd_toTrace_iff b).mpr hb) (dvd_mul_right _ _)
        exact adj_of_of_dvd_of_of_dvd hb_dvd hdvd (fun heq => hnot (heq ▸ hb))
      have hdvd_tail : Trace.of I a ∣ ((s₂ :: rest').map Step.toTrace).prod := by
        simp only [List.map_cons, List.prod_cons] at hdvd ⊢
        exact of_dvd_mul_of_forall_adj hdvd fun b hb => hadj b ((s.mem_toTrace_iff b).mp hb)
      have ha_s₂ : a ∈ s₂.letters := (ih htail).mpr hdvd_tail
      obtain ⟨b, hb_s, hdep⟩ := hlink a ha_s₂
      exact hdep (hadj b hb_s)

/-- Construct the maximal initial step of any non-identity trace `t`. -/
private theorem exists_first_step {t : Trace I} (ht : t ≠ 1) :
    ∃ s : Step I, (∀ a, a ∈ s.letters ↔ Trace.of I a ∣ t) ∧ ∃ t', t = s.toTrace * t' := by
  classical
  induction t using Trace.induction_on with
  | h w =>
    let letters : Finset α := w.toFinset.filter (fun a => Trace.of I a ∣ Trace.ofList I w)
    have hmem : ∀ a, a ∈ letters ↔ Trace.of I a ∣ Trace.ofList I w := by
      intro a
      simp only [letters, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
      rintro ⟨u, hu⟩
      have ha : a ∈ Trace.ofList I w := by
        rw [hu, mem_mul]
        exact Or.inl (mem_of.mpr rfl)
      exact mem_ofList.mp ha
    have hne : letters.Nonempty := by
      obtain ⟨a, ha⟩ := exists_of_dvd_of_ne_one ht
      exact ⟨a, (hmem a).mpr ha⟩
    have hindep : (letters : Set α).Pairwise I.Adj := by
      intro a ha b hb hne_ab
      exact adj_of_of_dvd_of_of_dvd ((hmem a).mp ha) ((hmem b).mp hb) hne_ab
    let s : Step I := ⟨letters, hne, hindep⟩
    have hdvd : s.toTrace ∣ Trace.ofList I w := s.toTrace_dvd_iff.mpr fun a ha => (hmem a).mp ha
    exact ⟨s, hmem, hdvd⟩

/-- Existence of a Cartier–Foata normal form for every trace. -/
private theorem exists_foataNormalForm (t : Trace I) :
    ∃ steps : List (Step I), IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod = t := by
  suffices ∀ n (t : Trace I), t.length = n →
      ∃ steps : List (Step I), IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod = t from
    this t.length t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hlen
    by_cases ht : t = 1
    · exact ⟨[], isFoataNormalForm_nil, by simp only [List.map_nil, List.prod_nil, ht]⟩
    · obtain ⟨s, hs_mem, t', ht'⟩ := exists_first_step ht
      have hcard_pos : 0 < s.letters.card := Finset.card_pos.mpr s.nonempty
      have ht'_lt : t'.length < n := by
        have hl := congrArg Trace.length ht'
        rw [hlen, length_mul, Step.length_toTrace] at hl
        omega
      obtain ⟨rest, hrest_foata, hrest_prod⟩ := ih t'.length ht'_lt t' rfl
      refine ⟨s :: rest, ?_, ?_⟩
      · cases rest with
        | nil => exact isFoataNormalForm_singleton s
        | cons s₂ rest' =>
          rw [isFoataNormalForm_cons_cons]
          refine ⟨fun b hb => ?_, hrest_foata⟩
          by_contra hnone
          push Not at hnone
          have hdvd_t' : Trace.of I b ∣ t' := by
            rw [← hrest_prod, List.map_cons, List.prod_cons]
            exact dvd_trans ((s₂.of_dvd_toTrace_iff b).mpr hb) (dvd_mul_right _ _)
          rcases hdvd_t' with ⟨u, hu⟩
          have hdvd_t : Trace.of I b ∣ t := by
            refine ⟨s.toTrace * u, ?_⟩
            rw [ht', hu, ← mul_assoc, (s.commute_of hnone).eq, mul_assoc]
          have hb_s : b ∈ s.letters := (hs_mem b).mpr hdvd_t
          exact I.loopless.irrefl b (hnone b hb_s)
      · simp only [List.map_cons, List.prod_cons, hrest_prod, ← ht']

/-- Uniqueness of the Cartier–Foata normal form for every trace. -/
private theorem foataNormalForm_unique {steps₁ steps₂ : List (Step I)}
    (h₁ : IsFoataNormalForm steps₁) (h₂ : IsFoataNormalForm steps₂)
    (heq : (steps₁.map Step.toTrace).prod = (steps₂.map Step.toTrace).prod) :
    steps₁ = steps₂ := by
  induction steps₁ generalizing steps₂ with
  | nil =>
    cases steps₂ with
    | nil => rfl
    | cons s₂ r₂ =>
      exfalso
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at heq
      have hlen := congrArg Trace.length heq
      rw [length_one, length_mul, Step.length_toTrace] at hlen
      have hpos : 0 < s₂.letters.card := Finset.card_pos.mpr s₂.nonempty
      omega
  | cons s₁ r₁ ih =>
    cases steps₂ with
    | nil =>
      exfalso
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at heq
      have hlen := congrArg Trace.length heq
      rw [length_one, length_mul, Step.length_toTrace] at hlen
      have hpos : 0 < s₁.letters.card := Finset.card_pos.mpr s₁.nonempty
      omega
    | cons s₂ r₂ =>
      have hs : s₁ = s₂ := by
        ext a
        rw [h₁.mem_head_iff_of_dvd a, heq, ← h₂.mem_head_iff_of_dvd a]
      subst hs
      have htail₁ : IsFoataNormalForm r₁ := by
        cases r₁ with
        | nil => exact isFoataNormalForm_nil
        | cons _ _ => exact (isFoataNormalForm_cons_cons.mp h₁).2
      have htail₂ : IsFoataNormalForm r₂ := by
        cases r₂ with
        | nil => exact isFoataNormalForm_nil
        | cons _ _ => exact (isFoataNormalForm_cons_cons.mp h₂).2
      simp only [List.map_cons, List.prod_cons] at heq
      exact congrArg (s₁ :: ·) (ih htail₁ htail₂ (Trace.mul_left_cancel heq))

/-- **Cartier–Foata normal form** (Diekert and Métivier, *Handbook of Formal Languages*,
Vol. 3, Ch. 8 [DiekertMetivier1997]): every trace `t : Trace I` admits a unique representation as
a product of steps in Cartier–Foata normal form. -/
theorem existsUnique_foataNormalForm (t : Trace I) :
    ∃! steps : List (Step I), IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod = t := by
  obtain ⟨steps, hfoata, hprod⟩ := exists_foataNormalForm t
  exact ⟨steps, ⟨hfoata, hprod⟩, fun s ⟨hs_foata, hs_prod⟩ =>
    foataNormalForm_unique hs_foata hfoata (hs_prod.trans hprod.symm)⟩

/-- Bundled Cartier–Foata normal form over an independence graph `I`. -/
@[ext]
structure FoataNormalForm (I : SimpleGraph α) where
  /-- The sequence of parallel steps in normal form. -/
  steps : List (Step I)
  /-- Consecutive steps satisfy the Cartier–Foata dependence linking condition. -/
  isFoata : IsFoataNormalForm steps

/-- Evaluate a Cartier–Foata normal form to its trace. -/
def FoataNormalForm.toTrace (nf : FoataNormalForm I) : Trace I :=
  (nf.steps.map Step.toTrace).prod

/-- The canonical Cartier–Foata normal form of a trace `t`. -/
noncomputable def foataNormalForm (t : Trace I) : FoataNormalForm I :=
  ⟨Classical.choose (existsUnique_foataNormalForm t),
    (Classical.choose_spec (existsUnique_foataNormalForm t)).1.1⟩

@[simp] theorem toTrace_foataNormalForm (t : Trace I) :
    t.foataNormalForm.toTrace = t :=
  (Classical.choose_spec (existsUnique_foataNormalForm t)).1.2

@[simp] theorem foataNormalForm_toTrace (nf : FoataNormalForm I) :
    nf.toTrace.foataNormalForm = nf := by
  ext1
  exact ((Classical.choose_spec (existsUnique_foataNormalForm nf.toTrace)).2 nf.steps
    ⟨nf.isFoata, rfl⟩).symm

/-- Canonical bijection between traces in `Trace I` and Cartier–Foata normal forms
`FoataNormalForm I`. -/
noncomputable def foataEquiv (I : SimpleGraph α) : Trace I ≃ FoataNormalForm I where
  toFun := foataNormalForm
  invFun := FoataNormalForm.toTrace
  left_inv := toTrace_foataNormalForm
  right_inv := foataNormalForm_toTrace

@[simp] theorem foataNormalForm_one_steps : (1 : Trace I).foataNormalForm.steps = [] := by
  have h : (FoataNormalForm.mk ([] : List (Step I)) isFoataNormalForm_nil).toTrace = 1 := rfl
  simp only [← h, foataNormalForm_toTrace]

theorem foataNormalForm_steps_eq_nil_iff {t : Trace I} :
    t.foataNormalForm.steps = [] ↔ t = 1 := by
  constructor
  · intro h
    rw [← toTrace_foataNormalForm t, FoataNormalForm.toTrace, h, List.map_nil, List.prod_nil]
  · rintro rfl
    exact foataNormalForm_one_steps

theorem foataNormalForm_of_steps (a : α) :
    (Trace.of I a).foataNormalForm.steps =
      [⟨{a}, Finset.singleton_nonempty a, by
        simp only [Finset.coe_singleton]
        exact Set.pairwise_singleton _ _⟩] := by
  let s : Step I := ⟨{a}, Finset.singleton_nonempty a, by
    simp only [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _⟩
  let nf : FoataNormalForm I := ⟨[s], isFoataNormalForm_singleton s⟩
  have hto : nf.toTrace = Trace.of I a := by
    simp only [nf, FoataNormalForm.toTrace, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Step.toTrace, Step.prodIndep, s, Finset.noncommProd_singleton]
  simp only [← hto, foataNormalForm_toTrace, nf, s]

/-! ### Correspondence between Foata layers and the dependence order -/

section DependenceLayers

variable [DecidableEq α]

/-- Embed occurrences of `t'` into `s.toTrace * t'` by shifting indices of letters in `s` by `1`. -/
private def shiftOcc (s : Step I) {t' : Trace I} (e' : Occ t') : Occ (s.toTrace * t') where
  letter := e'.letter
  index := e'.index + if e'.letter ∈ s.letters then 1 else 0
  index_lt := by
    rw [count_mul, Step.count_toTrace]
    have hidx := e'.index_lt
    by_cases h : e'.letter ∈ s.letters <;> simp only [h, ↓reduceIte] <;> omega

/-- Every non-minimal occurrence of `s.toTrace * t'` (when `s` is the first Foata step) lies in the
image of `shiftOcc s`. -/
private theorem exists_shiftOcc_of_not_isMin {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    {e : Occ (s.toTrace * (rest.map Step.toTrace).prod)} (hnot : ¬ IsMin e) :
    ∃ e' : Occ ((rest.map Step.toTrace).prod), shiftOcc s e' = e := by
  have hcount : (s.toTrace * (rest.map Step.toTrace).prod).count e.letter =
      (if e.letter ∈ s.letters then 1 else 0) + (rest.map Step.toTrace).prod.count e.letter := by
    rw [count_mul, Step.count_toTrace]
  by_cases hs : e.letter ∈ s.letters
  · have hpos : 0 < e.index := by
      by_contra h0
      have hz : e.index = 0 := by omega
      have hdvd : Trace.of I e.letter ∣ s.toTrace * (rest.map Step.toTrace).prod :=
        (hfoata.mem_head_iff_of_dvd e.letter).mp hs
      exact hnot (Occ.isMin_iff_index_zero_and_of_dvd.mpr ⟨hz, hdvd⟩)
    have hlt' : e.index - 1 < (rest.map Step.toTrace).prod.count e.letter := by
      have hidx := e.index_lt
      rw [hcount] at hidx
      simp only [hs, ↓reduceIte] at hidx
      omega
    refine ⟨⟨e.letter, e.index - 1, hlt'⟩, ?_⟩
    ext
    · rfl
    · simp only [shiftOcc, hs, ↓reduceIte]
      omega
  · have hlt' : e.index < (rest.map Step.toTrace).prod.count e.letter := by
      have hidx := e.index_lt
      rw [hcount] at hidx
      simpa only [hs, ↓reduceIte, Nat.zero_add] using hidx
    refine ⟨⟨e.letter, e.index, hlt'⟩, ?_⟩
    ext
    · rfl
    · simp only [shiftOcc, hs, ↓reduceIte, Nat.add_zero]

/-- Occurrence of a right-hand position in `w_s ++ w'` where `w_s` is a nodup word for step `s`. -/
private theorem wordOcc_step_append_right {s : Step I} {w_s w' : List α}
    (hnodup : w_s.Nodup) (hw_mem : ∀ a, a ∈ w_s ↔ a ∈ s.letters) (j : Fin w'.length) :
    wordOcc (w_s ++ w') ⟨w_s.length + j.val, by
      rw [List.length_append]
      exact Nat.add_lt_add_left j.isLt _⟩ =
      ⟨w'[j.val], (w'.take j.val).count w'[j.val] + if w'[j.val] ∈ s.letters then 1 else 0⟩ := by
  rw [wordOcc_append_right w_s w' j]
  have hcnt : w_s.count w'[j.val] = if w'[j.val] ∈ s.letters then 1 else 0 := by
    by_cases ha : w'[j.val] ∈ s.letters
    · simp only [ha, ↓reduceIte]
      exact List.count_eq_one_of_mem hnodup ((hw_mem _).mpr ha)
    · simp only [ha, ↓reduceIte, List.count_eq_zero.mpr (fun h => ha ((hw_mem _).mp h))]
  rw [hcnt, Nat.add_comm]

/-- Direct dependence edges in `t'` correspond bijectively via `shiftOcc s` to direct dependence
edges in `s.toTrace * t'`. -/
private theorem shiftOcc_edge_iff (s : Step I) {t' : Trace I} (e₁' e₂' : Occ t') :
    Occ.Edge (shiftOcc s e₁') (shiftOcc s e₂') ↔ Occ.Edge e₁' e₂' := by
  obtain ⟨w_s, hnodup, hw_mem, hw_eq⟩ := s.exists_nodup_word
  induction t' using Trace.induction_on with
  | h w' =>
    have hprod : s.toTrace * Trace.ofList I w' = Trace.ofList I (w_s ++ w') := by
      rw [ofList_append, hw_eq]
    have hocc_of : ∀ (e' : Occ (Trace.ofList I w')) (j : Fin w'.length),
        wordOcc w' j = e'.toOccurrence →
        wordOcc (w_s ++ w') ⟨w_s.length + j.val, by
          rw [List.length_append]
          exact Nat.add_lt_add_left j.isLt _⟩ = (shiftOcc s e').toOccurrence := by
      intro e' j hj
      rw [wordOcc_step_append_right hnodup hw_mem j]
      have hl : w'[j.val] = e'.letter := congrArg Occurrence.letter hj
      have hk : (w'.take j.val).count e'.letter = e'.index := by
        have h := congrArg Occurrence.index hj
        simpa only [wordOcc, Occ.toOccurrence, hl] using h
      simp only [hl, hk, shiftOcc, Occ.toOccurrence]
    have hdep_eq := congrFun (congrFun (congrArg Trace.depEdge hprod)
      (shiftOcc s e₁').toOccurrence) (shiftOcc s e₂').toOccurrence
    change (s.toTrace * Trace.ofList I w').depEdge (shiftOcc s e₁').toOccurrence
        (shiftOcc s e₂').toOccurrence ↔
      (Trace.ofList I w').depEdge e₁'.toOccurrence e₂'.toOccurrence
    rw [hdep_eq, depEdge_ofList, depEdge_ofList, wordDepEdge, wordDepEdge]
    constructor
    · rintro ⟨hdep, i₁, i₂, hlt, hi₁, hi₂⟩
      refine ⟨hdep, ?_⟩
      obtain ⟨j₁, hj₁⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₁'.index_lt)
      obtain ⟨j₂, hj₂⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₂'.index_lt)
      have ei₁ : i₁ = ⟨w_s.length + j₁.val, by
          rw [List.length_append]
          exact Nat.add_lt_add_left j₁.isLt _⟩ :=
        wordOcc_injective (w_s ++ w') (hi₁.trans (hocc_of e₁' j₁ hj₁).symm)
      have ei₂ : i₂ = ⟨w_s.length + j₂.val, by
          rw [List.length_append]
          exact Nat.add_lt_add_left j₂.isLt _⟩ :=
        wordOcc_injective (w_s ++ w') (hi₂.trans (hocc_of e₂' j₂ hj₂).symm)
      refine ⟨j₁, j₂, ?_, hj₁, hj₂⟩
      have hval : i₁.val < i₂.val := hlt
      rw [ei₁, ei₂] at hval
      exact Nat.lt_of_add_lt_add_left hval
    · rintro ⟨hdep, j₁, j₂, hlt, hj₁, hj₂⟩
      refine ⟨hdep,
        ⟨w_s.length + j₁.val, by
          rw [List.length_append]
          exact Nat.add_lt_add_left j₁.isLt _⟩,
        ⟨w_s.length + j₂.val, by
          rw [List.length_append]
          exact Nat.add_lt_add_left j₂.isLt _⟩,
        Nat.add_lt_add_left hlt _, hocc_of e₁' j₁ hj₁, hocc_of e₂' j₂ hj₂⟩

/-- `shiftOcc s` is an order embedding of `Occ t'` into `Occ (s.toTrace * t')`. -/
private theorem shiftOcc_lt_iff {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    (e₁' e₂' : Occ ((rest.map Step.toTrace).prod)) :
    shiftOcc s e₁' < shiftOcc s e₂' ↔ e₁' < e₂' := by
  constructor
  · intro hlt
    have htg := Occ.lt_iff_transGen.mp hlt
    suffices ∀ {x y : Occ (s.toTrace * (rest.map Step.toTrace).prod)},
        Relation.TransGen Occ.Edge x y →
        ∀ a b, shiftOcc s a = x → shiftOcc s b = y → a < b from
      this htg e₁' e₂' rfl rfl
    intro x y hxy
    induction hxy with
    | single hedge =>
      rintro a b rfl rfl
      exact Occ.lt_of_edge ((shiftOcc_edge_iff s a b).mp hedge)
    | @tail y z hxy' hedge ih =>
      rintro a c rfl rfl
      have hy_not_min : ¬ IsMin y := fun hmin =>
        not_lt_of_ge (hmin (Occ.lt_iff_transGen.mpr hxy').le) (Occ.lt_iff_transGen.mpr hxy')
      obtain ⟨b, rfl⟩ := exists_shiftOcc_of_not_isMin hfoata hy_not_min
      exact lt_trans (ih a b rfl rfl) (Occ.lt_of_edge ((shiftOcc_edge_iff s b c).mp hedge))
  · intro hlt
    have htg := Occ.lt_iff_transGen.mp hlt
    clear hlt
    induction htg with
    | single hedge => exact Occ.lt_of_edge ((shiftOcc_edge_iff s _ _).mpr hedge)
    | tail _ hedge ih => exact lt_trans ih (Occ.lt_of_edge ((shiftOcc_edge_iff s _ _).mpr hedge))

/-- Every minimal occurrence of `t'` has a direct predecessor in the preceding Foata step `s`. -/
private theorem exists_min_pred_of_shiftOcc {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    {e' : Occ ((rest.map Step.toTrace).prod)} (hmin : IsMin e') :
    ∃ e₀ : Occ (s.toTrace * (rest.map Step.toTrace).prod), e₀ < shiftOcc s e' := by
  cases rest with
  | nil =>
    have h := e'.index_lt
    simp only [List.map_nil, List.prod_nil, count_one, Nat.not_lt_zero] at h
  | cons s₂ rest' =>
    obtain ⟨hlink, htail⟩ := isFoataNormalForm_cons_cons.mp hfoata
    have he'_s₂ : e'.letter ∈ s₂.letters :=
      (htail.mem_head_iff_of_dvd e'.letter).mpr (Occ.isMin_iff_index_zero_and_of_dvd.mp hmin).2
    obtain ⟨a, ha_s, hdep⟩ := hlink e'.letter he'_s₂
    have ha_lt : 0 < (s.toTrace * ((s₂ :: rest').map Step.toTrace).prod).count a := by
      simp only [count_mul, Step.count_toTrace, ha_s, ↓reduceIte]
      omega
    let e₀ : Occ (s.toTrace * ((s₂ :: rest').map Step.toTrace).prod) := ⟨a, 0, ha_lt⟩
    refine ⟨e₀, Occ.lt_of_edge ?_⟩
    obtain ⟨w_s, hnodup, hw_mem, hw_eq⟩ := s.exists_nodup_word
    let t' := ((s₂ :: rest').map Step.toTrace).prod
    have ht'_rep : ∃ w', Trace.ofList I w' = t' := by
      induction t' using Trace.induction_on with
      | h w' => exact ⟨w', rfl⟩
    rcases ht'_rep with ⟨w', hw'⟩
    have hprod : s.toTrace * t' = Trace.ofList I (w_s ++ w') := by rw [ofList_append, hw_eq, hw']
    have hdep_eq := congrFun (congrFun (congrArg Trace.depEdge hprod)
      e₀.toOccurrence) (shiftOcc s e').toOccurrence
    change (s.toTrace * t').depEdge e₀.toOccurrence (shiftOcc s e').toOccurrence
    rw [hdep_eq, depEdge_ofList, wordDepEdge]
    refine ⟨hdep, ?_⟩
    have ha_cnt : 0 < w_s.count a := List.count_pos_iff.mpr ((hw_mem a).mpr ha_s)
    obtain ⟨k, hk⟩ := exists_wordOcc_eq ha_cnt
    have hk_app : k.val < (w_s ++ w').length :=
      Nat.lt_of_lt_of_le k.isLt (List.length_append ▸ Nat.le_add_right _ _)
    have hi₀ : wordOcc (w_s ++ w') ⟨k.val, hk_app⟩ = e₀.toOccurrence :=
      (wordOcc_append_left w_s w' k).trans hk
    have he'_lt_w' : e'.index < w'.count e'.letter := by
      have hidx : e'.index < t'.count e'.letter := e'.index_lt
      rw [← hw', count_ofList] at hidx
      exact hidx
    obtain ⟨j, hj⟩ := exists_wordOcc_eq he'_lt_w'
    have hj_occ : wordOcc (w_s ++ w') ⟨w_s.length + j.val, by
        rw [List.length_append]
        exact Nat.add_lt_add_left j.isLt _⟩ = (shiftOcc s e').toOccurrence := by
      rw [wordOcc_step_append_right hnodup hw_mem j]
      have hl : w'[j.val] = e'.letter := congrArg Occurrence.letter hj
      have hidx : (w'.take j.val).count e'.letter = e'.index := by
        have h := congrArg Occurrence.index hj
        simpa only [wordOcc, hl] using h
      simp only [hl, hidx, shiftOcc, Occ.toOccurrence]
    exact ⟨⟨k.val, hk_app⟩,
      ⟨w_s.length + j.val, by
        rw [List.length_append]
        exact Nat.add_lt_add_left j.isLt _⟩,
      Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _), hi₀, hj_occ⟩

/-- Shifting occurrences past the first Foata step increases dependence height by exactly `1`. -/
private theorem depHeight_shiftOcc {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    (e' : Occ ((rest.map Step.toTrace).prod)) :
    depHeight (shiftOcc s e') = depHeight e' + 1 := by
  rw [depHeight_eq_iff]
  constructor
  · suffices ∀ {n : ℕ} {x : Occ ((rest.map Step.toTrace).prod)},
        HasDepChain n x → HasDepChain (n + 1) (shiftOcc s x) from
      this (hasDepChain_depHeight e')
    intro n x hx
    induction hx with
    | zero x =>
      by_cases hmin : IsMin x
      · obtain ⟨e₀, hlt⟩ := exists_min_pred_of_shiftOcc hfoata hmin
        exact (HasDepChain.zero e₀).succ hlt
      · have hpos : 0 < depHeight x := Nat.pos_of_ne_zero (mt depHeight_eq_zero_iff_isMin.mp hmin)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        obtain ⟨y, hedge, _⟩ := exists_depEdge_depHeight_eq hk
        exact (HasDepChain.zero (shiftOcc s y)).succ
          ((shiftOcc_lt_iff hfoata y x).mpr (Occ.lt_of_edge hedge))
    | succ _ hlt ih =>
      exact ih.succ ((shiftOcc_lt_iff hfoata _ _).mpr hlt)
  · intro n hn
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      suffices ∀ {k : ℕ} {x : Occ (s.toTrace * (rest.map Step.toTrace).prod)},
          HasDepChain (k + 1) x → ∀ y, shiftOcc s y = x → HasDepChain k y by
        exact Nat.succ_le_succ (le_depHeight_of_hasDepChain (this hn e' rfl))
      intro k
      induction k with
      | zero =>
        intro _ _ y _
        exact HasDepChain.zero y
      | succ k' ih =>
        intro x hx y hy
        cases hx with
        | @succ _ x₁ _ hx₁ hlt =>
          have hx₁_not_min : ¬ IsMin x₁ := by
            intro hmin
            cases hx₁ with
            | succ _ hlt0 => exact not_lt_of_ge (hmin hlt0.le) hlt0
          obtain ⟨y₁, rfl⟩ := exists_shiftOcc_of_not_isMin hfoata hx₁_not_min
          have hy₁_lt : y₁ < y := (shiftOcc_lt_iff hfoata y₁ y).mp (hy ▸ hlt)
          exact (ih hx₁ y₁ rfl).succ hy₁_lt

private theorem depHeight_lt_steps_length (steps : List (Step I))
    (hfoata : IsFoataNormalForm steps) (e : Occ ((steps.map Step.toTrace).prod)) :
    depHeight e < steps.length := by
  induction steps with
  | nil =>
    have h := e.index_lt
    simp only [List.map_nil, List.prod_nil, count_one, Nat.not_lt_zero] at h
  | cons s rest ih =>
    by_cases hmin : IsMin e
    · rw [depHeight_eq_zero_iff_isMin.mpr hmin]
      exact Nat.zero_lt_succ _
    · have htail : IsFoataNormalForm rest := by
        cases rest with
        | nil => exact isFoataNormalForm_nil
        | cons _ _ => exact (isFoataNormalForm_cons_cons.mp hfoata).2
      change depHeight (t := s.toTrace * (rest.map Step.toTrace).prod) e < rest.length + 1
      obtain ⟨e', rfl⟩ := exists_shiftOcc_of_not_isMin hfoata hmin
      rw [depHeight_shiftOcc hfoata e']
      exact Nat.succ_lt_succ (ih htail e')

/-- Transport an occurrence across trace equality without dependent rewriting. -/
private def occCast {t₁ t₂ : Trace I} (h : t₁ = t₂) (e : Occ t₁) : Occ t₂ :=
  ⟨e.letter, e.index, h ▸ e.index_lt⟩

private theorem depHeight_occCast {t₁ t₂ : Trace I} (h : t₁ = t₂) (e : Occ t₁) :
    depHeight (occCast h e) = depHeight e := by
  subst h
  rfl

/-- Every occurrence in a trace has dependence height strictly less than the number of Foata
layers. -/
theorem depHeight_lt_foataLength (t : Trace I) (e : Occ t) :
    depHeight e < t.foataNormalForm.steps.length := by
  have hto : t = (t.foataNormalForm.steps.map Step.toTrace).prod := (toTrace_foataNormalForm t).symm
  rw [← depHeight_occCast hto e]
  exact depHeight_lt_steps_length t.foataNormalForm.steps t.foataNormalForm.isFoata (occCast hto e)

private theorem mem_step_iff_exists_depHeight (steps : List (Step I))
    (hfoata : IsFoataNormalForm steps) (k : Fin steps.length) (a : α) :
    a ∈ steps[k.val].letters ↔
      ∃ e : Occ ((steps.map Step.toTrace).prod), e.letter = a ∧ depHeight e = k.val := by
  induction steps with
  | nil => exact Fin.elim0 k
  | cons s rest ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.getElem_cons_zero]
      constructor
      · intro ha
        have hpos : 0 < ((s :: rest).map Step.toTrace).prod.count a := by
          simp only [List.map_cons, List.prod_cons, count_mul, Step.count_toTrace, ha, ↓reduceIte]
          omega
        refine ⟨⟨a, 0, hpos⟩, rfl, ?_⟩
        rw [depHeight_eq_zero_iff_isMin, Occ.isMin_iff_index_zero_and_of_dvd]
        exact ⟨rfl, (hfoata.mem_head_iff_of_dvd a).mp ha⟩
      · rintro ⟨e, rfl, h0⟩
        have hdvd := (Occ.isMin_iff_index_zero_and_of_dvd.mp
          (depHeight_eq_zero_iff_isMin.mp h0)).2
        exact (hfoata.mem_head_iff_of_dvd e.letter).mpr hdvd
    | succ k' =>
      have htail : IsFoataNormalForm rest := by
        cases rest with
        | nil => exact isFoataNormalForm_nil
        | cons _ _ => exact (isFoataNormalForm_cons_cons.mp hfoata).2
      simp only [Fin.val_succ, List.getElem_cons_succ]
      rw [ih htail k']
      change (∃ e' : Occ ((rest.map Step.toTrace).prod), e'.letter = a ∧ depHeight e' = k'.val) ↔
        ∃ e : Occ (s.toTrace * (rest.map Step.toTrace).prod),
          e.letter = a ∧ depHeight e = k'.val + 1
      constructor
      · rintro ⟨e', rfl, he'⟩
        exact ⟨shiftOcc s e', rfl, by rw [depHeight_shiftOcc hfoata e', he']⟩
      · rintro ⟨e, rfl, he⟩
        have hnot_min : ¬ IsMin e := by
          intro hmin
          have h0 := depHeight_eq_zero_iff_isMin.mpr hmin
          omega
        obtain ⟨e', rfl⟩ := exists_shiftOcc_of_not_isMin hfoata hnot_min
        rw [depHeight_shiftOcc hfoata e'] at he
        exact ⟨e', rfl, Nat.succ.inj he⟩

/-- **Layer characterization of the Cartier–Foata normal form** [DiekertMetivier1997]:
for every layer index `k`, a letter `a` belongs to the `k`-th Foata step of `t` if and only if
some occurrence of `a` in `t` has dependence height `k`. -/
theorem mem_foataStep_iff_exists_depHeight (t : Trace I)
    (k : Fin t.foataNormalForm.steps.length) (a : α) :
    a ∈ t.foataNormalForm.steps[k.val].letters ↔
      ∃ e : Occ t, e.letter = a ∧ depHeight e = k.val := by
  have h := mem_step_iff_exists_depHeight t.foataNormalForm.steps t.foataNormalForm.isFoata k a
  have hto : (t.foataNormalForm.steps.map Step.toTrace).prod = t := toTrace_foataNormalForm t
  rw [h]
  constructor
  · rintro ⟨e, rfl, he⟩
    exact ⟨occCast hto e, rfl, (depHeight_occCast hto e).trans he⟩
  · rintro ⟨e, rfl, he⟩
    exact ⟨occCast hto.symm e, rfl, (depHeight_occCast hto.symm e).trans he⟩

/-- The first Foata layer consists precisely of the letters of minimal elements of the dependence
order. -/
theorem mem_foataStep_zero_iff_exists_isMin (t : Trace I)
    (hk : 0 < t.foataNormalForm.steps.length) (a : α) :
    a ∈ t.foataNormalForm.steps[0].letters ↔ ∃ e : Occ t, e.letter = a ∧ IsMin e := by
  have h := mem_foataStep_iff_exists_depHeight t ⟨0, hk⟩ a
  simpa only [depHeight_eq_zero_iff_isMin] using h

/-- Distinct occurrences of the same letter have distinct dependence heights, so each letter in a
Foata layer corresponds to a unique occurrence at that height. -/
theorem eq_of_letter_eq_of_depHeight_eq {t : Trace I} {e₁ e₂ : Occ t}
    (hl : e₁.letter = e₂.letter) (hh : depHeight e₁ = depHeight e₂) : e₁ = e₂ := by
  induction t using Trace.induction_on with
  | h w =>
    obtain ⟨i₁, hi₁⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₁.index_lt)
    obtain ⟨i₂, hi₂⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₂.index_lt)
    have hdep12 : ¬ I.Adj e₁.toOccurrence.letter e₂.toOccurrence.letter := by
      simpa only [Occ.toOccurrence, hl] using I.loopless.irrefl e₂.letter
    have hdep21 : ¬ I.Adj e₂.toOccurrence.letter e₁.toOccurrence.letter := by
      simpa only [Occ.toOccurrence, hl] using I.loopless.irrefl e₂.letter
    rcases lt_trichotomy i₁ i₂ with hij | rfl | hji
    · have hedge : Occ.Edge e₁ e₂ :=
        (depEdge_ofList w _ _).mpr ⟨hdep12, i₁, i₂, hij, hi₁, hi₂⟩
      exact (Nat.ne_of_lt (depHeight_lt_of_lt (Occ.lt_of_edge hedge)) hh).elim
    · exact Occ.toOccurrence_injective (hi₁.symm.trans hi₂)
    · have hedge : Occ.Edge e₂ e₁ :=
        (depEdge_ofList w _ _).mpr ⟨hdep21, i₂, i₁, hji, hi₂, hi₁⟩
      exact (Nat.ne_of_gt (depHeight_lt_of_lt (Occ.lt_of_edge hedge)) hh).elim

/-- Every height strictly below the number of Foata layers is realized by some occurrence. -/
theorem exists_depHeight_eq_of_lt_foataLength (t : Trace I) {k : ℕ}
    (hk : k < t.foataNormalForm.steps.length) : ∃ e : Occ t, depHeight e = k := by
  obtain ⟨a, ha⟩ := (t.foataNormalForm.steps[k]'hk).nonempty
  obtain ⟨e, _, he⟩ := (mem_foataStep_iff_exists_depHeight t ⟨k, hk⟩ a).mp ha
  exact ⟨e, he⟩

/-- The number of Foata layers equals the height (maximum chain cardinality) of the dependence
poset: every occurrence has height `< n`, and when `n > 0` some occurrence has height `n - 1`. -/
theorem foataLength_eq_iff_depHeight (t : Trace I) (n : ℕ) :
    t.foataNormalForm.steps.length = n ↔
      (∀ e : Occ t, depHeight e < n) ∧ (n = 0 ∨ ∃ e : Occ t, depHeight e + 1 = n) := by
  constructor
  · rintro rfl
    refine ⟨depHeight_lt_foataLength t, ?_⟩
    cases h : t.foataNormalForm.steps.length with
    | zero => exact Or.inl rfl
    | succ m =>
      obtain ⟨e, he⟩ := exists_depHeight_eq_of_lt_foataLength t (k := m) (by omega)
      exact Or.inr ⟨e, by omega⟩
  · rintro ⟨hlt, hmax⟩
    have hle : t.foataNormalForm.steps.length ≤ n := by
      cases h : t.foataNormalForm.steps.length with
      | zero => exact Nat.zero_le n
      | succ m =>
        obtain ⟨e, he⟩ := exists_depHeight_eq_of_lt_foataLength t (k := m) (by omega)
        have he_lt := hlt e
        omega
    have hge : n ≤ t.foataNormalForm.steps.length := by
      rcases hmax with rfl | ⟨e, he⟩
      · exact Nat.zero_le _
      · have he_lt := depHeight_lt_foataLength t e
        omega
    exact le_antisymm hle hge

end DependenceLayers

/-! ### Concrete non-vacuity and boundary witnesses -/

private example :
    let I : SimpleGraph (Fin 3) :=
      { Adj := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
        symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩ }
    let s01 : Step I :=
      { letters := {0, 1}
        nonempty := ⟨0, by simp⟩
        indep := by
          intro a ha b hb hne
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne rfl).elim }
    let s0 : Step I :=
      { letters := {0}
        nonempty := Finset.singleton_nonempty 0
        indep := by
          simp only [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _ }
    let s1 : Step I :=
      { letters := {1}
        nonempty := Finset.singleton_nonempty 1
        indep := by
          simp only [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _ }
    let s2 : Step I :=
      { letters := {2}
        nonempty := Finset.singleton_nonempty 2
        indep := by
          simp only [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _ }
    IsFoataNormalForm [s01, s2, s0] ∧ ¬ IsFoataNormalForm [s0, s1] ∧
      (Trace.ofList I [0, 1, 2, 0]).foataNormalForm.steps = [s01, s2, s0] := by
  intro I s01 s0 s1 s2
  have hvalid : IsFoataNormalForm [s01, s2, s0] := by
    rw [isFoataNormalForm_cons_cons, isFoataNormalForm_cons_cons]
    refine ⟨?_, ?_, isFoataNormalForm_singleton s0⟩
    · intro b hb
      simp only [s2, Finset.mem_singleton] at hb
      subst hb
      refine ⟨0, by simp [s01], ?_⟩
      rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> omega
    · intro b hb
      simp only [s0, Finset.mem_singleton] at hb
      subst hb
      refine ⟨2, by simp [s2], ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
  have hfail : ¬ IsFoataNormalForm [s0, s1] := by
    rw [isFoataNormalForm_cons_cons]
    rintro ⟨hlink, _⟩
    obtain ⟨a, ha, hdep⟩ := hlink 1 (by simp [s1])
    simp only [s0, Finset.mem_singleton] at ha
    subst ha
    exact hdep (Or.inl ⟨rfl, rfl⟩)
  have hprod : ([s01, s2, s0].map Step.toTrace).prod = Trace.ofList I [0, 1, 2, 0] := by
    have hs01 : s01.toTrace = Trace.of I 0 * Trace.of I 1 := by
      rw [Step.toTrace]
      have hne : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
      rw [Step.prodIndep_insert hne s01.indep]
      simp only [Step.prodIndep, Finset.noncommProd_singleton]
    have hs2 : s2.toTrace = Trace.of I 2 := by
      simp only [Step.toTrace, Step.prodIndep, s2, Finset.noncommProd_singleton]
    have hs0 : s0.toTrace = Trace.of I 0 := by
      simp only [Step.toTrace, Step.prodIndep, s0, Finset.noncommProd_singleton]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ofList_cons, ofList_nil, hs01, hs2, hs0, mul_assoc]
  refine ⟨hvalid, hfail, ?_⟩
  let nf : FoataNormalForm I := ⟨[s01, s2, s0], hvalid⟩
  have hto : nf.toTrace = Trace.ofList I [0, 1, 2, 0] := hprod
  simp only [← hto, foataNormalForm_toTrace, nf]

end Cslib.Language.Trace
