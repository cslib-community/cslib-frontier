/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-associated list connectives and sized `Frege` combinators

Provides shared right-associated `andList` (`[] ↦ ⊤`) and `orList` (`[] ↦ ⊥`) connectives on
`Cslib.Logic.PL.Frege.Formula V`, Boolean constant formulas (`boolConst`), their evaluation,
atom-occurrence, substitution, and sharp symbol-size lemmas, and sized Hilbert-Frege derivation
combinators (schema instantiation, modus ponens chaining, closed atom-free evaluation, `andList`
introduction, `orList` injection / `andList` elimination, and negated-disjunction projection).

## Main definitions

* `Cslib.Logic.PL.Frege.andList`: right-associated conjunction of a list of formulas (`[] ↦ ⊤`).
* `Cslib.Logic.PL.Frege.orList`: right-associated disjunction of a list of formulas (`[] ↦ ⊥`).
* `Cslib.Logic.PL.Frege.boolConst`: propositional constant `⊤` (`true`) or `⊥` (`false`).

## Main results

* `Cslib.Logic.PL.Frege.eval_andList`, `Cslib.Logic.PL.Frege.eval_orList`: Boolean evaluation as
  `List.all` / `List.any`.
* `Cslib.Logic.PL.Frege.mem_atoms_andList_iff`, `Cslib.Logic.PL.Frege.mem_atoms_orList_iff`:
  atom membership characterizations.
* `Cslib.Logic.PL.Frege.subst_andList`, `Cslib.Logic.PL.Frege.subst_orList`: substitution
  distributes over `andList` and `orList`.
* `Cslib.Logic.PL.Frege.size_andList`, `Cslib.Logic.PL.Frege.size_orList`,
  `Cslib.Logic.PL.Frege.size_le_andList`, `Cslib.Logic.PL.Frege.size_le_orList`,
  `Cslib.Logic.PL.Frege.size_andList_le`, `Cslib.Logic.PL.Frege.size_orList_le`: exact formula
  sizes and lower/upper bounds.
* `Cslib.Logic.PL.Frege.schema_proofSize_le`, `Cslib.Logic.PL.Frege.IsProof.cut_proofSize_le`,
  `Cslib.Logic.PL.Frege.exists_proof_eval_closed`,
  `Cslib.Logic.PL.Frege.exists_proof_andList_of_forall`,
  `Cslib.Logic.PL.Frege.exists_proof_orList_elim_of_forall`,
  `Cslib.Logic.PL.Frege.exists_proof_listConnective_mem`,
  `Cslib.Logic.PL.Frege.exists_proof_not_orList_imp_not_mem`: sized `Frege` derivation combinators.
-/

public section

namespace Cslib.Logic.PL.Frege

open Formula

/-! ### List conjunction, list disjunction, and Boolean constants -/

/-- Right-associated conjunction of a list of formulas (`[] ↦ ⊤`). -/
@[expose] def andList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊤
  | φ :: fs => .and φ (andList fs)

/-- Right-associated disjunction of a list of formulas (`[] ↦ ⊥`). -/
@[expose] def orList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊥
  | φ :: fs => .or φ (orList fs)

/-- Propositional constant formula: `⊤` for `true`, `⊥` for `false`. -/
@[expose] def boolConst {V : Type*} (b : Bool) : Formula V :=
  if b then ⊤ else ⊥

/-- Boolean evaluation of `boolConst b` equals `b`. -/
@[simp] theorem eval_boolConst {V : Type*} (σ : V → Bool) (b : Bool) :
    (boolConst b : Formula V).eval σ = b := by
  cases b <;> rfl

/-- Symbol size of `boolConst b` is at most `3`. -/
theorem size_boolConst_le {V : Type*} (b : Bool) :
    (boolConst b : Formula V).size ≤ 3 := by
  cases b <;> simp [boolConst, Top.top, Proposition.verum, Bot.bot, Proposition.size]

/-- Substitution fixes `boolConst b`. -/
@[simp] theorem subst_boolConst {α β : Type*} (f : α → Formula β) (b : Bool) :
    (boolConst b : Formula α).subst f = boolConst b := by
  cases b <;> rfl

/-- `boolConst b` contains no propositional atoms. -/
@[simp] theorem atoms_boolConst {V : Type*} (b : Bool) :
    (boolConst b : Formula V).atoms = [] := by
  cases b <;> simp [boolConst, Top.top, Proposition.verum, Proposition.atoms]

/-- Boolean evaluation of `andList fs` equals `fs.all` of each formula's evaluation. -/
@[simp] theorem eval_andList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (andList fs).eval σ = fs.all (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [andList, Proposition.eval_and_bool, List.all_cons, ih]

/-- Boolean evaluation of `orList fs` equals `fs.any` of each formula's evaluation. -/
@[simp] theorem eval_orList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (orList fs).eval σ = fs.any (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [orList, Proposition.eval_or_bool, List.any_cons, ih]

/-- An atom occurs in `andList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_andList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (andList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [andList, Top.top, Proposition.verum, Proposition.atoms]
  | cons φ fs ih =>
    simp only [andList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- An atom occurs in `orList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_orList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (orList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [orList, Bot.bot, Proposition.atoms]
  | cons φ fs ih =>
    simp only [orList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- Substitution distributes over `andList`. -/
theorem subst_andList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (andList fs).subst f = andList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.and _ _ = _; rw [ih]; rfl

/-- Substitution distributes over `orList`. -/
theorem subst_orList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (orList fs).subst f = orList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.or _ _ = _; rw [ih]; rfl

/-- Exact formula size of `andList fs`: `proofSize fs + fs.length + 3`. -/
theorem size_andList {V : Type*} (fs : List (Formula V)) :
    (andList fs).size = proofSize fs + fs.length + 3 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [andList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Exact formula size of `orList fs`: `proofSize fs + fs.length + 1`. -/
theorem size_orList {V : Type*} (fs : List (Formula V)) :
    (orList fs).size = proofSize fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [orList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Every member of `fs` has formula size at most `(andList fs).size`. -/
theorem size_le_andList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (andList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [andList, Proposition.size]; omega
    · have := ih ha'; simp only [andList, Proposition.size]; omega

/-- Every member of `fs` has formula size at most `(orList fs).size`. -/
theorem size_le_orList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (orList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [orList, Proposition.size]; omega
    · have := ih ha'; simp only [orList, Proposition.size]; omega

/-- Sharp linear formula-size upper bound for `orList xs` given a uniform per-element bound `M`. -/
theorem size_orList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (orList xs).size ≤ xs.length * (M + 1) + 1 := by
  have h1 := size_orList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

/-- Sharp linear formula-size upper bound for `andList xs` given a uniform per-element bound `M`. -/
theorem size_andList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (andList xs).size ≤ xs.length * (M + 1) + 3 := by
  have h1 := size_andList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

/-! ### Sized `Frege` schema and list-connective derivation combinators -/

/-- Any truth-table tautology `T : Formula (Fin k)` yields a constant `C` such that every
substitution instance `T.subst f` (with `(f i).size ≤ M`) has a `Frege` proof of symbol size at
most `C * max 1 M`. -/
theorem schema_proofSize_le {k : ℕ} (T : Formula (Fin k))
    (hT : ∀ σ : Fin k → Bool, T.eval σ = true) :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (f : Fin k → Formula V) (M : ℕ),
      (∀ i, (f i).size ≤ M) →
      ∃ L, IsProof Γ L ∧ T.subst f ∈ L ∧ proofSize L ≤ C * max 1 M := by
  obtain ⟨L₀, hL₀, hmem₀⟩ := exists_isProof_iff_forall_eval (Γ := []).2 (fun σ _ => hT σ)
  exact ⟨proofSize L₀, fun Γ f M hM =>
    ⟨L₀.map (Proposition.subst f), (hL₀.subst f).mono (List.nil_subset Γ),
      List.mem_map_of_mem hmem₀, proofSize_map_subst_le (fun _ _ a _ => hM a)⟩⟩

/-- Combine `Frege` proofs of `A` and `A → B` into a proof of `B` with explicit symbol-size bound.
-/
theorem mp_proofSize_le {V : Type*} {Γ L₁ L₂ : List (Formula V)} {A B : Formula V}
    (hL₁ : IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : IsProof Γ L₂) (hm₂ : imp A B ∈ L₂) :
    ∃ L, IsProof Γ L ∧ B ∈ L ∧ proofSize L ≤ proofSize L₁ + proofSize L₂ + B.size :=
  ⟨_, (hL₁.append hL₂).mp (List.mem_append_right _ hm₁) (List.mem_append_left _ hm₂),
    List.mem_cons_self, by simp only [proofSize_cons, proofSize_append]; omega⟩

/-- Combine `Frege` proofs of `A`, `B`, and `A → B → C` into a proof of `C` with explicit
symbol-size bound. -/
theorem mp2_proofSize_le {V : Type*} {Γ L₁ L₂ L₃ : List (Formula V)} {A B C : Formula V}
    (hL₁ : IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : IsProof Γ L₃) (hm₃ : imp A (imp B C) ∈ L₃) :
    ∃ L, IsProof Γ L ∧ C ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + B.size + 2 * C.size + 1 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := mp_proofSize_le hL₁ hm₁ hL₃ hm₃
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := mp_proofSize_le hL₂ hm₂ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

/-- Cut lemma for `Frege.IsProof` preserving symbol size: if `M` proves formulas from `Γ ++ Δ` and
`L` proves all of `Δ` from `Γ`, there is a `Γ`-proof `M' ++ L` with `proofSize M' ≤ proofSize M`
containing every formula of `M`. -/
theorem IsProof.cut_proofSize_le {V : Type*} {Γ Δ M L : List (Formula V)}
    (hM : IsProof (Γ ++ Δ) M) (hL : IsProof Γ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    ∃ M', IsProof Γ (M' ++ L) ∧ proofSize M' ≤ proofSize M ∧ ∀ φ ∈ M, φ ∈ M' ++ L := by
  obtain ⟨M', hM', hmem, hsub, -, -⟩ := (isProof_iff_lineProof.1 hM).comp
    (isProof_iff_lineProof.1 hL) fun x hx => (List.mem_append.1 hx).imp_right (hΔ x)
  have hle : ∀ {xs ys : List (Formula V)}, xs.Sublist ys → proofSize xs ≤ proofSize ys := by
    intro xs ys h
    induction h with
    | slnil => exact le_rfl
    | cons _ _ ih => simp only [proofSize_cons]; omega
    | cons_cons _ _ ih => simp only [proofSize_cons]; omega
  exact ⟨M', isProof_iff_lineProof.2 hM', hle hsub, hmem⟩

/-- Combine `Frege` proofs of `A`, `B`, `C`, and `A → B → C → D` into a proof of `D` with explicit
symbol-size bound. -/
theorem mp3_proofSize_le {V : Type*} {Γ L₁ L₂ L₃ L₄ : List (Formula V)} {A B C D : Formula V}
    (hL₁ : IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : IsProof Γ L₃) (hm₃ : C ∈ L₃)
    (hL₄ : IsProof Γ L₄) (hm₄ : imp A (imp B (imp C D)) ∈ L₄) :
    ∃ L, IsProof Γ L ∧ D ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + proofSize L₄ +
        B.size + 2 * C.size + 3 * D.size + 3 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := mp2_proofSize_le hL₁ hm₁ hL₂ hm₂ hL₄ hm₄
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := mp_proofSize_le hL₃ hm₃ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

/-- Combine `Frege` proofs of `A`, `B`, `C`, `D`, and `A → B → C → D → E` into a proof of `E`
with explicit symbol-size bound. -/
theorem mp4_proofSize_le {V : Type*} {Γ L₁ L₂ L₃ L₄ L₅ : List (Formula V)}
    {A B C D E : Formula V}
    (hL₁ : IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : IsProof Γ L₃) (hm₃ : C ∈ L₃)
    (hL₄ : IsProof Γ L₄) (hm₄ : D ∈ L₄)
    (hL₅ : IsProof Γ L₅) (hm₅ : imp A (imp B (imp C (imp D E))) ∈ L₅) :
    ∃ L, IsProof Γ L ∧ E ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + proofSize L₄ + proofSize L₅ +
        B.size + 2 * C.size + 3 * D.size + 4 * E.size + 6 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := mp3_proofSize_le hL₁ hm₁ hL₂ hm₂ hL₃ hm₃ hL₅ hm₅
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := mp_proofSize_le hL₄ hm₄ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

/-- Shared implication-transitivity schema in `Frege`: `(A → B) → (B → C) → (A → C)` in
`O(M + 1)` symbols. -/
theorem exists_proof_imp_trans :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (A B C_f : Formula V) (M : ℕ),
      A.size ≤ M → B.size ≤ M → C_f.size ≤ M →
      ∃ L, IsProof Γ L ∧ imp (imp A B) (imp (imp B C_f) (imp A C_f)) ∈ L ∧
        proofSize L ≤ C * max 1 M := by
  obtain ⟨C, hC⟩ := schema_proofSize_le (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (var 2)) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  exact ⟨C, fun Γ A B C_f M hA hB hCf =>
    hC Γ ![A, B, C_f] M fun i => by fin_cases i <;> assumption⟩

/-- Chain `Frege` proofs of `X → Y` and `Y → Z` into a proof of `X → Z` in
`proofSize L₁ + proofSize L₂ + C * (M + 1)` symbols. -/
theorem exists_proof_imp_chain :
    ∃ C : ℕ, ∀ {V : Type*} {Γ L₁ L₂ : List (Formula V)} {X Y Z : Formula V} {M : ℕ},
      X.size ≤ M → Y.size ≤ M → Z.size ≤ M →
      IsProof Γ L₁ → imp X Y ∈ L₁ → IsProof Γ L₂ → imp Y Z ∈ L₂ →
      ∃ L, IsProof Γ L ∧ imp X Z ∈ L ∧
        proofSize L ≤ proofSize L₁ + proofSize L₂ + C * (M + 1) := by
  obtain ⟨Ctr, hCtr⟩ := exists_proof_imp_trans
  refine ⟨Ctr + 10, fun {V} {Γ L₁ L₂ X Y Z M} hX hY hZ hL₁ hm₁ hL₂ hm₂ => ?_⟩
  obtain ⟨L₃, hL₃, hm₃, hsz₃⟩ := hCtr Γ X Y Z M hX hY hZ
  obtain ⟨L, hL, hm, hsz⟩ := mp2_proofSize_le hL₁ hm₁ hL₂ hm₂ hL₃ hm₃
  have hL3' : proofSize L₃ ≤ Ctr * (M + 1) := hsz₃.trans (Nat.mul_le_mul_left _ (by omega))
  simp only [Proposition.size] at hsz
  have hring : Ctr * (M + 1) + 10 * (M + 1) = (Ctr + 10) * (M + 1) := by ring
  exact ⟨L, hL, hm, by omega⟩

/-- A closed `Frege` proof of `⊤` (`⊥ → ⊥`) in at most `45` symbols. -/
theorem exists_proof_top {V : Type*} (Γ : List (Formula V)) :
    ∃ L, IsProof Γ L ∧ (⊤ : Formula V) ∈ L ∧ proofSize L ≤ 45 := by
  have hK : IsAxiom (imp (⊥ : Formula V) (imp ⊥ ⊥)) := .k ⊥ ⊥
  have hK2 : IsAxiom (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥)) := .k ⊥ (imp ⊥ ⊥)
  have hS : IsAxiom (imp (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥))
      (imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥))) := .s ⊥ (imp ⊥ ⊥) ⊥
  let L₁ : List (Formula V) := [imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥),
    imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥),
    imp (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥)) (imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥))]
  have hL₁ : IsProof Γ L₁ :=
    ((IsProof.nil.ax hS).ax hK2).mp List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let L₂ : List (Formula V) := imp ⊥ ⊥ :: imp ⊥ (imp ⊥ ⊥) :: L₁
  have hL₂ : IsProof Γ L₂ :=
    (hL₁.ax hK).mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨L₂, hL₂, List.mem_cons_self, ?_⟩
  simp [L₂, L₁, proofSize, Bot.bot, Proposition.size]

/-- **Closed atom-free evaluation in `Frege`**: every atom-free formula `φ` (`φ.atoms = []`)
has a `Frege` proof of `φ` (when `φ` evaluates to `true`) or `¬φ` (when `φ` evaluates to `false`)
of symbol size `O((φ.size + 1) ^ 2)`, proved via `Frege.kalmar_eval`. -/
theorem exists_proof_eval_closed :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (φ : Formula V), φ.atoms = [] →
      ∃ L, IsProof Γ L ∧
        (if φ.eval (fun _ => false) then φ else Proposition.neg φ) ∈ L ∧
        proofSize L ≤ C * (φ.size + 1) ^ 2 := by
  refine ⟨40400, fun {V} Γ φ hφ => ?_⟩
  have hk := (kalmar_eval ([] : List V) var (fun _ => false) φ (by simp [hφ])).mono_hyp
    (List.nil_subset Γ)
  rw [subst_var] at hk
  obtain ⟨L, hL, hm, -, hsz⟩ := hk.exists_proofSize_le
  exact ⟨L, hL, hm, hsz.trans (by nlinarith)⟩

/-- Given `Frege` proofs of every `φ ∈ fs`, build a `Frege` proof of `andList fs` by folding
`Frege.IsAxiom.andIntro` with symbol-size overhead `O(|fs| · (proofSize fs + |fs| + 3))`. -/
theorem exists_proof_andList_of_forall {V : Type*} {Γ : List (Formula V)}
    (fs : List (Formula V)) (M : ℕ)
    (hfs : ∀ φ ∈ fs, ∃ L, IsProof Γ L ∧ φ ∈ L ∧ proofSize L ≤ M) :
    ∃ L, IsProof Γ L ∧ andList fs ∈ L ∧
      proofSize L ≤ fs.length * (M + 10 * (proofSize fs + fs.length + 3)) + 45 := by
  induction fs with
  | nil =>
    obtain ⟨L, hL, htop, hsz⟩ := exists_proof_top Γ
    exact ⟨L, hL, htop, by simpa using hsz⟩
  | cons φ fs ih =>
    obtain ⟨L₁, hL₁, hφ, hsz₁⟩ := hfs φ List.mem_cons_self
    obtain ⟨L₂, hL₂, htl, hsz₂⟩ := ih fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨L, hL, hm, hsz⟩ := mp2_proofSize_le hL₁ hφ hL₂ htl
      (IsProof.nil.ax (IsAxiom.andIntro φ (andList fs))) List.mem_cons_self
    refine ⟨L, hL, hm, ?_⟩
    have hsz_tl := size_andList fs
    have hmono : fs.length * (M + 10 * (proofSize fs + fs.length + 3)) ≤
        fs.length * (M + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3)) :=
      Nat.mul_le_mul_left _ (by simp only [proofSize_cons, List.length_cons]; omega)
    simp only [proofSize_cons, proofSize_nil, Proposition.size, List.length_cons,
      Nat.add_mul, one_mul] at hsz hmono ⊢
    omega

/-- Polarity-generic list-connective projection/injection in `Frege`: derives `andList xs → a`
(`isOr = false`) or `a → orList xs` (`isOr = true`) for any `a ∈ xs` in
`O(|xs| · (fold xs).size)` symbols. -/
theorem exists_proof_listConnective_mem (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      let fold : List (Formula V) → Formula V := match isOr with | true => orList | false => andList
      let goal : Formula V := match isOr with | true => imp a (fold xs) | false => imp (fold xs) a
      ∃ L, IsProof Γ L ∧ goal ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((fold xs).size + 1) := by
  obtain ⟨Cch, hCch⟩ := exists_proof_imp_chain
  refine ⟨Cch + 10, fun {V} Γ xs => ?_⟩
  induction xs with
  | nil => intro _ ha; cases ha
  | cons φ xs ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases isOr
      · refine ⟨[_], IsProof.nil.ax (IsAxiom.andElimL a (andList xs)), List.mem_cons_self, ?_⟩
        simp only [proofSize_cons, proofSize_nil, List.length_cons, andList, Proposition.size]
        have h2 := Nat.mul_le_mul_right ((a.size + (andList xs).size + 1) + 1)
          (by nlinarith : 2 ≤ (Cch + 10) * (xs.length + 1 + 1))
        omega
      · refine ⟨[_], IsProof.nil.ax (IsAxiom.orIntroL a (orList xs)), List.mem_cons_self, ?_⟩
        simp only [proofSize_cons, proofSize_nil, List.length_cons, orList, Proposition.size]
        have h2 := Nat.mul_le_mul_right ((a.size + (orList xs).size + 1) + 1)
          (by nlinarith : 2 ≤ (Cch + 10) * (xs.length + 1 + 1))
        omega
    · obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := ih ha'
      have hclose {A B : Formula V} {L : List (Formula V)} (hBA : B.size ≤ A.size)
          (hszL : proofSize L ≤ proofSize L₂ + (A.size + B.size + 1) + Cch * (A.size + 1))
          (hsz₂' : proofSize L₂ ≤ (Cch + 10) * (xs.length + 1) * (B.size + 1)) :
          proofSize L ≤ (Cch + 10) * (xs.length + 1 + 1) * (A.size + 1) := by
        have hL2' := hsz₂'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hBA 1))
        have hadd : (Cch + 10) * (xs.length + 1 + 1) * (A.size + 1) =
            (Cch + 10) * (xs.length + 1) * (A.size + 1) +
              Cch * (A.size + 1) + 10 * (A.size + 1) := by ring
        omega
      cases isOr
      · dsimp only at hm₂ hsz₂ ⊢
        have hsz_tl : (andList xs).size ≤ (andList (φ :: xs)).size := by
          simp only [andList, Proposition.size]; omega
        obtain ⟨L, hL, hm, hsz⟩ := hCch le_rfl hsz_tl ((size_le_andList ha').trans hsz_tl)
          (IsProof.nil.ax (IsAxiom.andElimR φ (andList xs))) List.mem_cons_self hL₂ hm₂
        simp only [proofSize_cons, proofSize_nil, Proposition.size] at hsz
        exact ⟨L, hL, hm, hclose hsz_tl
          (by have : (andList (φ :: xs)).size = φ.size + (andList xs).size + 1 := rfl; omega) hsz₂⟩
      · dsimp only at hm₂ hsz₂ ⊢
        have hsz_tl : (orList xs).size ≤ (orList (φ :: xs)).size := by
          simp only [orList, Proposition.size]; omega
        obtain ⟨L, hL, hm, hsz⟩ := hCch ((size_le_orList ha').trans hsz_tl) hsz_tl le_rfl
          hL₂ hm₂ (IsProof.nil.ax (IsAxiom.orIntroR φ (orList xs))) List.mem_cons_self
        simp only [proofSize_cons, proofSize_nil, Proposition.size] at hsz
        exact ⟨L, hL, hm, hclose hsz_tl
          (by have : (orList (φ :: xs)).size = φ.size + (orList xs).size + 1 := rfl; omega) hsz₂⟩

/-- From `andList xs`, derive any member `a ∈ xs` in `O(|xs| · (andList xs).size)` `Frege`
symbols. -/
theorem exists_proof_andList_elim :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      ∃ L, IsProof Γ L ∧ imp (andList xs) a ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((andList xs).size + 1) :=
  exists_proof_listConnective_mem false

/-- Derive `a → orList xs` for any `a ∈ xs` in `O(|xs| · (orList xs).size)` `Frege` symbols. -/
theorem exists_proof_orList_intro :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      ∃ L, IsProof Γ L ∧ imp a (orList xs) ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((orList xs).size + 1) :=
  exists_proof_listConnective_mem true

/-- Derive `⊥ → T` (ex falso quodlibet) in closed `Frege` of symbol size `≤ 20 * (T.size + 3)`. -/
theorem exists_proof_efq {V : Type*} (Γ : List (Formula V)) (T : Formula V) :
    ∃ L, IsProof Γ L ∧ imp ⊥ T ∈ L ∧ proofSize L ≤ 20 * (T.size + 3) := by
  have h1 : IsProof Γ [imp ⊥ (Proposition.neg (Proposition.neg T))] :=
    IsProof.nil.ax (IsAxiom.k ⊥ (Proposition.neg T))
  have h2 := h1.ax (IsAxiom.dne T)
  have h3 := h2.ax (IsAxiom.k (imp (Proposition.neg (Proposition.neg T)) T) ⊥)
  have h4 := h3.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h5 := h4.ax (IsAxiom.s ⊥ (Proposition.neg (Proposition.neg T)) T)
  have h6 := h5.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h7 := h6.mp
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    List.mem_cons_self
  refine ⟨_, h7, List.mem_cons_self, ?_⟩
  simp only [proofSize_cons, proofSize_nil, Proposition.size, Proposition.neg, Bot.bot]
  omega

/-- Disjunction elimination over `orList xs` in `Frege` with explicit symbol-size bound. -/
theorem exists_proof_orList_elim_of_forall {V : Type*} {Γ : List (Formula V)} {T : Formula V}
    (xs : List (Formula V)) (M : ℕ)
    (h : ∀ x ∈ xs, ∃ L, IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ M) :
    ∃ L, IsProof Γ L ∧ imp (orList xs) T ∈ L ∧
      proofSize L ≤ xs.length * (M + 10 * ((orList xs).size + T.size + 3)) +
        20 * (T.size + 3) := by
  induction xs with
  | nil =>
    obtain ⟨L, hL, hm, hsz⟩ := exists_proof_efq Γ T
    exact ⟨L, hL, hm, by simpa using hsz⟩
  | cons x ys ih =>
    obtain ⟨L₁, hL₁, hm₁, hsz₁⟩ := h x List.mem_cons_self
    obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨L, hL, hm, hsz⟩ := mp2_proofSize_le hL₁ hm₁ hL₂ hm₂
      (IsProof.nil.ax (IsAxiom.orElim x (orList ys) T)) List.mem_cons_self
    refine ⟨L, hL, hm, ?_⟩
    have hmono : ys.length * (M + 10 * ((orList ys).size + T.size + 3)) ≤
        ys.length * (M + 10 * ((orList (x :: ys)).size + T.size + 3)) :=
      Nat.mul_le_mul_left _ (by simp only [orList, Proposition.size]; omega)
    simp only [proofSize_cons, proofSize_nil, orList, Proposition.size, List.length_cons,
      Nat.add_mul, one_mul] at hsz hmono ⊢
    omega

/-- From `¬(orList fs)`, derive `¬a` for any `a ∈ fs` in `O(|fs| · (orList fs).size)` `Frege`
symbols, via `exists_proof_listConnective_mem true` and contraposition. -/
theorem exists_proof_not_orList_imp_not_mem :
    ∃ C : ℕ, ∀ {V : Type*} (Γ fs : List (Formula V)) {a : Formula V}, a ∈ fs →
      ∃ L, IsProof Γ L ∧
        imp (Proposition.neg (orList fs)) (Proposition.neg a) ∈ L ∧
        proofSize L ≤ C * (fs.length + 1) * ((orList fs).size + 1) := by
  obtain ⟨Cor, hCor⟩ := exists_proof_listConnective_mem true
  obtain ⟨Ccp, hCcp⟩ := schema_proofSize_le (k := 2)
    (imp (imp (var 0) (var 1)) (imp (Proposition.neg (var 1)) (Proposition.neg (var 0))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  refine ⟨Cor + Ccp + 10, fun {V} Γ fs a ha => ?_⟩
  obtain ⟨L₁, hL₁, hm₁, hsz₁⟩ := hCor Γ fs ha
  dsimp only at hm₁ hsz₁
  obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := hCcp Γ ![a, orList fs] (orList fs).size fun i => by
    fin_cases i
    · exact size_le_orList ha
    · exact le_rfl
  have hm₂' : imp (imp a (orList fs)) (imp (Proposition.neg (orList fs)) (Proposition.neg a)) ∈
      L₂ := hm₂
  obtain ⟨L, hL, hm, hsz⟩ := mp_proofSize_le hL₁ hm₁ hL₂ hm₂'
  have h2 : proofSize L₂ ≤ Ccp * (fs.length + 1) * ((orList fs).size + 1) := by
    have ha2 : Ccp * max 1 (orList fs).size ≤ Ccp * ((orList fs).size + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have ha3 : Ccp * ((orList fs).size + 1) ≤ Ccp * (fs.length + 1) * ((orList fs).size + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact hsz₂.trans (ha2.trans ha3)
  have h3 : (imp (Proposition.neg (orList fs)) (Proposition.neg a)).size ≤
      10 * (fs.length + 1) * ((orList fs).size + 1) := by
    have ha_sz := size_le_orList ha
    have h4 : (imp (Proposition.neg (orList fs)) (Proposition.neg a)).size ≤
        10 * ((orList fs).size + 1) := by
      simp only [Proposition.size]; omega
    exact h4.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hring : (Cor + Ccp + 10) * (fs.length + 1) * ((orList fs).size + 1) =
      Cor * (fs.length + 1) * ((orList fs).size + 1) +
        Ccp * (fs.length + 1) * ((orList fs).size + 1) +
        10 * (fs.length + 1) * ((orList fs).size + 1) := by ring
  exact ⟨L, hL, hm, by omega⟩

end Cslib.Logic.PL.Frege
