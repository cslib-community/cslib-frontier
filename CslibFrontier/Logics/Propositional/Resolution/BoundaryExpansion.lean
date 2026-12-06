/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Logics.Propositional.Resolution.SpaceWidth
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Boundary expansion and resolution width, size, and space lower bounds

**Ben-Sasson and Wigderson's boundary-expansion width theorem** [Ben-Sasson and Wigderson,
Section 4.3, Definition 4.18 and Theorem 4.19; Section 5][BenSassonWigderson2001]: a CNF formula
`φ` is an `(r, c / d)`-**boundary expander** (`Cslib.Logic.PL.CNF.IsBoundaryExpander`) if every
subset `S ⊆ φ.toFinset` of at most `r` clauses satisfies `c * #S ≤ d * #(uniqueBoundary S)`, where
`uniqueBoundary S` is the set of variables occurring in *exact one* clause of `S`.

By greedy peeling on a unique boundary variable, every subset of at most `r` clauses of a boundary
expander (`c > 0`) is satisfiable (`satisfiable_of_subset_of_isBoundaryExpander`).
Defining the subadditive complexity measure `μ(C)` as the minimum cardinality of a clause subset
`S ⊆ φ.toFinset` semantically implying `C`, any resolution refutation of `φ` must pass through a
clause `D` with `r / 2 < μ(D) ≤ r`. For a minimal implying subset `S` of `D`, every variable in
`uniqueBoundary S` must occur in `D`, forcing `c * (r / 2 + 1) ≤ d * D.width`
(`Cslib.Logic.PL.CNF.width_lower_of_isBoundaryExpander`).

Combined with the library's width-to-size (`SizeWidth`), width-to-clause-space (`SpaceWidth`),
width-to-variable/total-space (`TotalSpace`), and space-to-tree-like-size (`TreeLikeSpace`)
inequalities, boundary expansion yields all six resolution complexity lower bounds simultaneously
for any `k`-CNF:

1. **Resolution width** (`width_lower_of_isBoundaryExpander`): `c * (r / 2 + 1) ≤ d * w`;
2. **Exponential DAG resolution size** (`exp_le_of_refutableInSize_of_isBoundaryExpander`,
   [BenSassonWigderson2001]): `exp ((W - k - 2)² / (8 N)) ≤ s`;
3. **Clause space** (`clauseSpace_lower_of_isBoundaryExpander`,
   [AtseriasDalmau2008] [BenSassonGalesi2003] [FilmusLauriaMiksaNordstromVinyals2014]):
   `c * (r / 2 + 1) ≤ d * (s + k - 3)`;
4. **Variable space** (`varSpace_lower_of_isBoundaryExpander`):
   `c * (r / 2 + 1) ≤ d * max (s - 1) k`;
5. **Quadratic total space** (`totalSpace_lower_of_isBoundaryExpander`,
   [Bonacina2016] [GalesiKolodziejczykThapen2025]): `W² ≤ 8 * t` when `4 * k ≤ W`;
6. **Exponential tree-like size** (`treeLikeSize_lower_of_isBoundaryExpander`,
   [EstebanToran2001]): `2 ^ (W + 2 - k) ≤ T.size + 1`.

Vertex expansion implies boundary expansion for every `k`-CNF by incidence double-counting
(`Cslib.Logic.PL.CNF.isBoundaryExpander_of_vertexExpansion`), providing the bridge to random
`k`-CNFs in `CslibFrontier.Logics.Propositional.Resolution.RandomCNF`.

## Main definitions

* `Cslib.Logic.PL.CNF.uniqueBoundary`: variables occurring in exactly one clause of a `Finset`,
  built on `Cslib.Logic.PL.CNF.clauseVars` and `Cslib.Logic.PL.CNF.configVars` from `TotalSpace`.
* `Cslib.Logic.PL.CNF.IsBoundaryExpander`: `(r, c / d)`-boundary expansion of a CNF formula.

## Main results

* `Cslib.Logic.PL.CNF.isBoundaryExpander_of_vertexExpansion`: vertex expansion implies boundary
  expansion for any `k`-CNF.
* `Cslib.Logic.PL.CNF.satisfiable_of_subset_of_isBoundaryExpander`: every subset of at most `r`
  clauses is satisfiable.
* `Cslib.Logic.PL.CNF.width_lower_of_isBoundaryExpander`: Ben-Sasson–Wigderson width lower bound
  from boundary expansion.
* `Cslib.Logic.PL.CNF.exp_le_of_refutableInSize_of_isBoundaryExpander`,
  `Cslib.Logic.PL.CNF.clauseSpace_lower_of_isBoundaryExpander`,
  `Cslib.Logic.PL.CNF.varSpace_lower_of_isBoundaryExpander`,
  `Cslib.Logic.PL.CNF.totalSpace_lower_of_isBoundaryExpander`,
  `Cslib.Logic.PL.CNF.treeLikeSize_lower_of_isBoundaryExpander`: size, clause-space,
  variable-space, total-space, and tree-like-size lower bounds.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [E. Ben-Sasson, N. Galesi, *Space complexity of random formulae in
  resolution*][BenSassonGalesi2003]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [Y. Filmus, M. Lauria, M. Mikša, J. Nordström, M. Vinyals, *From Small Space to Small Width in
  Resolution*][FilmusLauriaMiksaNordstromVinyals2014]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
* [I. Bonacina, *Total space in resolution is at least width squared*][Bonacina2016]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial calculus space and resolution
  width*][GalesiKolodziejczykThapen2025]
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Variable sets and unique boundary -/

namespace CNF

/-- A variable `v` belongs to `clauseVars c` iff some literal of `c` has variable `v`. -/
theorem mem_clauseVars {c : Clause V} {v : V} :
    v ∈ clauseVars c ↔ ∃ b : Bool, (v, b) ∈ c := by
  simp only [clauseVars, Finset.mem_image, List.mem_toFinset, Prod.exists]
  constructor
  · rintro ⟨w, b, hmem, rfl⟩
    exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩
    exact ⟨v, b, hmem, rfl⟩

/-- Updating an assignment at a variable not occurring in `c` does not change `c.eval`. -/
private theorem eval_update_of_not_mem_clauseVars {c : Clause V} {σ : V → Bool} {v : V}
    {b : Bool} (hv : v ∉ clauseVars c) : c.eval (Function.update σ v b) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hlv : l.1 ≠ v := fun h =>
      hv (mem_clauseVars.2 ⟨l.2, by rw [← h]; exact List.mem_cons_self⟩)
    have hcv : v ∉ clauseVars c := fun h => by
      obtain ⟨b', hb'⟩ := mem_clauseVars.1 h
      exact hv (mem_clauseVars.2 ⟨b', List.mem_cons_of_mem _ hb'⟩)
    simp only [Clause.eval_cons, Literal.eval, Function.update_of_ne hlv, ih hcv]

/-- Setting a variable `v` to the polarity `b` of a literal `(v, b) ∈ c` satisfies `c`. -/
private theorem eval_update_eq_true {c : Clause V} {σ : V → Bool} {v : V} {b : Bool}
    (h : (v, b) ∈ c) : c.eval (Function.update σ v b) = true :=
  (Clause.eval_eq_true_iff _ _).2 ⟨(v, b), h, by simp⟩

/-- A variable lies in `configVars S` iff it occurs in some clause of `S`. -/
theorem mem_configVars {S : Finset (Clause V)} {v : V} :
    v ∈ configVars S ↔ ∃ c ∈ S, v ∈ clauseVars c := by
  simp [configVars]

/-- The **unique boundary** of a clause set `S`: the variables occurring in *exact one* clause of
`S`. -/
@[expose] def uniqueBoundary (S : Finset (Clause V)) : Finset V :=
  (configVars S).filter fun v => (S.filter fun c => v ∈ clauseVars c).card = 1

/-- Every unique-boundary variable belongs to `configVars S`. -/
theorem uniqueBoundary_subset_configVars (S : Finset (Clause V)) :
    uniqueBoundary S ⊆ configVars S :=
  Finset.filter_subset _ _

/-- A variable `v` lies in `uniqueBoundary S` iff there is a unique clause `c ∈ S` containing
`v`. -/
theorem mem_uniqueBoundary {S : Finset (Clause V)} {v : V} :
    v ∈ uniqueBoundary S ↔ ∃! c, c ∈ S ∧ v ∈ clauseVars c := by
  simp only [uniqueBoundary, Finset.mem_filter, Finset.card_eq_one,
    Finset.eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨-, c, hc, huniq⟩
    exact ⟨c, hc, huniq⟩
  · rintro ⟨c, ⟨hcS, hvc⟩, huniq⟩
    exact ⟨mem_configVars.2 ⟨c, hcS, hvc⟩, c, ⟨hcS, hvc⟩, huniq⟩

/-- A CNF formula `φ` is an **`(r, c / d)`-boundary expander** if every subset `S ⊆ φ.toFinset` of
at most `r` clauses satisfies `c * #S ≤ d * #(uniqueBoundary S)`. -/
@[expose] def IsBoundaryExpander (φ : CNF V) (r c d : ℕ) : Prop :=
  ∀ S ⊆ φ.toFinset, S.card ≤ r → c * S.card ≤ d * (uniqueBoundary S).card

/-! ### Vertex expansion implies boundary expansion -/

/-- Incidence double-counting on a finite set `S` of clauses each mentioning at most `k` variables:
`2 * #(configVars S) ≤ k * #S + #(uniqueBoundary S)`. -/
theorem two_mul_card_configVars_le {S : Finset (Clause V)} {k : ℕ}
    (hk : ∀ c ∈ S, (clauseVars c).card ≤ k) :
    2 * (configVars S).card ≤ k * S.card + (uniqueBoundary S).card := by
  have hsum_le : ∑ c ∈ S, (clauseVars c).card ≤ k * S.card := by
    calc ∑ c ∈ S, (clauseVars c).card
        ≤ ∑ _c ∈ S, k := Finset.sum_le_sum fun c hc => hk c hc
      _ = k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble :
      ∑ c ∈ S, (clauseVars c).card =
        ∑ v ∈ configVars S, (S.filter fun c => v ∈ clauseVars c).card := by
    have h1 : ∀ c ∈ S, (clauseVars c).card =
        ∑ v ∈ configVars S, if v ∈ clauseVars c then 1 else 0 := fun c hc => by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv => ⟨mem_configVars.2 ⟨c, hc, hv⟩, hv⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hdeg : ∀ v ∈ configVars S,
      (if v ∈ uniqueBoundary S then 1 else 2) ≤ (S.filter fun c => v ∈ clauseVars c).card := by
    intro v hv
    obtain ⟨c, hcS, hvc⟩ := mem_configVars.1 hv
    have hpos : 1 ≤ (S.filter fun c => v ∈ clauseVars c).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hcS, hvc⟩⟩
    split_ifs with hb
    · exact hpos
    · have hne : (S.filter fun c => v ∈ clauseVars c).card ≠ 1 := fun h1 =>
        hb (Finset.mem_filter.2 ⟨hv, h1⟩)
      omega
  have hlow :
      2 * (configVars S).card - (uniqueBoundary S).card ≤
        ∑ v ∈ configVars S, (S.filter fun c => v ∈ clauseVars c).card := by
    have hsplit :
        ∑ v ∈ configVars S, (if v ∈ uniqueBoundary S then 1 else 2) =
          (uniqueBoundary S).card + 2 * ((configVars S).card - (uniqueBoundary S).card) := by
      have hsub := uniqueBoundary_subset_configVars S
      rw [← Finset.sum_sdiff hsub]
      have hL : ∑ v ∈ configVars S \ uniqueBoundary S,
          (if v ∈ uniqueBoundary S then 1 else 2) =
          2 * (configVars S \ uniqueBoundary S).card := by
        rw [Finset.sum_congr rfl (g := fun _ => 2)
          (fun v hv => by simp [(Finset.mem_sdiff.1 hv).2]),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hR : ∑ v ∈ uniqueBoundary S, (if v ∈ uniqueBoundary S then 1 else 2) =
          (uniqueBoundary S).card := by
        rw [Finset.sum_congr rfl (g := fun _ => 1) (fun v hv => by simp [hv]),
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [hL, hR, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, add_comm]
    have hle_sum := Finset.sum_le_sum hdeg
    rw [hsplit] at hle_sum
    have hcard_le : (uniqueBoundary S).card ≤ (configVars S).card :=
      Finset.card_le_card (uniqueBoundary_subset_configVars S)
    omega
  omega

/-- **Vertex expansion implies boundary expansion** for every `k`-CNF: if every clause of `φ` has
width at most `k`, and every subset `S ⊆ φ.toFinset` of at most `r` clauses satisfies
`(d * k + c) * #S ≤ 2 * d * #(configVars S)`, then `φ` is an `(r, c / d)`-boundary expander. -/
theorem isBoundaryExpander_of_vertexExpansion {φ : CNF V} {k r c d : ℕ}
    (hk : ∀ A ∈ φ, A.width ≤ k)
    (hvert : ∀ S ⊆ φ.toFinset, S.card ≤ r → (d * k + c) * S.card ≤ 2 * d * (configVars S).card) :
    φ.IsBoundaryExpander r c d := by
  intro S hS hcard
  have hkS : ∀ A ∈ S, (clauseVars A).card ≤ k := fun A hA =>
    (card_clauseVars_le_width A).trans (hk A (List.mem_toFinset.1 (hS hA)))
  have h1 := two_mul_card_configVars_le hkS
  have h2 := hvert S hS hcard
  have h3 : 2 * d * (configVars S).card ≤ d * k * S.card + d * (uniqueBoundary S).card := by
    calc 2 * d * (configVars S).card
        = d * (2 * (configVars S).card) := by ring
      _ ≤ d * (k * S.card + (uniqueBoundary S).card) := Nat.mul_le_mul_left d h1
      _ = d * k * S.card + d * (uniqueBoundary S).card := by ring
  have h4 : (d * k + c) * S.card = d * k * S.card + c * S.card := Nat.add_mul _ _ _
  omega

/-! ### Greedy peeling satisfiability for small subsets -/

/-- **Greedy peeling satisfiability**: in an `(r, c / d)`-boundary expander with `c > 0`, every
subset `S ⊆ φ.toFinset` of at most `r` clauses is simultaneously satisfiable. -/
theorem satisfiable_of_subset_of_isBoundaryExpander {φ : CNF V} {r c d : ℕ}
    (hc : 0 < c) (hexp : φ.IsBoundaryExpander r c d) :
    ∀ S ⊆ φ.toFinset, S.card ≤ r → ∃ σ : V → Bool, ∀ A ∈ S, A.eval σ = true := by
  intro S hS hcard
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => false, by simp⟩
    · have hpos : 0 < (uniqueBoundary S).card := by
        have h1 := hexp S hS (hn ▸ hcard)
        have hSpos : 0 < S.card := Finset.card_pos.2 hne
        have : 0 < c * S.card := Nat.mul_pos hc hSpos
        by_contra h0
        simp only [Nat.not_lt, Nat.le_zero] at h0
        rw [h0, mul_zero] at h1
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
      obtain ⟨A, ⟨hAS, hvA⟩, huniq⟩ := mem_uniqueBoundary.1 hv
      have hcard_erase : (S.erase A).card < m := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hAS
      obtain ⟨σ, hσ⟩ := ih _ hcard_erase (S.erase A) ((Finset.erase_subset A S).trans hS)
        (le_trans (Finset.card_erase_le) (hn ▸ hcard)) rfl
      obtain ⟨b, hvb⟩ := mem_clauseVars.1 hvA
      refine ⟨Function.update σ v b, fun B hBS => ?_⟩
      by_cases hBA : B = A
      · subst hBA
        exact eval_update_eq_true hvb
      · have hBer : B ∈ S.erase A := Finset.mem_erase.2 ⟨hBA, hBS⟩
        have hvB : v ∉ clauseVars B := fun hvB => hBA (huniq B ⟨hBS, hvB⟩)
        rw [eval_update_of_not_mem_clauseVars hvB]
        exact hσ B hBer

/-! ### Subadditive complexity measure and Ben-Sasson–Wigderson width lower bound -/

/-- Semantic implication: every assignment satisfying all clauses in `S` also satisfies `C`. -/
private def ClauseSetImplies (S : Finset (Clause V)) (C : Clause V) : Prop :=
  ∀ σ : V → Bool, (∀ A ∈ S, A.eval σ = true) → C.eval σ = true

/-- Every line of a resolution proof from `φ` is semantically implied by `φ.toFinset`. -/
private theorem clauseSetImplies_of_isProof {φ : CNF V} {ls : List (Clause V)}
    (hp : φ.IsProof ls) : ∀ C ∈ ls, ClauseSetImplies φ.toFinset C := by
  induction hp with
  | nil => simp
  | mem _ hA ih =>
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact fun σ hσ => hσ C (List.mem_toFinset.2 hA)
    · exact ih C hC
  | resolvent v _ h₁ h₂ _ _ ih =>
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact fun σ hσ => Clause.eval_resolvent v (ih _ h₁ σ hσ) (ih _ h₂ σ hσ)
    · exact ih C hC

/-- Minimum cardinality of a subset `S ⊆ φ.toFinset` semantically implying `C` (or `0` if none
exists). -/
private noncomputable def clauseComplexity (φ : CNF V) (C : Clause V) : ℕ :=
  open Classical in
  if h : ∃ m, ∃ S ⊆ φ.toFinset, S.card = m ∧ ClauseSetImplies S C then
    Nat.find h
  else 0

private theorem clauseComplexity_le_card {φ : CNF V} {S : Finset (Clause V)} {C : Clause V}
    (hS : S ⊆ φ.toFinset) (himp : ClauseSetImplies S C) :
    clauseComplexity φ C ≤ S.card := by
  classical
  have hex : ∃ m, ∃ S' ⊆ φ.toFinset, S'.card = m ∧ ClauseSetImplies S' C :=
    ⟨S.card, S, hS, rfl, himp⟩
  simp only [clauseComplexity, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨S, hS, rfl, himp⟩

private theorem exists_subset_clauseComplexity {φ : CNF V} {C : Clause V}
    (hex : ∃ S ⊆ φ.toFinset, ClauseSetImplies S C) :
    ∃ S ⊆ φ.toFinset, S.card = clauseComplexity φ C ∧ ClauseSetImplies S C := by
  classical
  have hex' : ∃ m, ∃ S ⊆ φ.toFinset, S.card = m ∧ ClauseSetImplies S C :=
    let ⟨S, hS, himp⟩ := hex; ⟨S.card, S, hS, rfl, himp⟩
  simp only [clauseComplexity, hex', ↓reduceDIte]
  exact Nat.find_spec hex'

private theorem clauseComplexity_le_one_of_mem {φ : CNF V} {A : Clause V} (hA : A ∈ φ) :
    clauseComplexity φ A ≤ 1 := by
  have hsub : ({A} : Finset (Clause V)) ⊆ φ.toFinset :=
    Finset.singleton_subset_iff.2 (List.mem_toFinset.2 hA)
  have himp : ClauseSetImplies ({A} : Finset (Clause V)) A :=
    fun σ hσ => hσ A (Finset.mem_singleton_self A)
  simpa using clauseComplexity_le_card hsub himp

private theorem clauseComplexity_resolvent_le {φ : CNF V} {c₁ c₂ : Clause V} (v : V)
    (h₁ : ∃ S ⊆ φ.toFinset, ClauseSetImplies S c₁)
    (h₂ : ∃ S ⊆ φ.toFinset, ClauseSetImplies S c₂) :
    clauseComplexity φ (c₁.resolvent c₂ v) ≤ clauseComplexity φ c₁ + clauseComplexity φ c₂ := by
  obtain ⟨S₁, hS₁, hcard₁, himp₁⟩ := exists_subset_clauseComplexity h₁
  obtain ⟨S₂, hS₂, hcard₂, himp₂⟩ := exists_subset_clauseComplexity h₂
  have hsub : S₁ ∪ S₂ ⊆ φ.toFinset := Finset.union_subset hS₁ hS₂
  have himp : ClauseSetImplies (S₁ ∪ S₂) (c₁.resolvent c₂ v) := fun σ hσ =>
    Clause.eval_resolvent v
      (himp₁ σ fun A hA => hσ A (Finset.mem_union_left S₂ hA))
      (himp₂ σ fun A hA => hσ A (Finset.mem_union_right S₁ hA))
  calc clauseComplexity φ (c₁.resolvent c₂ v)
      ≤ (S₁ ∪ S₂).card := clauseComplexity_le_card hsub himp
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = clauseComplexity φ c₁ + clauseComplexity φ c₂ := by rw [hcard₁, hcard₂]

/-- Every proof from `φ` containing a line of complexity `> r` (with `1 ≤ r`) contains a line of
intermediate complexity in `(r / 2, r]`. -/
private theorem exists_intermediate_clause {φ : CNF V} {r : ℕ} (hr : 1 ≤ r)
    {ls : List (Clause V)} (hp : φ.IsProof ls) :
    ∀ C ∈ ls, r < clauseComplexity φ C →
      ∃ D ∈ ls, r / 2 < clauseComplexity φ D ∧ clauseComplexity φ D ≤ r := by
  induction hp with
  | nil => simp
  | mem h hA ih =>
    intro C hC hgt
    rcases List.mem_cons.1 hC with rfl | hC
    · have hle := clauseComplexity_le_one_of_mem hA
      omega
    · obtain ⟨D, hD, hlo, hhi⟩ := ih C hC hgt
      exact ⟨D, List.mem_cons_of_mem _ hD, hlo, hhi⟩
  | @resolvent ls c₁ c₂ v h h₁ h₂ _ _ ih =>
    intro C hC hgt
    rcases List.mem_cons.1 hC with rfl | hC
    · by_cases hgt₁ : r < clauseComplexity φ c₁
      · obtain ⟨D, hD, hlo, hhi⟩ := ih c₁ h₁ hgt₁
        exact ⟨D, List.mem_cons_of_mem _ hD, hlo, hhi⟩
      · by_cases hgt₂ : r < clauseComplexity φ c₂
        · obtain ⟨D, hD, hlo, hhi⟩ := ih c₂ h₂ hgt₂
          exact ⟨D, List.mem_cons_of_mem _ hD, hlo, hhi⟩
        · have hsubadd := clauseComplexity_resolvent_le v
            ⟨φ.toFinset, Finset.Subset.refl _, clauseSetImplies_of_isProof h c₁ h₁⟩
            ⟨φ.toFinset, Finset.Subset.refl _, clauseSetImplies_of_isProof h c₂ h₂⟩
          by_cases hmid₁ : r / 2 < clauseComplexity φ c₁
          · exact ⟨c₁, List.mem_cons_of_mem _ h₁, hmid₁, by omega⟩
          · exact ⟨c₂, List.mem_cons_of_mem _ h₂, by omega, by omega⟩
    · obtain ⟨D, hD, hlo, hhi⟩ := ih C hC hgt
      exact ⟨D, List.mem_cons_of_mem _ hD, hlo, hhi⟩

/-- Every unique-boundary variable of a minimal implying subset `S` for `D` must occur in `D`. -/
private theorem uniqueBoundary_subset_clauseVars_of_minimal {φ : CNF V} {S : Finset (Clause V)}
    {D : Clause V} (hS : S ⊆ φ.toFinset) (hcard : S.card = clauseComplexity φ D)
    (himp : ClauseSetImplies S D) : uniqueBoundary S ⊆ clauseVars D := by
  intro v hv
  obtain ⟨A, ⟨hAS, hvA⟩, huniq⟩ := mem_uniqueBoundary.1 hv
  by_contra hvD
  have hnotimp : ¬ ClauseSetImplies (S.erase A) D := by
    intro himp'
    have hle := clauseComplexity_le_card ((Finset.erase_subset A S).trans hS) himp'
    have hlt := Finset.card_erase_lt_of_mem hAS
    omega
  unfold ClauseSetImplies at hnotimp
  push Not at hnotimp
  obtain ⟨σ, hσ, hDfalse⟩ := hnotimp
  obtain ⟨b, hvb⟩ := mem_clauseVars.1 hvA
  have hsat : ∀ B ∈ S, B.eval (Function.update σ v b) = true := fun B hBS => by
    by_cases hBA : B = A
    · subst hBA
      exact eval_update_eq_true hvb
    · have hvB : v ∉ clauseVars B := fun hvB => hBA (huniq B ⟨hBS, hvB⟩)
      rw [eval_update_of_not_mem_clauseVars hvB]
      exact hσ B (Finset.mem_erase.2 ⟨hBA, hBS⟩)
  have hDtrue := himp (Function.update σ v b) hsat
  rw [eval_update_of_not_mem_clauseVars hvD] at hDtrue
  exact hDfalse hDtrue

/-- **Ben-Sasson and Wigderson's boundary-expansion width lower bound**
[Ben-Sasson and Wigderson, Section 4.3, Theorem 4.19; Section 5][BenSassonWigderson2001]: if `φ`
is an `(r, c / d)`-boundary expander with `1 ≤ r` and `0 < c`, then every resolution refutation of
`φ` of width `w` satisfies `c * (r / 2 + 1) ≤ d * w`. -/
theorem width_lower_of_isBoundaryExpander {φ : CNF V} {r c d w : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hexp : φ.IsBoundaryExpander r c d)
    (hw : φ.RefutableInWidth w) : c * (r / 2 + 1) ≤ d * w := by
  obtain ⟨ls, hp, hnil, hwidth⟩ := hw
  have hnil_imp : ∃ S ⊆ φ.toFinset, ClauseSetImplies S [] :=
    ⟨φ.toFinset, Finset.Subset.refl _, clauseSetImplies_of_isProof hp [] hnil⟩
  have hgt : r < clauseComplexity φ [] := by
    by_contra hle
    obtain ⟨S, hS, hcard, himp⟩ := exists_subset_clauseComplexity hnil_imp
    obtain ⟨σ, hσ⟩ := satisfiable_of_subset_of_isBoundaryExpander hc hexp S hS (by omega)
    have hcontra := himp σ hσ
    simp at hcontra
  obtain ⟨D, hD_mem, hlo, hhi⟩ := exists_intermediate_clause hr hp [] hnil hgt
  obtain ⟨S, hS, hcard, himp⟩ := exists_subset_clauseComplexity
    ⟨φ.toFinset, Finset.Subset.refl _, clauseSetImplies_of_isProof hp D hD_mem⟩
  have hsub := uniqueBoundary_subset_clauseVars_of_minimal hS hcard himp
  have hbd : (uniqueBoundary S).card ≤ w :=
    (Finset.card_le_card hsub).trans ((card_clauseVars_le_width D).trans (hwidth D hD_mem))
  have hexpS := hexp S hS (by omega)
  calc c * (r / 2 + 1)
      ≤ c * S.card := Nat.mul_le_mul_left c (by omega)
    _ ≤ d * (uniqueBoundary S).card := hexpS
    _ ≤ d * w := Nat.mul_le_mul_left d hbd

/-! ### Exponential size, clause space, variable space, total space, and tree-like size -/

/-- **Exponential DAG resolution size lower bound from boundary expansion**
[Ben-Sasson and Wigderson, Corollary 3.6 and Section 4.3, Corollary 4.20][BenSassonWigderson2001]:
for a `k`-CNF `φ` on at most `N` variables that is an `(r, c / d)`-boundary expander (`1 ≤ r`,
`0 < c`, `0 < d`), every DAG resolution refutation of size `s` satisfies
`exp ((W - k - 2)² / (8 N)) ≤ s` for every integer `W ≥ k + 2` with `d * W ≤ c * (r / 2 + 1)`. -/
theorem exp_le_of_refutableInSize_of_isBoundaryExpander {φ : CNF V} {k N r c d W s : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hd : 0 < d)
    (hk : ∀ A ∈ φ, A.width ≤ k) (hN : φ.vars.toFinset.card ≤ N)
    (hexp : φ.IsBoundaryExpander r c d)
    (hW : d * W ≤ c * (r / 2 + 1)) (hkW : k + 2 ≤ W)
    (hs : φ.RefutableInSize s) :
    Real.exp (((W : ℝ) - k - 2) ^ 2 / (8 * N)) ≤ s := by
  refine exp_le_of_refutableInSize hk hN (fun w hw => ?_) hkW hs
  have h1 := width_lower_of_isBoundaryExpander hr hc hexp hw
  have h2 : d * W ≤ d * w := hW.trans h1
  exact Nat.le_of_mul_le_mul_left h2 hd

/-- **Clause-space lower bound from boundary expansion**
[Ben-Sasson and Galesi][BenSassonGalesi2003] [Atserias and Dalmau, Theorem 3][AtseriasDalmau2008]
[Filmus, Lauria, Mikša, Nordström and Vinyals, Theorem 1][FilmusLauriaMiksaNordstromVinyals2014]:
every clause-space-`s` resolution refutation of a `k`-CNF `(r, c / d)`-boundary expander
(`1 ≤ r`, `0 < c`) satisfies `c * (r / 2 + 1) ≤ d * (s + k - 3)`. -/
theorem clauseSpace_lower_of_isBoundaryExpander {φ : CNF V} {k r c d s : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hk : ∀ A ∈ φ, A.width ≤ k)
    (hexp : φ.IsBoundaryExpander r c d) (hs : φ.RefutableInSpace s) :
    c * (r / 2 + 1) ≤ d * (s + k - 3) :=
  width_lower_of_isBoundaryExpander hr hc hexp (hs.refutableInWidth hk)

/-- **Variable-space lower bound from boundary expansion**: every variable-space-`s` resolution
refutation of a `k`-CNF `(r, c / d)`-boundary expander (`1 ≤ r`, `0 < c`) satisfies
`c * (r / 2 + 1) ≤ d * max (s - 1) k`. -/
theorem varSpace_lower_of_isBoundaryExpander {φ : CNF V} {k r c d s : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hk : ∀ A ∈ φ, A.width ≤ k)
    (hexp : φ.IsBoundaryExpander r c d) (hs : φ.RefutableInVarSpace s) :
    c * (r / 2 + 1) ≤ d * max (s - 1) k :=
  width_lower_of_isBoundaryExpander hr hc hexp (hs.refutableInWidth hk)

/-- **Quadratic total-space lower bound from boundary expansion** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]: for a `k`-CNF
`(r, c / d)`-boundary expander (`1 ≤ r`, `0 < c`, `0 < d`) and any `W` with
`d * W ≤ c * (r / 2 + 1)` and `4 * k ≤ W`, every total-space-`t` resolution refutation satisfies
`W ^ 2 ≤ 8 * t`. -/
theorem totalSpace_lower_of_isBoundaryExpander {φ : CNF V} {k r c d W t : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hd : 0 < d) (hk : ∀ A ∈ φ, A.width ≤ k)
    (hexp : φ.IsBoundaryExpander r c d) (hW : d * W ≤ c * (r / 2 + 1)) (hWk : 4 * k ≤ W)
    (ht : φ.RefutableInTotalSpace t) : W ^ 2 ≤ 8 * t := by
  rcases Nat.eq_zero_or_pos W with rfl | hWpos
  · simp
  · have hlt : d * (W - 1) < c * (r / 2 + 1) := by
      have h1 : d * (W - 1) < d * W := Nat.mul_lt_mul_of_pos_left (by omega) hd
      exact lt_of_lt_of_le h1 hW
    have hnotw : ¬ φ.RefutableInWidth (W - 1) := fun hw => by
      linarith [width_lower_of_isBoundaryExpander hr hc hexp hw]
    have hsq := ht.sq_le_eight_mul_of_not_refutableInWidth hk (by omega) hnotw
    rwa [Nat.sub_add_cancel hWpos] at hsq

/-- **Exponential tree-like resolution size lower bound from boundary expansion**
[Esteban and Torán][EstebanToran2001]: for a `k`-CNF `(r, c / d)`-boundary expander (`1 ≤ r`,
`0 < c`, `0 < d`) and any `W ≥ max 1 k` with `d * W ≤ c * (r / 2 + 1)`, every tree-like resolution
refutation `T` satisfies `2 ^ (W + 2 - k) ≤ T.size + 1`. -/
theorem treeLikeSize_lower_of_isBoundaryExpander {φ : CNF V} {k r c d W : ℕ}
    (hr : 1 ≤ r) (hc : 0 < c) (hd : 0 < d) (hk : ∀ A ∈ φ, A.width ≤ k)
    (hexp : φ.IsBoundaryExpander r c d) (hW : d * W ≤ c * (r / 2 + 1))
    (hW1 : 1 ≤ W) (hWk : k ≤ W) (T : φ.Derivation []) :
    2 ^ (W + 2 - k) ≤ T.size + 1 := by
  refine T.two_pow_le_size_add_one fun hs => ?_
  have h1 := clauseSpace_lower_of_isBoundaryExpander hr hc hk hexp hs
  have hsub : W + 2 - k + k - 3 = W - 1 := by omega
  rw [hsub] at h1
  have hlt : d * (W - 1) < d * W := Nat.mul_lt_mul_of_pos_left (by omega) hd
  omega

end CNF

end Cslib.Logic.PL
