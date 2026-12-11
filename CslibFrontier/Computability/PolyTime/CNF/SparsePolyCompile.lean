/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile.Algebra
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile.Restriction
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.CNF.ParityTests
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Polynomial-time compilation of CNF parity checks to sparse `𝔽₂` monomial systems

This module implements the executable clause-falsification and parity-row compilers from
§6 / §6.2–6.3 (pp. 39–40, 42–43) of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH],
and re-exports the canonical monomial-list algebra and heavy-variable restriction submodules:

* `CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile.Algebra`: canonical monomial-list
  representation (`IsCanonicalMonomial`, `IsCanonicalEquation`), evaluation (`evalMonomialList`,
  `evalSystem`), mod-2 symmetric difference (`toggleMonomial`, `reduceEquation`, `xorEquation`),
  variable deduplication (`insertSorted`, `sortDedup`), and encodings (`encSparseEquation`,
  `encSparseSystem`).
* `CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile.Restriction`: heavy-variable
  detection (`equationVars`, `varDegree`, `findHeavyVar`) and single-variable Boolean restriction
  (`restrictEquation`, `restrictSystem`).

## Main definitions

* `Cslib.Complexity.isTautologicalClause`, `Cslib.Complexity.posVars`, `Cslib.Complexity.negVars`,
  `Cslib.Complexity.expandPosVars`, `Cslib.Complexity.compileClause`,
  `Cslib.Complexity.compileParityRow`, `Cslib.Complexity.compileParitySystem`: executable clause
  falsification and parity-row compilation.
* `Cslib.Complexity.compileClauseBounded`, `Cslib.Complexity.compileParityRowBounded`,
  `Cslib.Complexity.compileParitySystemBounded`: width-`k` guarded polynomial-time compilers.

## Main results

* `Cslib.Complexity.mem_posVars_iff`, `Cslib.Complexity.mem_negVars_iff`,
  `Cslib.Complexity.isTautologicalClause_eq_true_iff`: clause polarity and tautology specs.
* `Cslib.Complexity.evalMonomialList_compileClause`,
  `Cslib.Complexity.length_compileClause_le`, `Cslib.Complexity.length_mem_compileClause_le`,
  `Cslib.Complexity.isCanonicalEquation_compileClause`: clause compilation semantics and bounds.
* `Cslib.Complexity.evalMonomialList_compileParityRow_eq_dotProduct`,
  `Cslib.Complexity.evalSystem_compileParitySystem_iff_passesTests`,
  `Cslib.Complexity.length_compileParityRow_le`,
  `Cslib.Complexity.length_mem_compileParityRow_le`: parity-row semantics and sparsity/degree
  bounds.
* `Cslib.Complexity.compileClauseBounded_eq_compileClause`,
  `Cslib.Complexity.compileParityRowBounded_eq_compileParityRow`,
  `Cslib.Complexity.compileParitySystemBounded_eq_compileParitySystem`: agreement of guarded
  compilers on width-`≤ k` inputs.
* `Cslib.Complexity.computableInPolyTime_compileClauseBounded`,
  `Cslib.Complexity.computableInPolyTime_compileParityRowBounded`,
  `Cslib.Complexity.computableInPolyTime_compileParitySystemBounded`: polynomial-time compilation.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39) and
  §6 / §6.2–6.3 (pp. 39–40, 42–43).
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM
open scoped List

/-! ### 1. Executable Clause Falsification & Parity-Row Compiler (§6 eq. (6.1) & §6.3) -/

/-- Check whether clause `c` contains both `(v, true)` and `(v, false)` for some `v`. -/
@[expose] def isTautologicalClause (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => decide (l.1 = l'.1 ∧ l.2 ≠ l'.2)

/-- Sorted distinct positive-literal variables of `c`. -/
@[expose] def posVars (c : Clause ℕ) : List ℕ := sortDedup ((c.filter Prod.snd).map Prod.fst)

/-- Sorted distinct negative-literal variables of `c`. -/
@[expose] def negVars (c : Clause ℕ) : List ℕ := sortDedup ((c.filter fun l => !l.2).map Prod.fst)

/-- Expand `∏_{v ∈ vs} (1 ⊕ x_v)` starting from a canonical base monomial `base`. -/
@[expose] def expandPosVars (base : List ℕ) (vs : List ℕ) : List (List ℕ) :=
  vs.foldl (fun acc v => acc ++ acc.map fun m => insertSorted m v) [base]

/-- Compile the falsification indicator `v_c(x) = !c.eval x` of a clause `c : Clause ℕ` into a
canonical sparse `𝔽₂` polynomial (§6, p. 39). Tautological clauses compile to `[]` (`0`). -/
@[expose] def compileClause (c : Clause ℕ) : List (List ℕ) :=
  if isTautologicalClause c then [] else expandPosVars (negVars c) (posVars c)

/-- A variable lies in `posVars c` iff `(v, true)` occurs in `c`. -/
theorem mem_posVars_iff {c : Clause ℕ} {v : ℕ} : v ∈ posVars c ↔ (v, true) ∈ c := by
  simp only [posVars, mem_sortDedup, List.mem_map, List.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, b, ⟨hl, hb⟩, hv⟩ => hv ▸ hb ▸ hl, fun hl => ⟨v, true, ⟨hl, rfl⟩, rfl⟩⟩

/-- A variable lies in `negVars c` iff `(v, false)` occurs in `c`. -/
theorem mem_negVars_iff {c : Clause ℕ} {v : ℕ} : v ∈ negVars c ↔ (v, false) ∈ c := by
  simp only [negVars, mem_sortDedup, List.mem_map, List.mem_filter, Bool.not_eq_true', Prod.exists]
  exact ⟨fun ⟨_, b, ⟨hl, hb⟩, hv⟩ => hv ▸ hb ▸ hl, fun hl => ⟨v, false, ⟨hl, rfl⟩, rfl⟩⟩

/-- `posVars c` has at most `c.length` variables. -/
theorem length_posVars_le (c : Clause ℕ) : (posVars c).length ≤ c.length :=
  (length_sortDedup_le _).trans ((List.length_map _).trans_le (List.length_filter_le _ c))

/-- `negVars c` has at most `c.length` variables. -/
theorem length_negVars_le (c : Clause ℕ) : (negVars c).length ≤ c.length :=
  (length_sortDedup_le _).trans ((List.length_map _).trans_le (List.length_filter_le _ c))

/-- `isTautologicalClause c = true` iff `c` contains a variable both positively and negatively. -/
theorem isTautologicalClause_eq_true_iff {c : Clause ℕ} :
    isTautologicalClause c = true ↔ ∃ v, (v, true) ∈ c ∧ (v, false) ∈ c := by
  simp only [isTautologicalClause, List.any_eq_true, decide_eq_true_eq, Prod.exists]
  refine ⟨fun ⟨v, b, hl, _, b', hl', rfl, hne⟩ => ?_,
    fun ⟨v, ht, hf⟩ => ⟨v, true, ht, v, false, hf, rfl, by decide⟩⟩
  cases b <;> cases b' <;>
    first | exact False.elim (hne rfl) | exact ⟨v, hl, hl'⟩ | exact ⟨v, hl', hl⟩

private theorem evalMonomialList_append_insertSorted (acc : List (List ℕ)) (v : ℕ)
    (σ : ℕ → Bool) :
    evalMonomialList (acc ++ acc.map fun m => insertSorted m v) σ =
      (!σ v && evalMonomialList acc σ) := by
  rw [evalMonomialList_append]
  have hmap : evalMonomialList (acc.map fun m => insertSorted m v) σ =
      (σ v && evalMonomialList acc σ) := by
    induction acc with
    | nil => simp only [List.map_nil, evalMonomialList_nil, Bool.and_false]
    | cons m ms ih =>
      rw [List.map_cons, evalMonomialList_cons, all_insertSorted, ih, evalMonomialList_cons]
      cases σ v <;> cases m.all σ <;> cases evalMonomialList ms σ <;> rfl
  rw [hmap]; cases σ v <;> cases evalMonomialList acc σ <;> rfl

private theorem expandPosVars_props {vs : List ℕ} (hvs : vs.Nodup)
    {acc : List (List ℕ)} (hcan : IsCanonicalEquation acc)
    (hdisj : ∀ v ∈ vs, ∀ m ∈ acc, v ∉ m) :
    IsCanonicalEquation (vs.foldl (fun a v => a ++ a.map fun m => insertSorted m v) acc) ∧
      (vs.foldl (fun a v => a ++ a.map fun m => insertSorted m v) acc).length =
        acc.length * 2 ^ vs.length ∧
      (∀ m' ∈ vs.foldl (fun a v => a ++ a.map fun m => insertSorted m v) acc,
        ∃ m ∈ acc, m'.toFinset ⊆ m.toFinset ∪ vs.toFinset) ∧
      ∀ σ, evalMonomialList
        (vs.foldl (fun a v => a ++ a.map fun m => insertSorted m v) acc) σ =
        (!vs.any σ && evalMonomialList acc σ) := by
  induction vs generalizing acc with
  | nil =>
    exact ⟨hcan, by simp only [List.foldl_nil, List.length_nil, pow_zero, Nat.mul_one],
      fun m' hm' => ⟨m', hm', by simp only [List.toFinset_nil, Finset.union_empty,
        Finset.Subset.refl]⟩,
      fun _ => by simp only [List.foldl_nil, List.any_nil, Bool.not_false, Bool.true_and]⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hvs
    set acc' := acc ++ acc.map fun m => insertSorted m v
    have hcan' : IsCanonicalEquation acc' := by
      refine ⟨List.nodup_append.mpr ⟨hcan.1, ?_, fun m₁ hm₁ m₂ hm₂ heq => ?_⟩, fun m' hm' => ?_⟩
      · refine hcan.1.map_on fun m₁ hm₁ m₂ hm₂ heq => ?_
        have ht := congrArg (fun l : List ℕ => l.toFinset.erase v) heq
        simp only [toFinset_insertSorted,
          Finset.erase_insert (List.mem_toFinset.not.mpr (hdisj v List.mem_cons_self m₁ hm₁)),
          Finset.erase_insert (List.mem_toFinset.not.mpr (hdisj v List.mem_cons_self m₂ hm₂))] at ht
        exact (hcan.2 m₁ hm₁).eq_of_toFinset_eq (hcan.2 m₂ hm₂) ht
      · obtain ⟨m₀, -, rfl⟩ := List.mem_map.mp hm₂
        exact hdisj v List.mem_cons_self m₁ hm₁ (heq ▸ mem_insertSorted.mpr (Or.inr rfl))
      · rcases List.mem_append.mp hm' with hm₁ | hm₂
        · exact hcan.2 m' hm₁
        · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm₂
          exact isCanonicalMonomial_insertSorted (hcan.2 m₀ hm₀) v
    have hdisj' : ∀ w ∈ vs, ∀ m' ∈ acc', w ∉ m' := by
      intro w hw m' hm' hwm'
      rcases List.mem_append.mp hm' with hm₁ | hm₂
      · exact hdisj w (List.mem_cons_of_mem v hw) m' hm₁ hwm'
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm₂
        exact (mem_insertSorted.mp hwm').elim
          (hdisj w (List.mem_cons_of_mem v hw) m₀ hm₀) fun h => hvs.1 (h ▸ hw)
    obtain ⟨hcan_res, hlen_res, hsub_res, heval_res⟩ := ih hvs.2 hcan' hdisj'
    refine ⟨hcan_res, ?_, fun m' hm' => ?_, fun σ => ?_⟩
    · simp only [List.foldl_cons, hlen_res, acc', List.length_append, List.length_map,
        List.length_cons, pow_succ]; ring
    · obtain ⟨m₁, hm₁, hsub₁⟩ := hsub_res m' hm'
      rcases List.mem_append.mp hm₁ with hm_acc | hm_map
      · refine ⟨m₁, hm_acc, hsub₁.trans fun u hu => ?_⟩
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hu ⊢
        exact hu.imp_right Or.inr
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm_map
        refine ⟨m₀, hm₀, hsub₁.trans fun u hu => ?_⟩
        simp only [toFinset_insertSorted, Finset.mem_union, Finset.mem_insert,
          List.mem_toFinset, List.mem_cons] at hu ⊢
        exact hu.elim (fun h => h.elim (Or.inr ∘ Or.inl) Or.inl) (Or.inr ∘ Or.inr)
    · simp only [List.foldl_cons, heval_res σ, acc', evalMonomialList_append_insertSorted,
        List.any_cons, Bool.not_or]
      cases σ v <;> cases vs.any σ <;> cases evalMonomialList acc σ <;> rfl

private theorem compileClause_nontaut_props {c : Clause ℕ} (ht : ¬isTautologicalClause c = true) :
    IsCanonicalEquation (expandPosVars (negVars c) (posVars c)) ∧
      (expandPosVars (negVars c) (posVars c)).length = 2 ^ (posVars c).length ∧
      (∀ m' ∈ expandPosVars (negVars c) (posVars c),
        m'.toFinset ⊆ (negVars c).toFinset ∪ (posVars c).toFinset) ∧
      ∀ σ, evalMonomialList (expandPosVars (negVars c) (posVars c)) σ =
        (!(posVars c).any σ && (negVars c).all σ) := by
  have hbase : IsCanonicalEquation [negVars c] :=
    ⟨List.nodup_singleton _, fun _ hm => List.mem_singleton.mp hm ▸ isCanonicalMonomial_sortDedup _⟩
  have hdisj : ∀ v ∈ posVars c, ∀ m ∈ ([negVars c] : List (List ℕ)), v ∉ m := fun v hv m hm hvm =>
    ht (isTautologicalClause_eq_true_iff.mpr
      ⟨v, mem_posVars_iff.mp hv, mem_negVars_iff.mp (List.mem_singleton.mp hm ▸ hvm)⟩)
  obtain ⟨hcan, hlen, hsub, hev⟩ := expandPosVars_props (vs := posVars c) (nodup_sortDedup _)
    hbase hdisj
  dsimp only [expandPosVars]
  refine ⟨hcan, by simpa only [List.length_singleton, Nat.one_mul] using hlen, fun m' hm' => ?_,
    fun σ => by simpa only [evalMonomialList_singleton] using hev σ⟩
  obtain ⟨m₀, hm₀, hsub₀⟩ := hsub m' hm'
  exact List.mem_singleton.mp hm₀ ▸ hsub₀

/-- `compileClause c` always produces a canonical sparse `𝔽₂` equation. -/
theorem isCanonicalEquation_compileClause (c : Clause ℕ) :
    IsCanonicalEquation (compileClause c) := by
  unfold compileClause; split_ifs with ht
  · exact isCanonicalEquation_nil
  · exact (compileClause_nontaut_props ht).1

/-- Every variable occurring in `compileClause c` is a variable of `c`. -/
theorem mem_clause_of_mem_compileClause {c : Clause ℕ} {m : List ℕ} {v : ℕ}
    (hm : m ∈ compileClause c) (hv : v ∈ m) : ∃ b, (v, b) ∈ c := by
  unfold compileClause at hm; split_ifs at hm with ht
  · exact False.elim (List.not_mem_nil hm)
  · have hv' := (compileClause_nontaut_props ht).2.2.1 m hm (List.mem_toFinset.mpr hv)
    simp only [Finset.mem_union, List.mem_toFinset] at hv'
    exact hv'.elim (fun hn => ⟨false, mem_negVars_iff.mp hn⟩)
      fun hp => ⟨true, mem_posVars_iff.mp hp⟩

/-- Every monomial in `compileClause c` has length at most `c.length`. -/
theorem length_mem_compileClause_le {c : Clause ℕ} {m : List ℕ} (hm : m ∈ compileClause c) :
    m.length ≤ c.length := by
  rw [← List.toFinset_card_of_nodup ((isCanonicalEquation_compileClause c).2 m hm).nodup]
  have hsub : m.toFinset ⊆ (c.map Prod.fst).toFinset := fun v hv => by
    obtain ⟨b, hb⟩ := mem_clause_of_mem_compileClause hm (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, b), hb, rfl⟩)
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (by simp only [List.length_map, le_rfl]))

/-- `compileClause c` expands into at most `2 ^ c.length` monomials. -/
theorem length_compileClause_le (c : Clause ℕ) : (compileClause c).length ≤ 2 ^ c.length := by
  unfold compileClause; split_ifs with ht
  · exact Nat.zero_le _
  · rw [(compileClause_nontaut_props ht).2.1]
    exact Nat.pow_le_pow_right (by omega) (length_posVars_le c)

/-- **Exact clause falsification semantics (§6, p. 39)**: `compileClause c` evaluates to
`!c.eval σ` for every assignment `σ`. -/
theorem evalMonomialList_compileClause (c : Clause ℕ) (σ : ℕ → Bool) :
    evalMonomialList (compileClause c) σ = !c.eval σ := by
  unfold compileClause; split_ifs with ht
  · obtain ⟨v, hvt, hvf⟩ := isTautologicalClause_eq_true_iff.mp ht
    have hev : c.eval σ = true := by
      rw [Clause.eval_eq_true_iff]
      cases hσ : σ v
      · exact ⟨(v, false), hvf, hσ⟩
      · exact ⟨(v, true), hvt, hσ⟩
    simp only [evalMonomialList_nil, hev, Bool.not_true]
  · rw [(compileClause_nontaut_props ht).2.2.2 σ, Bool.eq_iff_iff, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, List.all_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Clause.eval_eq_true_iff]
    refine ⟨fun ⟨hpos, hneg⟩ ⟨⟨v, b⟩, hl, hσ⟩ => ?_, fun hunsat =>
      ⟨fun v hv hσ => hunsat ⟨(v, true), mem_posVars_iff.mp hv, hσ⟩, fun v hv => ?_⟩⟩
    · cases b
      · exact Bool.false_ne_true (hσ.symm.trans (hneg v (mem_negVars_iff.mpr hl)))
      · exact hpos v (mem_posVars_iff.mpr hl) hσ
    · cases hσ : σ v
      · exact False.elim (hunsat ⟨(v, false), mem_negVars_iff.mp hv, hσ⟩)
      · rfl

/-- Compile a parity-check row `row : List Bool` on `φ : CNF ℕ` into a sparse `𝔽₂` polynomial
equation by XORing `compileClause φ[e]` over `e < φ.length` with `row.getD e false = true`. -/
@[expose] def compileParityRow (φ : CNF ℕ) (row : List Bool) : List (List ℕ) :=
  (List.range φ.length).foldl
    (fun acc e => if row.getD e false then xorEquation acc (compileClause (φ.getD e [])) else acc)
    []

/-- Compile a list of parity-check rows on `φ : CNF ℕ` into a sparse `𝔽₂` polynomial system. -/
@[expose] def compileParitySystem (φ : CNF ℕ) (rows : List (List Bool)) : List (List (List ℕ)) :=
  rows.map (compileParityRow φ)

private theorem compileParityRow_prefix_props (φ : CNF ℕ) (row : List Bool) (k : ℕ)
    (hφ : ∀ c ∈ φ, c.length ≤ k) :
    ∀ n ≤ φ.length,
      let eq := (List.range n).foldl
        (fun acc e =>
          if row.getD e false then xorEquation acc (compileClause (φ.getD e [])) else acc) []
      IsCanonicalEquation eq ∧
        (∀ m ∈ eq, m.length ≤ k ∧ ∀ v ∈ m, v ∈ φ.vars) ∧
        eq.length ≤ ((List.range n).countP fun e => row.getD e false) * 2 ^ k := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨isCanonicalEquation_nil, fun _ hm => False.elim (List.not_mem_nil hm), ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.length_nil, List.countP_nil, Nat.zero_mul,
      le_rfl]
  | succ n ih =>
    have hnlt : n < φ.length := hn
    obtain ⟨hcan, hdeg, hlen⟩ := ih (Nat.le_of_lt hnlt)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.countP_append, List.countP_cons, List.countP_nil]
    split_ifs with hr
    · have hc_mem : φ[n] ∈ φ := List.getElem_mem hnlt
      rw [List.getD_eq_getElem _ _ hnlt]
      refine ⟨isCanonicalEquation_xorEquation hcan (isCanonicalEquation_compileClause φ[n]),
        fun m hm => ?_, ?_⟩
      · rcases mem_of_mem_xorEquation hm with hm1 | hm2
        · exact hdeg m hm1
        · refine ⟨(length_mem_compileClause_le hm2).trans (hφ φ[n] hc_mem), fun v hv => ?_⟩
          obtain ⟨b, hb⟩ := mem_clause_of_mem_compileClause hm2 hv
          exact CNF.mem_vars.mpr ⟨φ[n], hc_mem, b, hb⟩
      · have hcl : (compileClause φ[n]).length ≤ 2 ^ k :=
          (length_compileClause_le φ[n]).trans (Nat.pow_le_pow_right (by omega) (hφ φ[n] hc_mem))
        calc (xorEquation _ (compileClause φ[n])).length
            ≤ _ + (compileClause φ[n]).length := length_xorEquation_le _ _
          _ ≤ ((List.range n).countP fun e => row.getD e false) * 2 ^ k + 2 ^ k := by gcongr
          _ = (((List.range n).countP fun e => row.getD e false) + (0 + 1)) * 2 ^ k := by ring
    · simpa only [Nat.add_zero] using ⟨hcan, hdeg, hlen⟩

/-- `compileParityRow φ row` always produces a canonical sparse `𝔽₂` equation. -/
theorem isCanonicalEquation_compileParityRow (φ : CNF ℕ) (row : List Bool) :
    IsCanonicalEquation (compileParityRow φ row) :=
  (compileParityRow_prefix_props φ row _
    (fun c hc => List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)) φ.length le_rfl).1

/-- When every clause of `φ` has width at most `k`, every monomial in `compileParityRow φ row` has
degree at most `k`. -/
theorem length_mem_compileParityRow_le {k : ℕ} {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k)
    (row : List Bool) {m : List ℕ} (hm : m ∈ compileParityRow φ row) : m.length ≤ k :=
  ((compileParityRow_prefix_props φ row k hφ φ.length le_rfl).2.1 m hm).1

/-- Every variable occurring in `compileParityRow φ row` occurs in `φ`. -/
theorem mem_vars_of_mem_compileParityRow {φ : CNF ℕ} {row : List Bool} {m : List ℕ} {v : ℕ}
    (hm : m ∈ compileParityRow φ row) (hv : v ∈ m) : v ∈ φ.vars :=
  ((compileParityRow_prefix_props φ row _
    (fun c hc => List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)) φ.length le_rfl).2.1 m hm).2
    v hv

/-- **Row sparsity bound (§6.2, p. 42)**: when every clause of `φ` has width at most `k`,
`compileParityRow φ row` contains at most `row.count true * 2 ^ k` monomials. -/
theorem length_compileParityRow_le {k : ℕ} {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k)
    (row : List Bool) :
    (compileParityRow φ row).length ≤ row.count true * 2 ^ k := by
  have h := (compileParityRow_prefix_props φ row k hφ φ.length le_rfl).2.2
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [List.countP_range_eq_card_filter, List.count_eq_countP, List.countP_eq_card_filter_getElem]
  have valid (i : ℕ) (hi : row.getD i false = true) : i < row.length := by
    by_contra! hle
    rw [List.getD_eq_default _ _ hle] at hi
    exact Bool.false_ne_true hi
  refine Finset.card_le_card_of_injective (f := fun i =>
    ⟨⟨i.val.val, valid _ (Finset.mem_filter.mp i.prop).2⟩, ?_⟩) ?_
  · have hi := (Finset.mem_filter.mp i.prop).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [List.getD_eq_getElem _ _ (valid _ hi), beq_true] using! hi⟩
  · intro i j hij
    exact Subtype.ext (Fin.ext (congrArg (fun x => x.val.val) hij))

/-- **Exact parity-row semantics (§6 eq. (6.1))**: `compileParityRow φ row` evaluates to the `𝔽₂`
dot product of `row` with `φ.violations σ`. -/
theorem evalMonomialList_compileParityRow_eq_dotProduct (φ : CNF ℕ) (row : List Bool)
    (σ : ℕ → Bool) :
    evalMonomialList (compileParityRow φ row) σ =
      (fun e : Fin φ.length => row.getD e.val false) ⬝ᵥ φ.violations σ := by
  have hprefix : ∀ n (hn : n ≤ φ.length),
      evalMonomialList ((List.range n).foldl
        (fun acc e =>
          if row.getD e false then xorEquation acc (compileClause (φ.getD e [])) else acc) []) σ =
        ∑ i : Fin n, row.getD i.val false * !(φ[i.val]'(Nat.lt_of_lt_of_le i.isLt hn)).eval σ := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, evalMonomialList_nil, Finset.univ_eq_empty,
        Finset.sum_empty]; rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hgetD : φ.getD n [] = φ[n]'hn := List.getD_eq_getElem _ _ hn
      split_ifs with hr
      · rw [evalMonomialList_xorEquation, ih (Nat.le_of_lt hn), hgetD,
          evalMonomialList_compileClause, hr, Bool.add_eq_xor]
        cases (φ[n]'hn).eval σ <;> rfl
      · simp only [Bool.not_eq_true] at hr
        have h0 : (false * !(φ[n]'hn).eval σ) = false := by cases (φ[n]'hn).eval σ <;> rfl
        rw [ih (Nat.le_of_lt hn), hr, h0, Bool.add_eq_xor, Bool.xor_false]
  rw [compileParityRow, hprefix φ.length le_rfl]; rfl

/-- **System acceptance equivalence**: `σ` is a common zero of `compileParitySystem φ rows` over
`𝔽₂` if and only if `σ` passes all parity tests represented by `rows` on `φ.violations`. -/
theorem evalSystem_compileParitySystem_iff_passesTests (φ : CNF ℕ) (rows : List (List Bool))
    (σ : ℕ → Bool) :
    evalSystem (compileParitySystem φ rows) σ = true ↔
      PassesTests φ.violations (rows.map fun row (e : Fin φ.length) => row.getD e.val false) σ := by
  simp only [evalSystem_eq_true_iff, compileParitySystem, PassesTests, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    evalMonomialList_compileParityRow_eq_dotProduct]

/-- Width-`k` guarded clause compiler (agrees with `compileClause` on clauses of width `≤ k`). -/
@[expose] def compileClauseBounded (k : ℕ) (c : Clause ℕ) : List (List ℕ) :=
  compileClause (c.take k)

/-- Width-`k` guarded parity-row compiler. -/
@[expose] def compileParityRowBounded (k : ℕ) (φ : CNF ℕ) (row : List Bool) : List (List ℕ) :=
  compileParityRow (φ.map (List.take k)) row

/-- Width-`k` guarded parity-system compiler. -/
@[expose] def compileParitySystemBounded (k : ℕ) (φ : CNF ℕ) (rows : List (List Bool)) :
    List (List (List ℕ)) :=
  compileParitySystem (φ.map (List.take k)) rows

/-- On clauses of width at most `k`, `compileClauseBounded k` agrees with `compileClause`. -/
theorem compileClauseBounded_eq_compileClause {k : ℕ} {c : Clause ℕ} (hc : c.length ≤ k) :
    compileClauseBounded k c = compileClause c := by
  rw [compileClauseBounded, List.take_of_length_le hc]

/-- On formulas whose clauses have width at most `k`, `compileParityRowBounded k` agrees with
`compileParityRow`. -/
theorem compileParityRowBounded_eq_compileParityRow {k : ℕ} {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ k) (row : List Bool) :
    compileParityRowBounded k φ row = compileParityRow φ row := by
  rw [compileParityRowBounded,
    (List.map_congr_left fun c hc => List.take_of_length_le (hφ c hc)).trans (List.map_id φ)]

/-- On formulas whose clauses have width at most `k`, `compileParitySystemBounded k` agrees with
`compileParitySystem`. -/
theorem compileParitySystemBounded_eq_compileParitySystem {k : ℕ} {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ k) (rows : List (List Bool)) :
    compileParitySystemBounded k φ rows = compileParitySystem φ rows := by
  rw [compileParitySystemBounded,
    (List.map_congr_left fun c hc => List.take_of_length_le (hφ c hc)).trans (List.map_id φ)]

/-! ### 2. Polynomial-Time Compilation Certificates -/

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_isTautologicalClause :
    ComputableInPolyTime isTautologicalClause (encList (encProd encNat encBool)) encBool := by
  unfold isTautologicalClause; fun_prop

private theorem computableInPolyTime_posVars :
    ComputableInPolyTime posVars (encList (encProd encNat encBool)) (encList encNat) := by
  unfold posVars
  fun_prop

private theorem computableInPolyTime_negVars :
    ComputableInPolyTime negVars (encList (encProd encNat encBool)) (encList encNat) := by
  unfold negVars
  fun_prop

private theorem length_encNat_le_of_mem_clause {c : Clause ℕ} {v : ℕ} {b : Bool}
    (h : (v, b) ∈ c) : (encNat v).length ≤ (encList (encProd encNat encBool) c).length := by
  have hpair : (encNat v).length ≤ (encProd encNat encBool (v, b)).length :=
    length_le_encProd_left encNat encBool (v, b)
  exact hpair.trans (by simp only [enc_component, h])

private theorem foldl_expand_bounds (l : List ℕ) (B : ℕ) (hl : ∀ u ∈ l, (encNat u).length ≤ B) :
    ∀ (acc : List (List ℕ)) (d : ℕ),
      (∀ m ∈ acc, IsCanonicalMonomial m ∧ m.length ≤ d ∧ ∀ u ∈ m, (encNat u).length ≤ B) →
      let res := l.foldl (fun a v => a ++ a.map fun m => insertSorted m v) acc
      res.length = acc.length * 2 ^ l.length ∧
        ∀ m ∈ res, m.length ≤ d + l.length ∧ ∀ u ∈ m, (encNat u).length ≤ B := by
  induction l with
  | nil =>
    intro acc d hacc
    exact ⟨by simp only [List.foldl_nil, List.length_nil, pow_zero, Nat.mul_one], fun m hm =>
      ⟨by simpa only [List.length_nil, Nat.add_zero] using (hacc m hm).2.1, (hacc m hm).2.2⟩⟩
  | cons v vs ih =>
    intro acc d hacc
    obtain ⟨hr_len, hr_mem⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem v hu))
      (acc ++ acc.map fun m => insertSorted m v) (d + 1) fun m' hm' => by
      rcases List.mem_append.mp hm' with hm1 | hm2
      · obtain ⟨hmc, hml, hmsz⟩ := hacc m' hm1; exact ⟨hmc, Nat.le_succ_of_le hml, hmsz⟩
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm2
        obtain ⟨hmc, hml, hmsz⟩ := hacc m₀ hm₀
        refine ⟨isCanonicalMonomial_insertSorted hmc v,
          (length_insertSorted_le hmc v).trans (Nat.succ_le_succ hml), fun u hu => ?_⟩
        rcases mem_insertSorted.mp hu with hum₀ | huv
        · exact hmsz u hum₀
        · exact huv ▸ hl v List.mem_cons_self
    refine ⟨by simp only [List.foldl_cons, hr_len, List.length_append, List.length_map,
      List.length_cons, pow_succ]; ring, fun m hm => ?_⟩
    exact ⟨by have := (hr_mem m hm).1; simp only [List.length_cons]; omega, (hr_mem m hm).2⟩

private theorem expandPosVars_size_aux (base vs : List ℕ) (k B : ℕ)
    (hbase_can : IsCanonicalMonomial base) (hbase_len : base.length ≤ k) (hvs_len : vs.length ≤ k)
    (hbase_sz : ∀ u ∈ base, (encNat u).length ≤ B) (hvs_sz : ∀ u ∈ vs, (encNat u).length ≤ B) :
    ∀ i ≤ vs.length,
      (encList (encList encNat) ((vs.take i).foldl
        (fun acc v => acc ++ acc.map fun m => insertSorted m v) [base])).length ≤
        2 ^ k * (2 * ((2 * k) * (2 * B + 1)) + 1) := by
  intro i _
  have htake_len : (vs.take i).length ≤ k := (List.length_take_le' i vs).trans hvs_len
  obtain ⟨hr_len, hr_mem⟩ := foldl_expand_bounds (vs.take i) B
    (fun u hu => hvs_sz u (List.mem_of_mem_take hu)) [base] k
    (fun m hm => List.mem_singleton.mp hm ▸ ⟨hbase_can, hbase_len, hbase_sz⟩)
  refine (length_encList_le (encList encNat) _ (b := (2 * k) * (2 * B + 1)) fun m hm => ?_).trans ?_
  · obtain ⟨hml, hmu⟩ := hr_mem m hm
    exact (length_encList_le encNat m hmu).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [hr_len, List.length_singleton, Nat.one_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) htake_len)

/-- For any fixed width bound `k : ℕ`, compiling a clause with width guard `k` into a canonical
sparse `𝔽₂` polynomial is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_compileClauseBounded (k : ℕ) :
    ComputableInPolyTime (compileClauseBounded k)
      (encClause encNat) encSparseEquation := by
  let eM := encList encNat; let eEq := encList eM; let eC := encList (encProd encNat encBool)
  have htake : ComputableInPolyTime (fun c : Clause ℕ => c.take k) eC eC := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => p.1 ++ p.1.map fun m => insertSorted m p.2)
      (encProd eEq encNat) eEq := by
    fun_prop
  have hexpand : ComputableInPolyTime
      (fun c : Clause ℕ => expandPosVars (negVars (c.take k)) (posVars (c.take k))) eC eEq := by
    unfold expandPosVars
    have hp := computableInPolyTime_posVars.comp htake
    have hn := computableInPolyTime_negVars.comp htake
    exact foldl' (encA := encNat) (encL := eM) (encB := eEq)
      (list := fun c : Clause ℕ => posVars (c.take k))
      (init := fun c : Clause ℕ => [negVars (c.take k)])
      (step := fun acc v => acc ++ acc.map fun m => insertSorted m v)
      hp ((snoc eM).comp ((const []).prod hn)) hstep
      (B := fun c => 2 ^ k * (2 * ((2 * k) * (2 * (eC c).length + 1)) + 1)) (by growth_poly)
      (fun c i hi => by
        have hlen_c' : (c.take k).length ≤ k := List.length_take_le k c
        exact expandPosVars_size_aux (negVars (c.take k)) (posVars (c.take k)) k (eC c).length
          (isCanonicalMonomial_sortDedup _)
          ((length_negVars_le _).trans hlen_c') ((length_posVars_le _).trans hlen_c')
          (fun _ hu =>
            length_encNat_le_of_mem_clause (List.mem_of_mem_take (mem_negVars_iff.mp hu)))
          (fun _ hu =>
            length_encNat_le_of_mem_clause (List.mem_of_mem_take (mem_posVars_iff.mp hu)))
          i hi)
  exact (computableInPolyTime_isTautologicalClause.comp htake).ite (const []) hexpand

private theorem compileParityRowBounded_eq_foldl (k : ℕ) (φ : CNF ℕ) (row : List Bool) :
    compileParityRowBounded k φ row =
      (List.range φ.length).foldl
        (fun acc e =>
          if row.getD e false then xorEquation acc (compileClauseBounded k (φ.getD e [])) else acc)
        [] := by
  unfold compileParityRowBounded compileParityRow compileClauseBounded
  rw [List.length_map]
  suffices ∀ (l : List ℕ) (_ : ∀ e ∈ l, e < φ.length) (acc : List (List ℕ)),
      l.foldl (fun a e =>
        if row.getD e false then xorEquation a (compileClause ((φ.map (List.take k)).getD e []))
        else a) acc =
      l.foldl (fun a e =>
        if row.getD e false then xorEquation a (compileClause ((φ.getD e []).take k))
        else a) acc from this (List.range φ.length) (fun _ => List.mem_range.mp) []
  intro l hl acc; induction l generalizing acc with
  | nil => rfl
  | cons e es ih =>
    have he : e < φ.length := hl e List.mem_cons_self
    have hget1 : (φ.map (List.take k)).getD e [] = φ[e].take k := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact he), List.getElem_map]
    simp only [List.foldl_cons, hget1, List.getD_eq_getElem _ _ he]
    exact ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) _

private theorem length_encEq_compileClauseBounded_le (k : ℕ) (c : Clause ℕ) :
    (encList (encList encNat) (compileClauseBounded k c)).length ≤
      2 ^ k * (2 * (k * (2 * (encList (encProd encNat encBool) c).length + 1)) + 1) := by
  have hc_len : (c.take k).length ≤ k := List.length_take_le k c
  refine (length_encList_le (encList encNat) (compileClause (c.take k))
    (b := k * (2 * (encList (encProd encNat encBool) c).length + 1)) fun m hm => ?_).trans ?_
  · refine (length_encList_le encNat m
      (b := (encList (encProd encNat encBool) c).length) fun v hv => ?_).trans ?_
    · obtain ⟨b, hb⟩ := mem_clause_of_mem_compileClause hm hv
      exact length_encNat_le_of_mem_clause (List.mem_of_mem_take hb)
    · exact Nat.mul_le_mul_right _ ((length_mem_compileClause_le hm).trans hc_len)
  · exact Nat.mul_le_mul_right _
      ((length_compileClause_le (c.take k)).trans (Nat.pow_le_pow_right (by omega) hc_len))

/-- For any fixed width bound `k : ℕ`, compiling a parity-check row on `φ : CNF ℕ` is
polynomial-time (for any sized Boolean list encoding `encRow`, such as `encBits` or
`encList encBool`). -/
@[fun_prop]
theorem computableInPolyTime_compileParityRowBounded (k : ℕ)
    {encRow : List Bool ↪ List Bool} [ListEncoding encBool encRow]
    [SizedListEncoding encBool encRow] :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => compileParityRowBounded k p.1 p.2)
      (encProd encCNF encRow) encSparseEquation := by
  unfold encCNF
  let eC := encList (encProd encNat encBool)
  let eEq := encList (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : ((CNF ℕ × List Bool) × List (List ℕ)) × ℕ =>
        if q.1.1.2.getD q.2 false then
          xorEquation q.1.2 (compileClauseBounded k (q.1.1.1.getD q.2 []))
        else q.1.2)
      (encProd (encProd (encProd (encList eC) encRow) eEq) encUnary) eEq := by
    have := listGetD (encA := encBool) (encL := encRow) false
    realize_ppt
  have hfold := foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := eEq) (list := fun p : CNF ℕ × List Bool => List.range p.1.length)
    (init := fun _ => [])
    (step := fun p acc e =>
      if p.2.getD e false then xorEquation acc (compileClauseBounded k (p.1.getD e [])) else acc)
    (const []) ⟨by realize_ppt, hstep, inferInstance, inferInstance⟩
    (growth := fun p =>
      2 ^ k * (2 * (k * (2 * (encProd (encList eC) encRow p).length + 1)) + 1))
    ⟨by growth_poly, fun p acc e he => by
        split_ifs
        · have he_lt : e < p.1.length := List.mem_range.mp he
          have hc_sz : (eC (p.1.getD e [])).length ≤ (encProd (encList eC) encRow p).length := by
            rw [List.getD_eq_getElem _ _ he_lt]
            have hmem : (eC p.1[e]).length ≤ (encList eC p.1).length := by
              simp only [enc_component, List.getElem_mem he_lt]
            exact hmem.trans (by simp only [enc_component])
          have hcb := (length_encEq_compileClauseBounded_le k (p.1.getD e [])).trans
            (Nat.mul_le_mul_left (2 ^ k) (Nat.add_le_add_right (Nat.mul_le_mul_left 2
              (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc_sz) 1))) 1))
          exact (length_enc_xorEquation_le acc _).trans (Nat.add_le_add_left hcb _)
        · exact Nat.le_add_right _ _⟩
  exact hfold.of_enc_eq fun p => congrArg eEq (compileParityRowBounded_eq_foldl k p.1 p.2)

/-- For any fixed width bound `k : ℕ`, compiling a list of parity-check rows on `φ : CNF ℕ` into a
sparse degree-`≤ k` `𝔽₂` polynomial system is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_compileParitySystemBounded (k : ℕ)
    {encRow : List Bool ↪ List Bool} [ListEncoding encBool encRow]
    [SizedListEncoding encBool encRow] :
    ComputableInPolyTime
      (fun p : CNF ℕ × List (List Bool) => compileParitySystemBounded k p.1 p.2)
      (encProd encCNF (encList encRow)) encSparseSystem := by
  have := computableInPolyTime_compileParityRowBounded k (encRow := encRow)
  change ComputableInPolyTime (fun p : CNF ℕ × List (List Bool) =>
    p.2.map (compileParityRowBounded k p.1)) _ _
  realize_ppt

end PolyTime

end Cslib.Complexity
