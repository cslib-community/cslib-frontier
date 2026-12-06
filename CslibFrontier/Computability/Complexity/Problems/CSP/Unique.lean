/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.US
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Problems.USAT
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.OneHot
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime

/-!
# Unique-Solution Constraint Satisfaction for Finite Domains

For a fixed finite constraint language `(arity, sem)` over a finite domain `D` (in the framework
of [Chen2006CSP]), `Cslib.Complexity.UCSP arity sem` consists of the well-formed instances
`F : CSP Rel ℕ` admitting a unique satisfying assignment up to agreement on the occurring
variables `F.vars`, extending `Cslib.Complexity.USAT` [BlassGurevich1982] to arbitrary finite
domains under the framed binary-variable encoding `encCSP encRel encNat`.

Densely relabeling occurring variables into `{0, …, F.numVars - 1}` (`CSP.denseRelabel`) and
applying the bounded one-hot CNF compiler (`CSP.toOneHotCNFBounded`) preserves exact model counts
(`CSP.modelCount_toOneHotCNF`, `CSP.modelCountOn_denseRelabel`), yielding a polynomial-time
reduction from `UCSP arity sem` to `USAT` and placing `UCSP arity sem` in `US` (hence in `DP`).
When the language admits a unary constant polymorphism `d₀ : D`
(`CSP.HasPolymorphism arity sem (fun _ : Fin 1 → D => d₀)`), any instance using an empty relation
has zero solutions (hence lies outside `UCSP`), while every remaining well-formed instance is
satisfied by the constant assignment `fun _ => d₀`; adjoining a single clause forbidding the
all-`d₀` assignment reduces `(UCSP arity sem)ᶜ` in polynomial time to `SAT`, placing
`UCSP arity sem` in `coNP`.

## Main definitions

* `Cslib.Complexity.UCSP`: well-formed finite-domain CSP instances with a unique satisfying
  assignment on occurring variables.

## Main results

* `Cslib.Complexity.UCSP.polyTimeReducible_USAT`: polynomial-time many-one reduction from
  `UCSP arity sem` to `USAT` for any fixed finite relation alphabet and finite domain.
* `Cslib.Complexity.UCSP.mem_US`: `UCSP arity sem ∈ US (encCSP encRel encNat)`.
* `Cslib.Complexity.UCSP.mem_DP`: `UCSP arity sem ∈ DP (encCSP encRel encNat)`.
* `Cslib.Complexity.UCSP.polyTimeReducible_compl_SAT_of_const`: when a unary constant `d₀ : D`
  is a polymorphism of `(arity, sem)`, `(UCSP arity sem)ᶜ` reduces in polynomial time to `SAT`.
* `Cslib.Complexity.UCSP.mem_coNP_of_const`: under a common unary constant polymorphism,
  `UCSP arity sem ∈ coNP (encCSP encRel encNat)`.

## References

* [A. Blass, Y. Gurevich, *On the unique satisfiability problem*][BlassGurevich1982]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The unique-solution constraint satisfaction problem for a fixed constraint language
`(arity, sem)` over domain `D`: well-formed instances admitting a satisfying assignment that is
unique on all occurring variables `F.vars`. -/
def UCSP {Rel D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    Set (CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧
    ∃ σ : ℕ → D, F.eval sem σ = true ∧
      ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v}

namespace UCSP

/-- Membership characterization for `UCSP`. -/
theorem mem_iff {Rel D : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} :
    F ∈ UCSP arity sem ↔ F.WellFormed arity ∧
      ∃ σ : ℕ → D, F.eval sem σ = true ∧
        ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v :=
  Iff.rfl

/-! ### Model-count characterization and one-hot compilation -/

private theorem csp_modelCount_eq_one_iff {Rel D : Type*} [Fintype D] [Inhabited D]
    {sem : Rel → List D → Bool} {F : CSP Rel ℕ} :
    F.modelCount sem = 1 ↔
      ∃ σ : ℕ → D, F.eval sem σ = true ∧
        ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v := by
  classical
  rw [CSP.modelCount, CSP.modelCountOn, Finset.card_eq_one]
  constructor
  · rintro ⟨σ₀, hset⟩
    let σ : ℕ → D := fun v => if h : v ∈ F.vars.toFinset then σ₀ ⟨v, h⟩ else default
    have hσ₀ : σ₀ ∈ Finset.univ.filter (fun s : F.vars.toFinset → D =>
        F.eval sem (fun v => if h : v ∈ F.vars.toFinset then s ⟨v, h⟩ else default) = true) :=
      hset ▸ Finset.mem_singleton_self σ₀
    refine ⟨σ, (Finset.mem_filter.mp hσ₀).2, fun τ hτ v hv => ?_⟩
    let τ₀ : F.vars.toFinset → D := fun u => τ u.val
    have hτ₀ : τ₀ ∈ Finset.univ.filter (fun s : F.vars.toFinset → D =>
        F.eval sem (fun v => if h : v ∈ F.vars.toFinset then s ⟨v, h⟩ else default) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (CSP.eval_congr fun u hu => by simp [τ₀, List.mem_toFinset.mpr hu]).trans hτ⟩
    have heq : τ₀ = σ₀ := Finset.mem_singleton.mp (hset ▸ hτ₀)
    have hv' : v ∈ F.vars.toFinset := List.mem_toFinset.mpr hv
    simpa [σ, τ₀, hv] using congrFun heq ⟨v, hv'⟩
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨fun u => σ u.val, Finset.ext fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hs
      ext ⟨v, hv⟩
      have h := huniq _ hs v (List.mem_toFinset.mp hv)
      simpa [hv] using h
    · rintro rfl
      exact (CSP.eval_congr fun u hu => by simp [List.mem_toFinset.mpr hu]).trans hσ

private theorem mem_iff_modelCount_fin_eq_one {Rel D : Type*} {q : ℕ} (hq : 0 < q)
    (e : D ≃ Fin q) {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    F ∈ UCSP arity sem ↔
      F.WellFormed arity ∧ F.modelCount (fun r ts => sem r (ts.map e.symm)) = 1 := by
  let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  let sem' : Rel → List (Fin q) → Bool := fun r ts => sem r (ts.map e.symm)
  have heval (α : ℕ → Fin q) : F.eval sem' α = F.eval sem (e.symm ∘ α) := by
    rw [CSP.eval, CSP.eval]
    congr 1
    funext c
    simp only [Constraint.eval, sem', List.map_map]
  rw [mem_iff, csp_modelCount_eq_one_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨e ∘ σ, ?_, fun τ hτ v hv => ?_⟩
    · rw [heval]
      simpa [Function.comp_def] using hσ
    · exact e.symm.injective ((huniq (e.symm ∘ τ) (heval τ ▸ hτ) v hv).trans
        (e.symm_apply_apply (σ v)).symm)
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨e.symm ∘ σ, heval σ ▸ hσ, fun τ hτ v hv => ?_⟩
    have h1 : F.eval sem' (e ∘ τ) = true := by
      rw [heval]
      simpa [Function.comp_def] using hτ
    exact e.injective ((huniq (e ∘ τ) h1 v hv).trans (e.apply_symm_apply (σ v)).symm)

private theorem compile_eq_toOneHotCNF {Rel : Type*} [Fintype Rel] {q : ℕ}
    (arity : Rel → ℕ) (sem' : Rel → List (Fin q) → Bool) {F : CSP Rel ℕ}
    (hwf : F.WellFormed arity) :
    CSP.toOneHotCNFBounded q (Finset.univ.sup arity) F.distinctVars.length F.denseRelabel sem' =
      CSP.toOneHotCNF q F.numVars F.denseRelabel sem' := by
  rw [F.length_distinctVars]
  exact CSP.toOneHotCNFBounded_eq_toOneHotCNF sem'
    ((CSP.all_length_le_denseRelabel F).mpr fun c hc =>
      (hwf c hc).le.trans (Finset.le_sup (Finset.mem_univ c.rel)))

private theorem computableInPolyTime_compile {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (q k : ℕ) (sem' : Rel → List (Fin q) → Bool) :
    ComputableInPolyTime
      (fun F : CSP Rel ℕ => CSP.toOneHotCNFBounded q k F.distinctVars.length F.denseRelabel sem')
      (encCSP encRel encNat) encCNF :=
  (CSP.computableInPolyTime_toOneHotCNFBounded_of_finite encRel q k sem').comp
    (show ComputableInPolyTime (fun F : CSP Rel ℕ => (F.distinctVars.length, F.denseRelabel))
      (encCSP encRel encNat) (encProd encUnary (encCSP encRel encNat)) by polytime)

/-! ### Complexity upper bounds for `UCSP` -/

/-- For any fixed finite relation alphabet `Rel` and finite domain `D`, `UCSP arity sem` reduces
in polynomial time to `USAT` under the framed binary-variable CSP encoding. -/
theorem polyTimeReducible_USAT {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem) USAT := by
  rcases isEmpty_or_nonempty D with hEmpty | hNe
  · refine ⟨fun _ => [[]], by polytime, fun F => ?_⟩
    have hno : F ∉ UCSP arity sem := fun h => by
      obtain ⟨_, σ, _⟩ := mem_iff.mp h
      exact hEmpty.false (σ 0)
    have hunsat : ([[]] : CNF ℕ) ∉ USAT := fun ⟨_, h, _⟩ => by simp [CNF.eval, Clause.eval] at h
    exact iff_of_false hno hunsat
  · let _ : Fintype Rel := Fintype.ofFinite Rel
    let _ : Fintype D := Fintype.ofFinite D
    let q : ℕ := Fintype.card D
    have hq : 0 < q := Fintype.card_pos
    let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let e : D ≃ Fin q := Fintype.equivFin D
    let sem' : Rel → List (Fin q) → Bool := fun r ts => sem r (ts.map e.symm)
    let k : ℕ := Finset.univ.sup arity
    let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
      if F.validArity arity then
        CSP.toOneHotCNFBounded q k F.distinctVars.length F.denseRelabel sem'
      else [[]]
    refine ⟨reduce, (CSP.computableInPolyTime_validArity encRel arity).ite
      (computableInPolyTime_compile encRel q k sem') (by polytime), fun F => ?_⟩
    dsimp only [reduce]
    split_ifs with hvalid
    · have hwf := (CSP.validArity_eq_true_iff arity F).mp hvalid
      have hvars : ∀ v ∈ F.denseRelabel.vars, v < F.numVars := fun v hv =>
        Finset.mem_range.mp (F.vars_denseRelabel_toFinset ▸ List.mem_toFinset.mpr hv)
      rw [mem_iff_modelCount_fin_eq_one hq e, and_iff_right hwf,
        compile_eq_toOneHotCNF arity sem' hwf, SharpSAT.mem_USAT_iff, SharpSAT,
        CSP.modelCount_toOneHotCNF hq F.denseRelabel sem' hvars,
        CSP.modelCountOn_denseRelabel]
    · have hnw := mt (CSP.validArity_eq_true_iff arity F).mpr hvalid
      exact iff_of_false (fun h => hnw (mem_iff.mp h).1)
        (fun ⟨_, h, _⟩ => by simp [CNF.eval, Clause.eval] at h)

/-- Every fixed finite-domain constraint language has `UCSP arity sem ∈ US`. -/
theorem mem_US {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    UCSP arity sem ∈ US (encCSP encRel encNat) :=
  (polyTimeReducible_USAT encRel arity sem).mem_US USAT_usComplete.1

/-- Every fixed finite-domain constraint language has `UCSP arity sem ∈ DP`. -/
theorem mem_DP {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    UCSP arity sem ∈ DP (encCSP encRel encNat) :=
  US_subset_DP (mem_US encRel arity sem)

private theorem nonempty_relation_of_eval {Rel D : Type*} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {c : Constraint Rel ℕ} (hc : c.scope.length = arity c.rel)
    {σ : ℕ → D} (hσ : c.eval sem σ = true) : (CSP.relation arity sem c.rel).Nonempty := by
  refine ⟨fun i => σ (c.scope.getD i 0), ?_⟩
  change sem c.rel (List.ofFn fun i : Fin (arity c.rel) => σ (c.scope.getD i 0)) = true
  change sem c.rel (c.scope.map σ) = true at hσ
  rwa [List.ofFn_getD_eq_map_of_length σ 0 hc]

private theorem card_ne_one_iff_exists_ne {α : Type*} {S : Finset α} {x₀ : α}
    (hx₀ : x₀ ∈ S) : S.card ≠ 1 ↔ ∃ x ∈ S, x ≠ x₀ := by
  classical
  rw [ne_eq, Finset.card_eq_one]
  refine ⟨fun h => ?_, fun ⟨x, hx, hne⟩ ⟨y, hy⟩ =>
    hne ((Finset.mem_singleton.mp (hy ▸ hx)).trans (Finset.mem_singleton.mp (hy ▸ hx₀)).symm)⟩
  by_contra hall
  push Not at hall
  exact h ⟨x₀, Finset.ext fun x => ⟨fun hx => Finset.mem_singleton.mpr (hall x hx),
    fun hx => (Finset.mem_singleton.mp hx) ▸ hx₀⟩⟩

private theorem eval_toOneHotCNF_const {Rel : Type*} {q N : ℕ} (a₀ : Fin q)
    {F : CSP Rel ℕ} {sem' : Rel → List (Fin q) → Bool}
    (hconst : F.eval sem' (fun _ => a₀) = true) :
    (CSP.toOneHotCNF q N F sem').eval
      (fun x => if x ∈ Finset.range (N * q) then decide (x % q = a₀.val) else false) = true := by
  let σ₀ : ℕ → Bool := fun x =>
    if x ∈ Finset.range (N * q) then decide (x % q = a₀.val) else false
  change (CSP.toOneHotCNF q N F sem').eval σ₀ = true
  have hbit (v : ℕ) (hv : v < N) (a : ℕ) (ha : a < q) :
      σ₀ (v * q + a) = decide (a = a₀.val) := by
    have hlt : v * q + a < N * q := by
      have : (v + 1) * q ≤ N * q := Nat.mul_le_mul_right q hv
      linarith
    have hmod : (v * q + a) % q = a := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    simp only [σ₀, Finset.mem_range.mpr hlt, ↓reduceIte, hmod]
  rw [CSP.eval_toOneHotCNF]
  refine ⟨fun v hv => ⟨⟨a₀.val, a₀.isLt, by simp [hbit v hv a₀.val a₀.isLt]⟩,
      fun a₁ ha₁ a₂ ha₂ h1 h2 => ?_⟩, fun c hc ts hlen hfalse => ?_⟩
  · rw [hbit v hv a₁ ha₁, decide_eq_true_eq] at h1
    rw [hbit v hv a₂ ha₂, decide_eq_true_eq] at h2
    exact h1.trans h2.symm
  · by_contra hcs
    have hfalse_cl : (CSP.forbidOneHotClause q c.scope ts).eval σ₀ = false :=
      Bool.eq_false_iff.mpr hcs
    have hts : ts = c.scope.map (fun _ => a₀) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      have hzip : (c.scope[i]'(hlen ▸ hi), ts[i]) ∈ c.scope.zip ts :=
        List.mem_iff_getElem.mpr
          ⟨i, by rw [List.length_zip, hlen, min_self]; exact hlen ▸ hi, by simp⟩
      have hlit : ((c.scope[i]'(hlen ▸ hi)) * q + (ts[i]).val, false) ∈
          CSP.forbidOneHotClause q c.scope ts :=
        List.mem_map.mpr ⟨_, hzip, rfl⟩
      have hfl := (List.any_eq_false.mp hfalse_cl) _ hlit
      simp only [Literal.eval, beq_false, Bool.not_eq_true', Bool.not_eq_false, σ₀] at hfl
      split_ifs at hfl with hmem
      rw [decide_eq_true_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ts[i]).isLt] at hfl
      simpa [List.getElem_map] using Fin.ext hfl
    have hsat : c.eval sem' (fun _ => a₀) = true := (List.all_eq_true.mp hconst) c hc
    rw [Constraint.eval, ← hts, hfalse] at hsat
    cases hsat

private theorem eq_const_of_eval_diffClause_false {Rel : Type*} {q N : ℕ} (hq : 0 < q) (a₀ : Fin q)
    {F : CSP Rel ℕ} {sem' : Rel → List (Fin q) → Bool} {σ : ℕ → Bool}
    (hφ : (CSP.toOneHotCNF q N F sem').eval σ = true)
    (hdiff : Clause.eval σ ((List.range N).map fun v => (v * q + a₀.val, false)) = false)
    {x : ℕ} (hx : x < N * q) : σ x = decide (x % q = a₀.val) := by
  have hblock := ((CSP.eval_toOneHotCNF sem' σ).mp hφ).1 (x / q) ((Nat.div_lt_iff_lt_mul hq).mpr hx)
  have hmod_lt : x % q < q := Nat.mod_lt x hq
  have hx_eq : x = x / q * q + x % q := by rw [mul_comm, Nat.div_add_mod]
  have ha₀ : σ (x / q * q + a₀.val) = true := by
    have hmem : (x / q * q + a₀.val, false) ∈
        (List.range N).map fun v => (v * q + a₀.val, false) :=
      List.mem_map.mpr ⟨x / q, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr hx), rfl⟩
    simpa [Literal.eval] using (List.any_eq_false.mp hdiff) _ hmem
  by_cases h : x % q = a₀.val
  · rw [h, decide_eq_true rfl, hx_eq, h, ha₀]
  · simp only [h, decide_false]
    by_contra hne
    exact h (hblock.2 (x % q) hmod_lt a₀.val a₀.isLt
      (hx_eq ▸ Bool.eq_true_of_not_eq_false hne) ha₀)

private theorem sat_diffClause_cons_toOneHotCNF_iff {Rel : Type*} {q N : ℕ} (hq : 0 < q)
    (a₀ : Fin q) (F : CSP Rel ℕ) (sem' : Rel → List (Fin q) → Bool)
    (hvars : ∀ v ∈ F.vars, v < N) (hconst : F.eval sem' (fun _ => a₀) = true) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    (((List.range N).map fun v => (v * q + a₀.val, false)) :: CSP.toOneHotCNF q N F sem') ∈ SAT ↔
      F.modelCountOn sem' (Finset.range N) ≠ 1 := by
  classical
  let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  let φ := CSP.toOneHotCNF q N F sem'
  let ext (s : Finset.range (N * q) → Bool) : ℕ → Bool :=
    fun x => if h : x ∈ Finset.range (N * q) then s ⟨x, h⟩ else false
  let s₀ : Finset.range (N * q) → Bool := fun x => decide (x.val % q = a₀.val)
  have hs₀ : s₀ ∈ Finset.univ.filter (fun s => φ.eval (ext s) = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, eval_toOneHotCNF_const a₀ hconst⟩
  rw [← CSP.modelCountOn_toOneHotCNF hq F sem' hvars, CNF.modelCountOn,
    card_ne_one_iff_exists_ne hs₀, mem_SAT, CNF.Satisfiable]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    let s : Finset.range (N * q) → Bool := fun x => σ x.val
    have hsφ : φ.eval (ext s) = true :=
      (CNF.eval_congr fun x hx => by
        have hx' : x ∈ Finset.range (N * q) :=
          Finset.mem_range.mpr (CSP.vars_toOneHotCNF_subset_range sem' hvars hx)
        simp only [ext, s, hx', ↓reduceDIte]).trans hσ.2
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsφ⟩, fun heq => ?_⟩
    simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Literal.eval, beq_false, Bool.not_eq_true'] at hσ
    obtain ⟨v, hv, hfv⟩ := hσ.1
    have hlt : v * q + a₀.val < N * q := by
      have : (v + 1) * q ≤ N * q := Nat.mul_le_mul_right q hv
      linarith [a₀.isLt]
    have hmod : (v * q + a₀.val) % q = a₀.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a₀.isLt]
    have hval := congrFun heq ⟨v * q + a₀.val, Finset.mem_range.mpr hlt⟩
    simp only [s, s₀, hmod, decide_true] at hval
    exact Bool.false_ne_true (hfv.symm.trans hval)
  · rintro ⟨s, hs, hne⟩
    have hsφ : φ.eval (ext s) = true := (Finset.mem_filter.mp hs).2
    refine ⟨ext s, ?_⟩
    rw [CNF.eval_cons, Bool.and_eq_true]
    refine ⟨?_, hsφ⟩
    by_contra hdiff
    have heq : s = s₀ := funext fun ⟨x, hx⟩ => by
      have h := eq_const_of_eval_diffClause_false hq a₀ hsφ (Bool.eq_false_iff.mpr hdiff)
        (Finset.mem_range.mp hx)
      simpa only [ext, s₀, hx, ↓reduceDIte] using h
    exact hne heq

/-- When a unary constant `d₀ : D` is a polymorphism of the fixed finite-domain constraint
language `(arity, sem)`, non-membership in `UCSP arity sem` reduces in polynomial time to `SAT`:
ill-formed instances and instances containing an empty relation have zero solutions (hence lie
outside `UCSP`), while every remaining well-formed instance is satisfied by `fun _ => d₀`, so
non-uniqueness is equivalent to satisfiability of the one-hot CNF with a clause forbidding
all-`d₀`. -/
theorem polyTimeReducible_compl_SAT_of_const {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d₀ : D) (hconst : CSP.HasPolymorphism arity sem (fun _ : Fin 1 → D => d₀)) :
    PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem)ᶜ SAT := by
  classical
  have : Nonempty D := ⟨d₀⟩
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let _ : Fintype D := Fintype.ofFinite D
  let q : ℕ := Fintype.card D
  have hq : 0 < q := Fintype.card_pos
  let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  let e : D ≃ Fin q := Fintype.equivFin D
  let sem' : Rel → List (Fin q) → Bool := fun r ts => sem r (ts.map e.symm)
  let k : ℕ := Finset.univ.sup arity
  let possible : Rel → Bool := fun R => decide ((CSP.relation arity sem R).Nonempty)
  let guard : CSP Rel ℕ → Bool := fun F => F.validArity arity && F.all fun c => possible c.rel
  let diffClause : CSP Rel ℕ → Clause ℕ := fun F =>
    (List.range F.distinctVars.length).map fun v => (v * q + (e d₀).val, false)
  let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
    if guard F then
      diffClause F :: CSP.toOneHotCNFBounded q k F.distinctVars.length F.denseRelabel sem'
    else []
  have hguard : ComputableInPolyTime guard (encCSP encRel encNat) encBool := by
    have := CSP.computableInPolyTime_validArity encRel arity
    have : ComputableInPolyTime possible encRel encBool := ComputableInPolyTime.of_finite _
    polytime [guard]
  have hdiff : ComputableInPolyTime diffClause (encCSP encRel encNat) (encClause encNat) := by
    polytime [diffClause, encClause]
  have hcomp := computableInPolyTime_compile encRel q k sem'
  refine ⟨reduce, hguard.ite (by polytime [encCNF]) (by polytime), fun F => ?_⟩
  dsimp only [reduce]
  split_ifs with hgd
  · simp only [guard, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true] at hgd
    have hwf := hgd.1
    have hvars : ∀ v ∈ F.denseRelabel.vars, v < F.numVars := fun v hv =>
      Finset.mem_range.mp (F.vars_denseRelabel_toFinset ▸ List.mem_toFinset.mpr hv)
    have hconst_sat : F.denseRelabel.eval sem' (fun _ => e d₀) = true := by
      rw [CSP.denseRelabel, CSP.eval_relabel, CSP.eval, List.all_eq_true]
      intro c hc
      have hne := of_decide_eq_true (hgd.2 c hc)
      have hrel := (CSP.hasPolymorphism_const_iff arity sem d₀).mp hconst c.rel hne
      change sem c.rel (List.ofFn fun _ : Fin (arity c.rel) => d₀) = true at hrel
      simpa only [Constraint.eval, sem', Function.comp_def, List.map_const', List.map_replicate,
        Equiv.symm_apply_apply, List.ofFn_const, hwf c hc] using hrel
    dsimp only [diffClause]
    rw [Set.mem_compl_iff, mem_iff_modelCount_fin_eq_one hq e, and_iff_right hwf,
      compile_eq_toOneHotCNF arity sem' hwf, F.length_distinctVars,
      ← CSP.modelCountOn_denseRelabel sem' F]
    exact (sat_diffClause_cons_toOneHotCNF_iff hq (e d₀) F.denseRelabel sem' hvars hconst_sat).symm
  · refine iff_of_true (fun hmem => hgd ?_) ⟨fun _ => false, rfl⟩
    obtain ⟨hwf, σ, hσ, _⟩ := mem_iff.mp hmem
    simp only [guard, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true]
    exact ⟨hwf, fun c hc => decide_eq_true
      (nonempty_relation_of_eval (hwf c hc) ((List.all_eq_true.mp hσ) c hc))⟩

/-- If a fixed finite-domain constraint language admits a unary constant polymorphism `d₀ : D`,
then `UCSP arity sem ∈ coNP`. -/
theorem mem_coNP_of_const {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d₀ : D) (hconst : CSP.HasPolymorphism arity sem (fun _ : Fin 1 → D => d₀)) :
    UCSP arity sem ∈ coNP (encCSP encRel encNat) :=
  PolyTimeReducible.mem_NP (polyTimeReducible_compl_SAT_of_const encRel arity sem d₀ hconst)
    SAT.mem_NP

end UCSP

end Cslib.Complexity
