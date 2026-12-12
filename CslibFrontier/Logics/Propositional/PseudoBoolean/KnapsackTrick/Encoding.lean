/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import Mathlib.Data.List.GetD

/-!
# Two-equality knapsack propagator: encoding semantics and proof-run invariants

Position-sum lemmas, item-variable and sum-domain semantics (`rowPart`, `rowTot`, `Picks`,
`sPart`, `PicksD`, `holds_alo`, `eq_false_of_amo`, `holds_amo_of`, `holds_cS`), and the proof-run
invariant (`Inst.Run`) shared by the forward-pass proof
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Forward`) and the end-to-end
acceptance and exactness proof
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrickProof`).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack.Trick

open PBConstr
open Knapsack.Inst (part part_succ part_add_part lhs_sumTerms vars_sumTerms nodup_sumTerms
  holds_dimC bit Sub Sub.refl Sub.trans RunBase)

/-! ### Sums over lists of positions -/

private theorem sum_range_single {m k : ℕ} (f : ℕ → ℕ) (hk : k < m)
    (h0 : ∀ j < m, j ≠ k → f j = 0) : ((List.range m).map f).sum = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hkm : k = m
    · subst hkm
      have : ((List.range k).map f).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          have hjk : j < k := List.mem_range.1 hj
          exact h0 j (by omega) (by omega)
      simp [this]
    · rw [ih (by omega) (fun j hj hne => h0 j (by omega) hne)]
      simp [h0 m (by omega) (Ne.symm hkm)]

private theorem sum_range_add (m : ℕ) (f g : ℕ → ℕ) :
    ((List.range m).map fun j => f j + g j).sum =
      ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- Every entry at most `1` bounds the sum plus the number of zero entries by `m`. -/
private theorem sum_range_add_zeros_le {m : ℕ} (f : ℕ → ℕ) (h1 : ∀ j < m, f j ≤ 1) :
    ((List.range m).map f).sum + ((List.range m).filter (f · == 0)).length ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih fun j hj => h1 j (by omega)
    have hm := h1 m (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil, beq_iff_eq]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem lhs_filterMap_range (σ : ℕ → Bool) (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool) :
    lhs σ ((List.range m).filterMap fun k => if c k = 0 then none else some (c k, (lit k, pol))) =
      ((List.range m).map fun k => bit (σ (lit k)) pol (c k)).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      lhs_append, List.map_append, List.sum_append, ih]
    split_ifs with h
    · simp [bit, h]
    · simp only [lhs_cons, lhs_nil, termVal, Literal.eval_mk, bit, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      cases σ (lit m) <;> cases pol <;> simp

private theorem vars_filterMap_range {m : ℕ} {c lit : ℕ → ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ ((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar) :
    ∃ k < m, lit k = x := by
  simp only [List.mem_map, List.mem_filterMap, List.mem_range] at h
  obtain ⟨t, ⟨k, hk, ht⟩, rfl⟩ := h
  split_ifs at ht
  cases ht
  exact ⟨k, hk, rfl⟩

private theorem nodup_filterMap_range (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool)
    (hlit : ∀ k < m, ∀ k' < m, lit k = lit k' → k = k') :
    (((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar).Nodup := by
  rw [List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine List.nodup_range.imp_of_mem fun hk hk' hne x hx y hy hxy => ?_
  have hdigit (j z : ℕ)
      (hz : (if c j = 0 then none else some (c j, (lit j, pol))).map termVar = some z) :
      lit j = z := by
    by_cases hj : c j = 0
    · simp [hj] at hz
    · simpa only [hj, ite_false, Option.map_some, Option.some.injEq, termVar_mk] using hz
  exact hne (hlit _ (List.mem_range.mp hk) _ (List.mem_range.mp hk')
    ((hdigit _ x hx).trans (hxy.trans (hdigit _ y hy).symm)))

/-! ### The variables of the items -/

namespace Inst

variable (I : Inst)

private theorem off_succ (j : ℕ) : I.off (j + 1) = I.off j + I.len j := by
  simp [off, List.range_succ]

theorem off_mono {i j : ℕ} (h : i ≤ j) : I.off i ≤ I.off j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [off_succ]
    omega

/-- The terms of the items are the Boolean emitter's terms over their coefficients. -/
theorem terms_eq (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.terms a pol i = Knapsack.Inst.sumTerms (I.flat a) pol (I.off i) := rfl

/-- The totals of the items are the Boolean emitter's totals over their coefficients. -/
theorem tot_eq (a : ℕ → ℕ → ℕ) (i : ℕ) : I.tot a i = Knapsack.Inst.tot (I.flat a) (I.off i) := rfl

/-- The coefficients of the items `j < i`. -/
private def coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range i).flatMap fun j => (List.range (I.len j)).map (a j)

private theorem length_coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : (I.coefsN a i).length = I.off i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [coefsN, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map, List.length_range, off_succ] at ih ⊢
    omega

private theorem getD_coefsN (a : ℕ → ℕ → ℕ) {i j k : ℕ} (hj : j < i) (hk : k < I.len j) :
    (I.coefsN a i).getD (I.var j k) 0 = a j k := by
  induction i with
  | zero => omega
  | succ i ih =>
    have e : I.coefsN a (i + 1) = I.coefsN a i ++ (List.range (I.len i)).map (a i) := by
      simp [coefsN, List.range_succ]
    rw [e]
    by_cases hji : j < i
    · have hlt : I.var j k < (I.coefsN a i).length := by
        rw [length_coefsN, var]
        have := I.off_mono (show j + 1 ≤ i by omega)
        rw [off_succ] at this
        omega
      rw [List.getD_append _ _ _ _ hlt, ih hji]
    · have hji : j = i := by omega
      subst hji
      rw [List.getD_append_right _ _ _ _ (by
        rw [length_coefsN, var]
        omega)]
      simp [length_coefsN, var, List.getD_eq_getElem?_getD, hk]

private theorem flat_var (a : ℕ → ℕ → ℕ) {j k : ℕ} (hj : j < I.n) (hk : k < I.len j) :
    I.flat a (I.var j k) = a j k :=
  I.getD_coefsN a hj hk

/-- The variables of the items `j < i` are below `off i`. -/
theorem var_lt {i j k : ℕ} (hj : j < i) (hk : k < I.len j) : I.var j k < I.off i := by
  have := I.off_mono (show j + 1 ≤ i by omega)
  rw [off_succ] at this
  simp only [var]
  omega

theorem var_inj {j k j' k' : ℕ} (hk : k < I.len j) (hk' : k' < I.len j')
    (h : I.var j k = I.var j' k') : j = j' ∧ k = k' := by
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := I.var_lt hlt hk
    simp only [var] at this h
    omega
  · simp only [var] at h
    exact ⟨rfl, by omega⟩
  · have := I.var_lt hlt hk'
    simp only [var] at this h
    omega

theorem off_le_wBase {i : ℕ} (hi : i ≤ I.n) : I.off i ≤ I.wBase := I.off_mono hi

theorem wBase_le_M : I.wBase ≤ I.M := by
  simp only [M, pBase]
  omega

/-- The sum over the positions of item `i`. -/
def rowPart (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) : ℕ :=
  ((List.range (I.len i)).map fun k => bit (σ (I.var i k)) pol (a i k)).sum

/-- The total over the positions of item `i`. -/
def rowTot (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := ((List.range (I.len i)).map (a i)).sum

theorem rowTot_def (a : ℕ → ℕ → ℕ) (i : ℕ) :
    I.rowTot a i = ((List.range (I.len i)).map (a i)).sum := by rfl

private theorem part_add_len (σ : ℕ → Bool) (A : ℕ → ℕ) (pol : Bool) (m l : ℕ) :
    part σ A pol (m + l) = part σ A pol m + ((List.range l).map fun t => bit (σ (m + t)) pol
      (A (m + t))).sum := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, part_succ, ih, List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

private theorem tot_add_len (A : ℕ → ℕ) (m l : ℕ) :
    Knapsack.Inst.tot A (m + l) =
      Knapsack.Inst.tot A m + ((List.range l).map fun t => A (m + t)).sum := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, Knapsack.Inst.tot_succ, ih, List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

theorem part_off_succ (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) {i : ℕ} (hi : i < I.n) :
    part σ (I.flat a) pol (I.off (i + 1)) =
      part σ (I.flat a) pol (I.off i) + I.rowPart σ a pol i := by
  rw [off_succ, part_add_len, rowPart]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [show I.off i + t = I.var i t from rfl, I.flat_var a hi (by simpa using ht)]

theorem tot_succ (a : ℕ → ℕ → ℕ) {i : ℕ} (hi : i < I.n) :
    I.tot a (i + 1) = I.tot a i + I.rowTot a i := by
  rw [tot_eq, tot_eq, off_succ, tot_add_len, rowTot]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [show I.off i + t = I.var i t from rfl, I.flat_var a hi (by simpa using ht)]

private theorem rowPart_add (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.rowPart σ a pol i + I.rowPart σ a (!pol) i = I.rowTot a i := by
  rw [rowPart, rowPart, ← sum_range_add, rowTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (I.var i k) <;> cases pol <;> simp [bit]

/-- **The assignment picks the position `k` of item `i`**: its direct literal is true and the
others of the item false. -/
def Picks (σ : ℕ → Bool) (i k : ℕ) : Prop :=
  k < I.len i ∧ σ (I.var i k) = true ∧ ∀ k' < I.len i, k' ≠ k → σ (I.var i k') = false

theorem picks_iff {σ : ℕ → Bool} {i k : ℕ} :
    I.Picks σ i k ↔
      k < I.len i ∧ σ (I.var i k) = true ∧ ∀ k' < I.len i, k' ≠ k → σ (I.var i k') = false := by
  rfl

theorem rowPart_true {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a true i = a i k := by
  rw [rowPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem rowPart_false {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a false i + a i k = I.rowTot a i := by
  have := I.rowPart_add σ a false i
  rw [Bool.not_false, I.rowPart_true h] at this
  omega

theorem lhs_terms (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    lhs σ (I.terms a pol i) = part σ (I.flat a) pol (I.off i) := lhs_sumTerms σ _ pol _

theorem vars_terms {a : ℕ → ℕ → ℕ} {pol : Bool} {i x : ℕ}
    (h : x ∈ (I.terms a pol i).map termVar) : x < I.off i := vars_sumTerms h

theorem nodup_terms (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    ((I.terms a pol i).map termVar).Nodup := nodup_sumTerms _ pol _

theorem holds_dimC' (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i d : ℕ) :
    (I.dimC a pol i d).Holds σ ↔ d ≤ part σ (I.flat a) pol (I.off i) := holds_dimC σ _ pol _ d

theorem vars_dimC {a : ℕ → ℕ → ℕ} {pol : Bool} {i d x : ℕ} (h : x ∈ (I.dimC a pol i d).vars) :
    x < I.off i := vars_sumTerms h

/-! ### The domains of the sums -/

theorem lhs_sTerms (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    lhs σ (sTerms D base pol) =
      ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum :=
  lhs_filterMap_range σ _ (dval D) (base + ·) pol

theorem vars_sTerms {D : Dom} {base : ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ (sTerms D base pol).map termVar) : base ≤ x ∧ x < base + D.length := by
  obtain ⟨k, hk, rfl⟩ := vars_filterMap_range h
  omega

theorem nodup_sTerms (D : Dom) (base : ℕ) (pol : Bool) :
    ((sTerms D base pol).map termVar).Nodup :=
  nodup_filterMap_range _ _ _ pol fun k _ k' _ h => by simpa using h

/-- The sum of a domain at an assignment of its direct literals. -/
def sPart (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) : ℕ :=
  ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum

theorem sPart_def (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    sPart σ D base pol =
      ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum := by rfl

theorem sPart_add (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    sPart σ D base pol + sPart σ D base (!pol) = sTot D := by
  rw [sPart, sPart, ← sum_range_add, sTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (base + k) <;> cases pol <;> simp [bit]

/-- The assignment picks the position `k` of a domain. -/
def PicksD (σ : ℕ → Bool) (D : Dom) (base k : ℕ) : Prop :=
  k < D.length ∧ σ (base + k) = true ∧ ∀ k' < D.length, k' ≠ k → σ (base + k') = false

theorem picksD_iff {σ : ℕ → Bool} {D : Dom} {base k : ℕ} :
    PicksD σ D base k ↔
      k < D.length ∧ σ (base + k) = true ∧ ∀ k' < D.length, k' ≠ k → σ (base + k') = false := by
  rfl

theorem sPart_true {σ : ℕ → Bool} {D : Dom} {base k : ℕ} (h : PicksD σ D base k) :
    sPart σ D base true = dval D k := by
  rw [sPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem holds_alo (σ : ℕ → Bool) (base m : ℕ) :
    (alo base m).Holds σ ↔ ∃ k < m, σ (base + k) = true := by
  simp only [alo, Holds, lhs, List.map_map]
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Function.comp_apply, termVal, Literal.eval_mk]
    constructor
    · intro h
      by_cases hm : σ (base + m) = true
      · exact ⟨m, by omega, hm⟩
      · obtain ⟨k, hk, hσ⟩ := ih.1 (by
          have h0 : (false == true).toNat = 0 := rfl
          rw [Bool.eq_false_iff.2 hm, h0] at h
          omega)
        exact ⟨k, by omega, hσ⟩
    · rintro ⟨k, hk, hσ⟩
      by_cases hkm : k = m
      · subst hkm
        simp [hσ]
      · have := ih.2 ⟨k, by omega, hσ⟩
        omega

private theorem lhs_amo (σ : ℕ → Bool) (base m : ℕ) :
    lhs σ (amo base m).terms = ((List.range m).map fun k => (!σ (base + k)).toNat).sum := by
  simp only [amo, lhs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp [termVal]

theorem eq_false_of_amo {σ : ℕ → Bool} {base m k : ℕ} (h : (amo base m).Holds σ) (hk : k < m)
    (hσ : σ (base + k) = true) {k' : ℕ} (hk' : k' < m) (hne : k' ≠ k) :
    σ (base + k') = false := by
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  let f : ℕ → ℕ := fun j => (!σ (base + j)).toNat
  have hsum := sum_range_add_zeros_le (m := m) f fun j _ => by
    dsimp only [f]
    cases σ (base + j) <;> decide
  have h2 : 2 ≤ ((List.range m).filter (f · == 0)).length := by
    have hm₁ : k ∈ (List.range m).filter (f · == 0) :=
      List.mem_filter.2 ⟨List.mem_range.2 hk, by simp [f, hσ]⟩
    have hm₂ : k' ∈ (List.range m).filter (f · == 0) :=
      List.mem_filter.2 ⟨List.mem_range.2 hk', by simp [f, hc]⟩
    match hL : (List.range m).filter (f · == 0) with
    | [] => simp [hL] at hm₁
    | [x] =>
      simp only [hL, List.mem_singleton] at hm₁ hm₂
      exact absurd (hm₂.trans hm₁.symm) hne
    | _ :: _ :: _ => simp
  simp only [Holds] at h
  rw [lhs_amo] at h
  simp only [amo] at h
  dsimp only [f] at hsum h2
  omega

theorem holds_amo_of {σ : ℕ → Bool} {base m k : ℕ}
    (h : ∀ k' < m, k' ≠ k → σ (base + k') = false) : (amo base m).Holds σ := by
  simp only [Holds]
  rw [lhs_amo]
  simp only [amo]
  suffices ∀ m', m' ≤ m → (m' ≤ k → ((List.range m').map fun j => (!σ (base + j)).toNat).sum = m') ∧
      m' ≤ ((List.range m').map fun j => (!σ (base + j)).toNat).sum + 1 by
    have := (this m le_rfl).2
    omega
  intro m' hm'
  induction m' with
  | zero => simp
  | succ m' ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rcases lt_trichotomy m' k with hlt | rfl | hgt
    · simp [h m' (by omega) (by omega), ih₁ (by omega)]
    · constructor
      · intro
        omega
      · have := ih₁ le_rfl
        omega
    · simp only [h m' (by omega) (by omega), Bool.not_false, Bool.toNat_true]
      omega

theorem holds_cS (σ : ℕ → Bool) (v : ℕ) :
    (cS v).Holds σ ↔ σ v = true ∧ σ (v + 1) = true ∧ σ (v + 2) = true ∧ σ (v + 3) = true := by
  simp only [cS, Holds, lhs, List.range_succ, List.range_zero, List.nil_append,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    termVal, Literal.eval_mk, Nat.add_zero]
  cases σ v <;> cases σ (v + 1) <;> cases σ (v + 2) <;> cases σ (v + 3) <;> decide

/-! ### Running the proof -/

/-- The checker state with the database `db` and the next number `m`, all else as at the start. -/
def state (db : List (ℕ × PBConstr)) (m : ℕ) : State :=
  { State.init I.formula none (some I.pres) with db := db, next := m }

theorem state_def (db : List (ℕ × PBConstr)) (m : ℕ) :
    I.state db m = { State.init I.formula none (some I.pres) with db := db, next := m } := by rfl

theorem picks_iff_picksD {σ : ℕ → Bool} {i k : ℕ} :
    I.Picks σ i k ↔ PicksD σ (I.dom i) (I.off i) k := by rfl

/-- **The proof so far runs** from the formula to the database `db`: the numbers of `db` are
below the next one, its variables below the next free one, which is not a direct literal, and
`db` keeps the formula. -/
def Run (e : ProofLog) (db : List (ℕ × PBConstr)) : Prop :=
  RunBase I.formula none (State.init I.formula none (some I.pres)) I.M e db ∧
    Sub (initDb I.formula) db

theorem Run.base {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    RunBase I.formula none (State.init I.formula none (some I.pres)) I.M e db := h.1

/-- **A step that is not a deletion runs** when it adds the constraint `c` at the next number,
by `RunBase.step`. -/
theorem Run.step {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {st : Step}
    (hst : ∀ ids, st ≠ .del ids) {c : PBConstr}
    (hr : runStep db e.next st = some ((e.next, c) :: db, e.next + 1))
    (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step st] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) := by
  obtain ⟨h', hs⟩ := h.1.step hst hr hv
  exact ⟨⟨h', h.2.trans hs⟩, hs⟩

/-- **A `pol` step runs.** -/
theorem Run.pol {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {ops : List PolOp}
    {c : PBConstr} (hp : polEval db ops [] = some [c]) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) := by
  obtain ⟨h', hs⟩ := h.1.pol hp hv
  exact ⟨⟨h', h.2.trans hs⟩, hs⟩

/-- **A `rup` step runs** when the checker accepts it. -/
theorem Run.rup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    {hs : List Hint} (hr : rup db c hs = true) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db) := by
  obtain ⟨h', hs'⟩ := h.1.rup hr hv
  exact ⟨⟨h', h.2.trans hs'⟩, hs'⟩

/-- The variables of the formula are direct literals. -/
private theorem vars_formula : ∀ c ∈ I.formula, ∀ v ∈ c.vars, v < I.M := by
  intro c hc v hv
  have hW := I.wBase_le_M
  have hn := I.off_le_wBase (le_refl I.n)
  have hlink : ∀ {t₁ t₂ : List (ℕ × Literal ℕ)} {d : ℕ},
      (∀ u ∈ t₁.map termVar, u < I.off I.n) → (∀ u ∈ t₂.map termVar, u < I.M) →
      v ∈ (PBConstr.mk (t₁ ++ t₂) d).vars → v < I.M := fun h₁ h₂ hv' => by
    simp only [PBConstr.vars, List.map_append, List.mem_append] at hv'
    rcases hv' with hv' | hv'
    · have := h₁ _ hv'
      omega
    · exact h₂ _ hv'
  have hsTerms : ∀ {D : Dom} {b : ℕ} {pol : Bool}, b + D.length ≤ I.M →
      ∀ u ∈ (sTerms D b pol).map termVar, u < I.M := fun hb _ hu => by
    have := vars_sTerms hu
    omega
  have hdom : ∀ {b m : ℕ}, b + m ≤ I.M →
      ∀ c', c' = alo b m ∨ c' = amo b m → v ∈ c'.vars → v < I.M := fun hbm c' hc' hv' => by
    rcases hc' with rfl | rfl <;>
      · simp only [alo, amo, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
          Function.comp_apply, termVar_mk] at hv'
        obtain ⟨k, hk, rfl⟩ := hv'
        omega
  simp only [formula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc
  have hWM : I.wBase + I.wDom.length ≤ I.M := by
    simp only [M, pBase]
    omega
  have hPM : I.pBase + I.pDom.length ≤ I.M := by
    simp only [M]
    omega
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, hc⟩
  · exact hlink (fun _ => I.vars_terms) (hsTerms hWM) hv
  · exact hlink (fun _ => I.vars_terms) (hsTerms hWM) hv
  · exact hlink (fun _ => I.vars_terms) (hsTerms hPM) hv
  · exact hlink (fun _ => I.vars_terms) (hsTerms hPM) hv
  · exact hdom hWM _ (.inl rfl) hv
  · exact hdom hWM _ (.inr rfl) hv
  · exact hdom hPM _ (.inl rfl) hv
  · exact hdom hPM _ (.inr rfl) hv
  · refine hdom ?_ _ hc hv
    have hlt := I.off_mono (Nat.succ_le_of_lt hj)
    rw [off_succ] at hlt
    omega

private theorem vars_initDb : ∀ x ∈ initDb I.formula, ∀ v ∈ x.2.vars, v < I.M := by
  intro x hx v hv
  simp only [initDb, List.mem_map] at hx
  obtain ⟨⟨c, i⟩, hci, rfl⟩ := hx
  exact I.vars_formula c (List.fst_mem_of_mem_zipIdx hci) v (mem_vars_of_mem_vars_normalize hv)

private theorem length_formula : I.formula.length = 8 + 2 * I.n := by
  simp only [formula, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

private theorem find_zipIdx (L : List PBConstr) : ∀ (k m : ℕ), k ≤ m →
    (((L.zipIdx k).map fun e => (e.2 + 1, e.1.normalize)).find? (·.1 == m + 1)).map (·.2) =
      (L[m - k]?).map normalize := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro k m hkm
    rw [List.zipIdx_cons, List.map_cons, List.find?_cons]
    by_cases hk : k = m
    · subst hk
      simp
    · have : (k + 1 == m + 1) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp only [this]
      rw [ih (k + 1) m (by omega), show m - k = (m - (k + 1)) + 1 by omega]
      simp

private theorem lookup_initDb (L : List PBConstr) (m : ℕ) :
    lookup (initDb L) (m + 1) = (L[m]?).map normalize := by
  simpa [lookup, initDb] using find_zipIdx L 0 m (Nat.zero_le m)

/-- The proof starts at the formula. -/
theorem run_init : I.Run ⟨[], I.start, I.M⟩ (initDb I.formula) := by
  refine ⟨⟨?_, ?_, fun x hx v hv => I.vars_initDb x hx v hv, le_rfl⟩, Sub.refl _⟩
  · simp only [List.reverse_nil, runTop_nil]
    congr 1
    simp only [State.init, start, length_formula]
    congr 1
    omega
  · intro x hx
    simp only [initDb, List.mem_map] at hx
    obtain ⟨⟨c, i⟩, hci, rfl⟩ := hx
    have := List.mem_zipIdx_iff_getElem?.1 hci
    have hi : i < I.formula.length := by
      by_contra hc
      simp [List.getElem?_eq_none (by omega : I.formula.length ≤ i)] at this
    rw [length_formula] at hi
    simp only [start]
    omega

/-- **A reification by the next free variable runs**, for a satisfiable constraint over older
variables, by `RunBase.reify`. -/
private theorem Run.reify {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    I.Run (e.push (reify e.var c) 4 1)
        ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) ∧
      Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) := by
  obtain ⟨h', hsub⟩ := h.1.reify rfl I.vars_initDb (fun v hv' => by
    simp [State.avoidsVar, State.init, pres]
    omega) hv hsat
  exact ⟨⟨h', h.2.trans hsub⟩, hsub⟩

theorem vars_of_lookup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) : ∀ v ∈ c.vars, v < e.var :=
  h.1.vars_of_lookup hk

/-- A `pol` step adding two constraints of the database runs. -/
theorem Run.add {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {a b : ℕ}
    {c d : PBConstr} (ha : lookup db a = some c) (hb : lookup db b = some d) :
    I.Run (e.push [.step (.pol [.id a, .id b, .add])] 1 0) ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) := by
  obtain ⟨h', hs⟩ := h.1.add ha hb
  exact ⟨⟨h', h.2.trans hs⟩, hs⟩

/-- The formula's constraint number `m + 1` is in the database. -/
private theorem lookup_formula {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {m : ℕ}
    {c : PBConstr} (hm : I.formula[m]? = some c) : lookup db (m + 1) = some c.normalize := by
  have := lookup_initDb I.formula m
  rw [hm, Option.map_some] at this
  exact h.2.apply this

private theorem getElem?_flatMap_pair (a b : ℕ → PBConstr) : ∀ {n i : ℕ}, i < n →
    ((List.range n).flatMap fun j => [a j, b j])[2 * i]? = some (a i) ∧
      ((List.range n).flatMap fun j => [a j, b j])[2 * i + 1]? = some (b i)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hlen : ((List.range n).flatMap fun j => [a j, b j]).length = 2 * n := by
      simp only [List.length_flatMap, List.map_const', List.length_cons, List.length_nil,
        List.length_range, List.sum_replicate, smul_eq_mul]
      omega
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < n
    · obtain ⟨h1, h2⟩ := getElem?_flatMap_pair a b hi
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ⟨h1, h2⟩
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem lookup_item {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {i : ℕ}
    (hi : i < I.n) :
    lookup db (aloId i) = some (alo (I.off i) (I.len i)).normalize ∧
      lookup db (amoId i) = some (amo (I.off i) (I.len i)).normalize := by
  obtain ⟨h1, h2⟩ := getElem?_flatMap_pair (fun j => alo (I.off j) (I.len j))
    (fun j => amo (I.off j) (I.len j)) hi
  have halo : aloId i = 8 + 2 * i + 1 := by
    simp only [aloId]
    omega
  have hamo : amoId i = 9 + 2 * i + 1 := by
    simp only [amoId]
    omega
  rw [halo, hamo]
  constructor
  · refine I.lookup_formula h (m := 8 + 2 * i) ?_
    rw [formula, List.getElem?_append_right (by
      simp only [List.length_cons, List.length_nil]
      omega)]
    simpa using h1
  · refine I.lookup_formula h (m := 9 + 2 * i) ?_
    rw [formula, List.getElem?_append_right (by
      simp only [List.length_cons, List.length_nil]
      omega)]
    simpa [show 9 + 2 * i - 8 = 2 * i + 1 by omega] using h2

theorem lookup_fixed {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    lookup db 1 = some I.linkW₁.normalize ∧ lookup db 2 = some I.linkW₂.normalize ∧
      lookup db 3 = some I.linkP₁.normalize ∧ lookup db 4 = some I.linkP₂.normalize ∧
      lookup db 5 = some (alo I.wBase I.wDom.length).normalize ∧
      lookup db 6 = some (amo I.wBase I.wDom.length).normalize ∧
      lookup db 7 = some (alo I.pBase I.pDom.length).normalize ∧
      lookup db 8 = some (amo I.pBase I.pDom.length).normalize :=
  ⟨I.lookup_formula h (m := 0) rfl, I.lookup_formula h (m := 1) rfl,
    I.lookup_formula h (m := 2) rfl, I.lookup_formula h (m := 3) rfl,
    I.lookup_formula h (m := 4) rfl, I.lookup_formula h (m := 5) rfl,
    I.lookup_formula h (m := 6) rfl, I.lookup_formula h (m := 7) rfl⟩

/-- A reification by the next free variable runs, with the numbers of its halves. -/
theorem Run.reify' {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    ∃ db', I.Run (e.push (VeriPB.reify e.var c) 4 1) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (impl [(e.var, true)] c).normalize ∧
      lookup db' (e.next + 3) = some (impl [(e.var, false)] c.negate).normalize := by
  obtain ⟨h', s'⟩ := Run.reify I h hv hsat
  exact ⟨_, h', s', by simp (disch := omega) only [lookup_cons, ite_eq_right, ↓reduceIte],
    lookup_cons_self⟩

/-- A constraint of the database over the direct literals holds at every solution of the formula,
by `holds_of_runTop`. -/
theorem holds_of_run {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) (hv : ∀ x ∈ c.vars, x < I.M) {σ : ℕ → Bool}
    (hσ : ∀ c ∈ I.formula, c.Holds σ) : c.Holds σ :=
  Knapsack.Inst.holds_of_runTop (s := I.state db e.next) h.1.run rfl rfl rfl hk
    (fun x hx => by simpa [pres] using hv x hx) hσ

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack.Trick
