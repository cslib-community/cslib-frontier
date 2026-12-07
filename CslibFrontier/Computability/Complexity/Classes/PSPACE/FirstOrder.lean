/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P.FirstOrder
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime

/-!
# Polynomial-space evaluation of ordered FO(PFP)

Every fixed ordered FO(PFP) formula is evaluated on finite structures by a native multi-tape
Turing machine in polynomial space (`Cslib.Complexity.PSPACE`).

By the finite powerset pigeonhole bound (`Cslib.Logic.FO.PFP.iterate_two_pow_eq_interpretation`),
an arity-`k` partial fixed point on a universe of size `n` is completely determined by iterating
its `n ^ k`-bit truth-table transformer `2 ^ (n ^ k)` times from `[]` and checking whether one
more application leaves the `n ^ k`-bit table unchanged. Although `2 ^ (n ^ k)` is exponential in
`n`, its binary representation (`ComputableInPolyTime.binary_two_pow`) and every intermediate
`n ^ k`-bit truth table have length polynomial in `n ≤ |encStructure a|`, so
`ComputableInPolySpace.iterate` and `ComputableInPolySpace.natFold` certify native polynomial
space directly.

## Main definitions

* `Cslib.Logic.FO.PFP.ModelChecker.eval`: bounded truth-table evaluator for ordered FO(PFP).
* `Cslib.Logic.FO.PFP.ModelChecker.modelChecker`: complete sentence decider including shape and
  universe-size checks.

## Main results

* `Cslib.Logic.FO.PFP.ModelChecker.eval_eq_true_iff`: exact agreement between `eval` and
  `PFP.interpretation` on every canonical ordered structure.
* `Cslib.Logic.FO.PFP.ModelChecker.computableInPolySpace_eval`,
  `computableInPolySpace_modelChecker`: native polynomial-space certificates.
* `Cslib.Logic.FO.Ordered.PFPDefinable.encodedLanguage_mem_PSPACE`: **`FO(PFP) ⊆ PSPACE`**
  on canonically ordered finite structures [Vardi1982], [Immerman1999, Chapter 10, Section 10.2].

## References

* [M. Y. Vardi, *The Complexity of Relational Query Languages*][Vardi1982].
* [N. Immerman, *Descriptive Complexity*, Chapter 10, Section 10.2][Immerman1999].
-/

public section

universe u v w

open FirstOrder Language Turing.MultiTapeTM

namespace Cslib.Logic.FO.PFP.ModelChecker

open Cslib.Logic.FO.LFP.ModelChecker
  (relIndex termValue valuesIndex relBit foEval tableOf tableRelation relations
   tableRelation_nil relations_cons length_tableOf getD_tableOf valuesIndex_val)

variable {L : Language.{u, v}} [L.IsRelational]

/-- Bounded polynomial-space evaluator for ordered FO(PFP). Each arity-`k` partial fixed point
iterates its `a.1 ^ k`-bit truth-table step `2 ^ (a.1 ^ k)` times from `[]` and returns the table
if and only if it is fixed by one further step. -/
@[expose] def eval (v : Vocabulary L) : {Γ : List ℕ} → {α : Type w} →
    PFP.Formula (Ordered.language L) Γ α → EncodedStructure → List (List Bool) → (α → ℕ) → Bool
  | _, _, .ofFO φ, a, _, σ => foEval v a σ φ Fin.elim0
  | _, _, .rel r ts, a, tables, σ =>
    (tables.getD (relIndex r) []).getD
      (valuesIndex a.1 (fun j => termValue a.1 σ (ts j))) false
  | _, _, .neg φ, a, tables, σ => !eval v φ a tables σ
  | _, _, .conj φ ψ, a, tables, σ => eval v φ a tables σ && eval v ψ a tables σ
  | _, _, .ex φ, a, tables, σ =>
    (List.range a.1).any (fun x => eval v φ a tables (Option.elim · x σ))
  | _, _, .op k body ts, a, tables, σ =>
    let stepFn := fun table : List Bool =>
      tableOf a.1 k (fun xs => eval v (body 0) a (table :: tables) (Sum.elim σ xs))
    let final := (stepFn^[2 ^ (a.1 ^ k)]) []
    if stepFn final == final then
      final.getD (valuesIndex a.1 (fun j => termValue a.1 σ (ts j))) false
    else false

/-! ### Correctness of the bounded truth-table evaluator -/

private theorem tableRelation_eq_iff {n k : ℕ} {u w : List Bool}
    (hu : u.length = n ^ k) (hw : w.length = n ^ k) :
    tableRelation n k u = tableRelation n k w ↔ u = w := by
  constructor
  · intro heq
    refine List.ext_getElem (hu.trans hw.symm) fun i hi₁ hi₂ => ?_
    let xs : Fin k → Fin n := finFunctionFinEquiv.symm ⟨i, hu ▸ hi₁⟩
    have hidx : tupleIndex xs = i := by
      simp only [xs, tupleIndex, Equiv.apply_symm_apply]
    have hmem := Set.ext_iff.mp heq xs
    simp only [tableRelation, Set.mem_ofPred_eq, hidx, List.getD_eq_getElem _ _ hi₁,
      List.getD_eq_getElem _ _ hi₂] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · intro h; rw [h]

private theorem length_iterate_tableStep {n k : ℕ} {f : List Bool → (Fin k → ℕ) → Bool}
    {m : ℕ} (hm : 1 ≤ m) :
    ((fun t => tableOf n k (f t))^[m] []).length = n ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_succ_apply']
  exact length_tableOf n k _

private theorem sum_elim_val {α : Type w} {n k : ℕ} (σ : α → Fin n) (xs : Fin k → Fin n) :
    Sum.elim (fun x => (σ x : ℕ)) (fun j => (xs j : ℕ)) =
      fun x => Fin.val (Sum.elim σ xs x) := by
  funext x; cases x <;> rfl

private theorem option_elim_val {α : Type w} {n : ℕ} (σ : α → Fin n) (x : Fin n) :
    (Option.elim · (x : ℕ) fun y => (σ y : ℕ)) = fun y => Fin.val (Option.elim y x σ) := by
  funext y; cases y <;> rfl

private theorem termValue_eq {a : EncodedStructure} [L.Structure (Fin a.1)] [Fact (2 ≤ a.1)]
    {α : Type w} (σ : α → Fin a.1) (t : (Ordered.language L).Term α) :
    termValue a.1 (fun x => (σ x : ℕ)) t = Fin.val (t.realize σ) := by
  cases t with
  | var x => rfl
  | func f ts =>
    cases f with
    | inl f => exact isEmptyElim f
    | inr c => rfl

/-- The bounded evaluator decides exact FO(PFP) realization on the decoded canonical ordered
structure for every unrestricted formula, including arbitrary non-monotone nested fixed points. -/
theorem eval_eq_true_iff (v : Vocabulary L) {a : EncodedStructure} (hn : 2 ≤ a.1)
    {Γ : List ℕ} {α : Type w} (φ : PFP.Formula (Ordered.language L) Γ α)
    (tables : List (List Bool)) (σ : α → Fin a.1) :
    letI := v.decode a
    letI : Fact (2 ≤ a.1) := ⟨hn⟩
    eval v φ a tables (fun x => (σ x : ℕ)) = true ↔
      φ.Realize PFP.interpretation (relations Γ a.1 tables) σ := by
  let _ := v.decode a
  let _ : Fact (2 ≤ a.1) := ⟨hn⟩
  induction φ generalizing tables with
  | @ofFO Γ' α' ψ =>
    exact LFP.ModelChecker.eval_eq_true_iff v hn
      (Operator.Formula.ofFO ψ : LFP.RawFormula (Ordered.language L) Γ' α') rfl tables σ
  | @rel Γ' α' _ r ts =>
    exact LFP.ModelChecker.eval_eq_true_iff v hn
      (Operator.Formula.rel r ts : LFP.RawFormula (Ordered.language L) Γ' α') rfl tables σ
  | neg ψ ih =>
    simpa only [eval, Bool.not_eq_true', ← Bool.not_eq_true, Operator.Formula.realize_neg]
      using not_congr (ih tables σ)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    simpa only [eval, Bool.and_eq_true, Operator.Formula.realize_conj] using
      and_congr (ih₁ tables σ) (ih₂ tables σ)
  | ex ψ ih =>
    simp only [eval, List.any_eq_true, List.mem_range, Operator.Formula.realize_ex]
    exact ⟨fun ⟨x, hx, heval⟩ =>
        ⟨⟨x, hx⟩, (ih tables _).mp (option_elim_val σ ⟨x, hx⟩ ▸ heval)⟩,
      fun ⟨x, hx⟩ => ⟨x, x.isLt, option_elim_val σ x ▸ (ih tables _).mpr hx⟩⟩
  | @op Γ' α' k body ts ih =>
    have hop : Operator.Formula.op k body ts = PFP.pfp (body 0) ts := by
      unfold PFP.pfp; congr 1 with i : 1; rw [Subsingleton.elim i 0]
    let stepFn : List Bool → List Bool := fun table =>
      tableOf a.1 k (fun xs => eval v (body 0) a (table :: tables)
        (Sum.elim (fun x => (σ x : ℕ)) xs))
    have hstep (table : List Bool) :
        tableRelation a.1 k (stepFn table) =
          PFP.step (body 0) (relations Γ' a.1 tables) σ (tableRelation a.1 k table) := by
      ext xs
      simp only [tableRelation, Set.mem_ofPred_eq, stepFn, getD_tableOf, sum_elim_val,
        ih 0 (table :: tables) (Sum.elim σ xs), PFP.step]
      exact iff_of_eq <| congrArg ((body 0).Realize PFP.interpretation · _)
        (relations_cons Γ' a.1 k table tables)
    have hiter (i : ℕ) :
        tableRelation a.1 k (stepFn^[i] []) =
          (PFP.step (body 0) (relations Γ' a.1 tables) σ)^[i] ∅ := by
      induction i with
      | zero => exact tableRelation_nil _ _
      | succ i hi =>
        rw [Function.iterate_succ_apply', hstep, hi, Function.iterate_succ_apply']
    let M := 2 ^ (a.1 ^ k)
    have hM_pos : 1 ≤ M := Nat.one_le_two_pow
    let final := stepFn^[M] []
    have hlen_final : final.length = a.1 ^ k := length_iterate_tableStep hM_pos
    have hlen_next : (stepFn final).length = a.1 ^ k := length_tableOf a.1 k _
    have hfix_iff : (stepFn final == final) = true ↔
        PFP.step (body 0) (relations Γ' a.1 tables) σ
          ((PFP.step (body 0) (relations Γ' a.1 tables) σ)^[M] ∅) =
          (PFP.step (body 0) (relations Γ' a.1 tables) σ)^[M] ∅ := by
      rw [beq_iff_eq, ← tableRelation_eq_iff hlen_next hlen_final, hstep, hiter]
    rw [hop, PFP.realize_pfp (body 0) ts, PFP.iterate_two_pow_eq_interpretation]
    simp only [Fintype.card_fin]
    change (if stepFn final == final then
        final.getD (valuesIndex a.1 (fun j => termValue a.1 (fun x => (σ x : ℕ)) (ts j))) false
      else false) = true ↔ _
    by_cases hbeq : (stepFn final == final) = true
    · have hfix := hfix_iff.mp hbeq
      rw [ite_eq_left hbeq, ite_eq_left hfix]
      simp only [termValue_eq, valuesIndex_val]
      change (fun j => (ts j).realize σ) ∈ tableRelation a.1 k final ↔ _
      rw [hiter]
    · have hne : ¬ PFP.step (body 0) (relations Γ' a.1 tables) σ
          ((PFP.step (body 0) (relations Γ' a.1 tables) σ)^[M] ∅) =
          (PFP.step (body 0) (relations Γ' a.1 tables) σ)^[M] ∅ :=
        fun h => hbeq (hfix_iff.mpr h)
      rw [ite_eq_right hbeq, ite_eq_right hne]
      simp

/-! ### Polynomial-space certification of `eval` and `modelChecker` -/

section PolySpaceCert

open ComputableInPolySpace

private theorem of_isEmpty {γ β : Type} [IsEmpty γ] [Inhabited β]
    {enc : γ ↪ List Bool} {encB : β ↪ List Bool} (f : γ → β) :
    ComputableInPolySpace f enc encB :=
  (of_polyTime (ComputableInPolyTime.const (default : β))).congr fun x => isEmptyElim x

private theorem fold_any_eq {n : ℕ} (f : ℕ → Bool) :
    ∀ m ≤ n, m.fold (fun i _ acc => acc || f (min n i)) false = (List.range m).any f := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, ih (by omega), Nat.min_eq_right (by omega), List.range_succ,
      List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem anyRange_polySpace {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).any (f y)) enc encBool := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨y₀⟩⟩
  · exact of_isEmpty _
  let _ : Inhabited γ := ⟨y₀⟩
  have hcount : ComputableInPolyTime n enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hy : ComputableInPolyTime (fun p : γ × ℕ × Bool => p.1)
      (encProd enc (encProd encNat encBool)) enc :=
    ComputableInPolyTime.fst enc (encProd encNat encBool)
  have hi : ComputableInPolyTime (fun p : γ × ℕ × Bool => p.2.1)
      (encProd enc (encProd encNat encBool)) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.snd enc (encProd encNat encBool))
  have hacc : ComputableInPolyTime (fun p : γ × ℕ × Bool => p.2.2)
      (encProd enc (encProd encNat encBool)) encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp
      (ComputableInPolyTime.snd enc (encProd encNat encBool))
  have hidx : ComputableInPolyTime (fun p : γ × ℕ × Bool => min (n p.1) p.2.1)
      (encProd enc (encProd encNat encBool)) encUnary :=
    ComputableInPolyTime.binary_min_unary' (hn.comp hy) hi
  have hstep : ComputableInPolySpace (fun p : γ × ℕ × Bool => p.2.2 || f p.1 (min (n p.1) p.2.1))
      (encProd enc (encProd encNat encBool)) encBool :=
    (of_polyTime ComputableInPolyTime.bool_or).comp
      ((of_polyTime hacc).prod (hf.comp (of_polyTime (hy.prod hidx))))
  have hfold := natFold (step := fun y i acc => acc || f y (min (n y) i))
    (init := fun _ => false) (count := n) (bound := fun _ => 1)
    hcount (of_polyTime (ComputableInPolyTime.const false)) hstep (.const 1)
    (fun _ _ _ => by simp)
  exact hfold.congr fun y => fold_any_eq (f y) (n y) le_rfl

private theorem fold_map_eq {n : ℕ} (f : ℕ → Bool) :
    ∀ m ≤ n, m.fold (fun i _ acc => acc ++ [f (min n i)]) [] = (List.range m).map f := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, ih (by omega), Nat.min_eq_right (by omega), List.range_succ,
      List.map_append, List.map_singleton]

private theorem mapRangeToBits_polySpace {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).map (f y)) enc encBits := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨y₀⟩⟩
  · exact of_isEmpty _
  let _ : Inhabited γ := ⟨y₀⟩
  have hcount : ComputableInPolyTime n enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hy : ComputableInPolyTime (fun p : γ × ℕ × List Bool => p.1)
      (encProd enc (encProd encNat encBits)) enc :=
    ComputableInPolyTime.fst enc (encProd encNat encBits)
  have hi : ComputableInPolyTime (fun p : γ × ℕ × List Bool => p.2.1)
      (encProd enc (encProd encNat encBits)) encNat :=
    (ComputableInPolyTime.fst encNat encBits).comp
      (ComputableInPolyTime.snd enc (encProd encNat encBits))
  have hacc : ComputableInPolyTime (fun p : γ × ℕ × List Bool => p.2.2)
      (encProd enc (encProd encNat encBits)) encBits :=
    (ComputableInPolyTime.snd encNat encBits).comp
      (ComputableInPolyTime.snd enc (encProd encNat encBits))
  have hidx : ComputableInPolyTime (fun p : γ × ℕ × List Bool => min (n p.1) p.2.1)
      (encProd enc (encProd encNat encBits)) encUnary :=
    ComputableInPolyTime.binary_min_unary' (hn.comp hy) hi
  have hbit : ComputableInPolySpace (fun p : γ × ℕ × List Bool => f p.1 (min (n p.1) p.2.1))
      (encProd enc (encProd encNat encBits)) encBool :=
    hf.comp (of_polyTime (hy.prod hidx))
  have happ : ComputableInPolyTime (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encProd encBits encBool) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits encBool)
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.snd encBits encBool)
        (ComputableInPolyTime.const []))
  have hstep : ComputableInPolySpace
      (fun p : γ × ℕ × List Bool => p.2.2 ++ [f p.1 (min (n p.1) p.2.1)])
      (encProd enc (encProd encNat encBits)) encBits :=
    (of_polyTime happ).comp ((of_polyTime hacc).prod hbit)
  have hbound : PolyBounded (fun y => (enc y).length) n := by
    simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
  have hfold := natFold (step := fun y i acc => acc ++ [f y (min (n y) i)])
    (init := fun _ => []) (count := n) (bound := n)
    hcount (of_polyTime (ComputableInPolyTime.const [])) hstep hbound
    (fun y m hm => by
      rw [fold_map_eq (f y) m hm]
      simpa only [encBits_apply, List.length_map, List.length_range] using hm)
  exact hfold.congr fun y => fold_map_eq (f y) (n y) le_rfl

private theorem iterate_pair_snd {α β : Type} (step : α → β → β) (x : α) (b : β) (m : ℕ) :
    ((fun p : α × β => (p.1, step p.1 p.2))^[m] (x, b)) = (x, (step x)^[m] b) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

/-- Every fixed ordered FO(PFP) formula's bounded evaluator is computable in native polynomial
space, uniformly in polynomial-time input structures, table stacks, and assignments. -/
theorem computableInPolySpace_eval (v : Vocabulary L) {Γ : List ℕ} {α : Type w}
    (φ : PFP.Formula (Ordered.language L) Γ α) :
    ∀ {γ : Type} {enc : γ ↪ List Bool} {a : γ → EncodedStructure}
      {tables : γ → List (List Bool)} {σ : γ → α → ℕ},
      ComputableInPolyTime a enc encStructure →
      ComputableInPolyTime tables enc (encList encBits) →
      (∀ x, ComputableInPolyTime (fun y => σ y x) enc encUnary) →
      ComputableInPolySpace (fun y => eval v φ (a y) (tables y) (σ y)) enc encBool := by
  induction φ with
  | @ofFO Γ' α' ψ =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime (LFP.ModelChecker.computableInPolyTime_eval v
      (Operator.Formula.ofFO ψ : LFP.RawFormula (Ordered.language L) Γ' α') ha ht hσ)).congr
      fun _ => rfl
  | @rel Γ' α' _ r ts =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime (LFP.ModelChecker.computableInPolyTime_eval v
      (Operator.Formula.rel r ts : LFP.RawFormula (Ordered.language L) Γ' α') ha ht hσ)).congr
      fun _ => rfl
  | neg ψ ih =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime ComputableInPolyTime.bool_not).comp (ih ha ht hσ)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime ComputableInPolyTime.bool_and).comp ((ih₁ ha ht hσ).prod (ih₂ ha ht hσ))
  | ex ψ ih =>
    intro γ enc a tables σ ha ht hσ
    refine anyRange_polySpace ha.fst' ?_
    exact ih (ha.comp (ComputableInPolyTime.fst enc encUnary))
      (ht.comp (ComputableInPolyTime.fst enc encUnary)) fun z =>
        z.casesOn (ComputableInPolyTime.snd enc encUnary) fun x =>
          (hσ x).comp (ComputableInPolyTime.fst enc encUnary)
  | @op Γ' α' k body ts ih =>
    intro γ enc a tables σ ha ht hσ
    rcases isEmpty_or_nonempty γ with hγ | ⟨⟨y₀⟩⟩
    · exact of_isEmpty _
    let _ : Inhabited γ := ⟨y₀⟩
    let stepFn (y : γ) (table : List Bool) : List Bool :=
      tableOf (a y).1 k (fun xs => eval v (body 0) (a y) (table :: tables y) (Sum.elim (σ y) xs))
    have hcountU : ComputableInPolyTime (fun y => (a y).1 ^ k) enc encUnary :=
      (ComputableInPolyTime.unary_pow k).comp ha.fst'
    have hsteps : ComputableInPolyTime (fun y => 2 ^ ((a y).1 ^ k)) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp hcountU
    have htableStep : ComputableInPolySpace (fun p : γ × List Bool => stepFn p.1 p.2)
        (encProd enc encBits) encBits := by
      refine mapRangeToBits_polySpace (hcountU.comp (ComputableInPolyTime.fst enc encBits)) ?_
      have hpar := ComputableInPolyTime.fst (encProd enc encBits) encUnary
      have hinput := (ComputableInPolyTime.fst enc encBits).comp hpar
      have hn := ha.fst'.comp hinput
      refine ih 0 (ha.comp hinput)
        (ComputableInPolyTime.cons' ((ComputableInPolyTime.snd enc encBits).comp hpar)
          (ht.comp hinput)) fun z => ?_
      cases z with
      | inl x => exact (hσ x).comp hinput
      | inr j =>
        exact ComputableInPolyTime.unary_mod.comp
          ((ComputableInPolyTime.unary_div.comp
            ((ComputableInPolyTime.snd (encProd enc encBits) encUnary).prod
              ((ComputableInPolyTime.unary_pow j.val).comp hn))).prod hn)
    have hpairStep : ComputableInPolySpace (fun p : γ × List Bool => (p.1, stepFn p.1 p.2))
        (encProd enc encBits) (encProd enc encBits) :=
      (of_polyTime (ComputableInPolyTime.fst enc encBits)).prod htableStep
    have hinit : ComputableInPolySpace (fun y => (y, ([] : List Bool)))
        enc (encProd enc encBits) :=
      id'.prod (of_polyTime (ComputableInPolyTime.const []))
    have hcntPB : PolyBounded (fun y => (enc y).length) (fun y => (a y).1 ^ k) := by
      simpa only [encUnary_apply, List.length_replicate] using hcountU.polyBounded_length
    have hB : PolyBounded (fun y => (enc y).length)
        (fun y => 2 * (enc y).length + (a y).1 ^ k + 2) :=
      (((PolyBounded.const 2).mul PolyBounded.self).add hcntPB).add (.const 2)
    have hiterPair : ComputableInPolySpace
        (fun y => (fun p : γ × List Bool => (p.1, stepFn p.1 p.2))^[2 ^ ((a y).1 ^ k)] (y, []))
        enc (encProd enc encBits) :=
      iterate hsteps hinit hpairStep hB fun y m _ => by
        rw [iterate_pair_snd]
        simp only [length_encProd, encBits_apply]
        cases m with
        | zero => simp; omega
        | succ m =>
          rw [Function.iterate_succ_apply']
          have hlen : (stepFn y ((stepFn y)^[m] [])).length = (a y).1 ^ k :=
            length_tableOf (a y).1 k _
          omega
    have hfinal : ComputableInPolySpace (fun y => (stepFn y)^[2 ^ ((a y).1 ^ k)] [])
        enc encBits :=
      ((of_polyTime (ComputableInPolyTime.snd enc encBits)).comp hiterPair).congr fun y => by
        rw [iterate_pair_snd]
    have hnext : ComputableInPolySpace (fun y => stepFn y ((stepFn y)^[2 ^ ((a y).1 ^ k)] []))
        enc encBits :=
      htableStep.comp (id'.prod hfinal)
    have hcond : ComputableInPolySpace
        (fun y => stepFn y ((stepFn y)^[2 ^ ((a y).1 ^ k)] []) ==
          (stepFn y)^[2 ^ ((a y).1 ^ k)] []) enc encBool :=
      (of_polyTime (ComputableInPolyTime.beq
        (ComputableInPolyTime.fst encBits encBits)
        (ComputableInPolyTime.snd encBits encBits))).comp (hnext.prod hfinal)
    have hlookup : ComputableInPolySpace
        (fun y => ((stepFn y)^[2 ^ ((a y).1 ^ k)] []).getD
          (valuesIndex (a y).1 (fun j => termValue (a y).1 (σ y) (ts j))) false)
        enc encBool := by
      have hidx : ComputableInPolyTime
          (fun y => valuesIndex (a y).1 (fun j => termValue (a y).1 (σ y) (ts j)))
          enc encUnary := by
        have hterm (t : (Ordered.language L).Term α') :
            ComputableInPolyTime (fun y => termValue (a y).1 (σ y) t) enc encUnary := by
          cases t with
          | var x => exact hσ x
          | func f _ =>
            cases f with
            | inl f => exact isEmptyElim f
            | inr c =>
              cases c with
              | zero => exact ComputableInPolyTime.const 0
              | one => exact ComputableInPolyTime.const 1
              | max =>
                exact ComputableInPolyTime.unary_sub.comp
                  (ha.fst'.prod (ComputableInPolyTime.const 1))
        have hval : ∀ {m : ℕ} (f : Fin m → γ → ℕ),
            (∀ j, ComputableInPolyTime (f j) enc encUnary) →
            ComputableInPolyTime (fun y => valuesIndex (a y).1 (fun j => f j y)) enc encUnary := by
          intro m
          induction m with
          | zero => intro _ _; exact ComputableInPolyTime.const 0
          | succ m ihm =>
            intro f hf
            exact ComputableInPolyTime.unary_add.comp ((hf 0).prod
              (ComputableInPolyTime.unary_mul.comp
                (ha.fst'.prod (ihm (fun j => f j.succ) fun j => hf j.succ))))
        exact hval (fun j y => termValue (a y).1 (σ y) (ts j)) (fun j => hterm (ts j))
      exact (of_polyTime (ComputableInPolyTime.bitsGetD false)).comp
        (hfinal.prod (of_polyTime hidx))
    exact hcond.ite hlookup (of_polyTime (ComputableInPolyTime.const false))

/-- Decide a fixed FO(PFP) sentence, rejecting malformed relation tables and universes `< 2`. -/
@[expose] def modelChecker (v : Vocabulary L) (φ : PFP.Formula (Ordered.language L) [] Empty)
    (a : EncodedStructure) : Bool :=
  v.checkShape a && (decide (2 ≤ a.1) && eval v φ a [] Empty.elim)

/-- The complete FO(PFP) sentence decision procedure runs in native polynomial space. -/
theorem computableInPolySpace_modelChecker (v : Vocabulary L)
    (φ : PFP.Formula (Ordered.language L) [] Empty) :
    ComputableInPolySpace (modelChecker v φ) encStructure encBool := by
  have hshape : ComputableInPolySpace (v.checkShape) encStructure encBool :=
    of_polyTime v.computableInPolyTime_checkShape
  have hge2 : ComputableInPolySpace (fun a : EncodedStructure => decide (2 ≤ a.1))
      encStructure encBool :=
    of_polyTime (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.fst encUnary (encList encBits)))
  have hev : ComputableInPolySpace (fun a : EncodedStructure => eval v φ a [] Empty.elim)
      encStructure encBool :=
    computableInPolySpace_eval v φ .id' (.const []) (fun x => x.elim)
  have hband := of_polyTime ComputableInPolyTime.bool_and
  exact hband.comp (hshape.prod (hband.comp (hge2.prod hev)))

end PolySpaceCert

end Cslib.Logic.FO.PFP.ModelChecker

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity PFP.ModelChecker

/-- **`FO(PFP) ⊆ PSPACE`** [Vardi1982], [Immerman1999, Chapter 10, Section 10.2]: every ordered
FO(PFP)-definable query has its canonical source-only encoded language in native `PSPACE`. -/
theorem PFPDefinable.encodedLanguage_mem_PSPACE {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : PFPDefinable K) :
    K.encodedLanguage v ∈ PSPACE encStructure := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨modelChecker v φ, computableInPolySpace_modelChecker v φ, fun a => ?_⟩
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, modelChecker, Bool.and_eq_true,
    Vocabulary.checkShape_eq_true_iff, decide_eq_true_eq]
  have hrels : @LFP.ModelChecker.relations [] a.1 [] = ScopedEnv.empty := by
    ext k r
    exact nomatch r
  have hempty : (fun x : Empty => (Empty.elim x : Fin a.1).val) = Empty.elim :=
    Subsingleton.elim _ _
  refine and_congr_right fun _ => ?_
  by_cases hn : 2 ≤ a.1
  · have heval := eval_eq_true_iff v hn φ [] (Empty.elim : Empty → Fin a.1)
    rw [hrels, hempty] at heval
    simp [hn, (hφ (decoded v a hn)).trans heval.symm]
  · simp [hn]

end Cslib.Logic.FO.Ordered
