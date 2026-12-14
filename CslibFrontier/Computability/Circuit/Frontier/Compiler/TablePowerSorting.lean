/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.MapLines
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import Mathlib.Data.List.FinRange
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.ColumnSort
public import Mathlib.Order.PiLex
import CslibFrontier.Foundations.Data.BitString.BinaryOrder
import CslibFrontier.Computability.Circuit.Frontier.Compiler.GraphBudget
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Crypto.Protocols.MPC.ABY.RippleCircuit
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot
import Mathlib.Data.List.OfFn

/-!
# Weighted table powers from sorting graphs

Sort query and dictionary records by key, placing each dictionary row after the queries
for its key. A bounded counter checks and resets at dictionary rows. Only the true
multiplicity vector is accepted, so unary weights on its binary digits give the product
of the table entries for the original queries.

The product is symmetric in the query rows, so the construction needs only their key
multiplicities.
-/

noncomputable section

local notation "recordLexOrder" k =>
  LinearOrder.lift' (toLex : Cslib.BitString k ≃ Lex (Cslib.BitString k)) toLex.injective

namespace Cslib.Circuits.Boolean

open Cslib.Crypto.Protocols.MPC.ABY

private abbrev B2 := fullSignature 2 Bool
private abbrev FormulaB2 (n : ℕ) := Formula B2 n
private abbrev CircuitB2 (n m : ℕ) := Circuit B2 n m

private def gate2 {n : ℕ} (f : Bool → Bool → Bool) (x y : FormulaB2 n) : FormulaB2 n :=
  Formula.gate₂ (.fn fun i => f (i 0) (i 1)) rfl x y

private def constBit {n : ℕ} (b : Bool) : FormulaB2 n :=
  .gate (.con b) Fin.elim0

private theorem eval_gate2 {n : ℕ} (f : Bool → Bool → Bool) (x y : FormulaB2 n)
    (a : BitString n) :
    (gate2 f x y).eval fullInterpretation a = f (x.eval fullInterpretation a)
      (y.eval fullInterpretation a) := rfl

private theorem size_gate2 {n : ℕ} (f : Bool → Bool → Bool) (x y : FormulaB2 n) :
    (gate2 f x y).size = x.size + y.size + 1 := Formula.size_gate₂ x y

private theorem eval_constBit {n : ℕ} (b : Bool) (a : BitString n) :
    (constBit b).eval fullInterpretation a = b := rfl

private theorem size_constBit {n : ℕ} (b : Bool) : (constBit (n := n) b).size = 1 := by
  change 1 + (∑ i : Fin 0, (Fin.elim0 i : FormulaB2 n).size) = 1
  simp

-- Interpret a De Morgan line in the full binary signature so the shared
-- equality formula can be combined with the ripple adder.
private def fullLine {n g : ℕ} : Line signature n g → Line B2 n g
  | ⟨.const b, _⟩ => ⟨.con b, Fin.elim0⟩
  | ⟨.not, w⟩ => ⟨.fn (fun x => !x 0), fun _ => w 0⟩
  | ⟨.and, w⟩ => ⟨.fn (fun x => x 0 && x 1), w⟩
  | ⟨.or, w⟩ => ⟨.fn (fun x => x 0 || x 1), w⟩

private theorem eval_fullLine {n g : ℕ} (line : Line signature n g)
    (x : Fin n → Bool) (gates : Fin g → Bool) :
    (fullLine line).eval fullInterpretation x gates = line.eval interpretation x gates := by
  obtain ⟨op, w⟩ := line
  cases op <;> rfl

private def wordEq {n b : ℕ} (left right : Fin b → Fin n) : CircuitB2 n 1 :=
  (Formula.equalBits left right).toCircuit.mapLines fullLine

private theorem eval_wordEq {n b : ℕ} (left right : Fin b → Fin n) (x : BitString n) :
    (wordEq left right).eval fullInterpretation x 0 = decide (x ∘ left = x ∘ right) := by
  rw [wordEq, Circuit.eval_mapLines_at x (fun line gates => eval_fullLine line x gates),
    Formula.eval_toCircuit]
  exact Bool.eq_iff_iff.mpr
    ((Formula.eval_equalBits_iff left right x).trans decide_eq_true_iff.symm)

private theorem size_wordEq {n b : ℕ} (left right : Fin b → Fin n) :
    (wordEq left right).size = 6 * b + 1 := by
  rw [wordEq, Circuit.size_mapLines, Formula.size_toCircuit, Formula.size_equalBits]

private def increment {n b : ℕ} (counter : Fin b → Fin n) : CircuitB2 n b :=
  (rippleAddCircuit b).comp (Circuit.pi fun i : Fin (b + b) =>
    (Fin.addCases (motive := fun _ => FormulaB2 n) (fun j => Formula.input (counter j))
      (fun j => constBit ((BitString.equivZModPow2 b).symm 1 j)) i).toCircuit)

private theorem size_increment {n b : ℕ} (counter : Fin b → Fin n) :
    (increment counter).size ≤ 7 * b + 1 := by
  simp only [increment, Circuit.size_comp, size_rippleAddCircuit, Circuit.size_pi,
    Formula.size_toCircuit]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Formula.size_input,
    size_constBit, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.mul_zero, Nat.mul_one, zero_add, Nat.cast_id]
  omega

private theorem eval_increment {n b : ℕ} (counter : Fin b → Fin n) (x : BitString n) :
    BitString.equivZModPow2 b ((increment counter).eval fullInterpretation x) =
      BitString.equivZModPow2 b (x ∘ counter) + 1 := by
  rw [increment, Circuit.eval_comp]
  have h : (Circuit.pi fun i : Fin (b + b) =>
      (Fin.addCases (motive := fun _ => FormulaB2 n) (fun j => Formula.input (counter j))
        (fun j => constBit ((BitString.equivZModPow2 b).symm 1 j)) i).toCircuit).eval
        fullInterpretation x =
      Fin.append (x ∘ counter) ((BitString.equivZModPow2 b).symm 1) := by
    funext j
    rw [Circuit.eval_pi]
    induction j using Fin.addCases with
    | left j => simp
    | right j =>
      simp only [Fin.addCases_right, Fin.append_right,
        Formula.eval_toCircuit, eval_constBit]
  rw [h]
  simpa only [Equiv.symm_apply_apply] using
    equivZModPow2_eval_rippleAddCircuit (BitString.equivZModPow2 b (x ∘ counter)) 1

-- Input slots are selected by the caller so the same transition handles
-- explicit dictionary records, padded records, or records carrying other fields.
private def countStepCircuit {n b : ℕ} (ok isDict : Fin n)
    (counter claim : Fin b → Fin n) : CircuitB2 n (1 + b) :=
  let flags := (Circuit.wiring B2 ![ok, isDict]).append (wordEq counter claim)
  let valid : FormulaB2 3 := gate2 (· && ·) (.input 0)
    (gate2 (fun flag equal => !flag || equal) (.input 1) (.input 2))
  let incremented := (Circuit.wiring B2 (fun _ : Fin 1 => isDict)).append (increment counter)
  let reset := Circuit.pi fun j => (gate2 (fun flag x => !flag && x)
    (.input (Fin.castAdd b (0 : Fin 1))) (.input (Fin.natAdd 1 (j : Fin b)))).toCircuit
  (valid.toCircuit.comp flags).append (reset.comp incremented)

private theorem size_countStepCircuit {n b : ℕ} (ok isDict : Fin n)
    (counter claim : Fin b → Fin n) :
    (countStepCircuit ok isDict counter claim).size ≤ 14 * b + 4 := by
  simp only [countStepCircuit, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring,
    zero_add, Formula.size_toCircuit, size_gate2, Formula.size_input, size_wordEq, Circuit.size_pi,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_one, Nat.cast_id]
  have := size_increment counter
  omega

private theorem eval_countStepCircuit {n b : ℕ} (ok isDict : Fin n)
    (counter claim : Fin b → Fin n) (x : BitString n) :
    (countStepCircuit ok isDict counter claim).eval fullInterpretation x =
      Fin.append (fun (_ : Fin 1) => x ok && (!x isDict || decide (x ∘ counter = x ∘ claim)))
        (if x isDict then fun _ => false else (increment counter).eval fullInterpretation x) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hzero : (0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) := rfl
    have hone : (1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) := rfl
    have htwo : (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 1) := rfl
    simp only [countStepCircuit, Circuit.eval_append, Fin.append_left, Formula.eval_toCircuit,
      eval_gate2, Formula.eval_input, Circuit.eval_comp, Circuit.eval_wiring, hzero, hone, htwo,
      Fin.append_right, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordEq]
  | right i =>
    simp only [countStepCircuit, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
      Circuit.eval_pi, Formula.eval_toCircuit, eval_gate2, Formula.eval_input, Fin.append_left,
      Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x isDict <;> simp

open Frontier Frontier.Compiler Frontier.OpenBitNetwork

private def countStep (b : ℕ) (state row : BitString (1 + b)) : BitString (1 + b) :=
  let ok := state (Fin.castAdd b 0)
  let isDict := row (Fin.castAdd b 0)
  let count := fun j : Fin b => state (Fin.natAdd 1 j)
  let claim := fun j : Fin b => row (Fin.natAdd 1 j)
  Fin.append (fun (_ : Fin 1) => ok && (!isDict || decide (count = claim)))
    (if isDict then fun _ => false
     else (BitString.equivZModPow2 b).symm (BitString.equivZModPow2 b count + 1))

private theorem countStep_hasGraphNetwork {R : Type*} [CommSemiring R] (b : ℕ) :
    HasGraphNetwork R (fun x => countStep b (x ∘ Sum.inl) (x ∘ Sum.inr)) (64 * b + 24) := by
  let S := Fin (1 + b)
  let e : S ⊕ S ≃ Fin ((1 + b) + (1 + b)) := finSumFinEquiv
  let ok : S := Fin.castAdd b 0
  let bits : Fin b → S := fun j => Fin.natAdd 1 j
  let c := countStepCircuit (Fin.castAdd (1 + b) ok) (Fin.natAdd (1 + b) ok)
    (Fin.castAdd (1 + b) ∘ bits) (Fin.natAdd (1 + b) ∘ bits)
  have hfan : c.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le (by
    intro op
    cases op with
    | fn _ => exact le_rfl
    | con _ => exact Nat.zero_le _) c
  have hc := (HasGraphNetwork.of_circuit (R := R) c fullInterpretation
    hfan).reindex e (Equiv.refl S)
  have hsize : c.size ≤ 14 * b + 4 := size_countStepCircuit _ _ _ _
  have hb := hc.mono (show 2 * ((1 + b) + (1 + b)) + 4 * c.size + 4 * (1 + b) ≤
      64 * b + 24 by omega)
  convert hb using 1
  funext x
  have hf (w : BitString ((1 + b) + (1 + b))) :
      (increment (Fin.castAdd (1 + b) ∘ bits)).eval fullInterpretation w =
        (BitString.equivZModPow2 b).symm
          (BitString.equivZModPow2 b (w ∘ Fin.castAdd (1 + b) ∘ bits) + 1) := by
    exact (Equiv.eq_symm_apply _).mpr (eval_increment _ _)
  change countStep b (x ∘ Sum.inl) (x ∘ Sum.inr) = c.eval fullInterpretation (x ∘ e.symm)
  unfold c
  rw [eval_countStepCircuit, hf]
  have hl (i : S) : e.symm (Fin.castAdd (1 + b) i) = .inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  have hr (i : S) : e.symm (Fin.natAdd (1 + b) i) = .inr i :=
    finSumFinEquiv_symm_apply_natAdd i
  simp only [countStep, bits, ok, Function.comp_def, hl, hr]

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

private def queryRow {A : Type*} (a : A) : A × Option ℕ := (a, none)

private def dictionaryRow {A : Type*} (counts : A → ℕ) (a : A) : A × Option ℕ :=
  (a, some (counts a))

private def groupedRows {A : Type*} [DecidableEq A] (queries dict : List A) (counts : A → ℕ) :
    List (A × Option ℕ) :=
  dict.flatMap fun a => List.replicate (queries.count a) (queryRow a) ++ [dictionaryRow counts a]

private theorem groupedRows_perm {A : Type*} [DecidableEq A] (queries dict : List A)
    (counts : A → ℕ) (hn : dict.Nodup) (hall : ∀ a, a ∈ dict) :
    (groupedRows queries dict counts).Perm
      (queries.map queryRow ++ dict.map (dictionaryRow counts)) := by
  have h : (dict.flatMap fun a => List.replicate (queries.count a) a).Perm queries := by
    apply List.perm_iff_count.mpr
    intro a
    rw [List.count_flatMap, ← List.sum_toFinset _ hn]
    simp [List.count_replicate, Finset.sum_ite_eq', hall]
  refine (List.flatMap_append_perm dict _ _).symm.trans ?_
  have hq := h.map queryRow
  rw [List.map_flatMap] at hq
  simpa only [← List.map_eq_flatMap, List.map_replicate] using hq.append_right
    (dict.map (dictionaryRow counts))

private theorem groupedRows_sorted {A : Type*} [DecidableEq A] [LT A] (queries dict : List A)
    (counts : A → ℕ) (hs : dict.Pairwise (· < ·))
    (r : (A × Option ℕ) → (A × Option ℕ) → Prop)
    (hr : ∀ a, r (queryRow a) (queryRow a))
    (hd : ∀ a, r (queryRow a) (dictionaryRow counts a))
    (hk : ∀ x y, x.1 < y.1 → r x y) :
    (groupedRows queries dict counts).Pairwise r := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (hr a)), by simp, ?_⟩
    intro q hq d hd'
    rw [List.eq_of_mem_replicate hq, List.mem_singleton.mp hd']
    exact hd a
  · refine hs.imp (fun h x hx y hy => hk x y ?_)
    have key {a q : A × Option ℕ}
        (hq : q ∈ List.replicate (queries.count a.1) (queryRow a.1) ++
          [dictionaryRow counts a.1]) : q.1 = a.1 := by
      rcases List.mem_append.mp hq with hq | hq
      · rw [List.eq_of_mem_replicate hq]
        rfl
      · rw [List.mem_singleton.mp hq]
        rfl
    rw [key (a := (_, none)) hx, key (a := (_, none)) hy]
    exact h

-- The scanner uses a bounded counter and a sticky validity bit. Each dictionary row
-- checks the count and resets it. Query rows leave the validity bit alone.
private def countRow (m : ℕ) (s : Bool × ℕ) : Option ℕ → Bool × ℕ
  | none => (s.1, (s.2 + 1) % m)
  | some expected => (s.1 && decide (s.2 = expected), 0)

private theorem countQueries (m q : ℕ) (ok : Bool) :
    (List.replicate q none).foldl (countRow m) (ok, 0) = (ok, q % m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, countRow, Nat.mod_add_mod]

private def countGroup (actual expected : ℕ) : List (Option ℕ) :=
  List.replicate actual none ++ [some expected]

private theorem countGroups {A : Type*} [DecidableEq A] (m : ℕ)
    (queries dict : List A) (he : queries.length < m) (claimed : A → ℕ) (ok : Bool) :
    ((dict.flatMap fun a => countGroup (queries.count a) (claimed a)).foldl (countRow m)
        (ok, 0)) = (ok && decide (∀ a ∈ dict, queries.count a = claimed a), 0) := by
  classical
  induction dict generalizing ok with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.foldl_append, countGroup, List.foldl_append, countQueries]
    simp only [List.foldl_cons, List.foldl_nil, countRow]
    rw [Nat.mod_eq_of_lt (List.count_le_length.trans_lt he), ih]
    simp only [List.mem_cons, forall_eq_or_imp, Bool.and_assoc]
    by_cases h : queries.count a = claimed a <;> simp [h]

private theorem scan_sortedRows {A : Type*} [LinearOrder A] (m : ℕ)
    (queries dict : List A) (hn : dict.Nodup) (hall : ∀ a, a ∈ dict)
    (hs : dict.Pairwise (· < ·)) (hfit : queries.length < m)
    (claimed : A → ℕ) (rows : List (A × Option ℕ))
    (hperm : rows.Perm (queries.map queryRow ++ dict.map (dictionaryRow claimed)))
    (hsort : rows.Pairwise (fun a z =>
      (toLex a : Lex (A × WithBot ℕ)) ≤ (toLex z : Lex (A × WithBot ℕ)))) :
    ((rows.map Prod.snd).foldl (countRow m) (true, 0)).1 = true ↔
      ∀ a, queries.count a = claimed a := by
  classical
  let encode : A × Option ℕ → Lex (A × WithBot ℕ) := toLex
  have he : Function.Injective encode := toLex.injective
  have hgroup : (groupedRows queries dict claimed).Pairwise
      (fun a z => encode a ≤ encode z) :=
    groupedRows_sorted queries dict claimed hs _ (fun _ => le_rfl)
      (fun a => (@Prod.Lex.toLex_le_toLex A (WithBot ℕ) _ _ _ _).mpr
        (.inr ⟨rfl, bot_le⟩))
      (fun _ _ h => (@Prod.Lex.toLex_le_toLex A (WithBot ℕ) _ _ _ _).mpr (.inl h))
  have hr : rows = groupedRows queries dict claimed := by
    apply List.map_injective_iff.mpr he
    exact List.Perm.eq_of_pairwise' (List.pairwise_map.mpr hsort) (List.pairwise_map.mpr hgroup)
      ((hperm.trans (groupedRows_perm queries dict claimed hn hall).symm).map encode)
  rw [hr]
  have hm : (groupedRows queries dict claimed).map Prod.snd =
      dict.flatMap (fun a => countGroup (queries.count a) (claimed a)) := by
    simp [groupedRows, List.map_flatMap, countGroup, queryRow, dictionaryRow]
  rw [hm, countGroups m queries dict hfit claimed true]
  simp [hall]

private theorem listCount_eq_card_fiber {A : Type*} [DecidableEq A] {q : ℕ}
    (address : Fin q → A) (a : A) :
    (List.ofFn address).count a = Nat.card {i // address i = a} := by
  simp only [List.count_ofFn, Nat.card_eq_fintype_card, Fintype.card_subtype]

private noncomputable def encodedCounts {A : Type*} [DecidableEq A] {q b : ℕ}
    (address : Fin q → A) (hfit : q < 2 ^ b) (a : A) : BitString b :=
  (BitString.equivFin b).symm ⟨(List.ofFn address).count a, by
    exact (List.count_le_length.trans (by simp)).trans_lt hfit⟩

private theorem scan_sortedRows_count_bits {A : Type*} [LinearOrder A] {q b : ℕ}
    (address : Fin q → A) (dict : List A) (hn : dict.Nodup) (hall : ∀ a, a ∈ dict)
    (hs : dict.Pairwise (· < ·)) (hfit : q < 2 ^ b)
    (claim : A → BitString b) (rows : List (A × Option ℕ))
    (hperm : rows.Perm ((List.ofFn address).map queryRow ++
      dict.map (dictionaryRow (fun a => (BitString.equivFin b (claim a) : ℕ)))))
    (hsort : rows.Pairwise (fun a z =>
      (toLex a : Lex (A × WithBot ℕ)) ≤ (toLex z : Lex (A × WithBot ℕ)))) :
    ((rows.map Prod.snd).foldl (countRow (2 ^ b)) (true, 0)).1 = true ↔
      encodedCounts address hfit = claim := by
  rw [scan_sortedRows (2 ^ b) (List.ofFn address) dict hn hall hs
    (by simpa only [List.length_ofFn] using hfit) _ _ hperm hsort]
  rw [funext_iff]
  apply forall_congr' fun a => ?_
  rw [← (BitString.equivFin b).injective.eq_iff]
  simp only [encodedCounts, Equiv.apply_symm_apply, Fin.ext_iff]

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Frontier.Compiler

open OpenBitNetwork

open scoped Classical in
private theorem HasGraphNetwork.exists_scan {R S I W F : Type} [CommSemiring R]
    [Finite S] [Finite I]
    [Fintype W] [Fintype F] [DecidableEq F]
    (step : (S → Bool) → (I → Bool) → (S → Bool)) {s : ℕ}
    (hs : HasGraphNetwork R (fun x => step (x ∘ Sum.inl) (x ∘ Sum.inr)) s)
    (B : OpenBitNetwork R S W F) (hB : B.Trivalent)
    (initial : S → Bool) (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S ≤ 3 * t * s + B.volume ∧
        ∀ x, N.contraction x =
          B.contraction ((List.ofFn fun i : Fin t => fun j => x (i, j)).foldl step initial) := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨V, E, _, _, _, A, hA, hAs, hAc⟩ := hs
  obtain ⟨A', hA', hA'v, hA'c⟩ := A.exists_reindex hA (Equiv.sumComm S (S ⊕ I))
  have hav (x : I → Bool) (z y : S → Bool) :
      A'.contraction (Sum.elim y (Sum.elim z x)) = if step z x = y then 1 else 0 := by
    rw [hA'c, show Sum.elim y (Sum.elim z x) ∘ (Equiv.sumComm S (S ⊕ I)).symm =
      Sum.elim (Sum.elim z x) y by
        funext q
        cases q <;> rfl, hAc]
    by_cases h : step z x = y
    · have h' : (fun a => step (a ∘ Sum.inl) (a ∘ Sum.inr)) (Sum.elim z x) = y := h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : (fun a => step (a ∘ Sum.inl) (a ∘ Sum.inr)) (Sum.elim z x) ≠ y := h
      rw [ite_eq_right h', ite_eq_right h]
  have hscan (n : ℕ) (z : S → Bool) (x : Fin n → I → Bool) :
      chainValue A' B n z x = B.contraction ((List.ofFn x).foldl step z) := by
    induction n generalizing z with
    | zero => simp [chainValue]
    | succ n ih =>
      rw [chainValue, Finset.sum_eq_single (step z (x 0))]
      · rw [hav, ite_eq_left rfl, one_mul, ih, List.ofFn_succ, List.foldl_cons]
      · intro y _ hne
        simp [hav, Ne.symm hne]
      · simp
  obtain ⟨U, G, _, _, _, N, hN, hNv, hNx⟩ := exists_chainValue A' B hA' hB initial t
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, N, hN, ?_, fun x => ?_⟩
  · rw [hNv, hA'v]
    have hvol := hA.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hAs)
    calc
      _ ≤ t * (3 * s) + B.volume := Nat.add_le_add_right (Nat.mul_le_mul_left t hvol) _
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm t 3]
  · rw [hNx, hscan]

end Cslib.Circuits.Frontier.Compiler
namespace Cslib.Circuits.Boolean

open Frontier Frontier.Compiler Frontier.OpenBitNetwork

private def countState (b : ℕ) (s : BitString (1 + b)) : Bool × ℕ :=
  (s (Fin.castAdd b 0), (BitString.equivZModPow2 b (s ∘ Fin.natAdd 1)).val)

private def countInput (b : ℕ) (row : BitString (1 + b)) : Option ℕ :=
  if (countState b row).1 then some (countState b row).2 else none

private theorem count_zero (b : ℕ) :
    BitString.equivZModPow2 b (fun _ => false) = 0 := by
  simp [BitString.equivZModPow2_eq_sum]

private theorem countState_step (b : ℕ) (s row : BitString (1 + b)) :
    countState b (countStep b s row) = countRow (2 ^ b) (countState b s) (countInput b row) := by
  have heq : (fun j => s (Fin.natAdd 1 j)) = (fun j => row (Fin.natAdd 1 j)) ↔
      (BitString.equivZModPow2 b (fun j => s (Fin.natAdd 1 j))).val =
        (BitString.equivZModPow2 b (fun j => row (Fin.natAdd 1 j))).val :=
    (ZMod.val_injective _ |>.comp (BitString.equivZModPow2 b).injective).eq_iff.symm
  cases h : row (Fin.castAdd b 0) <;>
    simp only [countInput, countState, h, countStep, countRow, Bool.false_eq_true, ite_false,
      ite_true, Fin.append_left, Fin.append_right, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.not_true, Bool.false_or, Equiv.apply_symm_apply, Function.comp_def, count_zero,
      ZMod.val_zero, heq, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  congr 2

private theorem countState_fold (b : ℕ) (rows : List (BitString (1 + b)))
    (s : BitString (1 + b)) :
    countState b (rows.foldl (countStep b) s) =
      (rows.map (countInput b)).foldl (countRow (2 ^ b)) (countState b s) := by
  induction rows generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, ih, countState_step]

open scoped Classical in
private theorem countScan_exists {R : Type} [CommSemiring R] (b t : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin t × Fin (1 + b)) V E), N.Trivalent ∧
        N.volume ≤ 3 * t * (64 * b + 24) + 3 * (2 * (1 + b) + 4) ∧
        ∀ x, N.contraction x = if
          ((List.ofFn fun i : Fin t => countInput b (fun j => x (i, j))).foldl
            (countRow (2 ^ b)) (true, 0)).1 then 1 else 0 := by
  classical
  let S := Fin (1 + b)
  let valid : S := Fin.castAdd b 0
  let init : S → Bool := Fin.append (fun (_ : Fin 1) => true) (fun _ => false)
  obtain ⟨W, F, _, _, _, A, hA, hs, hval⟩ :=
    HasGraphNetwork.wiring (R := R) (fun _ : Unit => valid)
  let e : S ↪ S ⊕ Unit := ⟨Sum.inl, Sum.inl_injective⟩
  let fill : S ⊕ Unit → Bool := fun _ => true
  obtain ⟨B, _, _, hB, hBv, hBc⟩ := A.exists_pin hA e fill
  have hv : B.volume ≤ 3 * (2 * (1 + b) + 4) := hBv.trans
    (hA.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3
      (by simpa [S, Nat.card_eq_fintype_card] using hs)))
  have hb (s : S → Bool) : B.contraction s = if s valid then 1 else 0 := by
    have he : Function.extend e s fill = Sum.elim s (fun _ => true) := by
      funext a
      cases a with
      | inl a => exact e.injective.extend_apply _ _ a
      | inr a => exact Function.extend_apply' _ _ _ (by simp [e])
    rw [hBc, he, hval]
    have htest : (s ∘ (fun _ : Unit => valid)) = (fun _ => true) ↔ s valid = true :=
      ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
    by_cases h : s valid = true
    · simp only [htest.mpr h, h, ite_true]
    · simp only [mt htest.mp h, h, Bool.false_eq_true, ite_false]
  obtain ⟨V, E, _, _, _, N, hN, hNv, hNx⟩ :=
    HasGraphNetwork.exists_scan (countStep b) (countStep_hasGraphNetwork b) B hB init t
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, ?_, ?_⟩
  · exact (Nat.le_add_right ..).trans (hNv.trans (Nat.add_le_add_left hv _))
  · intro x
    have hinit : countState b init = (true, 0) := by
      simp [countState, init, Function.comp_def, count_zero]
    rw [hNx, hb]
    change (if (countState b (_ : S → Bool)).1 then 1 else 0) = _
    rw [countState_fold, hinit, List.map_ofFn]
    rfl

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Frontier Frontier.Compiler Frontier.OpenBitNetwork

open scoped Classical in
private theorem countGraph_of_sortedRows {R A I : Type} [CommSemiring R] [LinearOrder A]
    [Finite A] [Finite I] {q b t s : ℕ} (hfit : q < 2 ^ b)
    (addresses : (I → Bool) → Fin q → A) (dict : List A) (hn : dict.Nodup)
    (hall : ∀ a, a ∈ dict) (hs : dict.Pairwise (· < ·))
    (scan : ((I ⊕ (A × Fin b)) → Bool) → (Fin t × Fin (1 + b)) → Bool)
    (hscan : HasGraphNetwork R scan s)
    (hrows : ∀ x y, ∃ rows : List (A × Option ℕ),
      rows.Perm ((List.ofFn (addresses x)).map queryRow ++
        dict.map (dictionaryRow (fun a => (BitString.equivFin b (fun j => y (a, j)) : ℕ)))) ∧
      rows.Pairwise (fun a z =>
        (toLex a : Lex (A × WithBot ℕ)) ≤ (toLex z : Lex (A × WithBot ℕ))) ∧
      rows.map Prod.snd = List.ofFn (fun i : Fin t =>
        countInput b (fun j => scan (Sum.elim x y) (i, j)))) :
    HasGraphNetwork R (fun x (p : A × Fin b) => encodedCounts (addresses x) hfit p.1 p.2)
      (3 * s + (3 * t * (64 * b + 24) + 3 * (2 * (1 + b) + 4))) := by
  classical
  obtain ⟨V, E, _, _, _, N, hN, hNv, hNx⟩ := countScan_exists (R := R) b t
  obtain ⟨W, F, _, _, _, M, hM, hMv, hMx⟩ := hscan.exists_pullback N hN
  refine ⟨W, F, inferInstance, inferInstance, inferInstance, M, hM, ?_, ?_⟩
  · exact M.size_le_volume.trans ((Nat.le_add_right ..).trans
      (hMv.trans (Nat.add_le_add_left hNv _)))
  · intro x y
    obtain ⟨rows, hperm, hsort, he⟩ := hrows x y
    have hc := scan_sortedRows_count_bits (addresses x) dict hn hall hs hfit
      (fun a j => y (a, j)) rows hperm hsort
    have hf : encodedCounts (addresses x) hfit = (fun a j => y (a, j)) ↔
        (fun p => encodedCounts (addresses x) hfit p.1 p.2) = y := by
      simp only [funext_iff, Prod.forall]
    rw [hMx, hNx, ← he]
    by_cases h : (fun p : A × Fin b => encodedCounts (addresses x) hfit p.1 p.2) = y
    · simp only [(hc.trans hf).mpr h, h, ite_true]
    · simp only [mt (hc.trans hf).mp h, h, ite_false, Bool.false_eq_true]

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Function

private theorem lex_append_of_left {a b : ℕ} {x y : BitString a}
    (h : toLex x < toLex y) (u v : BitString b) :
    toLex (Fin.append x u) < toLex (Fin.append y v) := by
  obtain ⟨i, hi, hlt⟩ := h
  change ∀ j : Fin a, j < i → x j = y j at hi
  change x i < y i at hlt
  refine ⟨Fin.castAdd b i, ?_, ?_⟩
  · intro j hj
    change Fin.append x u j = Fin.append y v j
    induction j using Fin.addCases with
    | left j =>
      simpa only [Fin.append_left] using (hi j hj : x j = y j)
    | right j =>
      have := i.isLt
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hj
      omega
  · change Fin.append x u (Fin.castAdd b i) < Fin.append y v (Fin.castAdd b i)
    simpa only [Fin.append_left] using (hlt : x i < y i)

private theorem lex_append_of_right {a b : ℕ} (x : BitString a) {u v : BitString b}
    (h : toLex u < toLex v) : toLex (Fin.append x u) < toLex (Fin.append x v) := by
  obtain ⟨i, hi, hlt⟩ := h
  change ∀ j : Fin b, j < i → u j = v j at hi
  change u i < v i at hlt
  refine ⟨Fin.natAdd a i, ?_, ?_⟩
  · intro j hj
    change Fin.append x u j = Fin.append x v j
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]
    | right j =>
      exact (by simpa only [Fin.append_right] using
        (hi j (by simpa only [Fin.natAdd_lt_natAdd_iff] using hj) : u j = v j))
  · change Fin.append x u (Fin.natAdd a i) < Fin.append x v (Fin.natAdd a i)
    simpa only [Fin.append_right] using (hlt : u i < v i)

private theorem lex_append_le_iff {a b : ℕ} {x y : BitString a} {u v : BitString b} :
    toLex (Fin.append x u) ≤ toLex (Fin.append y v) ↔
      toLex x < toLex y ∨ x = y ∧ toLex u ≤ toLex v := by
  constructor
  · intro h
    rcases lt_trichotomy (toLex x) (toLex y) with hlt | he | hgt
    · exact .inl hlt
    · obtain rfl : x = y := he
      exact .inr ⟨rfl, not_lt.mp fun hgt => h.not_gt (lex_append_of_right x hgt)⟩
    · exact False.elim (h.not_gt (lex_append_of_left hgt v u))
  · rintro (hlt | ⟨rfl, hle⟩)
    · exact (lex_append_of_left hlt u v).le
    · rcases hle.eq_or_lt with he | hlt
      · obtain rfl : u = v := he
        exact le_rfl
      · exact (lex_append_of_right _ hlt).le

private def lookupKey {a b : ℕ} (row : BitString (a + (1 + b))) : Lex (BitString a) :=
  toLex (row ∘ Fin.castAdd (1 + b))

private def lookupTail {a b : ℕ} (row : BitString (a + (1 + b))) : BitString (1 + b) :=
  Fin.append (fun (_ : Fin 1) => row (Fin.natAdd a (Fin.castAdd b 0)))
    (fun j => row (Fin.natAdd a (Fin.natAdd 1 j.rev)))

private def lookupRow {a b : ℕ} (row : BitString (a + (1 + b))) :
    Lex (BitString a) × Option ℕ :=
  (lookupKey row, countInput b (lookupTail row))

private theorem lookupRow_monotone (a b : ℕ) :
    Monotone (fun row : Lex (BitString (a + (1 + b))) =>
      (toLex (lookupRow (ofLex row)) : Lex (_ × WithBot ℕ))) := by
  intro x y hxy
  let tx := ofLex x ∘ Fin.natAdd a
  let ty := ofLex y ∘ Fin.natAdd a
  have split (z : Lex (BitString (a + (1 + b)))) :
      ofLex z = Fin.append (ofLex (lookupKey (ofLex z))) (ofLex z ∘ Fin.natAdd a) :=
    Fin.append_castAdd_natAdd.symm
  have hprefix : toLex (Fin.append (ofLex (lookupKey (ofLex x))) tx) ≤
      toLex (Fin.append (ofLex (lookupKey (ofLex y))) ty) := by
    rw [← split x, ← split y]
    exact hxy
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases lex_append_le_iff.mp hprefix with hlt | ⟨he, ht⟩
  · exact .inl hlt
  · refine .inr ⟨he, ?_⟩
    let bx := tx (Fin.castAdd b 0)
    let byy := ty (Fin.castAdd b 0)
    let ux := tx ∘ Fin.natAdd 1
    let uy := ty ∘ Fin.natAdd 1
    have splitTail (tail : BitString (1 + b)) : tail =
        Fin.append (fun (_ : Fin 1) => tail (Fin.castAdd b 0)) (tail ∘ Fin.natAdd 1) := by
      conv_lhs => rw [← Fin.append_castAdd_natAdd (f := tail)]
      congr
      funext i
      rw [Subsingleton.elim i 0]
    have htail : toLex (Fin.append (fun (_ : Fin 1) => bx) ux) ≤
        toLex (Fin.append (fun (_ : Fin 1) => byy) uy) := by
      rw [← splitTail tx, ← splitTail ty]
      exact ht
    let ix := ux ∘ Fin.rev
    let iy := uy ∘ Fin.rev
    change @LE.le (WithBot ℕ) _ (countInput b (Fin.append (fun (_ : Fin 1) => bx) ix))
      (countInput b (Fin.append (fun (_ : Fin 1) => byy) iy))
    have hdecode (z : BitString b) :
        (BitString.equivZModPow2 b z).val = (BitString.equivFin b z : ℕ) :=
      ZMod.val_natCast_of_lt (BitString.equivFin b z).isLt
    simp only [countInput, countState, Fin.append_left, Fin.append_right, Function.comp_def,
      hdecode]
    cases hbx : bx
    · exact bot_le
    · have hrest : byy = true ∧ toLex ux ≤ toLex uy := by
        rcases lex_append_le_iff.mp htail with hlt | ⟨h, hle⟩
        · obtain ⟨i, _, hi⟩ := hlt
          change bx < byy at hi
          exact (Bool.false_ne_true ((Bool.lt_iff.mp hi).1.symm.trans hbx)).elim
        · exact ⟨(congrFun h 0).symm.trans hbx, hle⟩
      obtain ⟨hby, hwords⟩ := hrest
      rw [hby]
      change (↑(BitString.equivFin b ix).val : WithBot ℕ) ≤
        ↑(BitString.equivFin b iy).val
      apply WithBot.coe_le_coe.mpr
      by_contra! h
      have hrew (z : BitString b) :
          BitString.highBits b (BitString.equivFin b (z ∘ Fin.rev)) = z := by
        funext j
        rw [BitString.highBits_apply_testBit (BitString.equivFin b (z ∘ Fin.rev)).isLt,
          ← BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
        simp only [Function.comp_apply, Fin.rev_rev]
      have hword := BitString.strictMono_highBits b
        (show BitString.equivFin b iy < BitString.equivFin b ix from h)
      change toLex (BitString.highBits b (BitString.equivFin b (uy ∘ Fin.rev))) <
        toLex (BitString.highBits b (BitString.equivFin b (ux ∘ Fin.rev))) at hword
      rw [hrew, hrew] at hword
      exact hwords.not_gt hword

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Frontier.Compiler

open Boolean Function

private theorem HasGraphNetwork.substitution {R : Type*} [CommSemiring R] {I J : Type}
    [Finite I] [Finite J] (wire : J → I ⊕ Bool) :
    HasGraphNetwork R (fun x => Sum.elim x id ∘ wire)
      (2 * Nat.card I + 8 + 4 * Nat.card J) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  let select := Sum.map e id ∘ wire ∘ d.symm
  let c := substituteCircuit select
  have h := (HasGraphNetwork.of_circuit (R := R) c interpretation
    (Circuit.fanInAtMost_of_arity_le arity_le_two _)).reindex e d
  have hf (x : I → Bool) :
      c.eval interpretation (x ∘ e.symm) ∘ d = Sum.elim x id ∘ wire := by
    funext j
    simp only [c, eval_substituteCircuit, substitute, select, comp_apply, Equiv.symm_apply_apply]
    cases wire j <;> simp
  simpa only [hf, c, size_substituteCircuit, Nat.card_eq_fintype_card] using h

end Cslib.Circuits.Frontier.Compiler

namespace Cslib.Circuits.Boolean

open Frontier Frontier.Compiler Frontier.OpenBitNetwork Function

private abbrev LookupBits (q a b : ℕ) :=
  (Fin q × Fin a) ⊕ (Lex (BitString a) × Fin b)

private def lookupRecordWire {q a b m : ℕ} (keys : Fin m → Lex (BitString a))
    (p : Fin (q + m) × Fin (a + (1 + b))) : LookupBits q a b ⊕ Bool :=
  Fin.addCases
    (fun u => Fin.addCases (fun j => .inl (.inl (u, j))) (fun _ => .inr false) p.2)
    (fun d => Fin.addCases (fun j => .inr (ofLex (keys d) j))
      (Fin.addCases (fun _ => .inr true) (fun j => .inl (.inr (keys d, j.rev)))) p.2) p.1

private def countPort {q a b m : ℕ} (p : Fin (q + m) × Fin (1 + b)) :
    Fin (q + m) × Fin (a + (1 + b)) :=
  (p.1, Fin.natAdd a (Fin.addCases (Fin.castAdd b) (Fin.natAdd 1 ∘ Fin.rev) p.2))

private theorem lookupTail_eq_countPort {q a b m : ℕ}
    (z : Fin (q + m) × Fin (a + (1 + b)) → Bool)
    (i : Fin (q + m)) : lookupTail (fun j => z (i, j)) =
      (fun j => z (countPort (q := q) (m := m) (i, j))) := by
  funext j
  induction j using Fin.addCases with
  | left j => simp only [lookupTail, countPort, Fin.append_left, Fin.addCases_left,
      Subsingleton.elim j 0]
  | right j => simp only [lookupTail, countPort, Fin.append_right, Fin.addCases_right, comp_apply]

open scoped Classical in
private theorem countGraph_of_sorter {R : Type} [CommSemiring R] {q a b m s : ℕ}
    (hfit : q < 2 ^ b) (keys : Fin m → Lex (BitString a)) (hkeys : StrictMono keys)
    (hall : Surjective keys)
    (hs : HasGraphNetwork R
      (@sortRecordBits (q + m) (a + (1 + b)) (recordLexOrder _)) s) :
    HasGraphNetwork R (fun x (p : Lex (BitString a) × Fin b) =>
      encodedCounts (fun i => toLex (fun j => x (i, j))) hfit p.1 p.2)
      (3 * (s + (2 * Nat.card (LookupBits q a b) + 8 + 4 * ((q + m) * (a + (1 + b)))) +
        (2 * ((q + m) * (a + (1 + b))) + 4 * ((q + m) * (1 + b)))) +
        (3 * (q + m) * (64 * b + 24) + 3 * (2 * (1 + b) + 4))) := by
  classical
  let : LinearOrder (BitString (a + (1 + b))) := recordLexOrder _
  let build := fun z : LookupBits q a b → Bool => Sum.elim z id ∘ lookupRecordWire keys
  let sort := @sortRecordBits (q + m) (a + (1 + b)) inferInstance
  let scan := fun z (p : Fin (q + m) × Fin (1 + b)) =>
    sort (build z) (countPort (q := q) (m := m) p)
  have hbuild := HasGraphNetwork.substitution (R := R) (lookupRecordWire (q := q) (b := b) keys)
  have hproj := HasGraphNetwork.wiring (R := R) (countPort (q := q) (a := a) (b := b) (m := m))
  have hg := (hbuild.comp hs).comp hproj
  have hg' : HasGraphNetwork R scan
      (s + (2 * Nat.card (LookupBits q a b) + 8 + 4 * ((q + m) * (a + (1 + b)))) +
        (2 * ((q + m) * (a + (1 + b))) + 4 * ((q + m) * (1 + b)))) :=
    hg.mono (by simp only [Nat.card_prod, Nat.card_fin]; omega)
  let dict := List.ofFn keys
  have hds : dict.Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ h => hkeys h
  have hdn : dict.Nodup := hds.imp ne_of_lt
  have hda (k : Lex (BitString a)) : k ∈ dict := by
    obtain ⟨i, rfl⟩ := hall k
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  convert countGraph_of_sortedRows hfit (fun x i => toLex (fun j => x (i, j)))
    dict hdn hda hds scan hg' ?_ using 1
  · funext x p
    congr 2
  intro x y
  let z := build (Sum.elim x y)
  let rows (i : Fin (q + m)) : BitString (a + (1 + b)) := fun j => z (i, j)
  let sorted := rows ∘ Tuple.sort rows
  refine ⟨List.ofFn (lookupRow ∘ sorted), ?_, ?_, ?_⟩
  · have hp := ((Tuple.sort rows).ofFn_comp_perm rows).map lookupRow
    simp only [List.map_ofFn] at hp
    refine hp.trans ?_
    have hrow : lookupRow ∘ rows = Fin.append
        (fun i : Fin q => queryRow (toLex (fun j => x (i, j))))
        (fun i : Fin m => dictionaryRow (fun k => (BitString.equivFin b (fun j => y (k, j)) : ℕ))
          (keys i)) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        simp only [Function.comp_def, Fin.append_left, rows, z, build, lookupRow, lookupKey,
          lookupTail, lookupRecordWire, Fin.addCases_left, Fin.addCases_right, Sum.elim_inl,
          Sum.elim_inr, id_eq, countInput, countState, Bool.false_eq_true, ite_false, queryRow]
      | right i =>
        simp only [Function.comp_def, Fin.append_right, rows, z, build, lookupRow, lookupKey,
          lookupTail, lookupRecordWire, Fin.addCases_left, Fin.addCases_right, Sum.elim_inl,
          Sum.elim_inr, id_eq, countInput, countState, Fin.append_left,
          Fin.rev_rev, ite_true, dictionaryRow, toLex_ofLex, Prod.mk.injEq, true_and,
          Option.some.injEq]
        exact ZMod.val_natCast_of_lt (BitString.equivFin b (fun j => y (keys i, j))).isLt
    rw [hrow, List.ofFn_fin_append]
    simp only [dict, List.map_ofFn, comp_def, List.Perm.refl]
  · have hm := Tuple.monotone_sort rows
    exact List.pairwise_ofFn.mpr fun _ _ hij => lookupRow_monotone a b (hm hij.le)
  · rw [List.map_ofFn]
    congr 1
    funext i
    change countInput b (lookupTail (sorted i)) = countInput b (fun j =>
      sort z (countPort (q := q) (m := m) (i, j)))
    exact congrArg (countInput b) (lookupTail_eq_countPort (sort z) i)

end Cslib.Circuits.Boolean

namespace Cslib

open Finset

-- The lookup scan produces counts, while the tensor network needs the product of the
-- respective table values. Each binary counter bit contributes one unary weight.
private theorem prod_lookup_count_bits {R A Q : Type*} [CommMonoid R] [Fintype A] [Fintype Q]
    {b : ℕ} (f : A → R) (address : Q → A) (count : A → BitString b)
    (hc : ∀ a, (BitString.equivFin b (count a) : ℕ) = Nat.card {i // address i = a}) :
    (∏ a : A, ∏ j : Fin b, if count a j then f a ^ (2 ^ (j : ℕ)) else 1) =
      ∏ i : Q, f (address i) := by
  classical
  calc
    _ = ∏ a : A, f a ^ Nat.card {i // address i = a} := by
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← hc a, BitString.val_equivFin_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases count a i <;> simp
    _ = ∏ a : A, ∏ _ : {i // address i = a}, f a := by
      simp only [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
    _ = _ := Fintype.prod_fiberwise' address f

end Cslib

namespace Cslib.Circuits.Frontier.Compiler

open OpenBitNetwork

open scoped Classical in
private theorem HasGraphNetwork.exists_tablePower_of_counts {R Q P : Type} [CommSemiring R]
    [Fintype Q] [Finite P] {b s : ℕ} (f : (P → Bool) → R)
    (counts : (Q × P → Bool) → ((P → Bool) × Fin b) → Bool)
    (hs : HasGraphNetwork R counts s)
    (hc : ∀ x a, (BitString.equivFin b (fun j => counts x (a, j)) : ℕ) =
      Nat.card {i : Q // (fun p => x (i, p)) = a}) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Q × P) V E), N.Trivalent ∧ N.volume ≤ 3 * s ∧
        ∀ x, N.contraction x = ∏ i : Q, f (fun p => x (i, p)) := by
  classical
  let := Fintype.ofFinite P
  obtain ⟨V, E, _, _, _, N, hN, hsize, hval⟩ := hs
  let J := (P → Bool) × Fin b
  let : DecidableEq J := Classical.decEq _
  let legs := Equiv.refl ((Q × P) ⊕ J)
  let weight (p : J) (bit : Bool) : R := if bit then f p.1 ^ (2 ^ (p.2 : ℕ)) else 1
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N.cap legs weight,
    hN.cap legs weight, (N.volume_cap_le legs weight).trans
      (hN.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hsize)), fun x => ?_⟩
  rw [contraction_cap]
  have hx (y : J → Bool) : Sum.elim x y ∘ legs.symm = Sum.elim x y := rfl
  rw [Finset.sum_eq_single (counts x)]
  · rw [hx, hval, ite_eq_left rfl, mul_one]
    calc
      _ = ∏ a : P → Bool, ∏ j : Fin b, weight (a, j) (counts x (a, j)) :=
        Fintype.prod_prod_type' (fun a j => weight (a, j) (counts x (a, j)))
      _ = _ := prod_lookup_count_bits f (fun i p => x (i, p)) (fun a j => counts x (a, j)) (hc x)
  · intro y _ hne
    rw [hx, hval, ite_eq_right hne.symm, mul_zero]
  · simp

end Cslib.Circuits.Frontier.Compiler

namespace Cslib.Circuits.Boolean

open Frontier Frontier.Compiler Frontier.OpenBitNetwork Function

private theorem highBits_surjective (a : ℕ) :
    Surjective (fun i : Fin (2 ^ a) => toLex (BitString.highBits a i)) := by
  intro x
  let i := BitString.equivFin a (ofLex x ∘ Fin.rev)
  refine ⟨i, ?_⟩
  change BitString.highBits a i = ofLex x
  funext j
  rw [BitString.highBits_apply_testBit i.isLt, ← BitString.equivFin_symm_apply]
  simp only [i, Equiv.symm_apply_apply, Function.comp_apply, Fin.rev_rev]

open scoped Classical in
/-- An exact bounded sorting graph yields the product of a weight table on a batch of
`2 ^ a` queries. The sorter sees one row per query and one dictionary row per possible key.
Each record contains the key, a dictionary flag, and an `a + 1`-bit count.
The product is an exact contraction over any commutative semiring. -/
public theorem exists_tablePower_of_sorter {R : Type} [CommSemiring R] {a s : ℕ}
    (hs : HasGraphNetwork R
      (@sortRecordBits (2 ^ (a + 1)) (a + (1 + (a + 1))) (recordLexOrder _)) s)
    (f : BitString a → R) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin (2 ^ a) × Fin a) V E), N.Trivalent ∧
        N.volume ≤ 9 * s + 2200 * (2 ^ a) * (a + 1) ∧
        ∀ x, N.contraction x = ∏ i : Fin (2 ^ a), f (fun j => x (i, j)) := by
  classical
  have hadeq : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ, Nat.mul_two]
  have hfit : 2 ^ a < 2 ^ (a + 1) := by
    rw [← hadeq]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos a)
  have hsort : HasGraphNetwork R
      (@sortRecordBits (2 ^ a + 2 ^ a) (a + (1 + (a + 1)))
        (recordLexOrder _)) s :=
    Eq.mpr (congrArg (fun n => HasGraphNetwork R
      (@sortRecordBits n (a + (1 + (a + 1)))
        (recordLexOrder _)) s) hadeq) hs
  have hc := countGraph_of_sorter hfit (fun i : Fin (2 ^ a) => toLex (BitString.highBits a i))
    (BitString.strictMono_highBits a) (highBits_surjective a) hsort
  let e := (toLex : BitString a ≃ Lex (BitString a)).prodCongr (Equiv.refl (Fin (a + 1)))
  have hb := hc.reindex (Equiv.refl _) e
  have hcount (x : Fin (2 ^ a) × Fin a → Bool) (k : BitString a) :
      (BitString.equivFin (a + 1) (fun j =>
        encodedCounts (fun i => toLex (fun j => x (i, j))) hfit (toLex k) j) : ℕ) =
        Nat.card {i : Fin (2 ^ a) // (fun j => x (i, j)) = k} := by
    simp only [encodedCounts, Equiv.apply_symm_apply]
    rw [listCount_eq_card_fiber]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun i => toLex.injective.eq_iff)
  obtain ⟨V, E, _, _, _, N, hN, hNv, hNx⟩ :=
    HasGraphNetwork.exists_tablePower_of_counts f _ hb hcount
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, ?_, hNx⟩
  apply hNv.trans
  have hcard : Nat.card (Lex (BitString a)) = 2 ^ a := by
    rw [Nat.card_congr (toLex.symm.trans (BitString.equivFin a)), Nat.card_fin]
  simp only [LookupBits, Nat.card_sum, Nat.card_prod, Nat.card_fin, hcard]
  have hp := Nat.one_le_two_pow (n := a)
  generalize 2 ^ a = n at hp ⊢
  nlinarith [Nat.zero_le (n * a)]

end Cslib.Circuits.Boolean

end
