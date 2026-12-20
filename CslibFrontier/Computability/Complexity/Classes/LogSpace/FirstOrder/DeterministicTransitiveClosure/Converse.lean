/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
public import CslibFrontier.Logics.FirstOrder.Ordered.DeterministicTransitiveClosure
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered.Parity
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.DeterministicTransitiveClosure
import CslibFrontier.Logics.FirstOrder.Operator.DeterministicTransitiveClosure.Tuple
import CslibFrontier.Logics.FirstOrder.Ordered.Successor

/-!
# Deterministic logarithmic space in FO(DTC)

On the library's canonically ordered finite structures, every query whose source-only encoded
language belongs to native `L` is defined by one FO(DTC) sentence.

The sentence is the acceptance sentence of the NL ⊆ FO(TC) construction
(`ConfigurationGraph.acceptanceSentence`), read with deterministic closure. A deterministic
machine has at most one successor at every register tuple, with no validity guard
(`rightUnique_registerStep_fin`): the halting tag allows only the tuple itself, and otherwise the
observed state and symbols fix the action. On such a relation the deterministic reduct is the
relation itself, so deterministic closure of `stepFormula` is its closure, and the NL proof applies
through `exists_sentence_of_decidesInSpace` with the deterministic reduct as closure transform.
For a nondeterministic machine the two readings differ: a configuration with two successors has
none in the deterministic reduct.

## Main results

* `Cslib.Complexity.ConfigurationGraph.realize_acceptanceSentence_dtc`: under deterministic
  closure, the acceptance sentence of a deterministic machine holds exactly when it accepts.
* `Cslib.Logic.FO.Ordered.DTCDefinable.of_encodedLanguage_mem_L`: L ⊆ FO(DTC).
* `Cslib.Logic.FO.Ordered.dtcDefinable_iff_encodedLanguage_mem_L`: FO(DTC) captures L, with
  the converse inclusion `DTCDefinable.encodedLanguage_mem_L`.
* `Cslib.Logic.FO.Ordered.dtcDefinable_even_card`: even cardinality of any unary input relation
  is definable by one `FO(DTC)` sentence on canonically ordered finite structures.
* `Cslib.Logic.FO.Ordered.exists_dtcDefinable_not_foDefinable`: unconditional separation
  **`FO(DTC) ⊄ FO`** on canonically ordered finite structures over a finite relational
  vocabulary.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*, Theorem 4.2][Immerman1987]:
  L is the class of queries definable in FO(DTC) on ordered structures. As for NL, an
  instantaneous description is coded by a fixed tuple of variables; for a deterministic machine
  its successor relation is functional, so its deterministic closure is its closure.
-/

public section

open FirstOrder Language Turing Cslib.Turing Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Turing.MultiTapeNTM.ConfigurationGraph

namespace Cslib.Complexity.ConfigurationGraph

variable {L : Language} {k : ℕ} {State : Type} [Fintype State] {N : ℕ} [Fact (2 ≤ N)]
  [L.Structure (Fin N)]

/-- **Deterministic closure decides acceptance of a deterministic machine**: on a universe `Fin N`
that contains the input length and every register of every reachable configuration, the
acceptance sentence read with deterministic closure holds exactly when the machine accepts. -/
theorem realize_acceptanceSentence_dtc
    {inputFormula : Option Bool → (language L).Formula (Fin 1)}
    {lengthFormula : (language L).Formula (Fin 1)} {w : List Bool}
    (hinput : ∀ s (a : Fin N), (inputFormula s).Realize ![a] ↔ inputAt w a.val = s)
    (hlen : ∀ a : Fin N, lengthFormula.Realize ![a] ↔ w.length = a.val) (hn : w.length < N)
    (tm : MultiTapeTM k Bool State)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView w) v →
      Fits N (registers v)) :
    (acceptanceSentence L inputFormula lengthFormula tm.toMultiTapeNTM).Realize (M := Fin N)
        DTC.interpretation ScopedEnv.empty Empty.elim ↔ tm.toMultiTapeNTM.Accepts w := by
  rw [DTC.interpretation_eq_closureBy]
  exact realize_acceptanceSentence_closureBy DTC.transports_deterministicReduct hinput hlen hn
    tm.toMultiTapeNTM
    (DTC.deterministicReduct_eq_self (rightUnique_registerStep_fin tm.deterministic)) hfit

end Cslib.Complexity.ConfigurationGraph

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity Cslib.Complexity.ConfigurationGraph

/-- **L ⊆ FO(DTC)** on canonically ordered structures: a query whose source-only encoded language
is decided by a native deterministic logarithmic-space machine is defined by one FO(DTC)
sentence. -/
theorem DTCDefinable.of_encodedLanguage_mem_L {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : K.encodedLanguage v ∈ Complexity.L encStructure) :
    DTCDefinable K := by
  obtain ⟨f, ⟨_, _, _, State, _, tm, htm⟩, hA⟩ := hK
  let _ := Fintype.ofFinite State
  obtain ⟨φ, -, hφ⟩ := exists_sentence_of_decidesInSpace v DTC.transports_deterministicReduct
    (htm.decidesInSpace hA) fun _ _ =>
      DTC.deterministicReduct_eq_self (rightUnique_registerStep_fin tm.deterministic)
  exact ⟨φ, hφ⟩

/-- **FO(DTC) captures L** ([Immerman1987], Theorem 4.2): a single FO(DTC) sentence defines an
ordered query exactly when its source-only language is in native deterministic logarithmic
space. -/
theorem dtcDefinable_iff_encodedLanguage_mem_L {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    DTCDefinable K ↔ K.encodedLanguage v ∈ Complexity.L encStructure :=
  ⟨fun h => h.encodedLanguage_mem_L v, DTCDefinable.of_encodedLanguage_mem_L v⟩

/-! ### Unconditional separation `FO(DTC) ⊄ FO` via unary-relation parity -/

private def unaryRelAtom {L : Language} {α : Type} (P : L.Relations 1)
    (t : (language L).Term α) : (language L).Formula α :=
  Relations.formula ((LHom.sumInl : L →ᴸ language L).onRelation P) ![t]

private theorem realize_unaryRelAtom {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (P : L.Relations 1) (t : (language L).Term α) (v : α → Fin n) :
    (unaryRelAtom P t).Realize v ↔ Language.Structure.RelMap P ![t.realize v] := by
  simp only [unaryRelAtom, Formula.realize_rel]
  have harg : (fun i : Fin 1 => ((![t] : Fin 1 → (language L).Term α) i).realize v) =
      ![t.realize v] := funext (Fin.forall_fin_one.2 rfl)
  rw [harg]
  rfl

private noncomputable def parityStepFO {L : Language} (P : L.Relations 1) :
    (language L).Formula (Empty ⊕ Fin (2 * 2)) :=
  let b : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨1, by decide⟩)
  let x' : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨2, by decide⟩)
  let b' : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨3, by decide⟩)
  let z := Ordered.zero L
  let o := Ordered.one L
  (Ordered.successor L).relabel ![Sum.inr ⟨0, by decide⟩, Sum.inr ⟨2, by decide⟩] ⊓
    (((unaryRelAtom P x') ⊓ (((b.equal z) ⊓ (b'.equal o)) ⊔ ((b.equal o) ⊓ (b'.equal z)))) ⊔
     ((unaryRelAtom P x').not ⊓ (b'.equal b)))

private def parityStepRel {L : Language} (P : L.Relations 1) (M : Structure L)
    (u v : Fin 2 → M) : Prop :=
  let z : M := ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩
  let o : M := ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩
  (v 0).val = (u 0).val + 1 ∧
    ((Language.Structure.RelMap P ![v 0] ∧ ((u 1 = z ∧ v 1 = o) ∨ (u 1 = o ∧ v 1 = z))) ∨
     (¬ Language.Structure.RelMap P ![v 0] ∧ v 1 = u 1))

private theorem realize_parityStepFO {L : Language} (P : L.Relations 1) (M : Structure L)
    (u v : Fin 2 → M) :
    (parityStepFO P).Realize (Sum.elim Empty.elim (TC.pair u v)) ↔ parityStepRel P M u v := by
  have hp0 : TC.pair u v ⟨0, by decide⟩ = u 0 := rfl
  have hp2 : TC.pair u v ⟨2, by decide⟩ = v 0 := rfl
  simp only [parityStepFO, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_relabel, Ordered.realize_successor, realize_unaryRelAtom, Term.equal,
    Term.realize_var, Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hp0, hp2]
  rfl

private theorem rightUnique_parityStepRel {L : Language} (P : L.Relations 1) (M : Structure L) :
    Relator.RightUnique (parityStepRel P M) := by
  intro u v₁ v₂ h₁ h₂
  have h0 : v₁ 0 = v₂ 0 := Fin.ext (h₁.1.trans h₂.1.symm)
  have h01 : (⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩ : M) ≠
      ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩ :=
    fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h1 : v₁ 1 = v₂ 1 := by
    rcases h₁.2 with ⟨hP1, hflip1⟩ | ⟨hnP1, heq1⟩
    · rcases h₂.2 with ⟨_, hflip2⟩ | ⟨hnP2, _⟩
      · rcases hflip1 with ⟨hu0, hv1⟩ | ⟨hu1, hv1⟩
        · rcases hflip2 with ⟨_, hv2⟩ | ⟨hu1', _⟩
          · exact hv1.trans hv2.symm
          · exact absurd (hu0.symm.trans hu1') h01
        · rcases hflip2 with ⟨hu0', _⟩ | ⟨_, hv2⟩
          · exact absurd (hu0'.symm.trans hu1) h01
          · exact hv1.trans hv2.symm
      · exact absurd (h0 ▸ hP1) hnP2
    · rcases h₂.2 with ⟨hP2, _⟩ | ⟨_, heq2⟩
      · exact absurd (h0.symm ▸ hP2) hnP1
      · exact heq1.trans heq2.symm
  exact funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

private noncomputable def prefixParityBit {L : Language} (P : L.Relations 1) (M : Structure L)
    (k : ℕ) : M :=
  letI := Classical.decPred (fun i : M => Language.Structure.RelMap P ![i])
  if Even (Finset.univ.filter fun i : M => i.val ≤ k ∧ Language.Structure.RelMap P ![i]).card then
    ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩
  else
    ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩

private theorem prefixParityBit_zero {L : Language} (P : L.Relations 1) (M : Structure L) :
    let z : M := ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩
    let o : M := ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩
    letI := Classical.dec (Language.Structure.RelMap P ![z])
    prefixParityBit P M 0 = if Language.Structure.RelMap P ![z] then o else z := by
  classical
  let z : M := ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩
  by_cases hP : Language.Structure.RelMap P ![z]
  · have hfilt :
        (Finset.univ.filter fun i : M => i.val ≤ 0 ∧ Language.Structure.RelMap P ![i]) = {z} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro hi
        exact Nat.eq_zero_of_le_zero hi.1
      · intro hi
        have hiz : i = z := Fin.ext hi
        exact ⟨Nat.le_zero.mpr hi, hiz ▸ hP⟩
    dsimp only [prefixParityBit]
    rw [hfilt, Finset.card_singleton, ite_eq_right (by decide : ¬ Even 1), ite_eq_left hP]
  · have hfilt :
        (Finset.univ.filter fun i : M => i.val ≤ 0 ∧ Language.Structure.RelMap P ![i]) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hi hPi
      have hiz : i = z := Fin.ext (Nat.eq_zero_of_le_zero hi)
      exact hP (hiz ▸ hPi)
    dsimp only [prefixParityBit]
    rw [hfilt, Finset.card_empty, ite_eq_left (by decide : Even 0), ite_eq_right hP]

private theorem parityStepRel_prefixParityBit {L : Language} (P : L.Relations 1) (M : Structure L)
    {k : ℕ} (hk : k + 1 < M.size) :
    parityStepRel P M ![⟨k, Nat.lt_of_succ_lt hk⟩, prefixParityBit P M k]
      ![⟨k + 1, hk⟩, prefixParityBit P M (k + 1)] := by
  classical
  let s := Finset.univ.filter fun i : M => i.val ≤ k ∧ Language.Structure.RelMap P ![i]
  let s' := Finset.univ.filter fun i : M => i.val ≤ k + 1 ∧ Language.Structure.RelMap P ![i]
  let x' : M := ⟨k + 1, hk⟩
  refine ⟨rfl, ?_⟩
  by_cases hP : Language.Structure.RelMap P ![x']
  · have hs' : s' = insert x' s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · rintro ⟨hi, hPi⟩
        by_cases hix : i.val = k + 1
        · exact Or.inl hix
        · exact Or.inr ⟨by omega, hPi⟩
      · rintro (hix | ⟨hi, hPi⟩)
        · have heq : i = x' := Fin.ext hix
          have hval : i.val = k + 1 := hix
          exact ⟨by omega, heq ▸ hP⟩
        · exact ⟨by omega, hPi⟩
    have hnotmem : x' ∉ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hle
      have hval : x'.val = k + 1 := rfl
      omega
    have hcard : s'.card = s.card + 1 := by
      rw [hs', Finset.card_insert_of_notMem hnotmem]
    refine Or.inl ⟨hP, ?_⟩
    simp only [Matrix.cons_val_one, prefixParityBit]
    change (if Even s.card then _ else _) = _ ∧ (if Even s'.card then _ else _) = _ ∨
      (if Even s.card then _ else _) = _ ∧ (if Even s'.card then _ else _) = _
    by_cases he : Even s.card
    · have hne : ¬ Even s'.card := by
        rw [hcard, Nat.even_add_one]
        exact not_not.mpr he
      exact Or.inl ⟨by simp only [he, ↓reduceIte], by simp only [hne, ↓reduceIte]⟩
    · have he' : Even s'.card := by
        rw [hcard]
        exact Nat.even_add_one.mpr he
      exact Or.inr ⟨by simp only [he, ↓reduceIte], by simp only [he', ↓reduceIte]⟩
  · have hs' : s' = s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hPi⟩
        have hne : i.val ≠ k + 1 := fun hix => hP (Fin.ext (show i.val = x'.val from hix) ▸ hPi)
        exact ⟨by omega, hPi⟩
      · rintro ⟨hi, hPi⟩
        exact ⟨by omega, hPi⟩
    refine Or.inr ⟨hP, ?_⟩
    simp only [Matrix.cons_val_one, prefixParityBit]
    change (if Even s'.card then _ else _) = if Even s.card then _ else _
    rw [hs']

/-- **Even cardinality of any unary input relation is `FO(DTC)`-definable** on canonically ordered
finite structures: a deterministic two-variable closure scans positions `0, 1, …, max` while
toggling a parity bit `{0, 1}` whenever `P` holds. -/
theorem dtcDefinable_even_card {L : Language} (P : L.Relations 1) :
    DTCDefinable
      {M : Structure L | Even (Nat.card {x : M // Language.Structure.RelMap P ![x]})} := by
  let tcFrom (b0 : (language L).Term Empty) : Operator.Formula (language L) TC.shape [] Empty :=
    TC.tc (.ofFO (parityStepFO P)) (TC.pair ![Ordered.zero L, b0] ![Ordered.max L, Ordered.zero L])
  let p0 : Operator.Formula (language L) TC.shape [] Empty :=
    .ofFO (unaryRelAtom P (Ordered.zero L))
  let phi : Operator.Formula (language L) TC.shape [] Empty :=
    .neg (.conj (.neg (.conj p0 (tcFrom (Ordered.one L))))
                (.neg (.conj (.neg p0) (tcFrom (Ordered.zero L)))))
  refine ⟨phi, fun M => ?_⟩
  classical
  let z : M := ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩
  let o : M := ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩
  have h01 : z ≠ o := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hstep_eq :
      DTC.deterministicReduct (fun u v : Fin 2 → M =>
        (Operator.Formula.ofFO (parityStepFO P)).Realize DTC.interpretation ScopedEnv.empty
          (Sum.elim Empty.elim (TC.pair u v))) =
        parityStepRel P M := by
    rw [show (fun u v : Fin 2 → M =>
        (Operator.Formula.ofFO (parityStepFO P)).Realize DTC.interpretation ScopedEnv.empty
          (Sum.elim Empty.elim (TC.pair u v))) = parityStepRel P M from
      funext fun u => funext fun v => propext (realize_parityStepFO P M u v),
      DTC.deterministicReduct_eq_self (rightUnique_parityStepRel P M)]
  have htc_realize (b0 : (language L).Term Empty) :
      (tcFrom b0).Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim ↔
        Relation.ReflTransGen (parityStepRel P M)
          ![z, b0.realize Empty.elim] ![M.maxElem, z] := by
    rw [DTC.realize_tc_pair, hstep_eq,
      show (fun i : Fin 2 => (![Ordered.zero L, b0] i).realize (Empty.elim : Empty → M)) =
          ![z, b0.realize Empty.elim] from
        funext (Fin.forall_fin_two.2 ⟨Fin.ext (Ordered.realize_zero_val _), rfl⟩),
      show (fun i : Fin 2 =>
          (![Ordered.max L, Ordered.zero L] i).realize (Empty.elim : Empty → M)) =
          ![M.maxElem, z] from
        funext (Fin.forall_fin_two.2 ⟨Fin.ext (Ordered.realize_max_val _),
          Fin.ext (Ordered.realize_zero_val _)⟩)]
  have hphi_iff : phi.Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim ↔
      Relation.ReflTransGen (parityStepRel P M)
        ![z, prefixParityBit P M 0] ![M.maxElem, z] := by
    simp only [phi, Operator.Formula.realize_neg, Operator.Formula.realize_conj, not_and,
      htc_realize, p0, Operator.Formula.realize_ofFO, realize_unaryRelAtom]
    rw [show (Ordered.zero L).realize (Empty.elim : Empty → M) = z from
        Fin.ext (Ordered.realize_zero_val _),
      show (Ordered.one L).realize (Empty.elim : Empty → M) = o from
        Fin.ext (Ordered.realize_one_val _),
      prefixParityBit_zero]
    by_cases hP : Language.Structure.RelMap P ![z]
    · rw [ite_eq_left hP]
      simp only [hP]
      tauto
    · rw [ite_eq_right hP]
      simp only [hP]
      tauto
  have hreach_all : ∀ k (hk : k < M.size),
      Relation.ReflTransGen (parityStepRel P M)
        ![z, prefixParityBit P M 0] ![⟨k, hk⟩, prefixParityBit P M k] := by
    intro k hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact (ih (Nat.lt_of_succ_lt hk)).tail (parityStepRel_prefixParityBit P M hk)
  have hreach_unique : ∀ v : Fin 2 → M,
      Relation.ReflTransGen (parityStepRel P M) ![z, prefixParityBit P M 0] v →
      v 1 = prefixParityBit P M (v 0).val := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail w w' _ hstep ih =>
      have hw_eq : w = ![⟨(w 0).val, (w 0).isLt⟩, prefixParityBit P M (w 0).val] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, ih⟩)
      have hdet := rightUnique_parityStepRel P M (hw_eq ▸ hstep)
        (parityStepRel_prefixParityBit P M (hstep.1 ▸ (w' 0).isLt))
      rw [hstep.1]
      exact congrFun hdet 1
  have hcard_eq : Nat.card {x : M // Language.Structure.RelMap P ![x]} =
      (Finset.univ.filter fun i : M =>
        i.val ≤ M.size - 1 ∧ Language.Structure.RelMap P ![i]).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨Nat.le_sub_one_of_lt i.isLt, h⟩, And.right⟩
  rw [hphi_iff]
  change Even (Nat.card {x : M // Language.Structure.RelMap P ![x]}) ↔ _
  rw [hcard_eq]
  refine ⟨fun heven => ?_, fun hreach => ?_⟩
  · have hbit : prefixParityBit P M (M.size - 1) = z := ite_eq_left heven
    simpa only [Structure.maxElem, hbit] using hreach_all (M.size - 1) M.maxElem.isLt
  · have hbit := hreach_unique ![M.maxElem, z] hreach
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbit
    exact by_contra fun hodd => h01 (hbit.trans (ite_eq_right hodd))

private def parityUnaryLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

private instance : parityUnaryLang.IsRelational := fun _ => ⟨PEmpty.elim⟩

private noncomputable def parityUnaryVocab : Vocabulary parityUnaryLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, ()⟩
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun ⟨r, rel⟩ => by
        cases r with
        | zero => exact PEmpty.elim rel
        | succ r =>
          cases r with
          | zero =>
            cases rel
            rfl
          | succ r => exact PEmpty.elim rel }

/-- **Unconditional ordered `FO(DTC) ⊄ FO` separation**: there exist a finite relational language
`L` (equipped with an explicit vocabulary `Vocabulary L`) and an ordered query `K` — even
cardinality of a unary input relation — that is definable in `FO(DTC)`
(`Cslib.Logic.FO.Ordered.dtcDefinable_even_card`) yet not definable in canonical ordered
first-order logic (`Cslib.Circuits.Boolean.ModelChecking.Ordered.not_definable_even_card`). -/
theorem exists_dtcDefinable_not_foDefinable :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Vocabulary L) (K : Query L),
      DTCDefinable K ∧ ¬ Ordered.Definable K := by
  let _ : Finite (Σ l, parityUnaryLang.Relations l) :=
    Finite.of_equiv (Fin parityUnaryVocab.count) parityUnaryVocab.symbol
  let P : parityUnaryLang.Relations 1 := ()
  exact ⟨parityUnaryLang, inferInstance, parityUnaryVocab,
    {M : Structure parityUnaryLang |
      Even (Nat.card {x : M // Language.Structure.RelMap (L := parityUnaryLang) P ![x]})},
    dtcDefinable_even_card (L := parityUnaryLang) P,
    Cslib.Circuits.Boolean.ModelChecking.Ordered.not_definable_even_card
      (L := parityUnaryLang) P⟩

end Cslib.Logic.FO.Ordered
