/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.PolynomialTimeEnumeration
public import CslibFrontier.Logics.BoundedArithmetic.UnarySearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases

/-!
# Sazonov's countermodel to exponentiation

Theorem 3.8 of [Sazonov1980] concerns the universal theory of finite words. This is a
one-sorted theory. Unary numbers are words of the form `encUnary n`. The language here allows
even arbitrary additional relation symbols, since taking a substructure requires closure only
under functions. Forgetting those additional relations gives the polynomial-time vocabulary.

In an ultrapower of the standard words, keep precisely the classes represented by polynomial-time
functions of one unary input. Closure follows by composition. Every such representative has a
polynomial-time unary index in any sequence with the reindexing property, and its length is
eventually less than two raised to the length of the generating unary input. This polynomial-time
ultrapower construction (cf. [BydzovskyMuller2020]) replaces the cut of indices in the source.
We use just the unary reindexing property (2.2.2) and rule out even the non-strict length
bound. An extra bit on the output also converts that bound to a strict one.

## Main definitions

* `universalTheory` consists of every universal sentence true of the standard words.
* `det ξ` asserts that every word has a unary index in `ξ`.
* `exp` asserts the existence of exponentially long words.
* `clockedSearch W` asks for a program and an exponent working on all inputs in the model.

## Main results

* `not_models_exp` gives semantic non-entailment for each sequence with unary reindexing.
  `isUnaryOptimalSequence_enumeration` supplies a concrete sequence.
* `standard_clockedSearch_iff` identifies the sentence on finite words with the existence
  of a polynomial-time function returning a witness on every positive instance.
* `not_models_not_clockedSearch` applies this model to verified search with a binary exponent.
  For each polynomial-time witness relation one deterministic machine meets the deadline
  on every input with an internal witness. This application uses no totality axiom.
  The exponent is the class of the binary representations of the unary input lengths.

## References

* [J. Bydžovský, M. Müller, *Polynomial time ultrapowers and the consistency of circuit lower
  bounds*][BydzovskyMuller2020].
* [V. Yu. Sazonov, *A logical approach to the problem “P = NP?”*][Sazonov1980],
  Theorem 3.8 and Remark 3.9, p. 568. See also the correction in [Sazonov1981], p. 490.
-/

public section

namespace Cslib.Logic.BoundedArithmetic.Sazonov

open _root_.Turing.MultiTapeTM Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- Finite-arity polynomial-time word functions and an unrestricted relational expansion. -/
abbrev language : Language where
  Functions n := {f : (Fin n → List Bool) → List Bool //
    ComputableInPolyTime f (encFinFn n encBits) encBits}
  Relations n := (Fin n → List Bool) → Prop

/-- Interpret each symbol by its defining operation or relation on binary words. -/
instance : language.Structure (List Bool) where
  funMap f := f.val
  RelMap r := r

/-- The full true universal theory of words in the expanded language. -/
@[expose] def universalTheory : language.Theory :=
  {φ | φ.IsUniversal ∧ List Bool ⊨ φ}

instance : universalTheory.IsUniversal := ⟨fun _ h => h.1⟩

/-- The sentence `∀ x, ∃ y, R x y` for a binary word relation. -/
@[expose] def forallExists (R : List Bool → List Bool → Prop) : language.Sentence :=
  let r : language.Relations 2 := fun a => R (a 0) (a 1)
  .all (.ex (r.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1))))

/-- Every word is the output at a unary position of the given sequence. -/
@[expose] def det (ξ : ℕ → List Bool) : language.Sentence :=
  forallExists fun x y => y = encUnary y.length ∧ ξ y.length = x

/-- Exponentiation in the sense of word lengths. -/
@[expose] def exp : language.Sentence :=
  forallExists fun x y => 2 ^ x.length ≤ y.length

private abbrev Seq := {f : ℕ → List Bool // ComputableInPolyTime f encUnary encBits}

private abbrev Power := (hyperfilter ℕ : Filter ℕ).Product (fun _ => List Bool)

private noncomputable def liftSeq (g : Seq) : Power := (g.val : Power)

private noncomputable def hull : language.Substructure Power where
  carrier := Set.range liftSeq
  fun_mem := by
    intro n f v hv
    choose g hg using hv
    let args := fun m i => (g i).val m
    have ha := ComputableInPolyTime.finFn (values := args) (fun i => (g i).property)
    refine ⟨⟨_, f.property.comp ha⟩, ?_⟩
    rw [← funext hg]
    exact (Ultraproduct.funMap_cast (M := fun _ : ℕ => List Bool)
      (u := hyperfilter ℕ) (L := language) f (fun i => (g i).val)).symm

private noncomputable def mk : Seq → hull := Set.rangeFactorization liftSeq

private theorem mk_surjective : Function.Surjective mk :=
  Set.rangeFactorization_surjective (f := liftSeq)

private def seed : Seq := ⟨encUnary, .of_eq fun _ => rfl⟩

private instance : Nonempty hull := ⟨mk seed⟩

private instance : hull ⊨ universalTheory :=
  have : Power ⊨ universalTheory := universalTheory.model_iff.mpr fun φ hφ =>
    (Ultraproduct.sentence_realize (M := fun _ : ℕ => List Bool) (u := hyperfilter ℕ) φ).mpr
      (Eventually.of_forall fun _ => hφ.2)
  inferInstance

private theorem rel_mk {n : ℕ} (R : language.Relations n) (v : Fin n → Seq) :
    RelMap R (fun i => mk (v i)) ↔ ∀ᶠ m in hyperfilter ℕ, R (fun i => (v i).val m) :=
  relMap_quotient_mk' ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => List Bool))
    R (fun i => (v i).val)

private theorem rel_pair (R : List Bool → List Bool → Prop) (f g : Seq) :
    RelMap (L := language) (fun a : Fin 2 → List Bool => R (a 0) (a 1)) ![mk f, mk g] ↔
      ∀ᶠ m in hyperfilter ℕ, R (f.val m) (g.val m) := by
  have h : ![mk f, mk g] = fun i => mk (![f, g] i) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact rel_mk (n := 2) (fun a => R (a 0) (a 1)) ![f, g]

private theorem realize_forallExists (R : List Bool → List Bool → Prop) :
    hull ⊨ forallExists R ↔ ∀ f : Seq, ∃ g : Seq,
      ∀ᶠ m in hyperfilter ℕ, R (f.val m) (g.val m) := by
  simp only [forallExists, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  rw [mk_surjective.forall]
  refine forall_congr' fun f => ?_
  rw [mk_surjective.exists]
  refine exists_congr fun g => ?_
  exact rel_pair R f g

private theorem models_det {ξ : ℕ → List Bool} (hξ : IsUnaryOptimalSequence ξ) :
    hull ⊨ det ξ := by
  apply (realize_forallExists _).mpr
  intro f
  obtain ⟨q, hq, heq⟩ := hξ.reindex f.property
  refine ⟨⟨_, seed.property.comp hq⟩, Eventually.of_forall fun m => ?_⟩
  change encUnary (q m) = encUnary (encUnary (q m)).length ∧ ξ (encUnary (q m)).length = f.val m
  simp [heq]

private theorem length_lt_exp (g : Seq) :
    ∀ᶠ m in hyperfilter ℕ, (g.val m).length < 2 ^ m := by
  have hb : PolyBounded (fun n : ℕ => n) (fun n => (g.val n).length) := by
    simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
      g.property.polyBounded_length
  exact hb.polynomiallyBounded.eventually_lt_two_pow.filter_mono Nat.hyperfilter_le_atTop

/-- **Sazonov's Theorem 3.8** [Sazonov1980, p. 568], in semantic form. Even with a unary
index for every word, the true universal theory does not entail exponentiation. -/
theorem not_models_exp {ξ : ℕ → List Bool} (hξ : IsUnaryOptimalSequence ξ) :
    ¬ (insert (det ξ) universalTheory ⊨ᵇ exp) := by
  intro h
  have : hull ⊨ insert (det ξ) universalTheory :=
    Theory.model_insert_iff.mpr ⟨models_det hξ, inferInstance⟩
  obtain ⟨g, hg⟩ := (realize_forallExists _).mp (h.realize_sentence hull) seed
  obtain ⟨m, hge, hlt⟩ := (hg.and (length_lt_exp g)).exists
  exact hlt.not_ge (by simpa [seed] using hge)

/-! ## A clock with an internal exponent -/

open Cslib.Kolmogorov.DescriptionMethod Cslib.Complexity
open Cslib.Encoding (delimit)

/-- A unary time allowance bounded by a power of the input length, and the output of the
machine described by `e` within that many steps. The exponent is a binary word. -/
@[expose] def clockedRun (e k x t w : List Bool) : Prop :=
  t = encUnary t.length ∧ t.length ≤ (x.length + 2) ^ ofBits k ∧
    universalTMRunFor (delimit e ++ x) t.length = some w

/-- The sentence `∃ e k, ∀ x, (∃ w, W(x,w)) ↔ ∃ t w, Run(e,k,x,t,w) ∧ W(x,w)`.
The machine has only `x` as input. An accepted computation must return a verified witness.
Both quantifiers over machine and exponent are *inside* the object language. -/
def clockedSearch (W : Set (List Bool × List Bool)) : language.Sentence :=
  let R : language.Relations 2 := fun a => (a 0, a 1) ∈ W
  let run : language.Relations 5 := fun a => clockedRun (a 0) (a 1) (a 2) (a 3) (a 4)
  let witness : language.BoundedFormula Empty 4 :=
    R.boundedFormula₂ (.var (.inr 2)) (.var (.inr 3))
  let accepts : language.BoundedFormula Empty 5 :=
    run.boundedFormula (fun i => .var (.inr i)) ⊓
      R.boundedFormula₂ (.var (.inr 2)) (.var (.inr 4))
  .ex (.ex (.all (witness.ex.iff accepts.ex.ex)))

/-- Read the object-language quantifiers in any structure. In particular the two witnesses
on the right are elements of that structure, even for a nonstandard exponent. -/
theorem realize_clockedSearch (M : Type*) [language.Structure M]
    (W : Set (List Bool × List Bool)) :
    M ⊨ clockedSearch W ↔
      let R : language.Relations 2 := fun a => (a 0, a 1) ∈ W
      let run : language.Relations 5 := fun a => clockedRun (a 0) (a 1) (a 2) (a 3) (a 4)
      ∃ e k : M, ∀ x : M, (∃ w : M, RelMap R ![x, w]) ↔
        ∃ t w : M, RelMap run ![e, k, x, t, w] ∧ RelMap R ![x, w] := by
  have h (e k x t w : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M)
        e) k) x) t) w = ![e, k, x, t, w] := by
    funext i
    fin_cases i <;> rfl
  simp only [clockedSearch, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr, h]
  rfl

open _root_.Turing.MultiTapeTM.Universal

/-- Over ordinary finite words, a clocked search program is equivalent to a polynomial-time
function correct on every instance with a witness. The forward implication simulates the
program for the entire fixed polynomial clock. The converse absorbs the machine's constant
factor into the exponent, also at input length zero. -/
theorem standard_clockedSearch_iff (W : Set (List Bool × List Bool)) :
    List Bool ⊨ clockedSearch W ↔ ∃ f, ComputableInPolyTime f encBits encBits ∧
      ∀ x y, (x, y) ∈ W → (x, f x) ∈ W := by
  rw [realize_clockedSearch]
  change (∃ e k : List Bool, ∀ x, (∃ w, (x, w) ∈ W) ↔
    ∃ t w, clockedRun e k x t w ∧ (x, w) ∈ W) ↔ _
  constructor
  · rintro ⟨e, k, h⟩
    let deadline := fun x : List Bool => (x.length + 2) ^ ofBits k
    have ht : ComputableInPolyTime deadline encBits encUnary := by polytime [deadline]
    have hp := computableInPolyTime_universalTMRunFor.comp
      (((ComputableInPolyTime.const (delimit e)).bitsAppend .id').prod ht)
    refine ⟨_, hp.optionGetDWithInput (.const []), fun x y hxy => ?_⟩
    obtain ⟨t, w, ⟨_, hle, hr⟩, hw⟩ := (h x).mp ⟨y, hxy⟩
    have hrun : universalTMRunFor (delimit e ++ x) (deadline x) = some w :=
      universalTMRunFor_mono _ hle hr
    change (x, (universalTMRunFor (delimit e ++ x) (deadline x)).getD []) ∈ W
    rw [hrun]
    exact hw
  · rintro ⟨f, ⟨T, S, hT, _, n, State, hfin, tm, htm⟩, hf⟩
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hT
    let := Fintype.ofFinite State
    let eS := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
    refine ⟨eDesc (desc eS eBit tm), (c + d).bits, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy⟩
      refine ⟨encUnary (T x.length), f x, ?_, hf x y hy⟩
      have hrun : tm.runFor x (T x.length) = some (f x) :=
        mem_ofMultiTapeTM_runFor_iff.mpr ⟨(htm x).2.1, (htm x).1⟩
      simp only [clockedRun, encUnary_apply, List.length_replicate, ofBits_bits,
        universalTMRunFor_delimit_eDesc_append, hrun, true_and, and_true, pow_add]
      exact (hcd _).trans (Nat.mul_le_mul
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c))
        (Nat.pow_le_pow_left (by omega) d))
    · rintro ⟨t, w, _, hw⟩
      exact ⟨w, hw⟩

private theorem realize_run (e k x t w : Seq) :
    RelMap (L := language) (fun a : Fin 5 → List Bool =>
      clockedRun (a 0) (a 1) (a 2) (a 3) (a 4)) ![mk e, mk k, mk x, mk t, mk w] ↔
    ∀ᶠ m in hyperfilter ℕ, clockedRun (e.val m) (k.val m) (x.val m) (t.val m) (w.val m) := by
  have h : ![mk e, mk k, mk x, mk t, mk w] = fun i => mk (![e, k, x, t, w] i) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact rel_mk (n := 5) (fun a => clockedRun (a 0) (a 1) (a 2) (a 3) (a 4)) ![e, k, x, t, w]

private theorem models_clockedSearch_of_runs {W : Set (List Bool × List Bool)} (e k : Seq)
    (h : ∀ x y : Seq, (∀ᶠ m in hyperfilter ℕ, (x.val m, y.val m) ∈ W) →
      ∃ t w : Seq, ∀ᶠ m in hyperfilter ℕ,
        clockedRun (e.val m) (k.val m) (x.val m) (t.val m) (w.val m) ∧ (x.val m, w.val m) ∈ W) :
    hull ⊨ clockedSearch W := by
  apply (realize_clockedSearch hull W).mpr
  refine ⟨mk e, mk k, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective a
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := mk_surjective b
    obtain ⟨t, w, hw⟩ := h x y ((rel_pair (fun a b => (a, b) ∈ W) x y).mp hb)
    exact ⟨mk t, mk w, (realize_run e k x t w).mpr (hw.mono fun _ hm => hm.1),
      (rel_pair (fun a b => (a, b) ∈ W) x w).mpr (hw.mono fun _ hm => hm.2)⟩
  · rintro ⟨t, w, _, hw⟩
    exact ⟨w, hw⟩

private def exponent : Seq :=
  ⟨Nat.bits, ComputableInPolyTime.natBits.comp .unary_to_binary⟩

private theorem models_clockedSearch {W : Set (List Bool × List Bool)}
    (hW : W ∈ P (encProd encBits encBits)) : hull ⊨ clockedSearch W := by
  have hξ := isUnaryOptimalSequence_enumeration
  obtain ⟨e, c, d, he⟩ := exists_unary_search_program hξ.computable hW
  apply models_clockedSearch_of_runs ⟨_, .const e⟩ exponent
  intro x y hy
  obtain ⟨q, hq, heq⟩ := hξ.reindex y.property
  let time (m : ℕ) := c * (q m + (x.val m).length + 1) ^ d
  have ht : ComputableInPolyTime time encUnary encUnary := by
    have hx := x.property
    polytime [time]
  let t : Seq := ⟨_, seed.property.comp ht⟩
  have hout := computableInPolyTime_universalTMRunFor.comp
    (((ComputableInPolyTime.const (delimit e)).bitsAppend x.property).prod ht)
  let w : Seq := ⟨_, hout.optionGetDWithInput (.const [])⟩
  refine ⟨t, w, ?_⟩
  filter_upwards [hy, length_lt_exp t] with m hm hlt
  obtain ⟨z, hz, hWz⟩ := he (x.val m) (q m) (by rwa [heq])
  have hw : w.val m = z := by
    change (universalTMRunFor (delimit e ++ x.val m) (time m)).getD [] = z
    rw [show universalTMRunFor (delimit e ++ x.val m) (time m) = some z from hz]
    rfl
  rw [hw]
  have hlen : (t.val m).length = time m := by
    change (encUnary (time m)).length = time m
    simp
  refine ⟨⟨?_, ?_, ?_⟩, hWz⟩
  · rw [hlen]
    rfl
  · change (t.val m).length ≤ ((x.val m).length + 2) ^ ofBits m.bits
    rw [ofBits_bits]
    exact hlt.le.trans (Nat.pow_le_pow_left (by omega) _)
  · rw [hlen]
    exact hz

/-- No true universal theory of these word operations can rule out a single deterministic
witness finder for a polynomial-time relation with an internally quantified exponent.
This is an application of the countermodel, with acceptance by deadline and no requirement
to halt on negative instances. -/
theorem not_models_not_clockedSearch {W : Set (List Bool × List Bool)}
    (hW : W ∈ P (encProd encBits encBits)) :
    ¬ (universalTheory ⊨ᵇ (clockedSearch W).not) := by
  intro h
  exact (Sentence.realize_not hull).mp (h.realize_sentence hull) (models_clockedSearch hW)

end Cslib.Logic.BoundedArithmetic.Sazonov
