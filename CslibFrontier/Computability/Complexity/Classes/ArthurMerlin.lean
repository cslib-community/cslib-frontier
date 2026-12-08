/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Data.BitString.List

import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The Arthur–Merlin classes MA and AM

The two-message public-coin proof systems of [Babai][Babai1985] and
[Babai and Moran][BabaiMoran1988] are defined, like `BPP` (`Cslib.Complexity.BPP`), through
deterministic polynomial-time verifiers that read their messages as one string
[Arora and Barak, Section 8.2][AroraBarak09]. Write `n` for the length of the encoded
instance `enc a`.

* In `MA` (`Cslib.Complexity.MA`) Merlin speaks first: a proof `y` of `q(n)` bits, then Arthur
  flips `p(n)` coins `r` and accepts when `V (a, y ++ r) = true`. On a member some proof is
  accepted on at least two thirds of the random strings; on a non-member every proof is rejected
  on at least two thirds of them.
* In `AM` (`Cslib.Complexity.AM`) Arthur speaks first: he sends his `p(n)` random bits `r`,
  Merlin replies with `y` of `q(n)` bits and the verifier accepts when `V (a, r ++ y) = true`. On
  a member, at least two thirds of the random strings admit an accepted reply; on a non-member at
  least two thirds of them admit none.

As in `NP`, the lengths are polynomials of `n`, the messages have exactly these lengths, and the
probabilities are counts of random strings, which are functions `Fin (p n) → Bool`. Merlin's
messages also range over functions `Fin (q n) → Bool`, so that the counted condition of `AM` is
decidable. Games with any fixed pattern of moves, and the round collapse `AM[k] = AM`, are in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games` and
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.RoundCollapse`. The characterisations
by
interactive machines are not proved.

Both classes contain `NP` (no coins) and `BPP` (no proof), and are closed under polynomial-time
many-one reductions. A reduction changes the lengths the verifier expects, so the new verifier
reads only prefixes of the proof and of the random string of the lengths it needs; the ignored
random bits multiply every count by the same power of two
(`Cslib.BitString.mul_two_pow_le_mul_card_filter_take`).
Error reduction, `MA ⊆ AM` and `MA ⊆ SBP` are in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification`, and the placements in
the second level of the polynomial hierarchy in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH`.

## Main definitions

* `Cslib.Complexity.coAM` is the class of languages whose complements belong to AM.

* `Cslib.Complexity.IsMerlinArthurVerifier`, `Cslib.Complexity.MA`.
* `Cslib.Complexity.arthurMerlinSlice`: reply-existence counting slice of an Arthur–Merlin verifier.
* `Cslib.Complexity.IsArthurMerlinVerifier`, `Cslib.Complexity.AM`, `Cslib.Complexity.PromiseAM`.

## Main results

* `Cslib.Complexity.isArthurMerlinVerifier_iff_decidesWithBoundedError`: an Arthur–Merlin verifier
  is a bounded-error decider when composed with existential quantification over Merlin's reply.
* `Cslib.Complexity.ofSet_mem_PromiseAM`: `PromiseAM` agrees with `AM` on total languages.
* `Cslib.Complexity.NP_subset_MA`, `Cslib.Complexity.BPP_subset_MA`.
* `Cslib.Complexity.union_mem_MA`: closure of `MA` under union.
* `Cslib.Complexity.mem_PromiseAM_of_polyTimeReducible`,
  `Cslib.Complexity.PolyTimeReducible.mem_MA`, `Cslib.Complexity.PolyTimeReducible.mem_AM`:
  closure under polynomial-time many-one reductions.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Merlin–Arthur -/

/-- `V` is a Merlin–Arthur verifier for `A`, with proofs of length `q` and random strings of
length `p`, both evaluated at the length of the encoded instance: on a member `a` some proof `y`
makes at least two thirds of the random strings `r` accepted, `V (a, y ++ r) = true`; on a
non-member every proof leaves at least two thirds of the random strings rejected. -/
def IsMerlinArthurVerifier (enc : α ↪ List Bool) (q p : Polynomial ℕ) (V : α × List Bool → Bool)
    (A : Set α) : Prop :=
  ∀ a, (a ∈ A → ∃ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
    (a ∉ A → ∀ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)

/-- The problems with polynomial-time Merlin–Arthur verifiers, with polynomially long proofs and
random strings, with respect to the encoding `enc` of instances [Babai][Babai1985]. -/
def MA (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ IsMerlinArthurVerifier enc q p V A}

theorem mem_MA : A ∈ MA enc ↔ ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsMerlinArthurVerifier enc q p V A :=
  Iff.rfl

/-! ### Arthur–Merlin -/

/-- Whether some reply `y` of length `q(|x.1|)` is accepted by `V` on `(x.1, x.2 ++ y)`.
This is a counting device rather than a polynomial-time verifier: it quantifies over all
`2 ^ q(|x.1|)` replies, and `DecidesWithBoundedError` carries no computability requirement. -/
def arthurMerlinSlice (enc : α ↪ List Bool) (q : Polynomial ℕ) (V : α × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  decide (∃ y : Fin (q.eval (enc x.1).length) → Bool, V (x.1, x.2 ++ List.ofFn y) = true)

/-- `V` is an Arthur–Merlin verifier for `A`, with random strings of length `p` and replies of
length `q`, both evaluated at the length of the encoded instance: on a member `a` at least two
thirds of the random strings `r` have a reply `y` with `V (a, r ++ y) = true`; on a non-member at
least two thirds of them have none. -/
def IsArthurMerlinVerifier (enc : α ↪ List Bool) (p q : Polynomial ℕ) (V : α × List Bool → Bool)
    (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ p.eval (enc a).length ≤
      3 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true).card) ∧
    (a ∉ A → 2 * 2 ^ p.eval (enc a).length ≤
      3 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∀ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = false).card)

/-- An Arthur–Merlin verifier is a bounded-error decider when composed with existential
quantification over Merlin's reply. -/
theorem isArthurMerlinVerifier_iff_decidesWithBoundedError {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    IsArthurMerlinVerifier enc p q V A ↔
      DecidesWithBoundedError enc p (arthurMerlinSlice enc q V) A := by
  simp only [IsArthurMerlinVerifier, DecidesWithBoundedError, PromiseProblem.SolvesWithBoundedError,
    BoundedErrorAt, arthurMerlinSlice, decide_eq_true_iff, decide_eq_false_iff_not, not_exists,
    Bool.not_eq_true]
  rfl

/-- The problems with polynomial-time Arthur–Merlin verifiers, with polynomially long random
strings and replies, with respect to the encoding `enc` of instances
[Babai][Babai1985], [Babai and Moran][BabaiMoran1988]. -/
def AM (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ IsArthurMerlinVerifier enc p q V A}

theorem mem_AM : A ∈ AM enc ↔ ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsArthurMerlinVerifier enc p q V A :=
  Iff.rfl

/-- Languages whose complements admit an Arthur–Merlin protocol. -/
def coAM (enc : α ↪ List Bool) : Set (Set α) := {A | Aᶜ ∈ AM enc}

/-- Promise-problem version of `AM`, matching `IsArthurMerlinVerifier` via
`PromiseProblem.SolvesWithBoundedError` on `arthurMerlinSlice`. -/
def PromiseAM (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
    PromiseProblem.SolvesWithBoundedError enc p (arthurMerlinSlice enc q V) X}

/-- A decision problem, as a total promise problem, lies in `PromiseAM` iff it lies in `AM`. -/
@[simp]
theorem ofSet_mem_PromiseAM : PromiseProblem.ofSet A ∈ PromiseAM enc ↔ A ∈ AM enc := by
  simp only [PromiseAM, AM, Set.mem_ofPred_eq, isArthurMerlinVerifier_iff_decidesWithBoundedError,
    DecidesWithBoundedError]

/-! ### `NP` and `BPP` -/

/-- With no random bits, the single random string is accepted or rejected. -/
private theorem two_mul_two_pow_le_card_filter_of_eq_zero {m : ℕ} (hm : m = 0)
    (g : (Fin m → Bool) → Prop) [DecidablePred g] (h : ∀ r, g r) :
    2 * 2 ^ m ≤ 3 * (univ.filter g).card := by
  subst hm
  rw [filter_true_of_mem fun r _ => h r]
  simp

/-- **`NP ⊆ MA`**: an `NP` verifier is a Merlin–Arthur verifier that flips no coins. -/
theorem NP_subset_MA : NP enc ⊆ MA enc := by
  rintro A ⟨p, V, hV, hA⟩
  refine ⟨p, 0, V, hV, fun a => ⟨fun ha => ?_, fun ha y => ?_⟩⟩
  · obtain ⟨w, hw, hVw⟩ := (hA a).1 ha
    refine ⟨BitString.ofList _ w, two_mul_two_pow_le_card_filter_of_eq_zero
      (Polynomial.eval_zero) _ fun r => ?_⟩
    dsimp only
    rw [BitString.ofFn_ofList hw,
      List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0), List.append_nil, hVw]
  · refine two_mul_two_pow_le_card_filter_of_eq_zero (Polynomial.eval_zero) _ fun r => ?_
    dsimp only
    rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0), List.append_nil]
    by_contra hVy
    exact ha ((hA a).2 ⟨_, List.length_ofFn, by simpa using hVy⟩)

/-- **`BPP ⊆ MA`**: a bounded-error verifier is a Merlin–Arthur verifier that reads no proof. -/
theorem BPP_subset_MA : BPP enc ⊆ MA enc := by
  rintro A ⟨p, V, hV, hA⟩
  have hnil (a : α) (y : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool) :
      List.ofFn y = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  refine ⟨0, p, V, hV, fun a => ⟨fun ha => ⟨fun _ => false, ?_⟩, fun ha y => ?_⟩⟩
  · simpa only [hnil, List.nil_append] using (hA a).1 ha
  · simpa only [hnil, List.nil_append] using (hA a).2 ha

/-! ### Closure under reductions -/

/-- Two-block form of `Cslib.Complexity.exists_truncated_verifier`: the verifier reads a prefix of
each of two consecutive blocks. -/
private theorem exists_truncated_verifier_append {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f enc encB) (p₁ p₂ : Polynomial ℕ)
    {V : β × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encB encBits) encBool) :
    ∃ (P₁ P₂ : Polynomial ℕ) (V' : α × List Bool → Bool),
      ComputableInPolyTime V' (encProd enc encBits) encBool ∧
      (∀ a, p₁.eval (encB (f a)).length ≤ P₁.eval (enc a).length) ∧
      (∀ a, p₂.eval (encB (f a)).length ≤ P₂.eval (enc a).length) ∧
      ∀ (a : α) (u : Fin (P₁.eval (enc a).length) → Bool)
        (v : Fin (P₂.eval (enc a).length) → Bool),
        V' (a, List.ofFn u ++ List.ofFn v) =
          V (f a, (List.ofFn u).take (p₁.eval (encB (f a)).length) ++
            (List.ofFn v).take (p₂.eval (encB (f a)).length)) := by
  obtain ⟨P₁, T₁, hT₁, hP₁, hT₁e⟩ := exists_truncated_verifier hf p₁ (.snd encB encBits)
  obtain ⟨P₂, T₂, hT₂, hP₂, hT₂e⟩ := exists_truncated_verifier hf p₂ (.snd encB encBits)
  have hP₁u : ComputableInPolyTime (fun a => P₁.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval P₁).comp (ComputableInPolyTime.encoding_length enc)
  refine ⟨P₁, P₂, fun x => V (f x.1, T₁ x ++ T₂ (x.1, x.2.drop (P₁.eval (enc x.1).length))),
    hV.comp ((hf.comp (.fst enc encBits)).prod (.bitsAppend hT₁
      (hT₂.comp ((ComputableInPolyTime.fst enc encBits).prod
        (.bitsDropWithInput (.snd enc encBits) (hP₁u.comp (.fst enc encBits))))))),
    hP₁, hP₂, fun a u v => ?_⟩
  simp only [hT₁e, hT₂e]
  rw [List.take_append_of_le_length (by simpa using hP₁ a), List.drop_left' List.length_ofFn]

/-- **`MA` is closed under polynomial-time reductions.** The verifier runs the verifier of the
target problem on the reduced instance, on the prefix of the proof and the prefix of the random
string of the lengths that it expects. -/
theorem PolyTimeReducible.mem_MA {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ MA encB) : A ∈ MA enc := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨q, p, V, hV, hVB⟩ := hB
  obtain ⟨Q, P, V', hV', hQe, hPe, hsplit⟩ := exists_truncated_verifier_append hf q p hV
  refine ⟨Q, P, V', hV', fun a => ?_⟩
  dsimp only [BoundedErrorAt]
  simp only [hsplit]
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := (hVB (f a)).1 ((hAB a).1 ha)
    refine ⟨BitString.ofList _ (List.ofFn y), ?_⟩
    rw [BitString.take_ofFn_ofList (hQe a)]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => V (f a, List.ofFn y ++ w) = true) hy
  · intro ha y
    have hy := (hVB (f a)).2 (fun hb => ha ((hAB a).2 hb))
      (BitString.ofList _ ((List.ofFn y).take (q.eval (encB (f a)).length)))
    rw [BitString.ofFn_ofList (by simp [hQe a])] at hy
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => V (f a, (List.ofFn y).take (q.eval (encB (f a)).length) ++ w) = false) hy

/-- **`PromiseAM` is closed under polynomial-time many-one promise reductions.** The verifier runs
the target verifier on the reduced instance, on the prefix of the random string and the prefix of
the reply of the lengths that it expects. -/
theorem mem_PromiseAM_of_polyTimeReducible {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) (hY : Y ∈ PromiseAM encB) :
    X ∈ PromiseAM encA := by
  obtain ⟨f, hf, hyes, hno⟩ := hXY
  obtain ⟨p, q, V, hV, hVY⟩ := hY
  obtain ⟨P, Q, V', hV', hPe, hQe, hsplit⟩ := exists_truncated_verifier_append hf p q hV
  refine ⟨P, Q, V', hV', fun a => ?_⟩
  have hslice_true (r : Fin (P.eval (encA a).length) → Bool) :
      arthurMerlinSlice encA Q V' (a, List.ofFn r) = true ↔
        arthurMerlinSlice encB q V
          (f a, (List.ofFn r).take (p.eval (encB (f a)).length)) = true := by
    simp only [arthurMerlinSlice, decide_eq_true_eq, hsplit]
    exact BitString.exists_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = true)
  have hslice_false (r : Fin (P.eval (encA a).length) → Bool) :
      arthurMerlinSlice encA Q V' (a, List.ofFn r) = false ↔
        arthurMerlinSlice encB q V
          (f a, (List.ofFn r).take (p.eval (encB (f a)).length)) = false := by
    simp only [arthurMerlinSlice, decide_eq_false_iff_not, not_exists, Bool.not_eq_true, hsplit]
    exact BitString.forall_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = false)
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · dsimp only [BoundedErrorAt]
    simp only [hslice_true]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => arthurMerlinSlice encB q V (f a, w) = true) ((hVY (f a)).1 (hyes ha))
  · dsimp only [BoundedErrorAt]
    simp only [hslice_false]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => arthurMerlinSlice encB q V (f a, w) = false) ((hVY (f a)).2 (hno ha))

/-- **`AM` is closed under polynomial-time reductions.** Derived from closure of `PromiseAM` under
polynomial-time promise reductions (`Cslib.Complexity.mem_PromiseAM_of_polyTimeReducible`). -/
theorem PolyTimeReducible.mem_AM {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ AM encB) : A ∈ AM enc :=
  ofSet_mem_PromiseAM.1
    (mem_PromiseAM_of_polyTimeReducible (PromiseProblem.polyTimeReducible_ofSet_iff.2 h)
      (ofSet_mem_PromiseAM.2 hB))

/-! ### Closure under union -/

private noncomputable def unionMAVerifier (enc : α ↪ List Bool)
    (q₁ p₁ q₂ p₂ : Polynomial ℕ) (V₁ V₂ : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let q := 1 + q₁ + q₂
  if !x.2.headD false then
    V₁ (x.1, (x.2.drop 1).take (q₁.eval n) ++ (x.2.drop (q.eval n)).take (p₁.eval n))
  else
    V₂ (x.1, (x.2.drop 1).take (q₂.eval n) ++ (x.2.drop (q.eval n)).take (p₂.eval n))

private theorem unionMAVerifier_pt {q₁ p₁ q₂ p₂ : Polynomial ℕ}
    {V₁ V₂ : α × List Bool → Bool}
    (hV₁ : ComputableInPolyTime V₁ (encProd enc encBits) encBool)
    (hV₂ : ComputableInPolyTime V₂ (encProd enc encBits) encBool) :
    ComputableInPolyTime (unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂)
      (encProd enc encBits) encBool := by
  open ComputableInPolyTime in
  unfold unionMAVerifier
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
  have htag : ComputableInPolyTime (fun x : α × List Bool => x.2.headD false)
      (encProd enc encBits) encBool :=
    (listHeadDWithInput (bitsToList.comp (snd enc encBits)) (const false)).of_enc_eq fun _ => rfl
  have hbranch (Vi : α × List Bool → Bool)
      (hVi : ComputableInPolyTime Vi (encProd enc encBits) encBool) (qi pi : Polynomial ℕ) :
      ComputableInPolyTime (fun x : α × List Bool =>
        Vi (x.1, (x.2.drop 1).take (qi.eval (enc x.1).length) ++
          (x.2.drop ((1 + q₁ + q₂).eval (enc x.1).length)).take (pi.eval (enc x.1).length)))
        (encProd enc encBits) encBool :=
    hVi.comp ((fst enc encBits).prod (bitsAppend
      (bitsTakeWithInput (bitsDropWithInput (snd enc encBits) (const 1)) ((unary_eval qi).comp hn))
      (bitsTakeWithInput (bitsDropWithInput (snd enc encBits) ((unary_eval (1 + q₁ + q₂)).comp hn))
        ((unary_eval pi).comp hn))))
  exact ite' (bool_not.comp htag) (hbranch V₁ hV₁ q₁ p₁) (hbranch V₂ hV₂ q₂ p₂)

private theorem unionMAVerifier_tag (enc : α ↪ List Bool) (q₁ p₁ q₂ p₂ : Polynomial ℕ)
    (V₁ V₂ : α × List Bool → Bool) (a : α)
    (y : Fin ((1 + q₁ + q₂).eval (enc a).length) → Bool)
    (r : Fin ((p₁ + p₂).eval (enc a).length) → Bool) :
    unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂ (a, List.ofFn y ++ List.ofFn r) =
      if !(List.ofFn y).headD false then
        V₁ (a, ((List.ofFn y).drop 1).take (q₁.eval (enc a).length) ++
          (List.ofFn r).take (p₁.eval (enc a).length))
      else
        V₂ (a, ((List.ofFn y).drop 1).take (q₂.eval (enc a).length) ++
          (List.ofFn r).take (p₂.eval (enc a).length)) := by
  have hq_eval :
      (1 + q₁ + q₂).eval (enc a).length =
        1 + q₁.eval (enc a).length + q₂.eval (enc a).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_one]
  have hlen_y : (List.ofFn y).length = (1 + q₁ + q₂).eval (enc a).length := List.length_ofFn
  have hhead : (List.ofFn y ++ List.ofFn r).headD false = (List.ofFn y).headD false := by
    cases h : List.ofFn y with
    | nil =>
      have h0 := congrArg List.length h
      rw [hlen_y, hq_eval, List.length_nil] at h0
      omega
    | cons _ _ => rfl
  have hdrop (m : ℕ) (hm : m ≤ (1 + q₁ + q₂).eval (enc a).length - 1) :
      ((List.ofFn y ++ List.ofFn r).drop 1).take m = ((List.ofFn y).drop 1).take m := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hlen_y]; omega)]
  dsimp only [unionMAVerifier]
  simp only [hhead, hdrop (q₁.eval (enc a).length) (by omega),
    hdrop (q₂.eval (enc a).length) (by omega), List.drop_left' hlen_y]

/-- **`MA` is closed under union**: Merlin prefixes his proof with a single branch bit selecting
`A` (`false`) or `B` (`true`), and Arthur runs the selected `MA` verifier on truncated proof and
randomness prefixes. -/
theorem union_mem_MA {B : Set α} (hA : A ∈ MA enc) (hB : B ∈ MA enc) : A ∪ B ∈ MA enc := by
  obtain ⟨q₁, p₁, V₁, hV₁, hMA₁⟩ := hA
  obtain ⟨q₂, p₂, V₂, hV₂, hMA₂⟩ := hB
  let q : Polynomial ℕ := 1 + q₁ + q₂
  let p : Polynomial ℕ := p₁ + p₂
  refine ⟨q, p, unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂, unionMAVerifier_pt hV₁ hV₂, fun a => ?_⟩
  set n := (enc a).length
  have hq_eval : q.eval n = 1 + q₁.eval n + q₂.eval n := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_one]
  have hp_eval : p.eval n = p₁.eval n + p₂.eval n := Polynomial.eval_add
  have hV_tag (y : Fin (q.eval n) → Bool) (r : Fin (p.eval n) → Bool) :
      unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂ (a, List.ofFn y ++ List.ofFn r) =
        if !(List.ofFn y).headD false then
          V₁ (a, ((List.ofFn y).drop 1).take (q₁.eval n) ++ (List.ofFn r).take (p₁.eval n))
        else
          V₂ (a, ((List.ofFn y).drop 1).take (q₂.eval n) ++ (List.ofFn r).take (p₂.eval n)) :=
    unionMAVerifier_tag enc q₁ p₁ q₂ p₂ V₁ V₂ a y r
  have hbuild_y {m : ℕ} (hm : m ≤ q.eval n - 1) (b : Bool) (u : Fin m → Bool) :
      let y : Fin (q.eval n) → Bool := BitString.ofList (q.eval n) (b :: List.ofFn u)
      (List.ofFn y).headD false = b ∧ ((List.ofFn y).drop 1).take m = List.ofFn u := by
    refine ⟨?_, ?_⟩
    · rw [BitString.ofFn_ofList_eq_take, List.cons_append,
        List.take_cons (by omega : 0 < q.eval n)]
      rfl
    · rw [BitString.ofFn_ofList_eq_take, List.cons_append,
        List.take_cons (by omega : 0 < q.eval n), List.drop_succ_cons, List.drop_zero,
        List.take_take, Nat.min_eq_left hm,
        List.take_append_of_le_length (by rw [List.length_ofFn]),
        List.take_of_length_le (by rw [List.length_ofFn])]
  have hcomp {Vi : α × List Bool → Bool} {qi pi : Polynomial ℕ} (b : Bool)
      (hqi : qi.eval n ≤ q.eval n - 1) (hpi : pi.eval n ≤ p.eval n)
      (hVb : ∀ (y : Fin (q.eval n) → Bool) (r : Fin (p.eval n) → Bool),
        (List.ofFn y).headD false = b →
        unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂ (a, List.ofFn y ++ List.ofFn r) =
          Vi (a, ((List.ofFn y).drop 1).take (qi.eval n) ++ (List.ofFn r).take (pi.eval n)))
      (u : Fin (qi.eval n) → Bool)
      (hu : 2 * 2 ^ pi.eval n ≤ 3 * (Finset.univ.filter fun r : Fin (pi.eval n) → Bool =>
        Vi (a, List.ofFn u ++ List.ofFn r) = true).card) :
      ∃ y : Fin (q.eval n) → Bool,
        2 * 2 ^ p.eval n ≤ 3 * (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          unionMAVerifier enc q₁ p₁ q₂ p₂ V₁ V₂ (a, List.ofFn y ++ List.ofFn r) = true).card := by
    obtain ⟨hyh, hyt⟩ := hbuild_y hqi b u
    refine ⟨BitString.ofList (q.eval n) (b :: List.ofFn u), ?_⟩
    simp_rw [hVb _ _ hyh, hyt]
    exact BitString.mul_two_pow_le_mul_card_filter_take hpi
      (fun w => Vi (a, List.ofFn u ++ w) = true) hu
  constructor
  · rintro (haA | haB)
    · obtain ⟨y₁, hy₁⟩ := (hMA₁ a).1 haA
      exact hcomp false (by omega) (by omega)
        (fun y r hy => by
          rw [hV_tag, hy]
          rfl) y₁ hy₁
    · obtain ⟨y₂, hy₂⟩ := (hMA₂ a).1 haB
      exact hcomp true (by omega) (by omega)
        (fun y r hy => by
          rw [hV_tag, hy]
          rfl) y₂ hy₂
  · intro ha y
    dsimp only [BoundedErrorAt]
    have hlen_y : (List.ofFn y).length = q.eval n := List.length_ofFn
    have hrej {Vi : α × List Bool → Bool} {qi pi : Polynomial ℕ}
        (hqi : qi.eval n ≤ q.eval n - 1) (hpi : pi.eval n ≤ p.eval n)
        (hbound : ∀ u : Fin (qi.eval n) → Bool,
          2 * 2 ^ pi.eval n ≤ 3 * (Finset.univ.filter fun r : Fin (pi.eval n) → Bool =>
            Vi (a, List.ofFn u ++ List.ofFn r) = false).card) :
        let yiL := ((List.ofFn y).drop 1).take (qi.eval n)
        2 * 2 ^ p.eval n ≤ 3 * (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          Vi (a, yiL ++ (List.ofFn r).take (pi.eval n)) = false).card := by
      set yiL := ((List.ofFn y).drop 1).take (qi.eval n)
      have hyi_len : yiL.length = qi.eval n := by
        rw [List.length_take, List.length_drop, hlen_y, Nat.min_eq_left hqi]
      have h0 := hbound (BitString.ofList (qi.eval n) yiL)
      rw [BitString.ofFn_ofList hyi_len] at h0
      exact BitString.mul_two_pow_le_mul_card_filter_take hpi (fun w => Vi (a, yiL ++ w) = false) h0
    cases htag : (List.ofFn y).headD false
    · simp_rw [hV_tag, htag]
      exact hrej (by omega) (by omega) (fun u => (hMA₁ a).2 (fun h => ha (Or.inl h)) u)
    · simp_rw [hV_tag, htag]
      exact hrej (by omega) (by omega) (fun u => (hMA₂ a).2 (fun h => ha (Or.inr h)) u)

end Cslib.Complexity
