/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLineNormalization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Tactic.PolyTime

/-!
# Unique End of Potential Line (`UEOPL`)

This module formalizes the total search complexity class `UEOPL` (*Unique End of Potential Line*)
of [Fearnley, Gordon, Mehta and Savani][FearnleyGordonMehtaSavani2020] (Section 2, Definition 12,
`\label{def:UEOPL}` in `arXiv:1811.03841v1`), built directly on the multi-tape Turing-machine and
Boolean-circuit complexity hierarchy of `Cslib.Complexity` (`FNP`, `TFNP`, `PLS`, `PPAD`, `EOPL`,
`SOPL`, `SearchReducible`, and `SearchComplete`).

An instance on vertex space `{0, 1} ^ n` is given by predecessor and successor maps
`P, S : {0, 1} ^ n → {0, 1} ^ n` and a potential (odometer) `V : {0, 1} ^ n → {0, …, 2 ^ m - 1}`
satisfying the source promise `P (0 ^ n) = 0 ^ n ≠ S (0 ^ n)` and `V (0 ^ n) = 0`
(`Cslib.Complexity.PromisedPotentialLine`). The four solution types of *UniqueEOPL* are:

* **(U1)** a vertex `x ∈ {0, 1} ^ n` with `P (S x) ≠ x` (end of the line);
* **(UV1)** a vertex `x ∈ {0, 1} ^ n` with `x ≠ S x`, `P (S x) = x`, and `V (S x) ≤ V x`
  (failure of strict potential increase);
* **(UV2)** a vertex `x ∈ {0, 1} ^ n` with `S (P x) ≠ x` and `x ≠ 0 ^ n` (start of a second line);
* **(UV3)** two vertices `x, y ∈ {0, 1} ^ n` with `x ≠ y`, `x ≠ S x`, `y ≠ S y`, and either
  `V x = V y` or `V x < V y < V (S x)` (potential collision or potential-interval intrusion
  witnessing two distinct active lines).

## Source → Lean mapping

* **Solution encoding**: single-vertex solutions `(U1)/(UV1)/(UV2)` are encoded as `false :: x` of
  length `n + 1`, and two-vertex solutions `(UV3)` are encoded as `true :: (x ++ y)` of length
  `2 * n + 1`.
* **Uniform vs. promised vs. circuit presentations**: following `EOPL`, `UEOPL` is defined via
  uniform polynomial-time width-preserving families under the totalized relation
  `uniqueEOPLViolationRel` (accepting `false :: 0 ^ n` if `PromisedPotentialLine` fails), and shown
  equivalent both to the unconditionally promised `(n + 1)`-bit presentation
  (`mem_UEOPL_iff_promised`) and to polynomial-time search reducibility to the canonical
  Boolean-circuit problem `UniqueEOPL` (`UniqueEOPL_searchComplete`,
  `mem_UEOPL_iff_searchReducible_UniqueEOPL`).
* **Inclusions**: proves `UEOPL ⊆ EOPL`, `UEOPL ⊆ PLS ∩ PPAD`, and `UEOPL ⊆ TFNP`
  ([FearnleyGordonMehtaSavani2020]; together with `EOPL = PLS ∩ PPAD` of [GoosEtAl2022]).

## Main definitions

* `Cslib.Complexity.IsUniqueEOPLSolU1`, `Cslib.Complexity.IsUniqueEOPLSolUV1`,
  `Cslib.Complexity.IsUniqueEOPLSolUV2`, `Cslib.Complexity.IsUniqueEOPLSolUV3`: the four solution
  predicates `(U1)`, `(UV1)`, `(UV2)`, `(UV3)` of *UniqueEOPL*.
* `Cslib.Complexity.uniqueEOPLPromisedRel`, `Cslib.Complexity.uniqueEOPLViolationRel`: promised
  and totalized *UniqueEOPL* search relations for uniform families.
* `Cslib.Complexity.UEOPL`: the complexity class of `FNP` search problems polynomial-time
  search-reducible to *UniqueEOPL*.
* `Cslib.Complexity.UniqueEOPLInstance`, `Cslib.Complexity.encUniqueEOPL`,
  `Cslib.Complexity.UniqueEOPL`: the canonical Boolean-circuit-presented *UniqueEOPL* total search
  problem.

## Main results

* `Cslib.Complexity.isTotalSearch_uniqueEOPLPromisedRel`,
  `Cslib.Complexity.isTotalSearch_uniqueEOPLViolationRel`: totality of *UniqueEOPL*.
* `Cslib.Complexity.SearchReducible.mem_UEOPL`: closure of `UEOPL` under `SearchReducible`.
* `Cslib.Complexity.UEOPL_subset_EOPL`, `Cslib.Complexity.UEOPL_subset_PLS_inter_PPAD`,
  `Cslib.Complexity.UEOPL_subset_TFNP`: inclusions of `UEOPL` into `EOPL`, `PLS ∩ PPAD`, and
  `TFNP`.
* `Cslib.Complexity.mem_UEOPL_iff_promised`: equivalence with unconditionally promised families.
* `Cslib.Complexity.UniqueEOPL_mem_UEOPL`, `Cslib.Complexity.UniqueEOPL_searchComplete`,
  `Cslib.Complexity.mem_UEOPL_iff_searchReducible_UniqueEOPL`: `UEOPL`-completeness of canonical
  Boolean-circuit `UniqueEOPL`.

## References

* [J. Fearnley, S. Gordon, R. Mehta, R. Savani, *Unique End of Potential
  Line*][FearnleyGordonMehtaSavani2020]
* [M. Göös, A. Hollender, S. Jain, G. Maystre, W. Pires, R. Robere, R. Tao, *Further Collapses in
  TFNP*][GoosEtAl2022]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Solution predicates and totality -/

section SolutionPredicates

variable {α : Type}

/-- Solution type **(U1)** of *UniqueEOPL*: a point `x` with `P (a, S (a, x)) ≠ x` (an end of
the line). -/
@[expose] def IsUniqueEOPLSolU1 (P S : α × List Bool → List Bool) (a : α) (x : List Bool) : Prop :=
  P (a, S (a, x)) ≠ x

/-- Solution type **(UV1)** of *UniqueEOPL*: an active edge `x → S (a, x)` (`x ≠ S (a, x)` and
`P (a, S (a, x)) = x`) along which the potential `V` fails to strictly increase. -/
@[expose] def IsUniqueEOPLSolUV1 (P S : α × List Bool → List Bool) (V : α × List Bool → ℕ)
    (a : α) (x : List Bool) : Prop :=
  x ≠ S (a, x) ∧ P (a, S (a, x)) = x ∧ V (a, S (a, x)) ≤ V (a, x)

/-- Solution type **(UV2)** of *UniqueEOPL*: a point `x ≠ 0 ^ n` with `S (a, P (a, x)) ≠ x`
(start of a line distinct from the canonical line at `0 ^ n`). -/
@[expose] def IsUniqueEOPLSolUV2 (n : α → ℕ) (P S : α × List Bool → List Bool)
    (a : α) (x : List Bool) : Prop :=
  S (a, P (a, x)) ≠ x ∧ x ≠ zeroVertex (n a)

/-- Solution type **(UV3)** of *UniqueEOPL*: two distinct non-fixed points `x ≠ y`
(`x ≠ S (a, x)` and `y ≠ S (a, y)`) that either share the same potential `V (a, x) = V (a, y)` or
satisfy `V (a, x) < V (a, y) < V (a, S (a, x))`. -/
@[expose] def IsUniqueEOPLSolUV3 (S : α × List Bool → List Bool) (V : α × List Bool → ℕ)
    (a : α) (x y : List Bool) : Prop :=
  x ≠ y ∧ x ≠ S (a, x) ∧ y ≠ S (a, y) ∧
    (V (a, x) = V (a, y) ∨ (V (a, x) < V (a, y) ∧ V (a, y) < V (a, S (a, x))))

instance instDecidableIsUniqueEOPLSolU1 (P S : α × List Bool → List Bool)
    (a : α) (x : List Bool) : Decidable (IsUniqueEOPLSolU1 P S a x) :=
  inferInstanceAs (Decidable (P (a, S (a, x)) ≠ x))

instance instDecidableIsUniqueEOPLSolUV1 (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (a : α) (x : List Bool) : Decidable (IsUniqueEOPLSolUV1 P S V a x) :=
  inferInstanceAs (Decidable (x ≠ S (a, x) ∧ P (a, S (a, x)) = x ∧ V (a, S (a, x)) ≤ V (a, x)))

instance instDecidableIsUniqueEOPLSolUV2 (n : α → ℕ)
    (P S : α × List Bool → List Bool) (a : α) (x : List Bool) :
    Decidable (IsUniqueEOPLSolUV2 n P S a x) :=
  inferInstanceAs (Decidable (S (a, P (a, x)) ≠ x ∧ x ≠ zeroVertex (n a)))

instance instDecidableIsUniqueEOPLSolUV3 (S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (a : α) (x y : List Bool) :
    Decidable (IsUniqueEOPLSolUV3 S V a x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ x ≠ S (a, x) ∧ y ≠ S (a, y) ∧
    (V (a, x) = V (a, y) ∨ (V (a, x) < V (a, y) ∧ V (a, y) < V (a, S (a, x))))))

/-- Promised *UniqueEOPL* search relation: a solution `w` is either `false :: x` for
`x ∈ {0, 1} ^ (n a)` satisfying `(U1)`, `(UV1)`, or `(UV2)`, or `true :: (x ++ y)` for
`x, y ∈ {0, 1} ^ (n a)` satisfying `(UV3)`. -/
@[expose] def uniqueEOPLPromisedRel (n : α → ℕ) (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (a : α) (w : List Bool) : Prop :=
  (∃ x, w = false :: x ∧ x.length = n a ∧
    (IsUniqueEOPLSolU1 P S a x ∨ IsUniqueEOPLSolUV1 P S V a x ∨
      IsUniqueEOPLSolUV2 n P S a x)) ∨
  (∃ x y, w = true :: (x ++ y) ∧ x.length = n a ∧ y.length = n a ∧
    IsUniqueEOPLSolUV3 S V a x y)

/-- Totalized *UniqueEOPL* search relation: accepts all `uniqueEOPLPromisedRel` solutions and also
accepts the fallback witness `false :: 0 ^ (n a)` whenever `PromisedPotentialLine n P S V a`
fails. -/
@[expose] def uniqueEOPLViolationRel (n : α → ℕ) (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (a : α) (w : List Bool) : Prop :=
  (w = false :: zeroVertex (n a) ∧ ¬PromisedPotentialLine n P S V a) ∨
    uniqueEOPLPromisedRel n P S V a w

/-- Computable Boolean decider for `uniqueEOPLPromisedRel`. -/
private def checkUniqueEOPLPromised (n : α → ℕ) (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (p : α × List Bool) : Bool :=
  !p.2.isEmpty &&
    if p.2.headD false then
      let x := p.2.tail.take (n p.1)
      let y := p.2.tail.drop (n p.1)
      decide (p.2.tail.length = 2 * n p.1) &&
        decide (x ≠ y) && decide (x ≠ S (p.1, x)) && decide (y ≠ S (p.1, y)) &&
        (decide (V (p.1, x) = V (p.1, y)) ||
          (decide (V (p.1, x) < V (p.1, y)) && decide (V (p.1, y) < V (p.1, S (p.1, x)))))
    else
      let x := p.2.tail
      decide (x.length = n p.1) &&
        (decide (P (p.1, S (p.1, x)) ≠ x) ||
          (decide (x ≠ S (p.1, x)) && decide (P (p.1, S (p.1, x)) = x) &&
            decide (V (p.1, S (p.1, x)) ≤ V (p.1, x))) ||
          (decide (S (p.1, P (p.1, x)) ≠ x) && decide (x ≠ zeroVertex (n p.1))))

/-- Computable Boolean decider for `PromisedPotentialLine`. -/
private def checkPromisedPotentialLine (n : α → ℕ) (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (a : α) : Bool :=
  decide (P (a, zeroVertex (n a)) = zeroVertex (n a)) &&
    decide (S (a, zeroVertex (n a)) ≠ zeroVertex (n a)) &&
    decide (V (a, zeroVertex (n a)) = 0)

/-- Computable Boolean decider for `uniqueEOPLViolationRel`. -/
private def checkUniqueEOPLViolation (n : α → ℕ) (P S : α × List Bool → List Bool)
    (V : α × List Bool → ℕ) (p : α × List Bool) : Bool :=
  (decide (p.2 = false :: zeroVertex (n p.1)) && !checkPromisedPotentialLine n P S V p.1) ||
    checkUniqueEOPLPromised n P S V p

variable {n : α → ℕ} {P S : α × List Bool → List Bool} {V : α × List Bool → ℕ}
  {a : α} {x w : List Bool}

private theorem checkPromisedPotentialLine_eq_true_iff :
    checkPromisedPotentialLine n P S V a = true ↔ PromisedPotentialLine n P S V a := by
  simp only [checkPromisedPotentialLine, PromisedPotentialLine, LineSourcePromise,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem checkUniqueEOPLPromised_eq_true_iff :
    checkUniqueEOPLPromised n P S V (a, w) = true ↔ uniqueEOPLPromisedRel n P S V a w := by
  rcases w with _ | ⟨_ | _, t⟩
  · simp only [checkUniqueEOPLPromised, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, uniqueEOPLPromisedRel, reduceCtorEq, false_and, exists_false, or_self]
  · change (decide (t.length = n a) &&
        (decide (P (a, S (a, t)) ≠ t) ||
          (decide (t ≠ S (a, t)) && decide (P (a, S (a, t)) = t) &&
            decide (V (a, S (a, t)) ≤ V (a, t))) ||
          (decide (S (a, P (a, t)) ≠ t) && decide (t ≠ zeroVertex (n a))))) = true ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, uniqueEOPLPromisedRel,
      List.cons.injEq, true_and, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false,
      IsUniqueEOPLSolU1, IsUniqueEOPLSolUV1, IsUniqueEOPLSolUV2, and_assoc, or_assoc]
  · change (decide (t.length = 2 * n a) &&
        decide (t.take (n a) ≠ t.drop (n a)) &&
        decide (t.take (n a) ≠ S (a, t.take (n a))) &&
        decide (t.drop (n a) ≠ S (a, t.drop (n a))) &&
        (decide (V (a, t.take (n a)) = V (a, t.drop (n a))) ||
          (decide (V (a, t.take (n a)) < V (a, t.drop (n a))) &&
            decide (V (a, t.drop (n a)) < V (a, S (a, t.take (n a))))))) = true ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, uniqueEOPLPromisedRel,
      List.cons.injEq, reduceCtorEq, false_and, exists_false, true_and, false_or,
      IsUniqueEOPLSolUV3, and_assoc]
    constructor
    · rintro ⟨htlen, hne, hxS, hyS, hV⟩
      refine ⟨t.take (n a), t.drop (n a), (List.take_append_drop (n a) t).symm, ?_, ?_,
        hne, hxS, hyS, hV⟩
      · rw [List.length_take]
        omega
      · rw [List.length_drop]
        omega
    · rintro ⟨x, y, rfl, hx, hy, hne, hxS, hyS, hV⟩
      have htk : (x ++ y).take (n a) = x := List.take_left' hx
      have hdr : (x ++ y).drop (n a) = y := List.drop_left' hx
      rw [htk, hdr, List.length_append, hx, hy]
      exact ⟨by omega, hne, hxS, hyS, hV⟩

private theorem checkUniqueEOPLViolation_eq_true_iff :
    checkUniqueEOPLViolation n P S V (a, w) = true ↔ uniqueEOPLViolationRel n P S V a w := by
  simp only [checkUniqueEOPLViolation, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, ← Bool.not_eq_true, checkPromisedPotentialLine_eq_true_iff,
    checkUniqueEOPLPromised_eq_true_iff, uniqueEOPLViolationRel]

/-- Under `PromisedPotentialLine`, the totalized and promised *UniqueEOPL* relations coincide. -/
theorem uniqueEOPLViolationRel_iff_promised_of_promise (h : PromisedPotentialLine n P S V a) :
    uniqueEOPLViolationRel n P S V a w ↔ uniqueEOPLPromisedRel n P S V a w := by
  simp only [uniqueEOPLViolationRel, h, not_true_eq_false, and_false, false_or]

/-- Every promised *EOPL* solution `x` (`(R1)` or `(R2)`) gives a single-vertex *UniqueEOPL*
solution `false :: x` (`(UV2)`, `(U1)`, or `(UV1)`). -/
theorem uniqueEOPLPromisedRel_of_eoplPromised (h : endOfPotentialLinePromisedRel n P S V a x) :
    uniqueEOPLPromisedRel n P S V a (false :: x) := by
  obtain ⟨hlen, hUV2 | hU1 | hUV1⟩ := h
  · exact .inl ⟨x, rfl, hlen, .inr (.inr hUV2)⟩
  · exact .inl ⟨x, rfl, hlen, .inl hU1⟩
  · exact .inl ⟨x, rfl, hlen, .inr (.inl hUV1)⟩

private theorem length_le_of_uniqueEOPLPromisedRel (h : uniqueEOPLPromisedRel n P S V a w) :
    w.length ≤ 2 * n a + 1 := by
  rcases h with ⟨x, rfl, hx, -⟩ | ⟨x, y, rfl, hx, hy, -⟩
  · simp only [List.length_cons, hx]
    omega
  · simp only [List.length_cons, List.length_append, hx, hy]
    omega

private theorem length_le_of_uniqueEOPLViolationRel (h : uniqueEOPLViolationRel n P S V a w) :
    w.length ≤ 2 * n a + 1 := by
  rcases h with ⟨rfl, -⟩ | h
  · simp only [List.length_cons, length_zeroVertex]
    omega
  · exact length_le_of_uniqueEOPLPromisedRel h

/-- **Totality of promised *UniqueEOPL*:** any successor-width-preserving family satisfying
`LineSourcePromise` admits at least one solution in `uniqueEOPLPromisedRel`. -/
theorem isTotalSearch_uniqueEOPLPromisedRel (hprom : ∀ a, LineSourcePromise n P S a)
    (hS_len : PreservesWidth n S) :
    IsTotalSearch (uniqueEOPLPromisedRel n P S V) := fun a => by
  obtain ⟨x, hx⟩ := isTotalSearch_sinkOfPotentialLinePromisedRel (V := V) hprom hS_len a
  exact ⟨false :: x, uniqueEOPLPromisedRel_of_eoplPromised
    (endOfPotentialLinePromisedRel_of_sink hx)⟩

/-- **Totality of *UniqueEOPL*:** any successor-width-preserving family admits at least one
solution in `uniqueEOPLViolationRel`. -/
theorem isTotalSearch_uniqueEOPLViolationRel
    (hS_len : PreservesWidth n S) :
    IsTotalSearch (uniqueEOPLViolationRel n P S V) := fun a => by
  by_cases hprom : PromisedPotentialLine n P S V a
  · obtain ⟨u, hu⟩ := isTotalSearch_sinkOfPotentialLineRel (P := P) (V := V) hS_len a
    have hv := (sinkOfPotentialLineViolationRel_iff_promised_of_promise hprom.1).mp
      (sinkOfPotentialLineViolationRel_potentialLineBack hu)
    exact ⟨false :: potentialLineBack n P S V (a, u),
      .inr (uniqueEOPLPromisedRel_of_eoplPromised (endOfPotentialLinePromisedRel_of_sink hv))⟩
  · exact ⟨false :: zeroVertex (n a), .inl ⟨rfl, hprom⟩⟩

end SolutionPredicates

/-! ### Polynomial-time computability and `FNP` membership -/

section Computability

variable {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
  {P S : α × List Bool → List Bool} {V : α × List Bool → ℕ}

private theorem computableInPolyTime_checkPromisedPotentialLine
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat) :
    ComputableInPolyTime (checkPromisedPotentialLine n P S V) enc encBool := by
  polytime [checkPromisedPotentialLine]

private theorem computableInPolyTime_checkUniqueEOPLPromised
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat) :
    ComputableInPolyTime (checkUniqueEOPLPromised n P S V) (encProd enc encBits) encBool := by
  polytime [checkUniqueEOPLPromised]

private theorem computableInPolyTime_checkUniqueEOPLViolation
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat) :
    ComputableInPolyTime (checkUniqueEOPLViolation n P S V) (encProd enc encBits) encBool := by
  have := computableInPolyTime_checkPromisedPotentialLine hn hP hS hV
  have := computableInPolyTime_checkUniqueEOPLPromised hn hP hS hV
  polytime [checkUniqueEOPLViolation]

/-- A uniform polynomial-time family defines an `FNP` promised *UniqueEOPL* relation. -/
theorem uniqueEOPLPromisedRel_mem_FNP
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat) :
    uniqueEOPLPromisedRel n P S V ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hn).exists_polynomial
  refine mem_FNP.mpr ⟨⟨2 * p + 1, fun a w hw => ?_⟩,
    checkUniqueEOPLPromised n P S V,
    computableInPolyTime_checkUniqueEOPLPromised hn hP hS hV,
    fun a w => checkUniqueEOPLPromised_eq_true_iff.symm⟩
  have hlen := length_le_of_uniqueEOPLPromisedRel hw
  have hpa := hp a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-- A uniform polynomial-time family defines an `FNP` totalized *UniqueEOPL* relation. -/
theorem uniqueEOPLViolationRel_mem_FNP
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat) :
    uniqueEOPLViolationRel n P S V ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hn).exists_polynomial
  refine mem_FNP.mpr ⟨⟨2 * p + 1, fun a w hw => ?_⟩,
    checkUniqueEOPLViolation n P S V,
    computableInPolyTime_checkUniqueEOPLViolation hn hP hS hV,
    fun a w => checkUniqueEOPLViolation_eq_true_iff.symm⟩
  have hlen := length_le_of_uniqueEOPLViolationRel hw
  have hpa := hp a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

end Computability

/-! ### The complexity class `UEOPL` and its inclusions in `EOPL`, `SOPL`, `PLS`, `PPAD`, `TFNP` -/

section Class

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
  {R : α → List Bool → Prop} {T : β → List Bool → Prop}

/-- **Unique End of Potential Line (`UEOPL`)** ([FearnleyGordonMehtaSavani2020]): the class of
`FNP` search problems polynomial-time search-reducible to finding a *UniqueEOPL* solution of a
uniform polynomial-time width-preserving family `(n, P, S, V)`. -/
@[expose] def UEOPL (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n : α → ℕ) (P S : α × List Bool → List Bool) (V : α × List Bool → ℕ),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime P (encProd enc encBits) encBits ∧
    ComputableInPolyTime S (encProd enc encBits) encBits ∧
    ComputableInPolyTime V (encProd enc encBits) encNat ∧
    PreservesWidth n P ∧ PreservesWidth n S ∧
    SearchReducible enc enc R (uniqueEOPLViolationRel n P S V)}

/-- Every uniform polynomial-time width-preserving *UniqueEOPL* family lies in `UEOPL`. -/
theorem uniqueEOPLViolationRel_mem_UEOPL {n : α → ℕ} {P S : α × List Bool → List Bool}
    {V : α × List Bool → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S) :
    uniqueEOPLViolationRel n P S V ∈ UEOPL enc :=
  ⟨uniqueEOPLViolationRel_mem_FNP hn hP hS hV, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len,
    .refl _ _⟩

/-- Every promised uniform polynomial-time width-preserving *UniqueEOPL* family lies in `UEOPL`. -/
theorem uniqueEOPLPromisedRel_mem_UEOPL {n : α → ℕ} {P S : α × List Bool → List Bool}
    {V : α × List Bool → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S)
    (hprom : ∀ a, PromisedPotentialLine n P S V a) :
    uniqueEOPLPromisedRel n P S V ∈ UEOPL enc :=
  ⟨uniqueEOPLPromisedRel_mem_FNP hn hP hS hV, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len,
    .of_isTotalSearch (isTotalSearch_uniqueEOPLViolationRel hS_len)
      ComputableInPolyTime.id' (snd enc encBits) fun a _ hw =>
      (uniqueEOPLViolationRel_iff_promised_of_promise (hprom a)).mp hw⟩

/-- `UEOPL` is closed under polynomial-time search reductions across arbitrary instance types. -/
theorem SearchReducible.mem_UEOPL (h : SearchReducible enc encB R T) (hR : R ∈ FNP enc)
    (hT : T ∈ UEOPL encB) : R ∈ UEOPL enc := by
  obtain ⟨-, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hT⟩ := hT
  obtain ⟨f, hf, hred⟩ := (h.trans hT).exists_reindex
  exact ⟨hR, n ∘ f, fun p => P (f p.1, p.2), fun p => S (f p.1, p.2), fun p => V (f p.1, p.2),
    by polytime, by polytime, by polytime, by polytime,
    fun a => hP_len (f a), fun a => hS_len (f a), hred⟩

/-- **`UEOPL ⊆ TFNP`:** every search problem in `UEOPL` is total and lies in `FNP`. -/
theorem UEOPL_subset_TFNP : UEOPL enc ⊆ TFNP enc := by
  rintro R ⟨hR, n, P, S, V, -, -, -, -, -, hS_len, hred⟩
  exact ⟨hR, hred.isTotalSearch (isTotalSearch_uniqueEOPLViolationRel hS_len)⟩

/-- **`UEOPL ⊆ EOPL`** ([FearnleyGordonMehtaSavani2020]): every `(R1)` or `(R2)` solution of
*End-of-Potential-Line* is immediately a `(U1)`, `(UV1)`, or `(UV2)` solution of *UniqueEOPL*. -/
theorem UEOPL_subset_EOPL : UEOPL enc ⊆ EOPL enc := by
  rintro R ⟨hR, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hred⟩
  let back (p : α × List Bool) : List Bool :=
    if checkPromisedPotentialLine n P S V p.1 then false :: p.2
    else false :: zeroVertex (n p.1)
  have hback : ComputableInPolyTime back (encProd enc encBits) encBits := by
    have := computableInPolyTime_checkPromisedPotentialLine hn hP hS hV
    polytime [back]
  have htot : IsTotalSearch (endOfPotentialLineViolationRel n P S V) := fun a => by
    obtain ⟨u, hu⟩ := isTotalSearch_endOfPotentialLineRel (P := P) (V := V) hS_len a
    exact ⟨_, endOfPotentialLineViolationRel_potentialLineBack (hP_len a) hu⟩
  have hstep : SearchReducible enc enc (uniqueEOPLViolationRel n P S V)
      (endOfPotentialLineViolationRel n P S V) :=
    .of_isTotalSearch htot ComputableInPolyTime.id' hback fun a x hx => by
      dsimp only [back]
      cases hcp : checkPromisedPotentialLine n P S V a
      · refine .inl ⟨rfl, fun hp => ?_⟩
        rw [checkPromisedPotentialLine_eq_true_iff.mpr hp] at hcp
        exact Bool.false_ne_true hcp.symm
      · have hp := checkPromisedPotentialLine_eq_true_iff.mp hcp
        have hxp := (endOfPotentialLineViolationRel_iff_promised_of_promise hp.1).mp hx
        exact .inr (uniqueEOPLPromisedRel_of_eoplPromised hxp)
  exact mem_EOPL_iff_violation.mpr
    ⟨hR, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hred.trans hstep⟩

/-- **`UEOPL ⊆ PLS ∩ PPAD`.** -/
theorem UEOPL_subset_PLS_inter_PPAD : UEOPL enc ⊆ PLS enc ∩ PPAD enc :=
  UEOPL_subset_EOPL.trans EOPL_subset_PLS_inter_PPAD

end Class

/-! ### Promised `(n + 1)`-bit embedding -/

section PromisedEmbedding

variable {α : Type}

/-- Padded predecessor map on `{0, 1} ^ (n a + 1)` enforcing `PromisedPotentialLine`
unconditionally. -/
private def ueoplPadPred (useInner : α → Bool) (n : α → ℕ) (P : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  if p.2.headD false then
    if decide (p.2.tail = zeroVertex (n p.1)) then
      false :: zeroVertex (n p.1)
    else if useInner p.1 then
      true :: P (p.1, p.2.tail)
    else
      true :: p.2.tail
  else
    false :: p.2.tail

/-- Padded successor map on `{0, 1} ^ (n a + 1)` paired with `ueoplPadPred`. -/
private def ueoplPadSucc (useInner : α → Bool) (n : α → ℕ) (S : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  if p.2.headD false then
    if useInner p.1 then
      true :: S (p.1, p.2.tail)
    else
      true :: p.2.tail
  else if decide (p.2.tail = zeroVertex (n p.1)) then
    true :: zeroVertex (n p.1)
  else
    false :: p.2.tail

/-- Padded potential map on `{0, 1} ^ (n a + 1)` paired with `ueoplPadPred` and `ueoplPadSucc`. -/
private def ueoplPadPotential (useInner : α → Bool) (n : α → ℕ) (V : α × List Bool → ℕ)
    (p : α × List Bool) : ℕ :=
  if p.2.headD false then
    if useInner p.1 then
      V (p.1, p.2.tail) + 1
    else if decide (p.2.tail = zeroVertex (n p.1)) then 1 else 0
  else 0

private theorem promisedPotentialLine_ueoplPad (useInner : α → Bool) (n : α → ℕ)
    (P S : α × List Bool → List Bool) (V : α × List Bool → ℕ) (a : α) :
    PromisedPotentialLine (fun a => n a + 1) (ueoplPadPred useInner n P)
      (ueoplPadSucc useInner n S) (ueoplPadPotential useInner n V) a := by
  rw [PromisedPotentialLine, LineSourcePromise,
    show zeroVertex (n a + 1) = false :: zeroVertex (n a) from List.replicate_succ]
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  simp [ueoplPadSucc]

private theorem preservesWidth_ueoplPadPred {useInner : α → Bool} {n : α → ℕ}
    {P : α × List Bool → List Bool} (hP : PreservesWidth n P) :
    PreservesWidth (fun a => n a + 1) (ueoplPadPred useInner n P) := by
  intro a w hw
  rcases w with _ | ⟨b, u⟩
  · simp only [List.length_nil] at hw
    omega
  · have hu : u.length = n a := by
      simp only [List.length_cons] at hw
      omega
    cases b <;> simp only [ueoplPadPred, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte]
    · simp only [List.length_cons, hu]
    · split_ifs <;> simp only [List.length_cons, length_zeroVertex, hu, hP a u hu]

private theorem preservesWidth_ueoplPadSucc {useInner : α → Bool} {n : α → ℕ}
    {S : α × List Bool → List Bool} (hS : PreservesWidth n S) :
    PreservesWidth (fun a => n a + 1) (ueoplPadSucc useInner n S) := by
  intro a w hw
  rcases w with _ | ⟨b, u⟩
  · simp only [List.length_nil] at hw
    omega
  · have hu : u.length = n a := by
      simp only [List.length_cons] at hw
      omega
    cases b <;> simp only [ueoplPadSucc, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte]
    · split_ifs <;> simp only [List.length_cons, length_zeroVertex, hu]
    · split_ifs <;> simp only [List.length_cons, hu, hS a u hu]

private theorem ueoplPad_single_sound {useInner : α → Bool} {n : α → ℕ}
    {P S : α × List Bool → List Bool} {V : α × List Bool → ℕ} {a : α} {z : List Bool}
    (hui : useInner a = true) (hp : PromisedPotentialLine n P S V a) (hz : z.length = n a + 1)
    (hsol : IsUniqueEOPLSolU1 (ueoplPadPred useInner n P) (ueoplPadSucc useInner n S) a z ∨
      IsUniqueEOPLSolUV1 (ueoplPadPred useInner n P) (ueoplPadSucc useInner n S)
        (ueoplPadPotential useInner n V) a z ∨
      IsUniqueEOPLSolUV2 (fun a => n a + 1) (ueoplPadPred useInner n P)
        (ueoplPadSucc useInner n S) a z) :
    ∃ x, z = true :: x ∧ x.length = n a ∧
      (IsUniqueEOPLSolU1 P S a x ∨ IsUniqueEOPLSolUV1 P S V a x ∨
        IsUniqueEOPLSolUV2 n P S a x) := by
  have hz0 : zeroVertex (n a + 1) = false :: zeroVertex (n a) := List.replicate_succ
  rcases z with _ | ⟨b, x⟩
  · cases hz
  have hx : x.length = n a := Nat.succ_injective hz
  cases b
  · exfalso
    by_cases hx0 : x = zeroVertex (n a)
    · subst hx0
      rcases hsol with h1 | ⟨_, _, hV⟩ | ⟨_, hne⟩
      · apply h1
        simp only [ueoplPadSucc, ueoplPadPred, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte, decide_true]
      · simp only [ueoplPadSucc, ueoplPadPotential, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte, decide_true, hui, hp.2] at hV
        omega
      · exact hne hz0.symm
    · have hSf : ueoplPadSucc useInner n S (a, false :: x) = false :: x := by
        simp only [ueoplPadSucc, List.headD_cons, List.tail_cons, Bool.false_eq_true,
          decide_eq_true_eq, hx0, ↓reduceIte]
      have hPf : ueoplPadPred useInner n P (a, false :: x) = false :: x := rfl
      rcases hsol with h1 | ⟨hne, _, _⟩ | ⟨h2, _⟩
      · exact h1 (by rw [hSf, hPf])
      · exact hne hSf.symm
      · exact h2 (by rw [hPf, hSf])
  · refine ⟨x, rfl, hx, ?_⟩
    rcases hsol with h1 | ⟨hne, hPS, hV⟩ | ⟨h2, _⟩
    · dsimp only [IsUniqueEOPLSolU1, ueoplPadSucc, ueoplPadPred] at h1
      simp only [↓reduceIte, hui, List.headD_cons, List.tail_cons] at h1
      by_cases hS0 : S (a, x) = zeroVertex (n a)
      · exact .inl fun hPSx => hp.1.2 (by
          have hx0 : x = zeroVertex (n a) := by rw [← hPSx, hS0, hp.1.1]
          exact hx0 ▸ hS0)
      · simp only [decide_eq_false hS0, Bool.false_eq_true, ↓reduceIte, ne_eq, List.cons.injEq,
          true_and] at h1
        exact .inl h1
    · dsimp only [ueoplPadSucc, ueoplPadPred, ueoplPadPotential] at hne hPS hV
      simp only [↓reduceIte, hui, List.headD_cons, List.tail_cons, ne_eq, List.cons.injEq,
        true_and] at hne hPS hV
      by_cases hS0 : S (a, x) = zeroVertex (n a)
      · simp only [decide_eq_true hS0, ↓reduceIte] at hPS
        cases hPS
      · simp only [decide_eq_false hS0, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
          true_and] at hPS
        exact .inr (.inl ⟨hne, hPS, by omega⟩)
    · by_cases hx0 : x = zeroVertex (n a)
      · exfalso
        apply h2
        rw [hx0]
        simp only [ueoplPadPred, ueoplPadSucc, ↓reduceIte, decide_true, List.headD_cons,
          List.tail_cons, Bool.false_eq_true]
      · have hPt : ueoplPadPred useInner n P (a, true :: x) = true :: P (a, x) := by
          simp only [ueoplPadPred, List.headD_cons, List.tail_cons, decide_eq_true_eq, hx0,
            ↓reduceIte, hui]
        have hSt : ueoplPadSucc useInner n S (a, true :: P (a, x)) =
            true :: S (a, P (a, x)) := by
          change (if useInner a then true :: S (a, P (a, x)) else true :: P (a, x)) = _
          exact ite_eq_left hui
        rw [hPt, hSt] at h2
        exact .inr (.inr ⟨fun h => h2 (congrArg (true :: ·) h), hx0⟩)

private theorem ueoplPad_pair_sound {useInner : α → Bool} {n : α → ℕ}
    {S : α × List Bool → List Bool} {V : α × List Bool → ℕ} {a : α} {z₁ z₂ : List Bool}
    (hui : useInner a = true) (hV0 : V (a, zeroVertex (n a)) = 0)
    (hz₁ : z₁.length = n a + 1) (hz₂ : z₂.length = n a + 1)
    (hsol : IsUniqueEOPLSolUV3 (ueoplPadSucc useInner n S) (ueoplPadPotential useInner n V)
      a z₁ z₂) :
    ∃ x y, z₁ = true :: x ∧ z₂ = true :: y ∧ x.length = n a ∧ y.length = n a ∧
      IsUniqueEOPLSolUV3 S V a x y := by
  rcases z₁ with _ | ⟨b₁, x⟩
  · cases hz₁
  rcases z₂ with _ | ⟨b₂, y⟩
  · cases hz₂
  have hx : x.length = n a := Nat.succ_injective hz₁
  have hy : y.length = n a := Nat.succ_injective hz₂
  obtain ⟨hne, hS₁, hS₂, hV⟩ := hsol
  have hfalse_eq {u : List Bool} (h : false :: u ≠ ueoplPadSucc useInner n S (a, false :: u)) :
      u = zeroVertex (n a) := by
    by_contra hu
    have hSu : ueoplPadSucc useInner n S (a, false :: u) = false :: u := by
      simp only [ueoplPadSucc, List.headD_cons, List.tail_cons, Bool.false_eq_true,
        decide_eq_true_eq, hu, ↓reduceIte]
    exact h hSu.symm
  cases b₁ <;> cases b₂
  · exact absurd (congrArg (false :: ·) ((hfalse_eq hS₁).trans (hfalse_eq hS₂).symm)) hne
  · have hx0 := hfalse_eq hS₁
    subst hx0
    simp only [ueoplPadPotential, ueoplPadSucc, List.headD_cons, List.tail_cons,
      Bool.false_eq_true, ↓reduceIte, decide_true, hui, hV0] at hV
    omega
  · have hy0 := hfalse_eq hS₂
    subst hy0
    simp only [ueoplPadPotential, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte, hui] at hV
    omega
  · simp only [ueoplPadSucc, ueoplPadPotential, List.headD_cons, List.tail_cons, ↓reduceIte,
      hui, ne_eq, List.cons.injEq, true_and] at hne hS₁ hS₂ hV
    exact ⟨x, y, rfl, rfl, hx, hy, hne, hS₁, hS₂, by omega⟩

private def ueoplPadBack (useInner : α → Bool) (n : α → ℕ) (p : α × List Bool) : List Bool :=
  if useInner p.1 then
    if p.2.headD false then
      true :: (p.2.tail.take (n p.1 + 1)).tail ++ (p.2.tail.drop (n p.1 + 1)).tail
    else
      false :: p.2.tail.tail
  else
    false :: zeroVertex (n p.1)

/-- Every totalized *UniqueEOPL* family search-reduces in polynomial time to an unconditionally
promised *UniqueEOPL* family on width `n a + 1`. -/
theorem mem_UEOPL_iff_promised {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ UEOPL enc ↔ R ∈ FNP enc ∧
      ∃ (n : α → ℕ) (P S : α × List Bool → List Bool) (V : α × List Bool → ℕ),
        ComputableInPolyTime n enc encUnary ∧
        ComputableInPolyTime P (encProd enc encBits) encBits ∧
        ComputableInPolyTime S (encProd enc encBits) encBits ∧
        ComputableInPolyTime V (encProd enc encBits) encNat ∧
        PreservesWidth n P ∧ PreservesWidth n S ∧
        (∀ a, PromisedPotentialLine n P S V a) ∧
        SearchReducible enc enc R (uniqueEOPLPromisedRel n P S V) := by
  constructor
  · rintro ⟨hR, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hred⟩
    let ui := checkPromisedPotentialLine n P S V
    have hui : ComputableInPolyTime ui enc encBool :=
      computableInPolyTime_checkPromisedPotentialLine hn hP hS hV
    let n' (a : α) : ℕ := n a + 1
    let P' := ueoplPadPred ui n P
    let S' := ueoplPadSucc ui n S
    let V' := ueoplPadPotential ui n V
    have hP'_len : PreservesWidth n' P' := preservesWidth_ueoplPadPred hP_len
    have hS'_len : PreservesWidth n' S' := preservesWidth_ueoplPadSucc hS_len
    have hprom' : ∀ a, PromisedPotentialLine n' P' S' V' a :=
      promisedPotentialLine_ueoplPad ui n P S V
    refine ⟨hR, n', P', S', V', by polytime [n'], by polytime [P', ueoplPadPred],
      by polytime [S', ueoplPadSucc], by polytime [V', ueoplPadPotential],
      hP'_len, hS'_len, hprom',
      hred.trans (.of_isTotalSearch
        (isTotalSearch_uniqueEOPLPromisedRel (fun a => (hprom' a).1) hS'_len)
        ComputableInPolyTime.id'
        (by polytime [ueoplPadBack] : ComputableInPolyTime (ueoplPadBack ui n)
          (encProd enc encBits) encBits)
        fun a w hw => ?_)⟩
    unfold ueoplPadBack
    cases hca : ui a
    · refine .inl ⟨rfl, fun hp => ?_⟩
      have : ui a = true := checkPromisedPotentialLine_eq_true_iff.mpr hp
      rw [this] at hca
      exact Bool.false_ne_true hca.symm
    · have hp : PromisedPotentialLine n P S V a := checkPromisedPotentialLine_eq_true_iff.mp hca
      rcases hw with ⟨z, rfl, hz, hsol⟩ | ⟨z₁, z₂, rfl, hz₁, hz₂, hsol⟩
      · obtain ⟨x, rfl, hx, hvalid⟩ := ueoplPad_single_sound hca hp hz hsol
        exact .inr (.inl ⟨x, rfl, hx, hvalid⟩)
      · obtain ⟨x, y, rfl, rfl, hx, hy, hUV3⟩ :=
          ueoplPad_pair_sound hca hp.2 hz₁ hz₂ hsol
        have htk : ((true :: x) ++ (true :: y)).take (n a + 1) = true :: x :=
          List.take_left' (by simp only [List.length_cons, hx])
        have hdr : ((true :: x) ++ (true :: y)).drop (n a + 1) = true :: y :=
          List.drop_left' (by simp only [List.length_cons, hx])
        dsimp only [List.headD_cons, List.tail_cons]
        rw [ite_eq_left rfl, htk, hdr]
        exact .inr (.inr ⟨x, y, rfl, hx, hy, hUV3⟩)
  · rintro ⟨hR, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hprom, hred⟩
    exact SearchReducible.mem_UEOPL hred hR
      (uniqueEOPLPromisedRel_mem_UEOPL hn hP hS hV hP_len hS_len hprom)

end PromisedEmbedding

/-! ### Canonical Boolean-circuit `UniqueEOPL` problem and `UEOPL`-completeness -/

section CircuitProblem

/-- An instance of the canonical Boolean-circuit-presented **UniqueEOPL** problem
([FearnleyGordonMehtaSavani2020]): vertex bit-width `width` (in unary), potential bit-width
`potWidth` (in unary, bounding outputs to `{0, …, 2 ^ potWidth - 1}`), predecessor circuit code
`predCircuit`, successor circuit code `succCircuit`, and potential circuit code `potCircuit`. -/
@[ext]
structure UniqueEOPLInstance where
  /-- Vertex bit-width `n` for domain `{0, 1} ^ n`. -/
  width : ℕ
  /-- Potential bit-width `m` for codomain `{0, …, 2 ^ m - 1}`. -/
  potWidth : ℕ
  /-- Boolean circuit code computing the predecessor function `P : {0, 1} ^ n → {0, 1} ^ n`. -/
  predCircuit : CircuitCode
  /-- Boolean circuit code computing the successor function `S : {0, 1} ^ n → {0, 1} ^ n`. -/
  succCircuit : CircuitCode
  /-- Boolean circuit code computing the `m`-bit potential `V : {0, 1} ^ n → {0, …, 2 ^ m - 1}`. -/
  potCircuit : CircuitCode

/-- Canonical binary encoding of `UniqueEOPLInstance`: unary `width`, unary `potWidth`, and the
three De Morgan circuit codes `predCircuit`, `succCircuit`, `potCircuit` in right-associated
delimited `encProd` layout. -/
enc_structure encUniqueEOPL : UniqueEOPLInstance where
  width : encUnary, potWidth : encUnary, predCircuit : encCode,
  succCircuit : encCode, potCircuit : encCode

/-- Evaluate the potential circuit of `I` on `u`, truncated to `I.potWidth` bits so its binary
value lies in `{0, …, 2 ^ I.potWidth - 1}`. -/
@[expose] def evalUniqueEOPLPotential (I : UniqueEOPLInstance) (u : List Bool) : ℕ :=
  binaryValue (padBits I.potWidth (evalCircuitOutputs I.potCircuit u))

/-- Every potential value `evalUniqueEOPLPotential I u` lies strictly below `2 ^ I.potWidth`. -/
theorem evalUniqueEOPLPotential_lt_two_pow (I : UniqueEOPLInstance) (u : List Bool) :
    evalUniqueEOPLPotential I u < 2 ^ I.potWidth := by
  simpa only [evalUniqueEOPLPotential, length_padBits] using
    binaryValue_lt_two_pow (padBits I.potWidth (evalCircuitOutputs I.potCircuit u))

/-- **Canonical circuit-presented `UniqueEOPL` search problem**
([FearnleyGordonMehtaSavani2020]): given Boolean circuits `P, S : {0, 1} ^ n → {0, 1} ^ n` and
`V : {0, 1} ^ n → {0, …, 2 ^ m - 1}`, find a solution of type `(U1)`, `(UV1)`, `(UV2)`, or `(UV3)`
(or `false :: 0 ^ n` if the syntactic source promise fails). -/
@[expose] def UniqueEOPL : UniqueEOPLInstance → List Bool → Prop :=
  uniqueEOPLViolationRel UniqueEOPLInstance.width
    (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
    (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
    (fun p => evalUniqueEOPLPotential p.1 p.2)

/-- On any circuit instance satisfying `P (0 ^ n) = 0 ^ n ≠ S (0 ^ n)` and `V (0 ^ n) = 0`,
solutions of `UniqueEOPL` are precisely the pure `(U1)`, `(UV1)`, `(UV2)`, and `(UV3)`
solutions. -/
theorem UniqueEOPL_iff_promised {I : UniqueEOPLInstance}
    (hprom : PromisedPotentialLine UniqueEOPLInstance.width
      (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
      (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
      (fun p => evalUniqueEOPLPotential p.1 p.2) I)
    {w : List Bool} :
    UniqueEOPL I w ↔
      uniqueEOPLPromisedRel UniqueEOPLInstance.width
        (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
        (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
        (fun p => evalUniqueEOPLPotential p.1 p.2) I w :=
  uniqueEOPLViolationRel_iff_promised_of_promise hprom

/-- `UniqueEOPL` is a total search problem. -/
theorem isTotalSearch_UniqueEOPL : IsTotalSearch UniqueEOPL :=
  isTotalSearch_uniqueEOPLViolationRel
    (fun _ _ _ => length_evalCircuitCode _ _ _)

/-- Canonical circuit-presented `UniqueEOPL` lies in `UEOPL`. -/
theorem UniqueEOPL_mem_UEOPL : UniqueEOPL ∈ UEOPL encUniqueEOPL := by
  have hP : ComputableInPolyTime
      (fun p : UniqueEOPLInstance × List Bool => evalCircuitCode p.1.width p.1.predCircuit p.2)
      (encProd encUniqueEOPL encBits) encBits :=
    computableInPolyTime_evalCircuitCode (by fun_prop) (by fun_prop) (by fun_prop)
  have hS : ComputableInPolyTime
      (fun p : UniqueEOPLInstance × List Bool => evalCircuitCode p.1.width p.1.succCircuit p.2)
      (encProd encUniqueEOPL encBits) encBits :=
    computableInPolyTime_evalCircuitCode (by fun_prop) (by fun_prop) (by fun_prop)
  have hV : ComputableInPolyTime
      (fun p : UniqueEOPLInstance × List Bool => evalUniqueEOPLPotential p.1 p.2)
      (encProd encUniqueEOPL encBits) encNat :=
    computableInPolyTime_binaryValue_comp
      (computableInPolyTime_padBits (by fun_prop) (by fun_prop))
  exact uniqueEOPLViolationRel_mem_UEOPL (by fun_prop) hP hS hV
    (fun _ _ _ => length_evalCircuitCode _ _ _)
    (fun _ _ _ => length_evalCircuitCode _ _ _)

/-- Every promised uniform polynomial-time width-preserving *UniqueEOPL* family compiles in
polynomial time to promised instances of canonical Boolean-circuit `UniqueEOPL`. -/
theorem uniqueEOPLPromisedRel_searchReducible_UniqueEOPL {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {P S : α × List Bool → List Bool} {V : α × List Bool → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBits)
    (hS : ComputableInPolyTime S (encProd enc encBits) encBits)
    (hV : ComputableInPolyTime V (encProd enc encBits) encNat)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S)
    (hprom : ∀ a, PromisedPotentialLine n P S V a) :
    SearchReducible enc encUniqueEOPL (uniqueEOPLPromisedRel n P S V) UniqueEOPL := by
  obtain ⟨cP, hcP, hPs⟩ := exists_uniformCircuitCodes hn hn hP hP_len
  obtain ⟨cS, hcS, hSs⟩ := exists_uniformCircuitCodes hn hn hS hS_len
  obtain ⟨m, hm, hB⟩ := exists_potentialBound hn hV
  have hword : ComputableInPolyTime
      (fun p : α × List Bool => binaryWord (m p.1) (V p)) (encProd enc encBits) encBits :=
    binaryWord_polyTime (hm.comp (fst enc encBits)) hV
  have hword_len (a : α) (u : List Bool) (hu : u.length = n a) :
      (binaryWord (m a) (V (a, u))).length = m a :=
    length_binaryWord (hB a u hu)
  obtain ⟨cV, hcV, hVs⟩ := exists_uniformCircuitCodes hn hm hword hword_len
  let f (a : α) : UniqueEOPLInstance := ⟨n a, m a, cP a, cS a, cV a⟩
  have hevalP (a : α) (u : List Bool) (hu : u.length = n a) :
      evalCircuitCode (f a).width (f a).predCircuit u = P (a, u) := by
    change padBits (n a) (evalCircuitOutputs (cP a) u) = P (a, u)
    rw [hPs a u hu, padBits_of_length_eq (hP_len a u hu)]
  have hevalS (a : α) (u : List Bool) (hu : u.length = n a) :
      evalCircuitCode (f a).width (f a).succCircuit u = S (a, u) := by
    change padBits (n a) (evalCircuitOutputs (cS a) u) = S (a, u)
    rw [hSs a u hu, padBits_of_length_eq (hS_len a u hu)]
  have hevalV (a : α) (u : List Bool) (hu : u.length = n a) :
      evalUniqueEOPLPotential (f a) u = V (a, u) := by
    change binaryValue (padBits (m a) (evalCircuitOutputs (cV a) u)) = V (a, u)
    rw [hVs a u hu, padBits_of_length_eq (hword_len a u hu), binaryValue_binaryWord]
  have hfprom (a : α) : PromisedPotentialLine UniqueEOPLInstance.width
      (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
      (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
      (fun p => evalUniqueEOPLPotential p.1 p.2) (f a) := by
    have hz : (zeroVertex (n a)).length = n a := length_zeroVertex (n a)
    exact ⟨⟨(hevalP a _ hz).trans (hprom a).1.1,
        fun h => (hprom a).1.2 ((hevalS a _ hz).symm.trans h)⟩,
      (hevalV a _ hz).trans (hprom a).2⟩
  have hf : ComputableInPolyTime f enc encUniqueEOPL := by polytime [f]
  refine SearchReducible.of_isTotalSearch isTotalSearch_UniqueEOPL
    hf (snd enc encBits) fun a w hw => ?_
  have hwp := (UniqueEOPL_iff_promised (hfprom a)).mp hw
  rcases hwp with ⟨x, rfl, hx, hsol⟩ | ⟨x, y, rfl, hx, hy, hsol⟩
  · refine .inl ⟨x, rfl, hx, ?_⟩
    have hSx := hS_len a x hx
    have hPx := hP_len a x hx
    simp only [IsUniqueEOPLSolU1, IsUniqueEOPLSolUV1, IsUniqueEOPLSolUV2,
      hevalS a x hx, hevalP a x hx, hevalP a _ hSx, hevalS a _ hPx,
      hevalV a x hx, hevalV a _ hSx] at hsol
    exact hsol
  · refine .inr ⟨x, y, rfl, hx, hy, ?_⟩
    have hSx := hS_len a x hx
    simp only [IsUniqueEOPLSolUV3, hevalS a x hx, hevalS a y hy,
      hevalV a x hx, hevalV a y hy, hevalV a _ hSx] at hsol
    exact hsol

/-- **Canonical circuit `UniqueEOPL` is `UEOPL`-complete** under polynomial-time search reductions
([FearnleyGordonMehtaSavani2020]). -/
theorem UniqueEOPL_searchComplete : SearchComplete @UEOPL encUniqueEOPL UniqueEOPL := by
  refine ⟨UniqueEOPL_mem_UEOPL, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hprom, hred⟩ :=
    mem_UEOPL_iff_promised.mp hR
  exact hred.trans (uniqueEOPLPromisedRel_searchReducible_UniqueEOPL hn hP hS hV hP_len hS_len
    hprom)

/-- **Equivalence with the circuit definition:** an `FNP` search problem lies in `UEOPL` if and
only if it is polynomial-time search-reducible to canonical Boolean-circuit `UniqueEOPL`. -/
theorem mem_UEOPL_iff_searchReducible_UniqueEOPL {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} :
    R ∈ UEOPL enc ↔ R ∈ FNP enc ∧ SearchReducible enc encUniqueEOPL R UniqueEOPL :=
  ⟨fun h => ⟨(UEOPL_subset_TFNP h).1, UniqueEOPL_searchComplete.2 enc R h⟩,
   fun ⟨hR, hred⟩ => SearchReducible.mem_UEOPL hred hR UniqueEOPL_mem_UEOPL⟩

end CircuitProblem

end Cslib.Complexity
