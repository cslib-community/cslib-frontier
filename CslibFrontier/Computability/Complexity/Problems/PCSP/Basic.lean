/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.PCSP.Minion
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Native promise problems for PCSP and bipartite minor conditions

This module defines the native `Cslib.Complexity.PromiseProblem` formulations of Promise Constraint
Satisfaction Problems (`PCSPProblem`) and bounded-arity bipartite minor condition satisfaction
(`PromiseMinorCondition`, corresponding to `PMC_M(N)` and `MC(N)` in
[BartoBulinKrokhinOprsal2021]).

`PCSPProblem T` pairs exact-arity source satisfiability `ExactCSPSAT D₁ arity T.srcSem` as
yes-instances with the complement of exact-arity target satisfiability as no-instances. When
`T = PCSPTemplate.ofCSP A`, it collapses to `PromiseProblem.ofSet (ExactCSPSAT ...)`; for finite
source domain and finite signature it lies in `PromiseNP (encCSP encRel encNat)`; and any
`HomRelaxation T₁ T₂` induces an identity reduction from `PCSPProblem T₂` to `PCSPProblem T₁`.

Finite bipartite minor conditions are represented as named-field records `EncodedBMC` encoded via
`encEncodedBMC` (framed lists of binary natural numbers via `enc_structure`), with an executable
polynomial-time syntax and arity-bound guard `EncodedBMC.validArityBound`. `PromiseMinorCondition`
recovers `PromiseProblem.ofSet (MinorConditionTriviality N)` on `projMinion` and transports
contravariantly along minion homomorphisms (`PromiseMinorCondition.polyTimeReducible_of_minionHom`).

## Main definitions

* `Cslib.Complexity.PCSP.PCSPProblem`: native `PromiseProblem (CSP Rel ℕ)` for a PCSP template.
* `Cslib.Complexity.PCSP.EncodedMinorIdentity`, `Cslib.Complexity.PCSP.EncodedBMC`: named-field
  records representing finite bipartite minor conditions.
* `Cslib.Complexity.PCSP.encEncodedMinorIdentity`, `Cslib.Complexity.PCSP.encEncodedBMC`: binary
  structural encodings via `enc_structure`.
* `Cslib.Complexity.PCSP.EncodedBMC.WellFormed`, `Cslib.Complexity.PCSP.EncodedBMC.ArityBounded`,
  `Cslib.Complexity.PCSP.EncodedBMC.validArityBound`, `Cslib.Complexity.PCSP.EncodedBMC.toBMC`:
  syntax predicates, executable guard, and semantic decoding to `BipartiteMinorCondition`.
* `Cslib.Complexity.PCSP.MinorConditionTriviality`, `Cslib.Complexity.PCSP.PromiseMinorCondition`:
  native `MC(N)` decision set and `PMC_M(N)` promise problem.
* `Cslib.Complexity.PCSP.PPAtom`, `Cslib.Complexity.PCSP.PPFormula`,
  `Cslib.Complexity.PCSP.PPFormula.eval`, `Cslib.Complexity.PCSP.IsPPPower`,
  `Cslib.Complexity.PCSP.PPConstructible`: primitive-positive formulas, powers, and
  pp-constructibility between PCSP templates.

## Main results

* `Cslib.Complexity.PCSP.PCSPProblem_ofCSP`, `Cslib.Complexity.PCSP.PCSPProblem_ofCSP_ofSem`:
  exact collapse to `PromiseProblem.ofSet (ExactCSPSAT ...)`.
* `Cslib.Complexity.PCSP.PCSPProblem_mem_PromiseNP`: native `PromiseNP` membership for finite
  source domain and finite relation alphabet.
* `Cslib.Complexity.PCSP.HomRelaxation.polyTimeReducible`: homomorphic relaxations induce native
  identity reductions between PCSP promise problems ([BartoBulinKrokhinOprsal2021], Definition 4.6
  and Lemma 4.8(1)).
* `Cslib.Complexity.PCSP.EncodedBMC.computableInPolyTime_validArityBound`: native polynomial-time
  exact-arity and bound guard for `EncodedBMC`.
* `Cslib.Complexity.PCSP.PromiseMinorCondition_projMinion`: exact collapse of
  `PromiseMinorCondition projMinion N` to `PromiseProblem.ofSet (MinorConditionTriviality N)`.
* `Cslib.Complexity.PCSP.PromiseMinorCondition.polyTimeReducible_of_minionHom`: contravariant
  identity reduction along any minion homomorphism ([BartoBulinKrokhinOprsal2021], Remark 3.11).
* `Cslib.Complexity.PCSP.PPFormula.eval.map_hom`,
  `Cslib.Complexity.PCSP.IsPPPower.nonempty_minionHom`,
  `Cslib.Complexity.PCSP.PPConstructible.nonempty_minionHom`,
  `Cslib.Complexity.PCSP.exists_ppPower_homRelaxation_freeStruct`,
  `Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_all_bmc`,
  `Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_all_finite_bmc`,
  `Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_canonicalBMC_freeStruct`,
  `Cslib.Complexity.PCSP.nonempty_minionHom_iff_ppConstructible`: algebraic characterization of
  minion homomorphisms via minor conditions and pp-constructibility
  ([BartoBulinKrokhinOprsal2021], Lemmas 4.8(2), 4.11, Corollary 4.10, and Theorem 4.12). Here
  `nonempty_minionHom_iff_satisfies_all_bmc` holds for arbitrary minions `M₁`, `M₂` (including
  `polMinion T₂` over infinite domains or signatures) by quantifying over arbitrary-size (possibly
  infinite) `BipartiteMinorCondition`s, whereas `nonempty_minionHom_iff_satisfies_all_finite_bmc`
  gives the exact [BartoBulinKrokhinOprsal2021] Definition 3.2 / Theorem 4.12 (1) ↔ (2)
  equivalence over finite bipartite minor conditions (finite `U` and finite `V`, which
  automatically implies finite `identities`) under `[Finite Rel₂]`, `[Finite A₂]`, and finiteness
  of `M₁.ops n` at `n = Nat.card A₂` (equivalently `Finite (M₁.ops (cardPNat A₂))` when `A₂` is
  nonempty, discharged directly by `Subtype.finite` for `polMinion` of any finite template).

## References

* [L. Barto, J. Bulin, A. Krokhin, J. Oprsal, *Algebraic Approach to Promise Constraint
  Satisfaction*][BartoBulinKrokhinOprsal2021], Definitions 2.5, 2.23, 2.24, 3.2, 3.7, 3.10,
  4.6, 4.7, 4.9, Example 3.3, Remark 3.11, Lemmas 4.8, 4.11, Corollary 4.10, and Theorem 4.12
  (arXiv:1811.00970v3, pp. 9, 14-18, 25-27).
* Direct library imports authored by contributors other than Samuel Schlesinger:
  Edward Lockhart (`Computability.Complexity.Problems.CSP.ExactArity`,
  `Computability.Complexity.Problems.CSP.FiniteDomain.Basic`),
  Christian Reitwiessner (`Computability.Machines.Turing.MultiTape.Encodings.Structure`),
  Karn Seth (`Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary`).
-/

public section

namespace Cslib.Complexity.PCSP

open Cslib.Logic.PL Cslib.Logic.PCSP Cslib.Complexity Turing.MultiTapeTM

/-! ### Native `PromiseProblem` for PCSP -/

section PCSPProblem

variable {Rel : Type*} {arity : Rel → ℕ} {D D₁ D₂ : Type*}

/-- The native promise problem `PCSP(T)` associated to a PCSP template `T`
([BartoBulinKrokhinOprsal2021], Definition 2.5, p. 9): yes-instances are well-formed CSP instances
satisfiable under `T.srcSem`, and no-instances are malformed instances together with instances
unsatisfiable under `T.tgtSem`. -/
def PCSPProblem (T : PCSPTemplate Rel arity D₁ D₂) : PromiseProblem (CSP Rel ℕ) where
  yes := {F | F.WellFormed arity ∧ F.Satisfiable T.srcSem}
  no := {F | ¬F.WellFormed arity ∨ ¬F.Satisfiable T.tgtSem}
  disjoint := Set.disjoint_left.2 fun _ ⟨hwf, hsrc⟩ hno =>
    hno.elim (fun h => h hwf) (fun h => h (T.satisfiable_tgtSem_of_srcSem hsrc))

/-- Yes-instances of `PCSPProblem T` are well-formed instances satisfiable in `T.src`. -/
@[simp, scoped grind =]
theorem mem_yes_PCSPProblem_iff (T : PCSPTemplate Rel arity D₁ D₂) (F : CSP Rel ℕ) :
    F ∈ (PCSPProblem T).yes ↔ F.WellFormed arity ∧ F.Satisfiable T.srcSem :=
  Iff.rfl

/-- No-instances of `PCSPProblem T` are malformed instances or instances unsatisfiable in
`T.tgt`. -/
@[simp, scoped grind =]
theorem mem_no_PCSPProblem_iff (T : PCSPTemplate Rel arity D₁ D₂) (F : CSP Rel ℕ) :
    F ∈ (PCSPProblem T).no ↔ ¬F.WellFormed arity ∨ ¬F.Satisfiable T.tgtSem :=
  Iff.rfl

/-- Since `T.srcSem` rejects mismatched scope lengths, yes-membership simplifies to source
satisfiability alone. -/
theorem mem_yes_PCSPProblem_iff_satisfiable (T : PCSPTemplate Rel arity D₁ D₂) (F : CSP Rel ℕ) :
    F ∈ (PCSPProblem T).yes ↔ F.Satisfiable T.srcSem :=
  ⟨fun h => h.2, fun h => ⟨RelStructure.wellFormed_of_satisfiable_toSem T.src h, h⟩⟩

/-- Since `T.tgtSem` rejects mismatched scope lengths, no-membership simplifies to target
unsatisfiability alone. -/
theorem mem_no_PCSPProblem_iff_not_satisfiable (T : PCSPTemplate Rel arity D₁ D₂) (F : CSP Rel ℕ) :
    F ∈ (PCSPProblem T).no ↔ ¬F.Satisfiable T.tgtSem :=
  ⟨fun h hsat => h.elim (fun hwf => hwf (RelStructure.wellFormed_of_satisfiable_toSem T.tgt hsat))
    (fun hns => hns hsat), Or.inr⟩

/-- On well-formed instances, yes-membership in `PCSPProblem T` is equivalent to admitting a
homomorphism into `T.src`. -/
theorem mem_yes_PCSPProblem_iff_nonempty_hom (T : PCSPTemplate Rel arity D₁ D₂) {F : CSP Rel ℕ}
    (hwf : F.WellFormed arity) :
    F ∈ (PCSPProblem T).yes ↔ Nonempty (RelHom (RelStructure.ofCSP arity F) T.src) := by
  rw [mem_yes_PCSPProblem_iff, and_iff_right hwf, RelStructure.nonempty_hom_ofCSP_iff hwf]

/-- On well-formed instances, no-membership in `PCSPProblem T` is equivalent to admitting no
homomorphism into `T.tgt`. -/
theorem mem_no_PCSPProblem_iff_not_nonempty_hom (T : PCSPTemplate Rel arity D₁ D₂) {F : CSP Rel ℕ}
    (hwf : F.WellFormed arity) :
    F ∈ (PCSPProblem T).no ↔ ¬Nonempty (RelHom (RelStructure.ofCSP arity F) T.tgt) := by
  rw [mem_no_PCSPProblem_iff_not_satisfiable, RelStructure.nonempty_hom_ofCSP_iff hwf]

/-- On an ordinary CSP template `PCSPTemplate.ofCSP A`, `PCSPProblem` collapses exactly to
`PromiseProblem.ofSet (ExactCSPSAT D arity A.toSem)`. -/
theorem PCSPProblem_ofCSP {Rel : Type} {arity : Rel → ℕ} (A : RelStructure Rel arity D) :
    PCSPProblem (PCSPTemplate.ofCSP A) = PromiseProblem.ofSet (ExactCSPSAT D arity A.toSem) := by
  ext F
  · rfl
  · simp only [mem_no_PCSPProblem_iff, PromiseProblem.no_ofSet, Set.mem_compl_iff,
      ExactCSPSAT.mem_iff]
    tauto

/-- On a fixed-arity list semantics `sem`, `PCSPProblem (PCSPTemplate.ofCSP (ofSem arity sem))`
collapses exactly to `PromiseProblem.ofSet (ExactCSPSAT D arity sem)`. -/
theorem PCSPProblem_ofCSP_ofSem {Rel : Type} {arity : Rel → ℕ} (sem : Rel → List D → Bool) :
    PCSPProblem (PCSPTemplate.ofCSP (RelStructure.ofSem arity sem)) =
      PromiseProblem.ofSet (ExactCSPSAT D arity sem) := by
  have heq : ExactCSPSAT D arity (RelStructure.ofSem arity sem).toSem =
      ExactCSPSAT D arity sem := by
    ext F
    simp only [ExactCSPSAT.mem_iff]
    refine and_congr_right fun hwf => ?_
    rw [← RelStructure.nonempty_hom_ofCSP_iff hwf,
      RelStructure.nonempty_hom_ofCSP_ofSem_iff hwf sem]
  rw [PCSPProblem_ofCSP, heq]

/-- Every PCSP template with finite source domain `D₁` and finite signature `Rel` defines a
problem in native `PromiseNP (encCSP encRel encNat)`, witnessed by the separating NP decision
problem `ExactCSPSAT D₁ arity T.srcSem`. -/
theorem PCSPProblem_mem_PromiseNP [Finite D₁] {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {arity : Rel → ℕ} (T : PCSPTemplate Rel arity D₁ D₂) :
    PCSPProblem T ∈ PromiseNP (encCSP encRel encNat) :=
  ⟨ExactCSPSAT D₁ arity T.srcSem, FinCSP.exactCSPSAT_mem_NP encRel arity T.srcSem,
    subset_rfl, (PCSPProblem T).disjoint⟩

/-- Any homomorphic relaxation `r : HomRelaxation T₁ T₂` yields a native polynomial-time
(identity) reduction from `PCSPProblem T₂` to `PCSPProblem T₁` ([BartoBulinKrokhinOprsal2021],
Definition 4.6 and Lemma 4.8(1), p. 25; note that the stronger promise `T₂` reduces to `T₁`). -/
theorem HomRelaxation.polyTimeReducible {Rel : Type} {arity : Rel → ℕ} {A₁ B₁ A₂ B₂ : Type*}
    (encRel : Rel ↪ List Bool) {T₁ : PCSPTemplate Rel arity A₁ B₁}
    {T₂ : PCSPTemplate Rel arity A₂ B₂} (r : HomRelaxation T₁ T₂) :
    PromiseProblem.PolyTimeReducible (encCSP encRel encNat) (encCSP encRel encNat)
      (PCSPProblem T₂) (PCSPProblem T₁) := by
  refine PromiseProblem.PolyTimeReducible.of_subset ?_ ?_
  · intro F hF
    have hwf : F.WellFormed arity := hF.1
    rw [mem_yes_PCSPProblem_iff_nonempty_hom T₁ hwf]
    exact ((mem_yes_PCSPProblem_iff_nonempty_hom T₂ hwf).mp hF).map fun h => r.homSrc.comp h
  · intro F hF
    by_cases hwf : F.WellFormed arity
    · rw [mem_no_PCSPProblem_iff_not_nonempty_hom T₁ hwf]
      intro ⟨h⟩
      exact (mem_no_PCSPProblem_iff_not_nonempty_hom T₂ hwf).mp hF ⟨r.homTgt.comp h⟩
    · exact Or.inl hwf

end PCSPProblem

/-! ### Finite encoded bipartite minor conditions -/

/-- A single encoded bipartite minor identity
`f_lhs(x_0, ..., x_{n-1}) ≈ g_rhs(x_{map[0]}, ..., x_{map[m-1]})`
([BartoBulinKrokhinOprsal2021], Definition 3.2, p. 15). -/
@[ext]
structure EncodedMinorIdentity where
  /-- Index of the left-hand symbol in `U`. -/
  lhs : ℕ
  /-- Index of the right-hand symbol in `V`. -/
  rhs : ℕ
  /-- Coordinate map `π : Fin m → Fin n` stored as `[π(0), ..., π(m - 1)]`. -/
  map : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Structural binary encoding of `EncodedMinorIdentity`: binary `lhs`, binary `rhs`, and framed
list of binary natural numbers `map`. -/
enc_structure encEncodedMinorIdentity : EncodedMinorIdentity where
  lhs : encNat, rhs : encNat, map : (encList encNat)

/-- A finite encoded bipartite minor condition `(U, V, Σ)` whose left-hand symbols are indexed by
`Fin aritiesU.length`, right-hand symbols by `Fin aritiesV.length`, and identities listed in
`identities` ([BartoBulinKrokhinOprsal2021], Definitions 3.2, 3.7, and 3.10, pp. 15-18). -/
@[ext]
structure EncodedBMC where
  /-- Declared positive arities of the left-hand symbols `U`. -/
  aritiesU : List ℕ
  /-- Declared positive arities of the right-hand symbols `V`. -/
  aritiesV : List ℕ
  /-- Finite list of encoded bipartite minor identities. -/
  identities : List EncodedMinorIdentity
  deriving DecidableEq, Repr, Inhabited

/-- Structural binary encoding of `EncodedBMC`: framed lists of binary arities `aritiesU` and
`aritiesV`, followed by the framed list of `encEncodedMinorIdentity` entries. -/
enc_structure encEncodedBMC : EncodedBMC where
  aritiesU : (encList encNat), aritiesV : (encList encNat),
  identities : (encList encEncodedMinorIdentity)

namespace EncodedBMC

/-- A fixed malformed `EncodedBMC` containing a zero-arity left symbol, used as a universal
reject target for guarded reductions into `PromiseMinorCondition`. -/
@[expose] def malformedReject : EncodedBMC :=
  ⟨[0], [], []⟩

/-- Syntactic well-formedness of an `EncodedBMC`: all declared arities are positive, every
identity refers to valid left and right symbol indices, `e.map` has length equal to the right
symbol's arity, and every entry of `e.map` is strictly below the left symbol's arity. -/
@[expose] def WellFormed (mc : EncodedBMC) : Prop :=
  (∀ a ∈ mc.aritiesU, 0 < a) ∧
  (∀ b ∈ mc.aritiesV, 0 < b) ∧
  ∀ e ∈ mc.identities,
    e.lhs < mc.aritiesU.length ∧
    e.rhs < mc.aritiesV.length ∧
    e.map.length = mc.aritiesV.getD e.rhs 0 ∧
    ∀ k ∈ e.map, k < mc.aritiesU.getD e.lhs 0

/-- Arity bound `N` on an `EncodedBMC`: every left and right symbol has arity at most `N`
([BartoBulinKrokhinOprsal2021], Definitions 3.7 and 3.10, pp. 17-18). -/
@[expose] def ArityBounded (N : ℕ) (mc : EncodedBMC) : Prop :=
  (∀ a ∈ mc.aritiesU, a ≤ N) ∧ (∀ b ∈ mc.aritiesV, b ≤ N)

/-- The universal reject target `EncodedBMC.malformedReject` is not well-formed. -/
theorem not_wellFormed_malformedReject : ¬malformedReject.WellFormed := by
  rintro ⟨hU, _, _⟩
  exact Nat.lt_irrefl 0 (hU 0 (by simp [malformedReject]))

/-- Executable Boolean guard testing both `mc.WellFormed` and `mc.ArityBounded N`. -/
@[expose] def validArityBound (N : ℕ) (mc : EncodedBMC) : Bool :=
  mc.aritiesU.all (fun a => decide (0 < a) && decide (a ≤ N)) &&
  mc.aritiesV.all (fun b => decide (0 < b) && decide (b ≤ N)) &&
  mc.identities.all fun e =>
    decide (e.lhs < mc.aritiesU.length) &&
    decide (e.rhs < mc.aritiesV.length) &&
    decide (e.map.length = mc.aritiesV.getD e.rhs 0) &&
    e.map.all fun k => decide (k < mc.aritiesU.getD e.lhs 0)

/-- The executable guard `validArityBound N` agrees exactly with `WellFormed ∧ ArityBounded N`. -/
@[simp, scoped grind =]
theorem validArityBound_eq_true_iff (N : ℕ) (mc : EncodedBMC) :
    mc.validArityBound N = true ↔ mc.WellFormed ∧ mc.ArityBounded N := by
  simp only [validArityBound, WellFormed, ArityBounded, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hU, hV⟩, hId⟩
    exact ⟨⟨fun a ha => (hU a ha).1, fun b hb => (hV b hb).1, fun e he => by
      obtain ⟨⟨⟨hl, hr⟩, hlen⟩, hmap⟩ := hId e he
      exact ⟨hl, hr, hlen, hmap⟩⟩,
      ⟨fun a ha => (hU a ha).2, fun b hb => (hV b hb).2⟩⟩
  · rintro ⟨⟨hUpos, hVpos, hId⟩, ⟨hUbd, hVbd⟩⟩
    exact ⟨⟨fun a ha => ⟨hUpos a ha, hUbd a ha⟩, fun b hb => ⟨hVpos b hb, hVbd b hb⟩⟩,
      fun e he => by
        obtain ⟨hl, hr, hlen, hmap⟩ := hId e he
        exact ⟨⟨⟨hl, hr⟩, hlen⟩, hmap⟩⟩

/-- Deciding `EncodedBMC.validArityBound N` is native polynomial-time under `encEncodedBMC`. -/
@[fun_prop]
theorem computableInPolyTime_validArityBound (N : ℕ) :
    ComputableInPolyTime (validArityBound N) encEncodedBMC encBool := by
  polytime [validArityBound]

/-- Decode a well-formed `EncodedBMC` into a `BipartiteMinorCondition` over left symbols
`Fin mc.aritiesU.length` and right symbols `Fin mc.aritiesV.length`. -/
@[expose] def toBMC (mc : EncodedBMC) (hwf : mc.WellFormed) :
    BipartiteMinorCondition (Fin mc.aritiesU.length) (Fin mc.aritiesV.length) where
  arityU u := ⟨mc.aritiesU[u.val], hwf.1 _ (List.getElem_mem u.isLt)⟩
  arityV v := ⟨mc.aritiesV[v.val], hwf.2.1 _ (List.getElem_mem v.isLt)⟩
  identities :=
    {id | ∃ (e : EncodedMinorIdentity), e ∈ mc.identities ∧
      id.lhs.val = e.lhs ∧ id.rhs.val = e.rhs ∧
      ∀ j : Fin (mc.aritiesV[id.rhs.val]), (id.map j).val = e.map.getD j.val 0}

/-- Left-hand symbol arity in `mc.toBMC hwf`. -/
@[simp, scoped grind =]
theorem toBMC_arityU_val (mc : EncodedBMC) (hwf : mc.WellFormed) (u : Fin mc.aritiesU.length) :
    ((mc.toBMC hwf).arityU u : ℕ) = mc.aritiesU[u.val] :=
  rfl

/-- Right-hand symbol arity in `mc.toBMC hwf`. -/
@[simp, scoped grind =]
theorem toBMC_arityV_val (mc : EncodedBMC) (hwf : mc.WellFormed) (v : Fin mc.aritiesV.length) :
    ((mc.toBMC hwf).arityV v : ℕ) = mc.aritiesV[v.val] :=
  rfl

/-- Membership characterization of identities in `mc.toBMC hwf`. -/
@[simp]
theorem mem_toBMC_identities_iff (mc : EncodedBMC) (hwf : mc.WellFormed)
    {id : MinorIdentity (mc.toBMC hwf).arityU (mc.toBMC hwf).arityV} :
    id ∈ (mc.toBMC hwf).identities ↔
      ∃ e ∈ mc.identities, id.lhs.val = e.lhs ∧ id.rhs.val = e.rhs ∧
        ∀ j : Fin (mc.aritiesV[id.rhs.val]), (id.map j).val = e.map.getD j.val 0 :=
  Iff.rfl

/-- Construct the decoded `MinorIdentity` corresponding to an entry `e ∈ mc.identities`. -/
def toMinorIdentity (mc : EncodedBMC) (hwf : mc.WellFormed)
    (e : EncodedMinorIdentity) (he : e ∈ mc.identities) :
    MinorIdentity (mc.toBMC hwf).arityU (mc.toBMC hwf).arityV where
  lhs := ⟨e.lhs, (hwf.2.2 e he).1⟩
  rhs := ⟨e.rhs, (hwf.2.2 e he).2.1⟩
  map j :=
    let he' := hwf.2.2 e he
    have hltV : j.val < e.map.length :=
      lt_of_lt_of_eq j.isLt (he'.2.2.1.trans (List.getD_eq_getElem mc.aritiesV 0 he'.2.1)).symm
    have hmem : e.map.getD j.val 0 ∈ e.map := by
      rw [List.getD_eq_getElem _ _ hltV]
      exact List.getElem_mem hltV
    ⟨e.map.getD j.val 0,
      lt_of_lt_of_eq (he'.2.2.2 _ hmem) (List.getD_eq_getElem mc.aritiesU 0 he'.1)⟩

/-- Left-hand symbol index of `mc.toMinorIdentity hwf e he`. -/
@[simp, scoped grind =]
theorem toMinorIdentity_lhs_val (mc : EncodedBMC) (hwf : mc.WellFormed)
    {e : EncodedMinorIdentity} (he : e ∈ mc.identities) :
    (mc.toMinorIdentity hwf e he).lhs.val = e.lhs := by
  rfl

/-- Right-hand symbol index of `mc.toMinorIdentity hwf e he`. -/
@[simp, scoped grind =]
theorem toMinorIdentity_rhs_val (mc : EncodedBMC) (hwf : mc.WellFormed)
    {e : EncodedMinorIdentity} (he : e ∈ mc.identities) :
    (mc.toMinorIdentity hwf e he).rhs.val = e.rhs := by
  rfl

/-- Coordinate map entry of `mc.toMinorIdentity hwf e he`. -/
@[simp, scoped grind =]
theorem toMinorIdentity_map_val (mc : EncodedBMC) (hwf : mc.WellFormed)
    {e : EncodedMinorIdentity} (he : e ∈ mc.identities)
    (j : Fin ((mc.toBMC hwf).arityV (mc.toMinorIdentity hwf e he).rhs)) :
    ((mc.toMinorIdentity hwf e he).map j).val = e.map.getD j.val 0 := by
  rfl

/-- Every entry `e ∈ mc.identities` decodes to a member of `(mc.toBMC hwf).identities`. -/
theorem toMinorIdentity_mem (mc : EncodedBMC) (hwf : mc.WellFormed)
    {e : EncodedMinorIdentity} (he : e ∈ mc.identities) :
    mc.toMinorIdentity hwf e he ∈ (mc.toBMC hwf).identities :=
  ⟨e, he, rfl, rfl, fun _ => rfl⟩

/-- Every identity in `(mc.toBMC hwf).identities` equals `mc.toMinorIdentity hwf e he` for some
`e ∈ mc.identities`. -/
theorem eq_toMinorIdentity_of_mem (mc : EncodedBMC) (hwf : mc.WellFormed)
    {id : MinorIdentity (mc.toBMC hwf).arityU (mc.toBMC hwf).arityV}
    (hid : id ∈ (mc.toBMC hwf).identities) :
    ∃ (e : EncodedMinorIdentity) (he : e ∈ mc.identities),
      id = mc.toMinorIdentity hwf e he := by
  obtain ⟨e, he, hl, hr, hmap⟩ := hid
  refine ⟨e, he, ?_⟩
  rcases id with ⟨lhs, rhs, map⟩
  dsimp only at hl hr hmap
  have hl' : lhs = ⟨e.lhs, (hwf.2.2 e he).1⟩ := Fin.ext hl
  have hr' : rhs = ⟨e.rhs, (hwf.2.2 e he).2.1⟩ := Fin.ext hr
  subst hl'
  subst hr'
  congr 1
  funext j
  exact Fin.ext (hmap j)

/-- Satisfaction of `mc.toBMC hwf` in a minion `M`, stated directly over `e ∈ mc.identities`. -/
theorem satisfies_toBMC_iff {M : Minion} (mc : EncodedBMC) (hwf : mc.WellFormed) :
    M.Satisfies (mc.toBMC hwf) ↔
      ∃ (ζU : ∀ u : Fin mc.aritiesU.length, M.ops ((mc.toBMC hwf).arityU u))
        (ζV : ∀ v : Fin mc.aritiesV.length, M.ops ((mc.toBMC hwf).arityV v)),
        ∀ (e : EncodedMinorIdentity) (he : e ∈ mc.identities),
          ζU (mc.toMinorIdentity hwf e he).lhs =
            M.minor (mc.toMinorIdentity hwf e he).map (ζV (mc.toMinorIdentity hwf e he).rhs) := by
  rw [Minion.satisfies_iff]
  constructor
  · rintro ⟨ζU, ζV, hζ⟩
    exact ⟨ζU, ζV, fun e he => hζ _ (mc.toMinorIdentity_mem hwf he)⟩
  · rintro ⟨ζU, ζV, hζ⟩
    refine ⟨ζU, ζV, fun id hid => ?_⟩
    obtain ⟨e, he, rfl⟩ := mc.eq_toMinorIdentity_of_mem hwf hid
    exact hζ e he

end EncodedBMC

/-! ### Native `MC(N)` and `PMC_M(N)` promise problems -/

/-- The decision problem `MC(N)` of deciding whether a bounded-arity finite bipartite minor
condition (arity at most `N`) is trivial ([BartoBulinKrokhinOprsal2021], Definition 3.7, p. 17). -/
def MinorConditionTriviality (N : ℕ) : Set EncodedBMC :=
  {mc | ∃ hwf : mc.WellFormed, mc.ArityBounded N ∧ (mc.toBMC hwf).IsTrivial}

/-- Membership characterization of `MinorConditionTriviality N`. -/
@[simp, scoped grind =]
theorem mem_MinorConditionTriviality_iff (N : ℕ) (mc : EncodedBMC) :
    mc ∈ MinorConditionTriviality N ↔
      ∃ hwf : mc.WellFormed, mc.ArityBounded N ∧ (mc.toBMC hwf).IsTrivial :=
  Iff.rfl

/-- The promise problem `PMC_M(N)` of distinguishing trivial arity-`N`-bounded bipartite minor
conditions from those not satisfied in minion `M` ([BartoBulinKrokhinOprsal2021], Definition 3.10,
p. 18). Malformed instances and instances exceeding arity bound `N` are placed in `no`. -/
def PromiseMinorCondition (M : Minion) (N : ℕ) : PromiseProblem EncodedBMC where
  yes := MinorConditionTriviality N
  no := {mc | ∀ hwf : mc.WellFormed, mc.ArityBounded N → ¬M.Satisfies (mc.toBMC hwf)}
  disjoint := Set.disjoint_left.2 fun _ ⟨hwf, hbd, htriv⟩ hno =>
    hno hwf hbd (htriv.satisfies M)

/-- Yes-instances of `PromiseMinorCondition M N` are well-formed arity-`N`-bounded trivial BMCs. -/
@[simp, scoped grind =]
theorem mem_yes_PromiseMinorCondition_iff (M : Minion) (N : ℕ) (mc : EncodedBMC) :
    mc ∈ (PromiseMinorCondition M N).yes ↔
      ∃ hwf : mc.WellFormed, mc.ArityBounded N ∧ (mc.toBMC hwf).IsTrivial :=
  Iff.rfl

/-- No-instances of `PromiseMinorCondition M N` are instances that are malformed, exceed arity
bound `N`, or are not satisfied in `M`. -/
@[simp, scoped grind =]
theorem mem_no_PromiseMinorCondition_iff (M : Minion) (N : ℕ) (mc : EncodedBMC) :
    mc ∈ (PromiseMinorCondition M N).no ↔
      ∀ hwf : mc.WellFormed, mc.ArityBounded N → ¬M.Satisfies (mc.toBMC hwf) :=
  Iff.rfl

/-- The universal malformed BMC is always a no-instance of `PromiseMinorCondition M N`. -/
theorem malformedReject_mem_no_PromiseMinorCondition (M : Minion) (N : ℕ) :
    EncodedBMC.malformedReject ∈ (PromiseMinorCondition M N).no :=
  fun hwf => (EncodedBMC.not_wellFormed_malformedReject hwf).elim

/-- On the projection minion `projMinion`, `PromiseMinorCondition projMinion N` collapses exactly
to `PromiseProblem.ofSet (MinorConditionTriviality N)` (`MC(N)`). -/
theorem PromiseMinorCondition_projMinion (N : ℕ) :
    PromiseMinorCondition projMinion N = PromiseProblem.ofSet (MinorConditionTriviality N) := by
  ext mc
  · rfl
  · simp only [mem_no_PromiseMinorCondition_iff, PromiseProblem.no_ofSet, Set.mem_compl_iff,
      mem_MinorConditionTriviality_iff, not_exists, not_and]
    refine forall_congr' fun hwf => imp_congr_right fun _ => not_congr ?_
    exact (Minion.satisfies_iff projMinion _).trans (BipartiteMinorCondition.isTrivial_iff _).symm

/-- **Promise monotonicity along minion homomorphisms** ([BartoBulinKrokhinOprsal2021], Remark 3.11,
p. 18): any minion homomorphism `ξ : MinionHom M₁ M₂` strengthens the promise from `PMC_{M₁}(N)` to
`PMC_{M₂}(N)`, yielding an identity polynomial-time reduction `PMC_{M₂}(N) ≤_p PMC_{M₁}(N)`. -/
theorem PromiseMinorCondition.polyTimeReducible_of_minionHom {M₁ : Minion} {M₂ : Minion}
    (ξ : MinionHom M₁ M₂) (N : ℕ) :
    PromiseProblem.PolyTimeReducible encEncodedBMC encEncodedBMC
      (PromiseMinorCondition M₂ N) (PromiseMinorCondition M₁ N) :=
  PromiseProblem.PolyTimeReducible.of_subset subset_rfl fun _ hno hwf hbd hsat =>
    hno hwf hbd (hsat.map ξ)

/-! ### Primitive-positive powers and pp-constructions (`BBKO21` Section 4.2) -/

universe u v

/-- An atomic relational constraint `(v_0, ..., v_{arity rel - 1}) ∈ rel` in a primitive-positive
formula ([BartoBulinKrokhinOprsal2021], Definition 2.23, p. 14). -/
structure PPAtom (Rel : Type*) (arity : Rel → ℕ) (V : Type*) where
  /-- Relation symbol of the atomic constraint. -/
  rel : Rel
  /-- Variable assignment of exact length `arity rel`. -/
  args : Fin (arity rel) → V

/-- A primitive-positive formula with `k` free variables and `numAux` existentially quantified
variables, combining equality atoms and relational atoms without falsity `⊥`
([BartoBulinKrokhinOprsal2021], Definition 2.23, p. 14). -/
structure PPFormula (Rel : Type*) (arity : Rel → ℕ) (k : ℕ) where
  /-- Number of existentially quantified auxiliary variables. -/
  numAux : ℕ
  /-- Equality constraints between free and existentially quantified variables. -/
  eqAtoms : List ((Fin k ⊕ Fin numAux) × (Fin k ⊕ Fin numAux))
  /-- Relational constraints over free and existentially quantified variables. -/
  relAtoms : List (PPAtom Rel arity (Fin k ⊕ Fin numAux))

/-- Semantic satisfaction of a primitive-positive formula `φ` on tuple `a : Fin k → D` in structure
`A` ([BartoBulinKrokhinOprsal2021], Definition 2.23, p. 14). -/
def PPFormula.eval {Rel : Type*} {arity : Rel → ℕ} {D : Type*} {k : ℕ}
    (φ : PPFormula Rel arity k) (A : RelStructure Rel arity D) (a : Fin k → D) : Prop :=
  ∃ b : Fin φ.numAux → D,
    (∀ p ∈ φ.eqAtoms, Sum.elim a b p.1 = Sum.elim a b p.2) ∧
    ∀ c ∈ φ.relAtoms, (Sum.elim a b ∘ c.args) ∈ A.rel c.rel

/-- Unfolding characterization of `PPFormula.eval`. -/
theorem PPFormula.eval_iff {Rel : Type*} {arity : Rel → ℕ} {D : Type*} {k : ℕ}
    (φ : PPFormula Rel arity k) (A : RelStructure Rel arity D) (a : Fin k → D) :
    φ.eval A a ↔
      ∃ b : Fin φ.numAux → D,
        (∀ p ∈ φ.eqAtoms, Sum.elim a b p.1 = Sum.elim a b p.2) ∧
        ∀ c ∈ φ.relAtoms, (Sum.elim a b ∘ c.args) ∈ A.rel c.rel :=
  Iff.rfl

/-- Relational homomorphisms preserve satisfaction of primitive-positive formulas
([BartoBulinKrokhinOprsal2021], Definition 2.23, p. 14). -/
theorem PPFormula.eval.map_hom {Rel : Type*} {arity : Rel → ℕ} {D₁ D₂ : Type*} {k : ℕ}
    {φ : PPFormula Rel arity k} {A : RelStructure Rel arity D₁} {B : RelStructure Rel arity D₂}
    {a : Fin k → D₁} (h : φ.eval A a) (f : RelHom A B) :
    φ.eval B (f ∘ a) := by
  obtain ⟨b, hbEq, hbRel⟩ := h
  have hstep : Sum.elim (f ∘ a) (f ∘ b) = f ∘ Sum.elim a b :=
    funext fun z => by cases z <;> rfl
  refine ⟨f ∘ b, fun p hp => ?_, fun c hc => ?_⟩
  · rw [hstep]
    exact congrArg f (hbEq p hp)
  · rw [hstep, Function.comp_assoc]
    exact f.map_rel (hbRel c hc)

private abbrev uncurryFin {α : Type*} {k n : ℕ} (t : Fin k → Fin n → α) : Fin (k * n) → α :=
  fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- A template `T₂` over `(Fin n → A₁, Fin n → B₁)` is an `n`-th primitive-positive power of `T₁`
when each relation symbol `R` of `T₂` is defined in both `T₁.src` and `T₁.tgt` by a common
`PPFormula` of arity `arity₂ R * n` ([BartoBulinKrokhinOprsal2021], Definition 4.7, p. 25). -/
def IsPPPower {Rel₁ Rel₂ : Type*} {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ}
    {A₁ B₁ : Type*} {n : ℕ}
    (T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁)
    (T₂ : PCSPTemplate Rel₂ arity₂ (Fin n → A₁) (Fin n → B₁)) : Prop :=
  ∀ R : Rel₂, ∃ φ : PPFormula Rel₁ arity₁ (arity₂ R * n),
    (∀ t : Fin (arity₂ R) → Fin n → A₁,
      t ∈ T₂.src.rel R ↔
        φ.eval T₁.src
          fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) ∧
    (∀ t : Fin (arity₂ R) → Fin n → B₁,
      t ∈ T₂.tgt.rel R ↔
        φ.eval T₁.tgt
          fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- Unfolding characterization of `IsPPPower`. -/
theorem isPPPower_iff {Rel₁ Rel₂ : Type*} {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ}
    {A₁ B₁ : Type*} {n : ℕ}
    {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁}
    {T₂ : PCSPTemplate Rel₂ arity₂ (Fin n → A₁) (Fin n → B₁)} :
    IsPPPower T₁ T₂ ↔
      ∀ R : Rel₂, ∃ φ : PPFormula Rel₁ arity₁ (arity₂ R * n),
        (∀ t : Fin (arity₂ R) → Fin n → A₁,
          t ∈ T₂.src.rel R ↔
            φ.eval T₁.src
              fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) ∧
        (∀ t : Fin (arity₂ R) → Fin n → B₁,
          t ∈ T₂.tgt.rel R ↔
            φ.eval T₁.tgt
              fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) :=
  Iff.rfl

/-- Every pp-power `T₂` of `T₁` receives a minion homomorphism `polMinion T₁ → polMinion T₂` via
coordinatewise action ([BartoBulinKrokhinOprsal2021], Lemma 4.8(2), pp. 25-26). -/
theorem IsPPPower.nonempty_minionHom {Rel₁ Rel₂ : Type*} {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ}
    {A₁ B₁ : Type*} {n : ℕ}
    {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁}
    {T₂ : PCSPTemplate Rel₂ arity₂ (Fin n → A₁) (Fin n → B₁)}
    (hpow : IsPPPower T₁ T₂) :
    Nonempty (MinionHom (polMinion T₁) (polMinion T₂)) := by
  refine ⟨⟨fun {m} f => ⟨fun x r => f.val (fun j => x j r), ?_⟩, fun _ _ => Subtype.ext rfl⟩⟩
  rw [mem_polFunctionMinion_iff, isPromisePolymorphism_iff]
  intro R M hM
  obtain ⟨φ, hsrc, htgt⟩ := hpow R
  have hwit : ∀ j : Fin m, ∃ b : Fin φ.numAux → A₁,
      (∀ p ∈ φ.eqAtoms, Sum.elim (uncurryFin (M j)) b p.1 = Sum.elim (uncurryFin (M j)) b p.2) ∧
      ∀ c ∈ φ.relAtoms, (Sum.elim (uncurryFin (M j)) b ∘ c.args) ∈ T₁.src.rel c.rel :=
    fun j => (PPFormula.eval_iff φ T₁.src _).mp ((hsrc (M j)).mp (hM j))
  choose b hbEq hbRel using hwit
  have hstep : ∀ j z, Sum.elim (fun idx j => uncurryFin (M j) idx) (fun q j => b j q) z j =
      Sum.elim (uncurryFin (M j)) (b j) z := fun _ z => by
    cases z <;> rfl
  have hpowEval : φ.eval (T₁.src.pow (Fin m)) (fun idx j => uncurryFin (M j) idx) := by
    refine ⟨fun q j => b j q, fun p hp => funext fun j => ?_, fun c hc => ?_⟩
    · rw [hstep j p.1, hstep j p.2]
      exact hbEq j p hp
    · rw [RelStructure.mem_pow_iff]
      intro j
      have hrow : (fun i => ((Sum.elim (fun idx j => uncurryFin (M j) idx)
          (fun q j => b j q)) ∘ c.args) i j) = (Sum.elim (uncurryFin (M j)) (b j) ∘ c.args) :=
        funext fun i => hstep j (c.args i)
      rw [hrow]
      exact hbRel j c hc
  exact (htgt _).mpr (hpowEval.map_hom f.property.toRelHom)

/-- Primitive-positive constructibility between PCSP templates with signature types in `Type u`
and domains in `Type v`: the reflexive transitive closure of homomorphic relaxations and pp-powers
([BartoBulinKrokhinOprsal2021], Definition 4.9, p. 26). -/
inductive PPConstructible :
    ∀ {Rel₁ : Type u} {arity₁ : Rel₁ → ℕ} {A₁ B₁ : Type v}
      {Rel₂ : Type u} {arity₂ : Rel₂ → ℕ} {A₂ B₂ : Type v},
      PCSPTemplate Rel₁ arity₁ A₁ B₁ → PCSPTemplate Rel₂ arity₂ A₂ B₂ → Prop
  /-- Every template is pp-constructible from itself. -/
  | refl {Rel : Type u} {arity : Rel → ℕ} {A B : Type v}
      (T : PCSPTemplate Rel arity A B) : PPConstructible T T
  /-- Extend a pp-construction by a homomorphic relaxation. -/
  | homRelax {Rel₁ : Type u} {arity₁ : Rel₁ → ℕ} {A₁ B₁ : Type v}
      {Rel₂ : Type u} {arity₂ : Rel₂ → ℕ} {A₂ B₂ A₃ B₃ : Type v}
      {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁}
      {T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂}
      {T₃ : PCSPTemplate Rel₂ arity₂ A₃ B₃} :
      PPConstructible T₁ T₂ → Nonempty (HomRelaxation T₂ T₃) → PPConstructible T₁ T₃
  /-- Extend a pp-construction by an `n`-th pp-power. -/
  | ppPower {Rel₁ : Type u} {arity₁ : Rel₁ → ℕ} {A₁ B₁ : Type v}
      {Rel₂ : Type u} {arity₂ : Rel₂ → ℕ} {A₂ B₂ : Type v}
      {Rel₃ : Type u} {arity₃ : Rel₃ → ℕ} {n : ℕ}
      {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁}
      {T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂}
      {T₃ : PCSPTemplate Rel₃ arity₃ (Fin n → A₂) (Fin n → B₂)} :
      PPConstructible T₁ T₂ → IsPPPower T₂ T₃ → PPConstructible T₁ T₃

/-- Transitivity of `PPConstructible`. -/
theorem PPConstructible.trans {Rel₁ Rel₂ Rel₃ : Type u}
    {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ} {arity₃ : Rel₃ → ℕ}
    {A₁ B₁ A₂ B₂ A₃ B₃ : Type v}
    {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁}
    {T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂}
    {T₃ : PCSPTemplate Rel₃ arity₃ A₃ B₃}
    (h12 : PPConstructible T₁ T₂) (h23 : PPConstructible T₂ T₃) :
    PPConstructible T₁ T₃ := by
  induction h23 with
  | refl _ => exact h12
  | homRelax _ hrel ih => exact .homRelax (ih h12) hrel
  | ppPower _ hpow ih => exact .ppPower (ih h12) hpow

/-- **PP-construction implies minion homomorphism** ([BartoBulinKrokhinOprsal2021], Corollary 4.10,
p. 26): if `T₂` is pp-constructible from `T₁`, then there exists a minion homomorphism
`polMinion T₁ → polMinion T₂`. -/
theorem PPConstructible.nonempty_minionHom {Rel₁ Rel₂ : Type u}
    {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ} {A₁ B₁ A₂ B₂ : Type v}
    {T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁} {T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂}
    (h : PPConstructible T₁ T₂) :
    Nonempty (MinionHom (polMinion T₁) (polMinion T₂)) := by
  induction h with
  | refl T => exact ⟨MinionHom.id (polMinion T)⟩
  | homRelax _ hrel ih =>
    obtain ⟨ξ⟩ := ih
    obtain ⟨r⟩ := hrel
    exact ⟨r.toMinionHom.comp ξ⟩
  | ppPower _ hpow ih =>
    obtain ⟨ξ₁⟩ := ih
    obtain ⟨ξ₂⟩ := hpow.nonempty_minionHom
    exact ⟨ξ₂.comp ξ₁⟩

private noncomputable def ppPowerFreeFormula {Rel₁ Rel₂ : Type*} [Fintype Rel₁]
    {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ} {A₁ B₁ A₂ : Type*} [Fintype A₂]
    [Nonempty A₂] {n : ℕ} {m : Rel₂ → ℕ+} {aux : Rel₂ → ℕ}
    (T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁) (S₂ : RelStructure Rel₂ arity₂ A₂)
    [∀ S, Fintype {s : Fin (arity₁ S) → A₁ // s ∈ T₁.src.rel S}]
    (eDom : (Fin (cardPNat A₂) → A₁) ≃ Fin n)
    (eR : ∀ R, {t : Fin (arity₂ R) → A₂ // t ∈ S₂.rel R} ≃ Fin (m R))
    (eM : ∀ R, (Fin (m R) → A₁) ≃ Fin (aux R)) (R : Rel₂) :
    PPFormula Rel₁ arity₁ (arity₂ R * n) where
  numAux := aux R
  eqAtoms :=
    (Finset.univ : Finset (Fin (arity₂ R) × Fin n)).toList.map fun p =>
      (Sum.inl (finProdFinEquiv p),
        Sum.inr (eM R fun r => eDom.symm p.2 (equivFinPNat A₂ (((eR R).symm r).val p.1))))
  relAtoms :=
    (Finset.univ : Finset Rel₁).toList.flatMap fun S =>
      (Finset.univ : Finset (Fin (m R) → {s : Fin (arity₁ S) → A₁ // s ∈ T₁.src.rel S})).toList.map
        fun mat => ⟨S, fun j => Sum.inr (eM R fun r => (mat r).val j)⟩

private noncomputable def ppPowerTemplateOfFormulas {Rel₁ Rel₂ : Type*}
    {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ} {A₁ B₁ : Type*} {n : ℕ}
    (T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁)
    (form : ∀ R : Rel₂, PPFormula Rel₁ arity₁ (arity₂ R * n)) :
    PCSPTemplate Rel₂ arity₂ (Fin n → A₁) (Fin n → B₁) where
  src := ⟨fun R => {t | (form R).eval T₁.src (uncurryFin t)}⟩
  tgt := ⟨fun R => {t | (form R).eval T₁.tgt (uncurryFin t)}⟩
  hom := ⟨fun x c => T₁.hom (x c), fun _ _ ht => ht.map_hom T₁.hom⟩

/-- **Free-structure pp-power realization** ([BartoBulinKrokhinOprsal2021], Lemma 4.11, pp. 26-27):
for finite source structure `T₁.src` (finite signature `Rel₁`) and finite nonempty `S₂` (with
nonempty relations, matching `PPFormula` without `⊥`), there is an `|A₁|^{|A₂|}`-th pp-power `T'`
of `T₁` together with homomorphisms `S₂ → T'.src` and `T'.tgt → freeStruct (polMinion T₁) S₂`. -/
theorem exists_ppPower_homRelaxation_freeStruct
    {Rel₁ Rel₂ : Type*} [Finite Rel₁] {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ}
    {A₁ B₁ A₂ : Type*} [Finite A₁] [Fintype A₂] [Nonempty A₂]
    (T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁) (S₂ : RelStructure Rel₂ arity₂ A₂)
    (hR : ∀ R : Rel₂, (S₂.rel R).Nonempty) :
    ∃ (n : ℕ) (T' : PCSPTemplate Rel₂ arity₂ (Fin n → A₁) (Fin n → B₁)),
      IsPPPower T₁ T' ∧
      Nonempty (RelHom S₂ T'.src) ∧
      Nonempty (RelHom T'.tgt (freeStruct (polMinion T₁) S₂)) := by
  classical
  let _ : Fintype Rel₁ := Fintype.ofFinite Rel₁
  let _ : Fintype A₁ := Fintype.ofFinite A₁
  have : ∀ R, Nonempty {t : Fin (arity₂ R) → A₂ // t ∈ S₂.rel R} := fun R =>
    let ⟨t, ht⟩ := hR R
    ⟨⟨t, ht⟩⟩
  let eDom := Fintype.equivFin (Fin (cardPNat A₂) → A₁)
  let m (R : Rel₂) := cardPNat {t : Fin (arity₂ R) → A₂ // t ∈ S₂.rel R}
  let eR (R : Rel₂) := equivFinPNat {t : Fin (arity₂ R) → A₂ // t ∈ S₂.rel R}
  let eM (R : Rel₂) := Fintype.equivFin (Fin (m R) → A₁)
  let form := ppPowerFreeFormula T₁ S₂ eDom eR eM
  let T' := ppPowerTemplateOfFormulas T₁ form
  refine ⟨Fintype.card (Fin (cardPNat A₂) → A₁), T',
    fun R => ⟨form R, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ⟨⟨fun a c =>
      eDom.symm c (equivFinPNat A₂ a), fun R t ht => ?_⟩⟩, ?_⟩
  · let r₀ := eR R ⟨t, ht⟩
    refine ⟨fun q => (eM R).symm q r₀, fun p hp => ?_, fun c hc => ?_⟩
    · obtain ⟨⟨i, c⟩, _, rfl⟩ := List.mem_map.mp hp
      dsimp only [Sum.elim, Function.comp_def, uncurryFin, r₀, m]
      simp only [Equiv.symm_apply_apply]
    · obtain ⟨S, _, hmap⟩ := List.mem_flatMap.mp hc
      obtain ⟨mat, _, rfl⟩ := List.mem_map.mp hmap
      convert (mat r₀).property using 1
      funext j
      dsimp only [Function.comp_def, Sum.elim]
      simp only [Equiv.symm_apply_apply]
  · let defOp : (polMinion T₁).ops (cardPNat A₂) :=
      ⟨fun x => T₁.hom (x ⟨0, Fintype.card_pos⟩), isPromisePolymorphism_hom_proj T₁ _⟩
    let toF (f : Fin (Fintype.card (Fin (cardPNat A₂) → A₁)) → B₁) :
        (polMinion T₁).ops (cardPNat A₂) :=
      if hf : f ∘ eDom ∈ (polFunctionMinion T₁).mem (cardPNat A₂) then ⟨f ∘ eDom, hf⟩ else defOp
    refine ⟨⟨toF, fun R f ⟨b, hbEq, hbRel⟩ => ?_⟩⟩
    have hgPol : IsPromisePolymorphism T₁ (b ∘ eM R) := by
      rw [isPromisePolymorphism_iff]
      intro S mat hmat
      exact hbRel ⟨S, fun j => Sum.inr (eM R fun r => mat r j)⟩
        (List.mem_flatMap.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_univ S),
          List.mem_map.mpr ⟨fun r => ⟨mat r, hmat r⟩,
            Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩)
    let g : (polMinion T₁).ops (m R) := ⟨b ∘ eM R, (mem_polFunctionMinion_iff T₁).mpr hgPol⟩
    have hminor : ∀ i : Fin (arity₂ R),
        f i ∘ eDom = functionMinor (fun r => equivFinPNat A₂ (((eR R).symm r).val i)) g.val := by
      intro i
      funext x
      have hEq := hbEq _ (List.mem_map.mpr ⟨(i, eDom x),
        Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
      dsimp only [Sum.elim, uncurryFin] at hEq
      simp only [Equiv.symm_apply_apply] at hEq
      exact hEq
    have hfPol : ∀ i : Fin (arity₂ R),
        f i ∘ eDom ∈ (polFunctionMinion T₁).mem (cardPNat A₂) := fun i =>
      (mem_polFunctionMinion_iff T₁).mpr <| by
        rw [hminor i]
        exact hgPol.minor _
    rw [mem_freeStruct_iff_equiv (polMinion T₁) S₂ (eR R).symm]
    refine ⟨g, fun i => Subtype.ext ?_⟩
    change (toF (f i)).val = _
    rw [polMinion_minor_val]
    simp only [toF, hfPol i, ↓reduceDIte]
    exact hminor i

/-- **Minion homomorphism iff arbitrary-size minor-condition implication**
([BartoBulinKrokhinOprsal2021], Theorem 4.12 (1) ↔ (2), p. 27, generalized to arbitrary minions
and arbitrary-size `BipartiteMinorCondition`s without finiteness hypotheses): `M₁` maps to `M₂`
iff `M₂` satisfies every (possibly infinite) bipartite minor condition satisfied by `M₁`. In
particular, taking `M₂ = polMinion T₂` requires no finiteness or nonemptiness assumptions on `T₂`.
Unlike [BartoBulinKrokhinOprsal2021] Definition 3.2, `U`, `V`, and `mc.identities` are not
restricted to be finite here; see `nonempty_minionHom_iff_satisfies_all_finite_bmc` for the exact
finite-BMC equivalence for polymorphism minions of finite templates. -/
theorem nonempty_minionHom_iff_satisfies_all_bmc (M₁ : Minion.{u}) (M₂ : Minion.{v}) :
    Nonempty (MinionHom M₁ M₂) ↔
      ∀ (U V : Type u) (mc : BipartiteMinorCondition U V),
        M₁.Satisfies mc → M₂.Satisfies mc := by
  constructor
  · rintro ⟨ξ⟩ _ _ mc hsat
    exact hsat.map ξ
  · intro hall
    let mc : BipartiteMinorCondition (Σ n : ℕ+, M₁.ops n) (Σ n : ℕ+, M₁.ops n) :=
      { arityU := Sigma.fst
        arityV := Sigma.fst
        identities := {e | e.lhs.2 = M₁.minor e.map e.rhs.2} }
    obtain ⟨ξU, ξV, hξ⟩ := (Minion.satisfies_iff M₂ mc).mp <|
      hall _ _ mc ((Minion.satisfies_iff M₁ mc).mpr ⟨Sigma.snd, Sigma.snd, fun _ he => he⟩)
    have hUV : ∀ (n : ℕ+) (f : M₁.ops n), ξU ⟨n, f⟩ = ξV ⟨n, f⟩ := fun n f =>
      (hξ ⟨⟨n, f⟩, ⟨n, f⟩, id⟩ (M₁.minor_id f).symm).trans (M₂.minor_id _)
    exact ⟨⟨fun {n} f => ξU ⟨n, f⟩, fun {m n} π g =>
      (hξ ⟨⟨n, M₁.minor π g⟩, ⟨m, g⟩, π⟩ rfl).trans (congrArg (M₂.minor π) (hUV m g).symm)⟩⟩

/-- **Minion homomorphism iff finite minor-condition implication**
([BartoBulinKrokhinOprsal2021], Definition 3.2 and Theorem 4.12 (1) ↔ (2), pp. 15, 27): when `Rel₂`
and `A₂` are finite and `M₁.ops n` is finite at `n = Nat.card A₂` (equivalently
`Finite (M₁.ops (cardPNat A₂))` when `A₂` is nonempty, discharged directly by `Subtype.finite`
for `polMinion` of any finite template), `M₁` maps to `polMinion T₂` iff `polMinion T₂` satisfies
every finite bipartite minor condition (`Finite U` and `Finite V`, which automatically implies
`mc.identities.Finite` because `MinorIdentity mc.arityU mc.arityV` is finite) satisfied by `M₁`.
See `nonempty_minionHom_iff_satisfies_all_bmc` for the arbitrary-size generalization to arbitrary
minions without finiteness hypotheses. -/
theorem nonempty_minionHom_iff_satisfies_all_finite_bmc
    {M₁ : Minion.{u}} {Rel₂ : Type v} {arity₂ : Rel₂ → ℕ} {A₂ B₂ : Type*}
    [Finite Rel₂] [Finite A₂] (T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂)
    (hM₁ : ∀ n : ℕ+, (n : ℕ) = Nat.card A₂ → Finite (M₁.ops n)) :
    Nonempty (MinionHom M₁ (polMinion T₂)) ↔
      ∀ (U : Type u) (V : Type (max u v)) [Finite U] [Finite V]
        (mc : BipartiteMinorCondition U V),
        M₁.Satisfies mc → (polMinion T₂).Satisfies mc := by
  constructor
  · rintro ⟨ξ⟩ _ _ _ _ _ hsat
    exact hsat.map ξ
  · intro hall
    by_cases hA₂ : Nonempty A₂
    · classical
      let _ : Fintype A₂ := Fintype.ofFinite A₂
      have : Finite (M₁.ops (cardPNat A₂)) :=
        hM₁ (cardPNat A₂) (Nat.card_eq_fintype_card.symm)
      have : Finite (CanonicalConstraint (freeStruct M₁ T₂.src)) :=
        Finite.of_injective
          (f := fun c => (⟨c.rel, c.tuple⟩ : Σ R : Rel₂, Fin (arity₂ R) → M₁.ops (cardPNat A₂)))
          fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            cases h
            rfl
      have hsat := hall (M₁.ops (cardPNat A₂)) (CanonicalConstraint (freeStruct M₁ T₂.src))
        (canonicalBMC T₂.src (freeStruct M₁ T₂.src) (freeStruct_rel_nonempty_imp M₁ T₂.src))
        (satisfies_canonicalBMC_freeStruct M₁ T₂.src)
      exact (nonempty_relHom_of_satisfies_canonicalBMC T₂ _ hsat).map
        (minionHomEquivRelHomFreeStruct M₁ T₂).symm
    · refine ⟨⟨fun {m} _ => ⟨fun x => False.elim (hA₂ ⟨x ⟨0, m.pos⟩⟩),
          isPromisePolymorphism_iff.mpr fun R M hM => ?_⟩,
        fun {_ n} _ _ => Subtype.ext <| funext fun x => False.elim (hA₂ ⟨x ⟨0, n.pos⟩⟩)⟩⟩
      have hrow : (fun i : Fin (arity₂ R) =>
          (False.elim (hA₂ ⟨M ⟨0, m.pos⟩ i⟩) : B₂)) = T₂.hom ∘ M ⟨0, m.pos⟩ :=
        funext fun i => False.elim (hA₂ ⟨M ⟨0, m.pos⟩ i⟩)
      change (fun i : Fin (arity₂ R) =>
        (False.elim (hA₂ ⟨M ⟨0, m.pos⟩ i⟩) : B₂)) ∈ T₂.tgt.rel R
      rw [hrow]
      exact T₂.hom.map_rel (hM ⟨0, m.pos⟩)

/-- **Minion homomorphism iff canonical free-structure minor condition**
([BartoBulinKrokhinOprsal2021], Theorem 4.12 (1) ↔ (3), p. 27): `M₁` maps to `polMinion T₂` iff
`polMinion T₂` satisfies `Σ(T₂.src, F_{M₁}(T₂.src))`. -/
theorem nonempty_minionHom_iff_satisfies_canonicalBMC_freeStruct
    {M₁ : Minion} {Rel₂ : Type*} {arity₂ : Rel₂ → ℕ} {A₂ B₂ : Type*}
    [Fintype A₂] [Nonempty A₂] (T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂) :
    Nonempty (MinionHom M₁ (polMinion T₂)) ↔
      (polMinion T₂).Satisfies
        (canonicalBMC T₂.src (freeStruct M₁ T₂.src) (freeStruct_rel_nonempty_imp M₁ T₂.src)) := by
  constructor
  · rintro ⟨ξ⟩
    exact (satisfies_canonicalBMC_freeStruct M₁ T₂.src).map ξ
  · intro hsat
    exact (nonempty_relHom_of_satisfies_canonicalBMC T₂ _ hsat).map
      (minionHomEquivRelHomFreeStruct M₁ T₂).symm

/-- **Minion homomorphism iff pp-constructibility** ([BartoBulinKrokhinOprsal2021], Theorem 4.12
(1) ↔ (6) (via (5)), p. 27): for finite source `T₁` (finite signature `Rel₁`) and finite nonempty
`T₂` (with nonempty source relations in `T₂`, matching `PPFormula` without `⊥`), there exists a
minion homomorphism `polMinion T₁ → polMinion T₂` iff `T₂` is pp-constructible from `T₁`. -/
theorem nonempty_minionHom_iff_ppConstructible
    {Rel₁ Rel₂ : Type u} [Finite Rel₁] {arity₁ : Rel₁ → ℕ} {arity₂ : Rel₂ → ℕ}
    {A₁ B₁ A₂ B₂ : Type v} [Finite A₁] [Finite A₂] [Nonempty A₂]
    (T₁ : PCSPTemplate Rel₁ arity₁ A₁ B₁) (T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂)
    (hR : ∀ R : Rel₂, (T₂.src.rel R).Nonempty) :
    Nonempty (MinionHom (polMinion T₁) (polMinion T₂)) ↔ PPConstructible T₁ T₂ := by
  classical
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  constructor
  · rintro ⟨ξ⟩
    have hfree : RelHom (freeStruct (polMinion T₁) T₂.src) T₂.tgt :=
      minionHomEquivRelHomFreeStruct (polMinion T₁) T₂ ξ
    obtain ⟨n, T', hpow, ⟨hSrc⟩, ⟨hTgt⟩⟩ := exists_ppPower_homRelaxation_freeStruct T₁ T₂.src hR
    exact PPConstructible.homRelax (PPConstructible.ppPower (.refl T₁) hpow)
      ⟨⟨hSrc, hfree.comp hTgt⟩⟩
  · exact PPConstructible.nonempty_minionHom

/-! ### Non-vacuity and boundary witnesses -/

-- Boundary check: `CSP.malformedReject` lies in `(PCSPProblem oneInThreeVsNAE).no`, whereas the
-- empty formula `[]` lies in `(PCSPProblem oneInThreeVsNAE).yes`.
private example :
    CSP.malformedReject (fun _ : Unit => 3) () ∈ (PCSPProblem oneInThreeVsNAE).no ∧
      ([] : CSP Unit ℕ) ∈ (PCSPProblem oneInThreeVsNAE).yes := by
  rw [mem_no_PCSPProblem_iff, mem_yes_PCSPProblem_iff]
  exact ⟨Or.inl (CSP.not_wellFormed_malformedReject (fun _ : Unit => 3) ()),
    ⟨(fun _ hc => nomatch hc), ⟨fun _ => false, rfl⟩⟩⟩

-- Boundary check: at `N = 0`, the empty BMC `⟨[], [], []⟩` lies in `yes` while `malformedReject`
-- lies in `no`.
private example (M : Minion) :
    (⟨[], [], []⟩ : EncodedBMC) ∈ (PromiseMinorCondition M 0).yes ∧
      EncodedBMC.malformedReject ∈ (PromiseMinorCondition M 0).no := by
  refine ⟨?_, malformedReject_mem_no_PromiseMinorCondition M 0⟩
  rw [mem_yes_PromiseMinorCondition_iff]
  exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    (BipartiteMinorCondition.isTrivial_iff _).mpr
      ⟨fun u => Fin.elim0 u, fun v => Fin.elim0 v, fun _ ⟨_, h, _⟩ => nomatch h⟩⟩

-- Witness (`BBKO21` Example 3.3, p. 16): a concrete well-formed arity-4 encoded BMC belonging to
-- `(PromiseMinorCondition projMinion 4).no`.
private example :
    let mc : EncodedBMC :=
      ⟨[2], [4], [⟨0, 0, [1, 0, 0, 0]⟩, ⟨0, 0, [0, 1, 0, 0]⟩,
        ⟨0, 0, [0, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 0, 1]⟩]⟩
    mc.WellFormed ∧ mc.ArityBounded 4 ∧ mc ∈ (PromiseMinorCondition projMinion 4).no := by
  intro mc
  have hvalid : mc.WellFormed ∧ mc.ArityBounded 4 :=
    (EncodedBMC.validArityBound_eq_true_iff 4 mc).mp (by decide)
  refine ⟨hvalid.1, hvalid.2, fun hwf' _ hsat => ?_⟩
  rw [EncodedBMC.satisfies_toBMC_iff] at hsat
  obtain ⟨ζU, ζV, hζ⟩ := hsat
  have hstep : ∀ l : List ℕ, ⟨0, 0, l⟩ ∈ mc.identities →
      (ζU ⟨0, by decide⟩).val = l.getD (ζV ⟨0, by decide⟩).val 0 := fun l hl => by
    have h := hζ ⟨0, 0, l⟩ hl
    dsimp only [projMinion] at h
    exact (congrArg Fin.val h).trans (EncodedBMC.toMinorIdentity_map_val mc hwf' hl _)
  have h0 := hstep [1, 0, 0, 0] (by simp [mc])
  have h1 := hstep [0, 1, 0, 0] (by simp [mc])
  have h2 := hstep [0, 0, 1, 0] (by simp [mc])
  have h3 := hstep [0, 0, 0, 1] (by simp [mc])
  have hv : (ζV ⟨0, by decide⟩).val < 4 := (ζV ⟨0, by decide⟩).isLt
  match hval : (ζV ⟨0, by decide⟩).val, hv with
  | 0, _ =>
    rw [hval] at h0 h1
    simp at h0 h1
    omega
  | 1, _ =>
    rw [hval] at h0 h1
    simp at h0 h1
    omega
  | 2, _ =>
    rw [hval] at h0 h2
    simp at h0 h2
    omega
  | 3, _ =>
    rw [hval] at h0 h3
    simp at h0 h3
    omega

-- Boundary check: `isPPPower_iff` constructs a 1st pp-power of `oneInThreeVsNAE` from an explicit
-- `PPFormula` and derives `PPConstructible` and `MinionHom`.
private example :
    let T₁ : PCSPTemplate Unit (fun _ => 3) (Fin 1 → Bool) (Fin 1 → Bool) :=
      { src := ⟨fun () => {t | (fun i => t i 0) ∈ oneInThreeVsNAE.src.rel ()}⟩
        tgt := ⟨fun () => {t | (fun i => t i 0) ∈ oneInThreeVsNAE.tgt.rel ()}⟩
        hom := ⟨id, fun () _ ht => oneInThreeVsNAE.hom.map_rel ht⟩ }
    IsPPPower oneInThreeVsNAE T₁ ∧
      PPConstructible oneInThreeVsNAE T₁ ∧
      Nonempty (MinionHom (polMinion oneInThreeVsNAE) (polMinion T₁)) := by
  intro T₁
  let φ : PPFormula Unit (fun _ => 3) (3 * 1) :=
    ⟨0, [], [⟨(), fun i => Sum.inl (finProdFinEquiv (i, 0))⟩]⟩
  have hrel (A : RelStructure Unit (fun _ => 3) Bool) (t : Fin 3 → Fin 1 → Bool) :
      (fun i => t i 0) ∈ A.rel () ↔
        φ.eval A fun idx => t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
    rw [PPFormula.eval_iff]
    simp only [φ, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
      List.mem_singleton, forall_eq, exists_const, Function.comp_def, Sum.elim_inl,
      Equiv.symm_apply_apply]
  have hpow : IsPPPower oneInThreeVsNAE T₁ :=
    isPPPower_iff.mpr fun () => ⟨φ, hrel oneInThreeVsNAE.src, hrel oneInThreeVsNAE.tgt⟩
  exact ⟨hpow, PPConstructible.ppPower (.refl _) hpow, hpow.nonempty_minionHom⟩

-- Boundary check: empty source domain `Empty` (with a nonempty nullary relation) on both
-- `nonempty_minionHom_iff_satisfies_all_bmc` and `nonempty_minionHom_iff_satisfies_all_finite_bmc`,
-- infinite source domain `ℕ` on `nonempty_minionHom_iff_satisfies_all_bmc`, and finite-BMC
-- transfer on `oneInThreeVsNAE`.
private example (M₁ : Minion.{0}) :
    let T₀ : PCSPTemplate Unit (fun _ => 0) Empty Bool :=
      { src := ⟨fun () => Set.univ⟩
        tgt := ⟨fun () => Set.univ⟩
        hom := ⟨Empty.elim, fun () _ _ => trivial⟩ }
    let TNat : PCSPTemplate Unit (fun _ => 2) ℕ ℕ :=
      PCSPTemplate.ofCSP ⟨fun () => {t | t 0 ≤ t 1}⟩
    Nonempty (MinionHom M₁ (polMinion T₀)) ∧
      Nonempty (MinionHom projMinion (polMinion TNat)) ∧
      (∀ (U V : Type) [Finite U] [Finite V] (mc : BipartiteMinorCondition U V),
        (polMinion oneInThreeVsNAE).Satisfies mc → (polMinion oneInThreeVsNAE).Satisfies mc) := by
  intro T₀ TNat
  have hM₁ : ∀ n : ℕ+, (n : ℕ) = Nat.card Empty → Finite (M₁.ops n) :=
    fun n hn => absurd hn (by simp [n.ne_zero])
  have hpol₀ (n : ℕ+) : (polMinion T₀).ops n :=
    ⟨fun x => (x ⟨0, n.pos⟩).elim, isPromisePolymorphism_iff.mpr fun () _ _ => trivial⟩
  have hbmc := (nonempty_minionHom_iff_satisfies_all_bmc M₁ (polMinion T₀)).mpr
    fun _ _ mc _ => (Minion.satisfies_iff (polMinion T₀) mc).mpr
      ⟨fun u => hpol₀ (mc.arityU u), fun v => hpol₀ (mc.arityV v), fun e _ =>
        Subtype.ext <| funext fun x => (x ⟨0, (mc.arityU e.lhs).pos⟩).elim⟩
  have hfin := (nonempty_minionHom_iff_satisfies_all_finite_bmc (M₁ := M₁) T₀ hM₁).mp hbmc
  have hbmc' := (nonempty_minionHom_iff_satisfies_all_finite_bmc (M₁ := M₁) T₀ hM₁).mpr hfin
  have hnat : Nonempty (MinionHom projMinion (polMinion TNat)) :=
    (nonempty_minionHom_iff_satisfies_all_bmc projMinion (polMinion TNat)).mpr
      fun _ _ _ h => h.map (MinionHom.fromProj (polMinion TNat)
        ⟨fun x => x 0, isPromisePolymorphism_hom_proj TNat 0⟩)
  exact ⟨hbmc', hnat, (nonempty_minionHom_iff_satisfies_all_finite_bmc
    (M₁ := polMinion oneInThreeVsNAE) oneInThreeVsNAE fun _ _ => Subtype.finite).mp
    ⟨MinionHom.id _⟩⟩

end Cslib.Complexity.PCSP
