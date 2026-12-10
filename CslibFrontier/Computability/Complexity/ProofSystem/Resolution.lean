/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.Resolution.Interpolation.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# The Canonical Cook–Reckhow Resolution Proof System

This module packages ground propositional resolution as a canonical Cook–Reckhow refutation system
`Cslib.Logic.PL.Resolution.proofSystem : ProofSystem encCNF UNSAT`, checking forward-ordered
resolution certificates (`Cslib.Logic.PL.Resolution.ProofCert`) in polynomial time and falling back
to `[[]]` on malformed strings.

We prove three unconditional structural properties of `Resolution.proofSystem`:
1. **Uniform polynomial-time interpolation** (`proofSystem_hasPolyTimeInterpolation`), extracting
   De Morgan Craig interpolant circuits in polynomial time via `CNF.interpolantCode`
   [Krajíček][Krajicek1997], [Pudlák][Pudlak1997].
2. **Non-uniform feasible interpolation** (`proofSystem_hasFeasibleInterpolation`).
3. **Closure under restrictions** (`proofSystem_closedUnderRestrictions`), bounding restricted
   certificates polynomially via sublist-preserving proof restriction (`CNF.IsProof.restrictBy`).

## Main definitions

* `Cslib.Logic.PL.Resolution.ResRule`, `Cslib.Logic.PL.Resolution.ResLine`,
  `Cslib.Logic.PL.Resolution.ProofCert`: forward-ordered resolution certificates with
  `encResRule`, `encResLine`, `encProofCert`, and `proofCertDecoder`.
* `Cslib.Logic.PL.Resolution.validLineAt`, `Cslib.Logic.PL.Resolution.checkCert`: polynomial-time
  resolution verifier.
* `Cslib.Logic.PL.Resolution.proofSystem`: canonical Cook–Reckhow resolution proof system on
  `UNSAT`.

## Main results

* `Cslib.Logic.PL.Resolution.isProof_of_checkCert`,
  `Cslib.Logic.PL.Resolution.exists_checkCert_of_isProof`: exact equivalence between accepted
  `ProofCert`s and `CNF.IsProof` refutations.
* `Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation`,
  `Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation`: unconditional uniform and
  non-uniform feasible interpolation for `Resolution.proofSystem` [Krajicek1997], [Pudlak1997].
* `Cslib.Logic.PL.Resolution.proofSystem_closedUnderRestrictions`: unconditional polynomial-size
  closure under arbitrary partial assignments for `Resolution.proofSystem`.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][Robinson1965]
-/

public section

namespace Cslib.Logic.PL.Resolution

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.SplitCNFInstance
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Justification for a resolution step deriving a clause from two earlier lines on a pivot. -/
@[ext]
structure ResRule where
  /-- 0-based index of the positive-pivot premise line (`(pivot, true) ∈ c₁`). -/
  leftIdx : ℕ
  /-- 0-based index of the negative-pivot premise line (`(pivot, false) ∈ c₂`). -/
  rightIdx : ℕ
  /-- Pivot variable resolved between `leftIdx` and `rightIdx`. -/
  pivot : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResRule`, with premise indices `leftIdx`, `rightIdx` in unary and `pivot`
in binary (`encNat`). -/
enc_structure encResRule : ResRule where
  leftIdx : encUnary,
  rightIdx : encUnary,
  pivot : encNat

attribute [fun_prop] encResRule_leftIdx_polyTime encResRule_rightIdx_polyTime
  encResRule_pivot_polyTime encResRule_mk_polyTime

/-- One forward-order line of a certified resolution derivation. -/
@[ext]
structure ResLine where
  /-- Derived clause at this step. -/
  clause : Clause ℕ
  /-- `none` for an input clause of the formula; `some r` for resolving earlier lines
  `r.leftIdx` and `r.rightIdx` on pivot `r.pivot`. -/
  rule : Option ResRule
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResLine`. -/
enc_structure encResLine : ResLine where
  clause : (encClause encNat),
  rule : (encOption encResRule)

attribute [fun_prop] encResLine_clause_polyTime encResLine_rule_polyTime encResLine_mk_polyTime

private def resRuleDecoder : Decoder encResRule :=
  (Decoder.pair .unary (Decoder.pair .unary .nat)).map
    (fun ⟨l, r, v⟩ => ⟨l, r, v⟩) (fun r => (r.leftIdx, r.rightIdx, r.pivot))
    (fun ⟨_, _, _⟩ => rfl) (fun _ => rfl)

private def resLineDecoder : Decoder encResLine :=
  (Decoder.pair (.list (.pair .nat .bool)) (.option resRuleDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun l => (l.clause, l.rule))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Concrete certificate for a resolution refutation: the target CNF formula together with its
forward-ordered annotated lines. -/
@[ext]
structure ProofCert where
  /-- Target CNF formula being refuted. -/
  formula : CNF ℕ
  /-- Annotated resolution lines in forward (first-to-last) order. -/
  lines : List ResLine
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ProofCert`. -/
enc_structure encProofCert : ProofCert where
  formula : encCNF,
  lines : (encList encResLine)

attribute [fun_prop] encProofCert_formula_polyTime encProofCert_lines_polyTime
  encProofCert_mk_polyTime

/-- Total polynomial-time decoder for `encProofCert`. -/
def proofCertDecoder : Decoder encProofCert :=
  (Decoder.pair cnfDecoder (.list resLineDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.formula, c.lines))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

@[fun_prop]
private theorem computableInPolyTime_resolvent_nat :
    ComputableInPolyTime
      (fun q : (Clause ℕ × Clause ℕ) × ℕ => q.1.1.resolvent q.1.2 q.2)
      (encProd (encProd (encClause encNat) (encClause encNat)) encNat)
      (encClause encNat) := by
  unfold Clause.resolvent
  realize_ppt

/-- Checks whether `entry` at 0-based position `idx` of `lines` is a valid resolution step from
`φ` and earlier lines `< idx`. -/
@[expose] def validLineAt (φ : CNF ℕ) (lines : List ResLine) (entry : ResLine) (idx : ℕ) : Bool :=
  match entry.rule with
  | none => decide (entry.clause ∈ φ)
  | some r =>
    let c₁ := (lines.getD r.leftIdx default).clause
    let c₂ := (lines.getD r.rightIdx default).clause
    decide (r.leftIdx < idx) && decide (r.rightIdx < idx) &&
      decide ((r.pivot, true) ∈ c₁) && decide ((r.pivot, false) ∈ c₂) &&
      decide (c₁.resolvent c₂ r.pivot = entry.clause)

/-- Polynomial-time validity test for a resolution refutation certificate `ProofCert`. -/
@[expose] def checkCert (cert : ProofCert) : Bool :=
  (cert.lines.zipIdx.all fun p => validLineAt cert.formula cert.lines p.1 p.2) &&
    cert.lines.any fun entry => entry.clause.isEmpty

@[fun_prop]
theorem computableInPolyTime_checkCert :
    ComputableInPolyTime checkCert encProofCert encBool := by
  have hvalid : ComputableInPolyTime
      (fun q : ProofCert × (ResLine × ℕ) => validLineAt q.1.formula q.1.lines q.2.1 q.2.2)
      (encProd encProofCert (encProd encResLine encUnary)) encBool := by
    unfold validLineAt
    realize_ppt
  unfold checkCert
  realize_ppt

/-- Every accepted `ProofCert` yields a valid `CNF.IsProof` refutation of `cert.formula`. -/
theorem isProof_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    cert.formula.IsProof (cert.lines.map ResLine.clause).reverse ∧
      [] ∈ (cert.lines.map ResLine.clause).reverse := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := h
  have hpref : ∀ k ≤ cert.lines.length,
      cert.formula.IsProof ((cert.lines.take k).map ResLine.clause).reverse := by
    intro k hk
    induction k with
    | zero => simp only [List.take_zero, List.map_nil, List.reverse_nil]; exact .nil
    | succ k ih =>
      have hklt : k < cert.lines.length := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hklt)
      have hmem_zip : (cert.lines[k], k) ∈ cert.lines.zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hklt)
      have hv := hall (cert.lines[k], k) hmem_zip
      rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      unfold validLineAt at hv
      cases hrule : cert.lines[k].rule with
      | none =>
        rw [hrule, decide_eq_true_eq] at hv
        exact hprev.mem hv
      | some r =>
        rw [hrule] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hres⟩ := hv
        have hi₁_lt : r.leftIdx < cert.lines.length := hi₁.trans hklt
        have hi₂_lt : r.rightIdx < cert.lines.length := hi₂.trans hklt
        have hc₁_eq :
            (cert.lines.getD r.leftIdx default).clause = cert.lines[r.leftIdx].clause := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁_lt, Option.getD_some]
        have hc₂_eq :
            (cert.lines.getD r.rightIdx default).clause = cert.lines[r.rightIdx].clause := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂_lt, Option.getD_some]
        rw [hc₁_eq] at hv₁ hres
        rw [hc₂_eq] at hv₂ hres
        have hmem_take (i : ℕ) (hi : i < k) :
            (cert.lines[i]'(hi.trans hklt)).clause ∈
              ((cert.lines.take k).map ResLine.clause).reverse := by
          rw [List.mem_reverse, List.mem_map]
          exact ⟨cert.lines[i]'(hi.trans hklt),
            List.mem_take_iff_getElem.2 ⟨i, Nat.lt_min.2 ⟨hi, hi.trans hklt⟩, rfl⟩, rfl⟩
        rw [← hres]
        exact hprev.resolvent r.pivot (hmem_take r.leftIdx hi₁) (hmem_take r.rightIdx hi₂) hv₁ hv₂
  refine ⟨by simpa only [List.take_length] using hpref cert.lines.length le_rfl, ?_⟩
  rw [List.mem_reverse, List.mem_map]
  exact ⟨entry₀, hentry₀, List.isEmpty_iff.1 hempty₀⟩

private theorem validLineAt_append_singleton {φ : CNF ℕ} {lines : List ResLine}
    {newEntry : ResLine} {p : ResLine × ℕ} (hlt : p.2 < lines.length)
    (hold : validLineAt φ lines p.1 p.2 = true) :
    validLineAt φ (lines ++ [newEntry]) p.1 p.2 = true := by
  rcases p with ⟨⟨pe_c, pe_r⟩, idx⟩
  dsimp only at hlt hold ⊢
  unfold validLineAt at hold ⊢
  cases pe_r with
  | none => exact hold
  | some r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hold ⊢
    obtain ⟨⟨⟨⟨hj₁, hj₂⟩, hu₁⟩, hu₂⟩, hres⟩ := hold
    have hd₁ : (lines ++ [newEntry]).getD r.leftIdx default = lines.getD r.leftIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hj₁.trans hlt)]
    have hd₂ : (lines ++ [newEntry]).getD r.rightIdx default = lines.getD r.rightIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hj₂.trans hlt)]
    rw [hd₁, hd₂]
    exact ⟨⟨⟨⟨hj₁, hj₂⟩, hu₁⟩, hu₂⟩, hres⟩

private theorem forall_zipIdx_validLineAt_append {φ : CNF ℕ} {lines : List ResLine}
    {e : ResLine} (hold : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true)
    (hnew : validLineAt φ (lines ++ [e]) e lines.length = true) :
    ∀ p ∈ (lines ++ [e]).zipIdx, validLineAt φ (lines ++ [e]) p.1 p.2 = true := by
  rintro ⟨pe, idx⟩ hp
  have hsome : (lines ++ [e])[idx]? = some pe := List.mem_zipIdx_iff_getElem?.1 hp
  have hp_lt : idx < (lines ++ [e]).length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; cases hsome
  rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hsome
  subst hsome
  by_cases hlt : idx < lines.length
  · rw [List.getElem_append_left hlt]
    exact validLineAt_append_singleton hlt
      (hold (lines[idx], idx) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hlt)))
  · have heq : idx = lines.length := by
      simp only [List.length_append, List.length_singleton] at hp_lt; omega
    simpa only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      using hnew

private theorem exists_validLines_of_isProof {φ : CNF ℕ} :
    ∀ {ls : List (Clause ℕ)}, φ.IsProof ls →
      ∃ lines : List ResLine,
        lines.map ResLine.clause = ls.reverse ∧
          ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true := by
  intro ls h
  induction h with
  | nil => exact ⟨[], rfl, by simp⟩
  | @mem ls₀ c _ hc ih =>
    obtain ⟨lines, hmap, hval⟩ := ih
    refine ⟨lines ++ [⟨c, none⟩],
      by simp only [List.map_append, hmap, List.reverse_cons]; rfl,
      forall_zipIdx_validLineAt_append hval (by simp only [validLineAt, decide_eq_true_eq, hc])⟩
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨lines, hmap, hval⟩ := ih
    have hc₁_mem : c₁ ∈ lines.map ResLine.clause := by rw [hmap, List.mem_reverse]; exact h₁
    have hc₂_mem : c₂ ∈ lines.map ResLine.clause := by rw [hmap, List.mem_reverse]; exact h₂
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hc₁_mem
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hc₂_mem
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 he₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 he₂
    let newE : ResLine :=
      ⟨lines[i₁].clause.resolvent lines[i₂].clause v, some ⟨i₁, i₂, v⟩⟩
    refine ⟨lines ++ [newE],
      by simp only [newE, List.map_append, hmap, List.reverse_cons]; rfl,
      forall_zipIdx_validLineAt_append hval ?_⟩
    have hd₁ : ((lines ++ [newE]).getD i₁ default).clause = lines[i₁].clause := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₁,
        List.getElem?_eq_getElem hi₁, Option.getD_some]
    have hd₂ : ((lines ++ [newE]).getD i₂ default).clause = lines[i₂].clause := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₂,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
    simp only [newE, validLineAt, hd₁, hd₂, hi₁, hi₂, hv₁, hv₂, decide_true, Bool.and_self]

/-- Every `CNF.IsProof` refutation of `φ` can be annotated into an accepted `ProofCert` with the
exact same clauses. -/
theorem exists_checkCert_of_isProof {φ : CNF ℕ} {ls : List (Clause ℕ)}
    (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ lines : List ResLine,
      lines.map ResLine.clause = ls.reverse ∧ checkCert ⟨φ, lines⟩ = true := by
  obtain ⟨lines, hmap, hval⟩ := exists_validLines_of_isProof h
  refine ⟨lines, hmap, ?_⟩
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  refine ⟨hval, ?_⟩
  have hnil_mem : [] ∈ lines.map ResLine.clause := by rw [hmap, List.mem_reverse]; exact hnil
  obtain ⟨entry, hentry, hempty⟩ := List.mem_map.1 hnil_mem
  exact ⟨entry, hentry, List.isEmpty_iff.2 hempty⟩

/-- Evaluates a decoded `ProofCert` to the refuted formula if `checkCert` accepts, else `[[]]`. -/
@[expose] def evalCert (cert : ProofCert) : CNF ℕ :=
  if checkCert cert then cert.formula else [[]]

/-- **The canonical Cook–Reckhow Resolution proof system** on `UNSAT`: decodes `π` into a
`ProofCert`, checks every resolution step in polynomial time, and falls back to `[[]]` on invalid
certificates. -/
def proofSystem : ProofSystem encCNF UNSAT where
  toFun π := evalCert (proofCertDecoder.decode π)
  computable :=
    (computableInPolyTime_checkCert.comp proofCertDecoder.computableInPolyTime).ite'
      (encProofCert_formula_polyTime proofCertDecoder.computableInPolyTime)
      (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only [evalCert]
      split_ifs with h
      · obtain ⟨hproof, hnil⟩ := isProof_of_checkCert h
        exact (hproof.derives hnil).not_satisfiable
      · exact empty_clause_mem_UNSAT
    · obtain ⟨_, ls, hproof, hnil, _⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hφ
      obtain ⟨lines, -, hck⟩ := exists_checkCert_of_isProof hproof hnil
      refine ⟨encProofCert ⟨φ, lines⟩, ?_⟩
      dsimp only [evalCert]
      simp only [proofCertDecoder.decode_enc, hck, ↓reduceIte]

/-- Evaluates `Resolution.proofSystem` on any proof string `π`. -/
theorem proofSystem_apply (π : List Bool) :
    proofSystem π = evalCert (proofCertDecoder.decode π) := by
  rw [proofSystem]

private def linesOfCert (cert : ProofCert) : List (Clause (ℕ ⊕ (ℕ ⊕ ℕ))) :=
  (if checkCert cert then (cert.lines.map ResLine.clause).reverse else [[]]).map
    (Clause.relabel natToSplitVar)

private theorem computableInPolyTime_linesOfCert :
    ComputableInPolyTime linesOfCert encProofCert (encList (encClause encSplitVar)) := by
  have hrel := Clause.computableInPolyTime_relabel computableInPolyTime_natToSplitVar
  unfold linesOfCert
  realize_ppt

/-- **Unconditional polynomial-time interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]: `Resolution.proofSystem` extracts De Morgan interpolant circuits in
polynomial time via `CNF.interpolantCode`. -/
theorem proofSystem_hasPolyTimeInterpolation : proofSystem.HasPolyTimeInterpolation := by
  let linesOf : SplitCNFInstance × List Bool → List (Clause (ℕ ⊕ (ℕ ⊕ ℕ))) := fun p =>
    linesOfCert (proofCertDecoder.decode p.2)
  have hlinesOf : ComputableInPolyTime linesOf (encProd encSplitCNF encBits)
      (encList (encClause encSplitVar)) := by
    have hdec := proofCertDecoder.computableInPolyTime
    have hlc := computableInPolyTime_linesOfCert
    realize_ppt
  let extract : SplitCNFInstance × List Bool → List (Boolean.Op × List ℕ) × List ℕ := fun p =>
    CNF.interpolantCode p.1.shared p.1.left p.1.right (linesOf p)
  have hextract : ComputableInPolyTime extract (encProd encSplitCNF encBits) Boolean.encCode := by
    have hcode := CNF.computableInPolyTime_interpolantCode encNat encNat
    dsimp only [extract]
    realize_ppt
  refine ⟨extract, hextract, fun I π hsb hπ => ?_⟩
  rw [proofSystem_apply] at hπ
  have hid : I.toCNF.relabel natToSplitVar = I.left.appendShared I.right := by
    simp only [SplitCNFInstance.toCNF, CNF.relabel, List.map_map]
    refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
    simp only [Function.comp_apply, Clause.relabel, List.map_map]
    refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
    rcases l with ⟨v, b⟩
    simp only [Function.comp_apply, Prod.map, id_eq, natToSplitVar_splitVarToNat]
  have hp_cert : (I.left.appendShared I.right).IsProof (linesOfCert (proofCertDecoder.decode π)) ∧
      [] ∈ linesOfCert (proofCertDecoder.decode π) := by
    set cert := proofCertDecoder.decode π
    unfold evalCert at hπ
    unfold linesOfCert
    split_ifs at hπ ⊢ with hck
    · obtain ⟨hproofNat, hnilNat⟩ := isProof_of_checkCert hck
      rw [hπ] at hproofNat
      exact ⟨hid ▸ hproofNat.relabel natToSplitVar_injective, List.mem_map.2 ⟨[], hnilNat, rfl⟩⟩
    · have happ_eq : I.left.appendShared I.right = [[]] := by
        rw [← hid, ← hπ]
        rfl
      rw [happ_eq]
      exact ⟨CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self⟩
  obtain ⟨C, hof, _, hint⟩ :=
    CNF.IsProof.ofCode_interpolantCode hp_cert.1 hp_cert.2 hsb.1 hsb.2
  exact ⟨C, hof, hint⟩

/-- **Unconditional feasible interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]. -/
theorem proofSystem_hasFeasibleInterpolation : proofSystem.HasFeasibleInterpolation :=
  proofSystem_hasPolyTimeInterpolation.hasFeasibleInterpolation

/-! ### Closure under restrictions for `Resolution.proofSystem` -/

private theorem length_encList_le_of_forall₂ {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => (encA x).length ≤ (encB y).length) xs ys) :
    (encList encA xs).length ≤ (encList encB ys).length := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih => enc_len [encList_cons]

private theorem length_encList_le_of_forall {α : Type} (encA : α ↪ List Bool)
    {xs : List α} {B : ℕ} (hB : ∀ x ∈ xs, (encA x).length ≤ B) :
    (encList encA xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp only [encList_nil, List.length_nil, Nat.zero_le]
  | cons x xs ih =>
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    enc_len [encList_cons]

private theorem length_enc_le_of_mem_encList {α : Type} (encA : α ↪ List Bool)
    {x : α} {xs : List α} (hx : x ∈ xs) :
    (encA x).length ≤ (encList encA xs).length := by
  have hsub : [x].Sublist xs := List.singleton_sublist.2 hx
  have hlen := length_encList_sublist encA hsub
  have hx_le : (encA x).length ≤ (encList encA [x]).length := by enc_len [encList_cons, encList_nil]
  exact hx_le.trans hlen

/-- **Unconditional closure under restrictions for `Resolution.proofSystem`**: restricting a
certified resolution refutation by any partial assignment `ρ : ℕ → Option Bool` yields a valid
`ProofCert` of `(proofSystem π).restrictBy ρ` of length bounded by a fixed polynomial in `|π|`. -/
theorem proofSystem_closedUnderRestrictions : proofSystem.ClosedUnderRestrictions := by
  obtain ⟨qDec, hqDec⟩ :=
    proofCertDecoder.computableInPolyTime.polyBounded_length.exists_polynomial
  refine ⟨.C 32 * qDec ^ 2 + .C 64 * qDec + .C 3 + .X, fun ρ π => ?_⟩
  set cert := proofCertDecoder.decode π with hcert
  by_cases hck : checkCert cert = true
  · obtain ⟨hproof, hnil⟩ := isProof_of_checkCert hck
    obtain ⟨ls', hproof', hsub, ks, hks, -, hF⟩ := hproof.restrictBy ρ
    obtain ⟨c₀, hc₀, hsub₀⟩ := hsub [] hnil (by simp)
    obtain ⟨lines', hmap', hck'⟩ :=
      exists_checkCert_of_isProof hproof' (List.sublist_nil.1 hsub₀ ▸ hc₀)
    let cert' : ProofCert := ⟨cert.formula.restrictBy ρ, lines'⟩
    refine ⟨encProofCert cert', by
      simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, ← hcert, hck, hck',
        ↓reduceIte, cert'], ?_⟩
    set M := (encProofCert cert).length
    have hM_le : M ≤ qDec.eval π.length := hqDec π
    have hlines_M : (encList encResLine cert.lines).length ≤ M := by
      dsimp only [M]; enc_len [encProofCert_apply]
    have hform_le : (encCNF cert'.formula).length ≤ M := by
      have hcert_f : (encCNF cert.formula).length ≤ M := by
        dsimp only [M]; enc_len [encProofCert_apply]
      have hflt : (encCNF (cert.formula.restrictBy ρ)).length ≤ (encCNF cert.formula).length := by
        unfold CNF.restrictBy encCNF
        exact (length_encList_le_of_forall₂ _ _ (List.forall₂_map_left_iff.2
          (List.forall₂_same.2 fun _ _ => length_encList_sublist _ List.filter_sublist))).trans
          (length_encList_sublist _ List.filter_sublist)
      exact hflt.trans hcert_f
    have hlen_lines' : lines'.length ≤ M := by
      have h1 : lines'.length = ls'.length := by
        simpa only [List.length_map, List.length_reverse] using congrArg List.length hmap'
      have h2 : ls'.length ≤ cert.lines.length := by
        have := hF.length_eq
        have := hks.length_le
        simp only [List.length_reverse, List.length_map] at this
        omega
      exact (h1 ▸ h2).trans ((SizedListEncoding.length_le (encA := encResLine)
        (encL := encList encResLine) cert.lines).trans hlines_M)
    have hclause_M : ∀ e' ∈ lines', (encClause encNat e'.clause).length ≤ M := by
      intro e' he'
      have hc' : e'.clause ∈ ls' := List.mem_reverse.1 (hmap' ▸ List.mem_map_of_mem he')
      obtain ⟨i, hi, heq'⟩ := List.mem_iff_getElem.1 hc'
      have hik : i < ks.length := hF.length_eq ▸ hi
      obtain ⟨e, he, heq⟩ :=
        List.mem_map.1 (List.mem_reverse.1 (hks.subset (List.getElem_mem hik)))
      have h1 : (encClause encNat e'.clause).length ≤ (encClause encNat e.clause).length :=
        length_encList_sublist _ (heq' ▸ heq ▸ hF.get hi hik)
      have h2 : (encClause encNat e.clause).length ≤ (encResLine e).length := by
        enc_len [encResLine_apply]
      exact h1.trans (h2.trans ((length_enc_le_of_mem_encList encResLine he).trans hlines_M))
    have hall_valid := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hck').1
    have hline_bound : ∀ e' ∈ lines', (encResLine e').length ≤ 14 * M + 28 := by
      intro e' he'
      have hc'_le := hclause_M e' he'
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he'
      have hv := hall_valid (lines'[idx], idx)
        (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hidx))
      unfold validLineAt at hv
      cases hrule : lines'[idx].rule with
      | none => enc_len [encResLine_apply, hrule, encOption_none]
      | some r =>
        rw [hrule] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨hl, hr⟩, hpiv⟩, -⟩, -⟩ := hv
        have hl_lt : r.leftIdx < lines'.length := hl.trans hidx
        have hl_M : r.leftIdx ≤ M := by omega
        have hr_M : r.rightIdx ≤ M := by omega
        have hpiv_in : (r.pivot, true) ∈ lines'[r.leftIdx].clause := by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_lt,
            Option.getD_some] using hpiv
        have hpiv_M : (encNat r.pivot).length ≤ M := by
          have h1 :
              (encNat r.pivot).length ≤ (encProd encNat encBool (r.pivot, true)).length := by
            enc_len
          exact h1.trans ((length_enc_le_of_mem_encList (encProd encNat encBool) hpiv_in).trans
            (hclause_M _ (List.getElem_mem hl_lt)))
        enc_len [encResLine_apply, hrule, encOption_some, encResRule_apply]
    have hlist_le := (length_encList_le_of_forall encResLine hline_bound).trans
      (Nat.mul_le_mul_right (2 * (14 * M + 28) + 2) hlen_lines')
    have h0 : (encProofCert cert').length ≤
        2 * (encCNF cert'.formula).length + 2 + (encList encResLine lines').length := by
      dsimp only [cert']; enc_len [encProofCert_apply]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    nlinarith
  · refine ⟨π, ?_, ?_⟩
    · simp only [proofSystem_apply, evalCert, ← hcert, hck, CNF.restrictBy]
      rfl
    · simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega

end Cslib.Logic.PL.Resolution
