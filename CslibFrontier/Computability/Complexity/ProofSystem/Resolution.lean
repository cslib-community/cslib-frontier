/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Logics.Propositional.CNF.PolyTime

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
3. **Polynomial-time restriction closure** (`proofSystem_hasPolyTimeRestriction`), replaying forward
   resolution steps under any partial assignment `partialAssignOf assign` while preserving a strict
   `List.Sublist` clause invariant.

## Main definitions

* `Cslib.Logic.PL.Resolution.ResLine`, `Cslib.Logic.PL.Resolution.ProofCert`: forward-ordered
  resolution certificates with `encResLine`, `encProofCert`, and `proofCertDecoder`.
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
* `Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeRestriction`: unconditional polynomial-time
  restriction closure for `Resolution.proofSystem`.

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

/-- Encoding of an optional resolution-step justification `((i₁, i₂), v)` with premise indices
`i₁, i₂` in unary and pivot variable `v` in binary. -/
abbrev encResRule : Option ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encOption (encProd (encProd encUnary encUnary) encNat)

/-- One forward-order line of a certified resolution derivation. -/
@[ext]
structure ResLine where
  /-- Derived clause at this step. -/
  clause : Clause ℕ
  /-- `none` for an input clause of the formula; `some ((i₁, i₂), v)` for resolving earlier lines
  `i₁` and `i₂` on pivot `v`. -/
  rule : Option ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResLine`. -/
enc_structure encResLine : ResLine where
  clause : (encClause encNat),
  rule : encResRule

attribute [fun_prop] encResLine_clause_polyTime encResLine_rule_polyTime encResLine_mk_polyTime

/-- Total polynomial-time decoder for `encResLine`. -/
def resLineDecoder : Decoder encResLine :=
  (Decoder.pair (.list (.pair .nat .bool))
    (.option (.pair (.pair .unary .unary) .nat))).map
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

private theorem computableInPolyTime_resolvent_nat :
    ComputableInPolyTime
      (fun q : (Clause ℕ × Clause ℕ) × ℕ => q.1.1.resolvent q.1.2 q.2)
      (encProd (encProd (encClause encNat) (encClause encNat)) encNat)
      (encClause encNat) := by
  unfold Clause.resolvent
  have hq := id' (encIn := encProd (encProd (encClause encNat) (encClause encNat)) encNat)
  exact listAppend'
    (filterWithInput hq.fst'.fst'
      (decide_not (decide_eq' (snd _ _) ((fst _ _).snd'.prod (const true)))))
    (filterWithInput hq.fst'.snd'
      (decide_not (decide_eq' (snd _ _) ((fst _ _).snd'.prod (const false)))))

/-- Checks whether `entry` at 0-based position `idx` of `lines` is a valid resolution step from
`φ` and earlier lines `< idx`. -/
@[expose] def validLineAt (φ : CNF ℕ) (lines : List ResLine) (entry : ResLine) (idx : ℕ) : Bool :=
  match entry.rule with
  | none => decide (entry.clause ∈ φ)
  | some ((i₁, i₂), v) =>
    let c₁ := (lines.getD i₁ default).clause
    let c₂ := (lines.getD i₂ default).clause
    decide (i₁ < idx) && decide (i₂ < idx) &&
      decide ((v, true) ∈ c₁) && decide ((v, false) ∈ c₂) &&
      decide (c₁.resolvent c₂ v = entry.clause)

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
    have hrule := encResLine_rule_polyTime (snd encProofCert (encProd encResLine encUnary)).fst'
    have hnone : ComputableInPolyTime
        (fun q : ProofCert × (ResLine × ℕ) => decide (q.2.1.clause ∈ q.1.formula))
        (encProd encProofCert (encProd encResLine encUnary)) encBool :=
      decide_mem (encProofCert_formula_polyTime (fst _ _))
        (encResLine_clause_polyTime (snd _ _).fst')
    have hsome : ComputableInPolyTime
        (fun r : (ProofCert × (ResLine × ℕ)) × ((ℕ × ℕ) × ℕ) =>
          let c₁ := (r.1.1.lines.getD r.2.1.1 default).clause
          let c₂ := (r.1.1.lines.getD r.2.1.2 default).clause
          decide (r.2.1.1 < r.1.2.2) && decide (r.2.1.2 < r.1.2.2) &&
            decide ((r.2.2, true) ∈ c₁) && decide ((r.2.2, false) ∈ c₂) &&
            decide (c₁.resolvent c₂ r.2.2 = r.1.2.1.clause))
        (encProd (encProd encProofCert (encProd encResLine encUnary))
          (encProd (encProd encUnary encUnary) encNat))
        encBool := by
      have hr := id' (encIn := encProd (encProd encProofCert (encProd encResLine encUnary))
        (encProd (encProd encUnary encUnary) encNat))
      have hlines := encProofCert_lines_polyTime hr.fst'.fst'
      have hi₁ := hr.snd'.fst'.fst'
      have hi₂ := hr.snd'.fst'.snd'
      have hv := hr.snd'.snd'
      have hidx := hr.fst'.snd'.snd'
      have hc := encResLine_clause_polyTime hr.fst'.snd'.fst'
      have hc₁ := encResLine_clause_polyTime (listGetDWithInput hlines hi₁ default)
      have hc₂ := encResLine_clause_polyTime (listGetDWithInput hlines hi₂ default)
      exact bool_and'
        (bool_and'
          (bool_and'
            (bool_and' (unary_lt.comp (hi₁.prod hidx)) (unary_lt.comp (hi₂.prod hidx)))
            (decide_mem hc₁ (hv.prod (const true))))
          (decide_mem hc₂ (hv.prod (const false))))
        (decide_eq' (computableInPolyTime_resolvent_nat.comp ((hc₁.prod hc₂).prod hv)) hc)
    have heq : (fun q : ProofCert × (ResLine × ℕ) =>
        validLineAt q.1.formula q.1.lines q.2.1 q.2.2) =
        fun q => q.2.1.rule.elim (decide (q.2.1.clause ∈ q.1.formula))
          (fun t =>
            let c₁ := (q.1.lines.getD t.1.1 default).clause
            let c₂ := (q.1.lines.getD t.1.2 default).clause
            decide (t.1.1 < q.2.2) && decide (t.1.2 < q.2.2) &&
              decide ((t.2, true) ∈ c₁) && decide ((t.2, false) ∈ c₂) &&
              decide (c₁.resolvent c₂ t.2 = q.2.1.clause)) := by
      funext q
      unfold validLineAt
      rcases q.2.1.rule with _ | ⟨⟨_, _⟩, _⟩ <;> rfl
    rw [heq]
    exact optionElimWithInput hrule hnone hsome
  unfold checkCert
  exact bool_and'
    (allWithInput ((zipIdx encResLine).comp (encProofCert_lines_polyTime id')) hvalid)
    (anyWithInput (encProofCert_lines_polyTime id')
      ((listIsEmpty' (encProd encNat encBool)).comp (encResLine_clause_polyTime (snd _ _))))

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
      | some t =>
        rcases t with ⟨⟨i₁, i₂⟩, v⟩
        rw [hrule] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hres⟩ := hv
        have hi₁_lt : i₁ < cert.lines.length := hi₁.trans hklt
        have hi₂_lt : i₂ < cert.lines.length := hi₂.trans hklt
        have hc₁_eq : (cert.lines.getD i₁ default).clause = cert.lines[i₁].clause := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁_lt, Option.getD_some]
        have hc₂_eq : (cert.lines.getD i₂ default).clause = cert.lines[i₂].clause := by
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
        exact hprev.resolvent v (hmem_take i₁ hi₁) (hmem_take i₂ hi₂) hv₁ hv₂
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
  | some t =>
    rcases t with ⟨⟨j₁, j₂⟩, u⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hold ⊢
    obtain ⟨⟨⟨⟨hj₁, hj₂⟩, hu₁⟩, hu₂⟩, hres⟩ := hold
    have hd₁ : (lines ++ [newEntry]).getD j₁ default = lines.getD j₁ default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hj₁.trans hlt)]
    have hd₂ : (lines ++ [newEntry]).getD j₂ default = lines.getD j₂ default := by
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
      ⟨lines[i₁].clause.resolvent lines[i₂].clause v, some ((i₁, i₂), v)⟩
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

private theorem isProof_relabel_iff {V W : Type*} [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {φ : CNF V} {ls : List (Clause V)} :
    (φ.relabel f).IsProof (ls.map (Clause.relabel f)) → φ.IsProof ls := by
  have hcl_inj : Function.Injective (Clause.relabel f) :=
    Function.Injective.list_map fun ⟨_, _⟩ ⟨_, _⟩ h => by
      simp only [Prod.map, id_eq, Prod.mk.injEq] at h; exact Prod.ext (hf h.1) h.2
  intro h
  induction ls with
  | nil => exact .nil
  | cons c ls ih =>
    rw [List.map_cons] at h
    generalize hhead_eq : Clause.relabel f c = c_rel at h
    generalize htail_eq : ls.map (Clause.relabel f) = ls_rel at h
    cases h with
    | mem hprev hc =>
      subst hhead_eq htail_eq
      obtain ⟨d, hd, heq⟩ := List.mem_map.1 hc
      exact (ih hprev).mem (hcl_inj heq ▸ hd)
    | @resolvent _ c₁w c₂w w hprev h₁ h₂ hw₁ hw₂ =>
      subst htail_eq
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 h₁
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 h₂
      obtain ⟨⟨v, b₁⟩, hv₁, hb₁⟩ := List.mem_map.1 hw₁
      obtain ⟨⟨v', b₂⟩, hv₂, hb₂⟩ := List.mem_map.1 hw₂
      simp only [Prod.map, id_eq, Prod.mk.injEq] at hb₁ hb₂
      obtain ⟨rfl, rfl⟩ := hb₁
      obtain ⟨hvv', rfl⟩ := hb₂
      obtain rfl : v = v' := (hf hvv').symm
      rw [← Clause.relabel_resolvent hf] at hhead_eq
      exact (hcl_inj hhead_eq) ▸ (ih hprev).resolvent v hc₁ hc₂ hv₁ hv₂

private def linesOfCert (cert : ProofCert) : List (Clause (ℕ ⊕ (ℕ ⊕ ℕ))) :=
  (if checkCert cert then (cert.lines.map ResLine.clause).reverse else [[]]).map
    (Clause.relabel natToSplitVar)

private theorem computableInPolyTime_linesOfCert :
    ComputableInPolyTime linesOfCert encProofCert (encList (encClause encSplitVar)) := by
  have hlsNat : ComputableInPolyTime
      (fun cert : ProofCert =>
        if checkCert cert then (cert.lines.map ResLine.clause).reverse else [[]])
      encProofCert encCNF :=
    computableInPolyTime_checkCert.ite'
      ((listReverse (encClause encNat)).comp
        ((map (encResLine_clause_polyTime id')).comp (encProofCert_lines_polyTime id')))
      (const [[]])
  exact (map (Clause.computableInPolyTime_relabel computableInPolyTime_natToSplitVar)).comp hlsNat

/-- **Unconditional polynomial-time interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]: `Resolution.proofSystem` extracts De Morgan interpolant circuits in
polynomial time via `CNF.interpolantCode`. -/
theorem proofSystem_hasPolyTimeInterpolation : proofSystem.HasPolyTimeInterpolation := by
  let linesOf : SplitCNFInstance × List Bool → List (Clause (ℕ ⊕ (ℕ ⊕ ℕ))) := fun p =>
    linesOfCert (proofCertDecoder.decode p.2)
  have hlinesOf : ComputableInPolyTime linesOf (encProd encSplitCNF encBits)
      (encList (encClause encSplitVar)) :=
    computableInPolyTime_linesOfCert.comp
      (proofCertDecoder.computableInPolyTime.comp (snd encSplitCNF encBits))
  let extract : SplitCNFInstance × List Bool → List (Boolean.Op × List ℕ) × List ℕ := fun p =>
    CNF.interpolantCode p.1.shared p.1.left p.1.right (linesOf p)
  have hextract : ComputableInPolyTime extract (encProd encSplitCNF encBits) Boolean.encCode := by
    have hin := id' (encIn := encProd encSplitCNF encBits)
    have htuple :=
      (encSplitCNF_shared_polyTime hin.fst').prod
        (((encSplitCNF_left_polyTime hin.fst').prod
          (encSplitCNF_right_polyTime hin.fst')).prod hlinesOf)
    exact ((CNF.computableInPolyTime_interpolantCode encNat encNat).comp htuple).of_enc_eq
      fun _ => rfl
  refine ⟨extract, hextract, fun I π hsb hπ => ?_⟩
  rw [proofSystem_apply] at hπ
  have hls_proof : ∀ cert : ProofCert, evalCert cert = I.toCNF →
      (I.left.appendShared I.right).IsProof (linesOfCert cert) ∧ [] ∈ linesOfCert cert := by
    intro cert hform_ev
    unfold evalCert at hform_ev
    unfold linesOfCert
    split_ifs at hform_ev ⊢ with hck
    · obtain ⟨hproofNat, hnilNat⟩ := isProof_of_checkCert hck
      rw [hform_ev] at hproofNat
      have hmap_back :
          ((cert.lines.map ResLine.clause).reverse.map (Clause.relabel natToSplitVar)).map
            (Clause.relabel splitVarToNat) =
            (cert.lines.map ResLine.clause).reverse := by
        rw [List.map_map]
        refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
        simp only [Function.comp_apply, Clause.relabel, List.map_map]
        refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
        rcases l with ⟨m, b⟩
        simp only [Function.comp_apply, Prod.map, id_eq, splitVarToNat_natToSplitVar]
      refine ⟨isProof_relabel_iff splitVarToNat_injective
        (by rw [hmap_back]; exact hproofNat), ?_⟩
      rw [List.mem_map]
      exact ⟨[], hnilNat, rfl⟩
    · have happ_eq : I.left.appendShared I.right = [[]] := by
        have hrel := congrArg (CNF.relabel natToSplitVar) hform_ev.symm
        have hid : (I.toCNF).relabel natToSplitVar = I.left.appendShared I.right := by
          simp only [SplitCNFInstance.toCNF, CNF.relabel, List.map_map]
          refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
          dsimp only [Function.comp_apply]
          unfold Clause.relabel
          rw [List.map_map]
          refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
          rcases l with ⟨v, b⟩
          simp only [Function.comp_apply, Prod.map, id_eq, natToSplitVar_splitVarToNat]
        rw [← hid, hrel]
        rfl
      rw [happ_eq]
      exact ⟨CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self⟩
  have hp_cert := hls_proof (proofCertDecoder.decode π) hπ
  obtain ⟨C, hof, _, hint⟩ :=
    CNF.IsProof.ofCode_interpolantCode hp_cert.1 hp_cert.2 hsb.1 hsb.2
  exact ⟨C, hof, hint⟩

/-- **Unconditional feasible interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]. -/
theorem proofSystem_hasFeasibleInterpolation : proofSystem.HasFeasibleInterpolation :=
  proofSystem_hasPolyTimeInterpolation.hasFeasibleInterpolation

/-! ### Polynomial-time restriction closure for `Resolution.proofSystem` -/

/-- Fold state for restricting a `ProofCert`: accumulated restricted lines (in forward order) and,
for each original line index, the optional index of a restricted line that is a sublist of it. -/
private abbrev ResRestrictState : Type := List ResLine × List (Option ℕ)

/-- Encoding of `ResRestrictState`. -/
private abbrev encResRestrictState : ResRestrictState ↪ List Bool :=
  encProd (encList encResLine) (encList (encOption encUnary))

private def restrictResBoth (st : ResRestrictState) (j₁ j₂ v : ℕ) : ResRestrictState :=
  let c₁' := (st.1.getD j₁ default).clause
  let c₂' := (st.1.getD j₂ default).clause
  if decide ((v, true) ∉ c₁') then (st.1, st.2 ++ [some j₁])
  else if decide ((v, false) ∉ c₂') then (st.1, st.2 ++ [some j₂])
  else (st.1 ++ [⟨c₁'.resolvent c₂' v, some ((j₁, j₂), v)⟩], st.2 ++ [some st.1.length])

private def restrictResLookup (st : ResRestrictState) (v : ℕ) :
    Option ℕ × Option ℕ → ResRestrictState
  | (none, none) => (st.1, st.2 ++ [none])
  | (none, some j₂) => (st.1, st.2 ++ [some j₂])
  | (some j₁, none) => (st.1, st.2 ++ [some j₁])
  | (some j₁, some j₂) => restrictResBoth st j₁ j₂ v

private def restrictResStep (assign : Clause ℕ) (st : ResRestrictState)
    (entry : ResLine) : ResRestrictState :=
  if entry.clause.any fun l => decide (partialAssignOf assign l.1 = some l.2) then
    (st.1, st.2 ++ [none])
  else
    match entry.rule with
    | none =>
      let c' := entry.clause.filter fun l => decide (partialAssignOf assign l.1 = none)
      (st.1 ++ [⟨c', none⟩], st.2 ++ [some st.1.length])
    | some ((i₁, i₂), v) =>
      restrictResLookup st v (st.2.getD i₁ none, st.2.getD i₂ none)

private abbrev encRestrictInput :
    ((Clause ℕ × ResRestrictState) × ResLine) ↪ List Bool :=
  encProd (encProd (encClause encNat) encResRestrictState) encResLine

private theorem computableInPolyTime_restrictResBoth :
    ComputableInPolyTime
      (fun p : ((ResRestrictState × ℕ) × ℕ) × ℕ =>
        restrictResBoth p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encResRestrictState encUnary) encUnary) encNat)
      encResRestrictState := by
  unfold restrictResBoth
  have hp := id' (encIn := encProd (encProd (encProd encResRestrictState encUnary) encUnary) encNat)
  have hout := hp.fst'.fst'.fst'.fst'
  have hmap := hp.fst'.fst'.fst'.snd'
  have hj₁ := hp.fst'.fst'.snd'
  have hj₂ := hp.fst'.snd'
  have hv := hp.snd'
  have hc₁' := encResLine_clause_polyTime (listGetDWithInput hout hj₁ default)
  have hc₂' := encResLine_clause_polyTime (listGetDWithInput hout hj₂ default)
  have hnot₁ := ComputableInPolyTime.decide_not (decide_mem hc₁' (hv.prod (const true)))
  have hnot₂ := ComputableInPolyTime.decide_not (decide_mem hc₂' (hv.prod (const false)))
  have hkeep₁ := hout.prod (listAppend' hmap (cons' ((optionSome encUnary).comp hj₁) (const [])))
  have hkeep₂ := hout.prod (listAppend' hmap (cons' ((optionSome encUnary).comp hj₂) (const [])))
  have hc'_res := computableInPolyTime_resolvent_nat.comp ((hc₁'.prod hc₂').prod hv)
  have hrule_res := (optionSome (encProd (encProd encUnary encUnary) encNat)).comp
    ((hj₁.prod hj₂).prod hv)
  have hboth := (listAppend' hout (cons' (encResLine_mk_polyTime hc'_res hrule_res)
      (const []))).prod
    (listAppend' hmap
      (cons' ((optionSome encUnary).comp ((length_list encResLine).comp hout)) (const [])))
  exact hnot₁.ite' hkeep₁ (hnot₂.ite' hkeep₂ hboth)

private abbrev encLookupIn :
    ((ResRestrictState × ℕ) × (Option ℕ × Option ℕ)) ↪ List Bool :=
  encProd (encProd encResRestrictState encNat) (encProd (encOption encUnary) (encOption encUnary))

private theorem computableInPolyTime_restrictResLookup :
    ComputableInPolyTime
      (fun x : (ResRestrictState × ℕ) × (Option ℕ × Option ℕ) =>
        restrictResLookup x.1.1 x.1.2 x.2)
      encLookupIn encResRestrictState := by
  have hx := id' (encIn := encLookupIn)
  have hst := hx.fst'.fst'
  have hout := hst.fst'
  have hmap := hst.snd'
  have hv := hx.fst'.snd'
  have hm₁ := hx.snd'.fst'
  have hm₂ := hx.snd'.snd'
  have hxu := id' (encIn := encProd encLookupIn encUnary)
  have hm₁_none := optionElimWithInput
    (body := fun (x : (ResRestrictState × ℕ) × (Option ℕ × Option ℕ)) (j₂ : ℕ) =>
      (x.1.1.1, x.1.1.2 ++ [some j₂]))
    hm₂
    (hout.prod (listAppend' hmap (const [none])))
    ((hout.comp hxu.fst').prod
      (listAppend' (hmap.comp hxu.fst')
        (cons' ((optionSome encUnary).comp hxu.snd') (const []))))
  have hxuu := id' (encIn := encProd (encProd encLookupIn encUnary) encUnary)
  have hm₁_some := optionElimWithInput
    (fallback := fun s : ((ResRestrictState × ℕ) × (Option ℕ × Option ℕ)) × ℕ =>
      (s.1.1.1.1, s.1.1.1.2 ++ [some s.2]))
    (body := fun (s : ((ResRestrictState × ℕ) × (Option ℕ × Option ℕ)) × ℕ) (j₂ : ℕ) =>
      restrictResBoth s.1.1.1 s.2 j₂ s.1.1.2)
    (hm₂.comp hxu.fst')
    ((hout.comp hxu.fst').prod
      (listAppend' (hmap.comp hxu.fst')
        (cons' ((optionSome encUnary).comp hxu.snd') (const []))))
    ((computableInPolyTime_restrictResBoth.comp
      ((((hst.comp hxuu.fst'.fst').prod hxuu.fst'.snd').prod hxuu.snd').prod
        (hv.comp hxuu.fst'.fst'))).of_enc_eq fun _ => rfl)
  have heq : (fun x : (ResRestrictState × ℕ) × (Option ℕ × Option ℕ) =>
      restrictResLookup x.1.1 x.1.2 x.2) =
      fun x =>
        x.2.1.elim
          (x.2.2.elim (x.1.1.1, x.1.1.2 ++ [none]) fun j₂ => (x.1.1.1, x.1.1.2 ++ [some j₂]))
          (fun j₁ =>
            x.2.2.elim (x.1.1.1, x.1.1.2 ++ [some j₁]) fun j₂ =>
              restrictResBoth x.1.1 j₁ j₂ x.1.2) := by
    funext ⟨⟨_, _⟩, ⟨m₁, m₂⟩⟩
    cases m₁ <;> cases m₂ <;> rfl
  rw [heq]
  exact optionElimWithInput
    (body := fun (x : (ResRestrictState × ℕ) × (Option ℕ × Option ℕ)) (j₁ : ℕ) =>
      x.2.2.elim (x.1.1.1, x.1.1.2 ++ [some j₁]) fun j₂ =>
        restrictResBoth x.1.1 j₁ j₂ x.1.2)
    hm₁ hm₁_none hm₁_some

private theorem computableInPolyTime_restrictResStep :
    ComputableInPolyTime
      (fun q : (Clause ℕ × ResRestrictState) × ResLine => restrictResStep q.1.1 q.1.2 q.2)
      encRestrictInput encResRestrictState := by
  have hq := id' (encIn := encRestrictInput)
  have hassign := hq.fst'.fst'
  have hst := hq.fst'.snd'
  have hout := hst.fst'
  have hmap := hst.snd'
  have hc := encResLine_clause_polyTime hq.snd'
  have hrule := encResLine_rule_polyTime hq.snd'
  have hsat : ComputableInPolyTime
      (fun q : (Clause ℕ × ResRestrictState) × ResLine =>
        q.2.clause.any fun l => decide (partialAssignOf q.1.1 l.1 = some l.2))
      encRestrictInput encBool :=
    anyWithInput hc (decide_eq'
      (computableInPolyTime_partialAssignOf.comp
        ((hassign.comp (fst _ _)).prod (snd _ _).fst'))
      ((optionSome encBool).comp (snd _ _).snd'))
  have hpushNone : ComputableInPolyTime
      (fun q : (Clause ℕ × ResRestrictState) × ResLine => (q.1.2.1, q.1.2.2 ++ [none]))
      encRestrictInput encResRestrictState :=
    hout.prod (listAppend' hmap (const [none]))
  have hnoneBranch : ComputableInPolyTime
      (fun q : (Clause ℕ × ResRestrictState) × ResLine =>
        let c' := q.2.clause.filter fun l => decide (partialAssignOf q.1.1 l.1 = none)
        (q.1.2.1 ++ [⟨c', none⟩], q.1.2.2 ++ [some q.1.2.1.length]))
      encRestrictInput encResRestrictState := by
    have hc' := filterWithInput
      (test := fun (q : (Clause ℕ × ResRestrictState) × ResLine) (l : Literal ℕ) =>
        decide (partialAssignOf q.1.1 l.1 = none))
      hc (decide_eq'
        (computableInPolyTime_partialAssignOf.comp
          ((hassign.comp (fst _ _)).prod (snd _ _).fst'))
        (const none))
    exact (listAppend' hout (cons' (encResLine_mk_polyTime hc' (const none)) (const []))).prod
      (listAppend' hmap
        (cons' ((optionSome encUnary).comp ((length_list encResLine).comp hout)) (const [])))
  have hr := id' (encIn := encProd encRestrictInput (encProd (encProd encUnary encUnary) encNat))
  have hmap_r := hmap.comp hr.fst'
  have hsomeBranch : ComputableInPolyTime
      (fun r : ((Clause ℕ × ResRestrictState) × ResLine) × ((ℕ × ℕ) × ℕ) =>
        restrictResLookup r.1.1.2 r.2.2
          (r.1.1.2.2.getD r.2.1.1 none, r.1.1.2.2.getD r.2.1.2 none))
      (encProd encRestrictInput (encProd (encProd encUnary encUnary) encNat))
      encResRestrictState :=
    (computableInPolyTime_restrictResLookup.comp
      (((hst.comp hr.fst').prod hr.snd'.snd').prod
        ((listGetDWithInput hmap_r hr.snd'.fst'.fst' none).prod
          (listGetDWithInput hmap_r hr.snd'.fst'.snd' none)))).of_enc_eq fun _ => rfl
  have heq : (fun q : (Clause ℕ × ResRestrictState) × ResLine => restrictResStep q.1.1 q.1.2 q.2) =
      fun q =>
        if q.2.clause.any fun l => decide (partialAssignOf q.1.1 l.1 = some l.2) then
          (q.1.2.1, q.1.2.2 ++ [none])
        else
          q.2.rule.elim
            (let c' := q.2.clause.filter fun l => decide (partialAssignOf q.1.1 l.1 = none);
              (q.1.2.1 ++ [⟨c', none⟩], q.1.2.2 ++ [some q.1.2.1.length]))
            (fun t =>
              restrictResLookup q.1.2 t.2 (q.1.2.2.getD t.1.1 none, q.1.2.2.getD t.1.2 none)) := by
    funext q
    unfold restrictResStep
    split_ifs with h1
    · rfl
    · rcases q.2.rule with _ | ⟨⟨_, _⟩, _⟩ <;> rfl
  rw [heq]
  exact hsat.ite' hpushNone (optionElimWithInput hrule hnoneBranch hsomeBranch)

private def resFoldInvariant (x : Clause ℕ × ProofCert) (consumed : List ResLine)
    (st : ResRestrictState) : Prop :=
  let ρ := partialAssignOf x.1
  let cert := x.2
  st.2.length = consumed.length ∧
    st.1.length ≤ consumed.length ∧
    (∀ m ∈ st.2, ∀ j, m = some j → j < st.1.length) ∧
    (∀ k (hk : k < consumed.length) j, st.2[k]? = some (some j) →
      ∃ hlt : j < st.1.length, st.1[j].clause.Sublist consumed[k].clause) ∧
    (∀ e ∈ st.1, (encResLine e).length ≤ 20 * (encProofCert cert).length + 32) ∧
    (∀ p ∈ st.1.zipIdx, validLineAt (cert.formula.restrictBy ρ) st.1 p.1 p.2 = true) ∧
    (∀ e ∈ st.1, ∀ l ∈ e.clause, ρ l.1 = none) ∧
    (∀ k (hk : k < consumed.length),
      (∀ l ∈ consumed[k].clause, ρ l.1 ≠ some l.2) →
        ∃ j, st.2[k]? = some (some j))

private theorem resolvent_sublist_of_sublist {c₁ c₂ c₁' c₂' : Clause ℕ} {v : ℕ}
    (h₁ : c₁'.Sublist c₁) (h₂ : c₂'.Sublist c₂) :
    (c₁'.resolvent c₂' v).Sublist (c₁.resolvent c₂ v) :=
  (h₁.filter _).append (h₂.filter _)

private theorem sublist_resolvent_left_of_notMem {c₁ c₂ c₁' : Clause ℕ} {v : ℕ}
    (h₁ : c₁'.Sublist c₁) (hv : (v, true) ∉ c₁') :
    c₁'.Sublist (c₁.resolvent c₂ v) := by
  have heq : c₁'.filter (· ≠ (v, true)) = c₁' :=
    List.filter_eq_self.2 fun l hl => decide_eq_true fun h => hv (h ▸ hl)
  rw [Clause.resolvent, ← heq]
  exact (h₁.filter _).trans (List.sublist_append_left _ _)

private theorem sublist_resolvent_right_of_notMem {c₁ c₂ c₂' : Clause ℕ} {v : ℕ}
    (h₂ : c₂'.Sublist c₂) (hv : (v, false) ∉ c₂') :
    c₂'.Sublist (c₁.resolvent c₂ v) := by
  have heq : c₂'.filter (· ≠ (v, false)) = c₂' :=
    List.filter_eq_self.2 fun l hl => decide_eq_true fun h => hv (h ▸ hl)
  rw [Clause.resolvent, ← heq]
  exact (h₂.filter _).trans (List.sublist_append_right _ _)

private theorem length_encResLine_bound {cert : ProofCert} {entry : ResLine}
    (hentry : entry ∈ cert.lines) {c' : Clause ℕ} (hc' : c'.Sublist entry.clause)
    {r' : Option ((ℕ × ℕ) × ℕ)}
    (hr' : r' = none ∨ ∃ j₁ j₂ v i₁ i₂, r' = some ((j₁, j₂), v) ∧
      j₁ ≤ cert.lines.length ∧ j₂ ≤ cert.lines.length ∧ entry.rule = some ((i₁, i₂), v)) :
    (encResLine ⟨c', r'⟩).length ≤ 20 * (encProofCert cert).length + 32 := by
  have he_le : (encResLine entry).length ≤ (encProofCert cert).length :=
    (length_le_encList_of_mem encResLine hentry).trans (encProofCert_lines_length_le cert)
  have hlines_len : cert.lines.length ≤ (encProofCert cert).length :=
    (SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine)
      cert.lines).trans (encProofCert_lines_length_le cert)
  have hc'_le : (encClause encNat c').length ≤ (encProofCert cert).length :=
    (length_encList_sublist (encProd encNat encBool) hc').trans
      ((encResLine_clause_length_le entry).trans he_le)
  have hr'_le : (encResRule r').length ≤ 7 * (encProofCert cert).length + 8 := by
    rcases hr' with rfl | ⟨j₁, j₂, v, i₁, i₂, rfl, hj₁, hj₂, hrule_entry⟩
    · simp only [encResRule, encOption_none, List.length_nil]; omega
    · have hv_le : (encNat v).length ≤ (encProofCert cert).length := by
        have hrule_le := (encResLine_rule_length_le entry).trans he_le
        rw [hrule_entry] at hrule_le
        simp only [encResRule, encOption_some, List.length_cons, length_encProd] at hrule_le
        omega
      simp only [encResRule, encOption_some, List.length_cons, length_encProd, encUnary_apply,
        List.length_replicate]
      omega
  simp only [encResLine_apply, encResLineFields, length_encProd]
  omega

private theorem getElem?_append_singleton_of_len {α : Type*} {l : List α} {a : α} {n : ℕ}
    (h : l.length = n) : (l ++ [a])[n]? = some a := by subst h; simp

private theorem computableInPolyTime_restrictBy_formula :
    ComputableInPolyTime
      (fun p : Clause ℕ × CNF ℕ => p.2.restrictBy (partialAssignOf p.1))
      (encProd (encClause encNat) encCNF) encCNF := by
  unfold CNF.restrictBy
  have hassign := fst (encClause encNat) encCNF
  have hphi := snd (encClause encNat) encCNF
  have hunsat : ComputableInPolyTime
      (fun q : (Clause ℕ × CNF ℕ) × Clause ℕ =>
        decide (∀ l ∈ q.2, partialAssignOf q.1.1 l.1 ≠ some l.2))
      (encProd (encProd (encClause encNat) encCNF) (encClause encNat)) encBool := by
    have heq : (fun q : (Clause ℕ × CNF ℕ) × Clause ℕ =>
        decide (∀ l ∈ q.2, partialAssignOf q.1.1 l.1 ≠ some l.2)) =
        fun q => q.2.all fun l => decide (partialAssignOf q.1.1 l.1 ≠ some l.2) := by
      funext q
      rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
      exact forall₂_congr fun _ _ => decide_eq_true_iff.symm
    rw [heq]
    refine allWithInput (snd _ _) ?_
    exact ComputableInPolyTime.decide_not (decide_eq'
      (computableInPolyTime_partialAssignOf.comp
        ((hassign.comp (fst _ _).fst').prod (snd _ _).fst'))
      ((optionSome encBool).comp (snd _ _).snd'))
  have hfilt := filterWithInput
    (test := fun (x : Clause ℕ × CNF ℕ) (c : Clause ℕ) =>
      decide (∀ l ∈ c, partialAssignOf x.1 l.1 ≠ some l.2))
    hphi hunsat
  exact mapWithInput hfilt
    (filterWithInput (snd _ _)
      (decide_eq'
        (computableInPolyTime_partialAssignOf.comp
          ((hassign.comp (fst _ _).fst').prod (snd _ _).fst'))
        (const none)))

/-- Preserves `resFoldInvariant` when skipping/aliasing the current line to `opt` without pushing
a new output line. -/
private theorem resFoldInvariant_keep {x : Clause ℕ × ProofCert} {consumed : List ResLine}
    {st : ResRestrictState} {entry : ResLine} (hinv : resFoldInvariant x consumed st)
    (opt : Option ℕ)
    (hopt : ∀ j, opt = some j → ∃ hlt : j < st.1.length, st.1[j].clause.Sublist entry.clause)
    (hck_opt : (∀ l ∈ entry.clause, partialAssignOf x.1 l.1 ≠ some l.2) → ∃ j, opt = some j) :
    resFoldInvariant x (consumed ++ [entry]) (st.1, st.2 ++ [opt]) := by
  obtain ⟨hlen2, hlen1, hm_lt, hsub_at, hsize_e, hv1, hv2, hv3⟩ := hinv
  refine ⟨by simp [hlen2], by simp; omega, ?_, ?_, hsize_e, hv1, hv2, ?_⟩
  · intro m hm j hj
    rcases List.mem_append.1 hm with hm | hm
    · exact hm_lt m hm j hj
    · rw [List.mem_singleton] at hm
      subst hm
      exact (hopt j hj).1
  · intro k hk j hj
    by_cases hkl : k < consumed.length
    · rw [List.getElem?_append_left (hlen2 ▸ hkl)] at hj
      rw [List.getElem_append_left hkl]
      exact hsub_at k hkl j hj
    · have hkeq : k = consumed.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst hkeq
      rw [getElem?_append_singleton_of_len hlen2, Option.some.injEq] at hj
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact hopt j hj
  · intro k hk hunsat
    by_cases hkl : k < consumed.length
    · rw [List.getElem?_append_left (hlen2 ▸ hkl)]
      rw [List.getElem_append_left hkl] at hunsat
      exact hv3 k hkl hunsat
    · have hkeq : k = consumed.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst hkeq
      rw [getElem?_append_singleton_of_len hlen2]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hunsat
      obtain ⟨j, hj⟩ := hck_opt hunsat
      exact ⟨j, congrArg some hj⟩

/-- Preserves `resFoldInvariant` when emitting a new restricted line `newE` at index `st.1.length`.
-/
private theorem resFoldInvariant_push {x : Clause ℕ × ProofCert} {consumed : List ResLine}
    {st : ResRestrictState} {entry newE : ResLine} (hinv : resFoldInvariant x consumed st)
    (hsubE : newE.clause.Sublist entry.clause)
    (hsizeE : (encResLine newE).length ≤ 20 * (encProofCert x.2).length + 32)
    (hnew_val : validLineAt (x.2.formula.restrictBy (partialAssignOf x.1))
      (st.1 ++ [newE]) newE st.1.length = true)
    (hnew_none : ∀ l ∈ newE.clause, partialAssignOf x.1 l.1 = none) :
    resFoldInvariant x (consumed ++ [entry]) (st.1 ++ [newE], st.2 ++ [some st.1.length]) := by
  obtain ⟨hlen2, hlen1, hm_lt, hsub_at, hsize_e, hv1, hv2, hv3⟩ := hinv
  refine ⟨by simp [hlen2], by simp; omega, ?_, ?_, ?_,
    forall_zipIdx_validLineAt_append hv1 hnew_val, ?_, ?_⟩
  · intro m hm j hj
    simp only [List.length_append, List.length_singleton]
    rcases List.mem_append.1 hm with hm | hm
    · exact Nat.lt_succ_of_lt (hm_lt m hm j hj)
    · rw [List.mem_singleton] at hm
      cases hm.symm.trans hj
      exact Nat.lt_succ_self _
  · intro k hk j hj
    by_cases hkl : k < consumed.length
    · rw [List.getElem?_append_left (hlen2 ▸ hkl)] at hj
      obtain ⟨hjlt, hsubk⟩ := hsub_at k hkl j hj
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left hjlt, List.getElem_append_left hkl]
      exact hsubk
    · have hkeq : k = consumed.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst hkeq
      rw [getElem?_append_singleton_of_len hlen2, Option.some.injEq, Option.some.injEq] at hj
      subst hj
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact hsubE
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hsize_e e he
    · rw [List.mem_singleton] at he
      subst he
      exact hsizeE
  · intro e he l hl
    rcases List.mem_append.1 he with he | he
    · exact hv2 e he l hl
    · rw [List.mem_singleton] at he
      subst he
      exact hnew_none l hl
  · intro k hk hunsat
    by_cases hkl : k < consumed.length
    · rw [List.getElem?_append_left (hlen2 ▸ hkl)]
      rw [List.getElem_append_left hkl] at hunsat
      exact hv3 k hkl hunsat
    · have hkeq : k = consumed.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst hkeq
      rw [getElem?_append_singleton_of_len hlen2]
      exact ⟨st.1.length, rfl⟩

/-- Preserves `resFoldInvariant` across a resolution step `entry.rule = some ((i₁, i₂), v)` when
`entry.clause` is not satisfied by `partialAssignOf x.1`. -/
private theorem resFoldInvariant_step_resolvent {x : Clause ℕ × ProofCert} {consumed : List ResLine}
    {st : ResRestrictState} {entry : ResLine} {i₁ i₂ v : ℕ}
    (hinv : resFoldInvariant x consumed st) (hentry_mem : entry ∈ x.2.lines)
    (hcons_len : consumed.length < x.2.lines.length) (hrule : entry.rule = some ((i₁, i₂), v))
    (hi₁ : i₁ < consumed.length) (hi₂ : i₂ < consumed.length)
    (hres_eq : consumed[i₁].clause.resolvent consumed[i₂].clause v = entry.clause)
    (hunsat_entry : ∀ l ∈ entry.clause, partialAssignOf x.1 l.1 ≠ some l.2) :
    resFoldInvariant x (consumed ++ [entry])
      (restrictResLookup st v (st.2.getD i₁ none, st.2.getD i₂ none)) := by
  have ⟨hlen2, hlen1, _, hsub_at, _, _, hv2, hv3⟩ := hinv
  have hsat_of_none (i : ℕ) (hi : i < consumed.length) (hnone : st.2.getD i none = none) :
      ∃ l ∈ consumed[i].clause, partialAssignOf x.1 l.1 = some l.2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hv3 i hi hnot
    simp only [List.getD_eq_getElem?_getD, hj, Option.getD_some] at hnone
    cases hnone
  have hst2_some (i : ℕ) (hi : i < consumed.length) (j : ℕ) (hsome : st.2.getD i none = some j) :
      st.2[i]? = some (some j) := by
    rw [List.getElem?_eq_getElem (hlen2 ▸ hi)]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen2 ▸ hi),
      Option.getD_some] using congrArg some hsome
  have hkeep (j : ℕ) (hj : j < st.1.length)
      (hsub : st.1[j].clause.Sublist (consumed[i₁].clause.resolvent consumed[i₂].clause v)) :
      resFoldInvariant x (consumed ++ [entry]) (st.1, st.2 ++ [some j]) := by
    refine resFoldInvariant_keep hinv (some j) (fun j' hj' => ?_) (fun _ => ⟨j, rfl⟩)
    cases Option.some.inj hj'
    exact ⟨hj, hres_eq ▸ hsub⟩
  have hnot_lit (j : ℕ) (hj : j < st.1.length) (b : Bool)
      (hρ : partialAssignOf x.1 v = some (!b)) : (v, b) ∉ st.1[j].clause := fun hmem =>
    absurd (hρ.symm.trans (hv2 st.1[j] (List.getElem_mem hj) (v, b) hmem))
      (by cases b <;> simp)
  cases hm₁ : st.2.getD i₁ none with
  | none =>
    obtain ⟨l₁, hl₁, hρ₁⟩ := hsat_of_none i₁ hi₁ hm₁
    have hl₁_eq : l₁ = (v, true) :=
      Clause.eq_of_mem_of_notMem_resolvent_left hl₁ fun hmem =>
        hunsat_entry l₁ (hres_eq ▸ hmem) hρ₁
    subst hl₁_eq
    cases hm₂ : st.2.getD i₂ none with
    | none =>
      obtain ⟨l₂, hl₂, hρ₂⟩ := hsat_of_none i₂ hi₂ hm₂
      have hl₂_eq : l₂ = (v, false) :=
        Clause.eq_of_mem_of_notMem_resolvent_right hl₂ fun hmem =>
          hunsat_entry l₂ (hres_eq ▸ hmem) hρ₂
      subst hl₂_eq
      exact absurd (hρ₁.symm.trans hρ₂) (by simp)
    | some j₂ =>
      dsimp only [restrictResLookup, restrictResBoth]
      obtain ⟨hj₂_lt, hsub₂⟩ := hsub_at i₂ hi₂ j₂ (hst2_some i₂ hi₂ j₂ hm₂)
      exact hkeep j₂ hj₂_lt
        (sublist_resolvent_right_of_notMem hsub₂ (hnot_lit j₂ hj₂_lt false hρ₁))
  | some j₁ =>
    obtain ⟨hj₁_lt, hsub₁⟩ := hsub_at i₁ hi₁ j₁ (hst2_some i₁ hi₁ j₁ hm₁)
    cases hm₂ : st.2.getD i₂ none with
    | none =>
      dsimp only [restrictResLookup]
      obtain ⟨l₂, hl₂, hρ₂⟩ := hsat_of_none i₂ hi₂ hm₂
      have hl₂_eq : l₂ = (v, false) :=
        Clause.eq_of_mem_of_notMem_resolvent_right hl₂ fun hmem =>
          hunsat_entry l₂ (hres_eq ▸ hmem) hρ₂
      subst hl₂_eq
      exact hkeep j₁ hj₁_lt
        (sublist_resolvent_left_of_notMem hsub₁ (hnot_lit j₁ hj₁_lt true hρ₂))
    | some j₂ =>
      dsimp only [restrictResLookup, restrictResBoth]
      obtain ⟨hj₂_lt, hsub₂⟩ := hsub_at i₂ hi₂ j₂ (hst2_some i₂ hi₂ j₂ hm₂)
      have hget (j : ℕ) (hj : j < st.1.length) : (st.1.getD j default).clause = st.1[j].clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hget j₁ hj₁_lt, hget j₂ hj₂_lt]
      split_ifs with hvt hvf
      · exact hkeep j₁ hj₁_lt (sublist_resolvent_left_of_notMem hsub₁ (of_decide_eq_true hvt))
      · exact hkeep j₂ hj₂_lt (sublist_resolvent_right_of_notMem hsub₂ (of_decide_eq_true hvf))
      · have hvt_mem : (v, true) ∈ st.1[j₁].clause := by
          by_contra hnm; exact hvt (decide_eq_true hnm)
        have hvf_mem : (v, false) ∈ st.1[j₂].clause := by
          by_contra hnm; exact hvf (decide_eq_true hnm)
        let c' := st.1[j₁].clause.resolvent st.1[j₂].clause v
        have hsub_c' : c'.Sublist entry.clause :=
          hres_eq ▸ resolvent_sublist_of_sublist hsub₁ hsub₂
        let newLine : ResLine := ⟨c', some ((j₁, j₂), v)⟩
        refine resFoldInvariant_push hinv hsub_c'
          (length_encResLine_bound hentry_mem hsub_c'
            (Or.inr ⟨j₁, j₂, v, i₁, i₂, rfl,
              (Nat.le_of_lt hj₁_lt).trans (hlen1.trans (Nat.le_of_lt hcons_len)),
              (Nat.le_of_lt hj₂_lt).trans (hlen1.trans (Nat.le_of_lt hcons_len)), hrule⟩)) ?_ ?_
        · have hd (j : ℕ) (hj : j < st.1.length) :
              ((st.1 ++ [newLine]).getD j default).clause = st.1[j].clause := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
              List.getElem?_eq_getElem hj, Option.getD_some]
          simp only [validLineAt, hj₁_lt, hj₂_lt, decide_true, Bool.and_self, Bool.true_and]
          rw [hd j₁ hj₁_lt, hd j₂ hj₂_lt]
          simp only [hvt_mem, hvf_mem, decide_true, Bool.and_self]
        · intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
          · exact hv2 st.1[j₁] (List.getElem_mem hj₁_lt) l hl₁
          · exact hv2 st.1[j₂] (List.getElem_mem hj₂_lt) l hl₂

/-- Preserves `resFoldInvariant` across one step `restrictResStep` on a certified proof prefix. -/
private theorem resFoldInvariant_step {x : Clause ℕ × ProofCert} {consumed : List ResLine}
    {st : ResRestrictState} {entry : ResLine}
    (hpref : consumed ++ [entry] <+: if checkCert x.2 then x.2.lines else [])
    (hinv : resFoldInvariant x consumed st) :
    resFoldInvariant x (consumed ++ [entry]) (restrictResStep x.1 st entry) := by
  have hck : checkCert x.2 = true := by
    by_contra hnot
    simp only [Bool.eq_false_iff.2 hnot, Bool.false_eq_true, ↓reduceIte] at hpref
    obtain ⟨rest, hrest⟩ := hpref
    have hlen := congrArg List.length hrest
    simp at hlen
  have hpref_lines : consumed ++ [entry] <+: x.2.lines := by
    simpa only [hck, ↓reduceIte] using hpref
  have hentry_mem : entry ∈ x.2.lines := hpref_lines.subset (by simp)
  have hcons_len : consumed.length < x.2.lines.length := by
    have hp := hpref_lines.length_le
    simp only [List.length_append, List.length_singleton] at hp
    omega
  have hcons_eq : x.2.lines[consumed.length] = entry := by
    obtain ⟨rest, hrest⟩ := hpref_lines
    have h1 : ((consumed ++ [entry]) ++ rest)[consumed.length]'(by simp) = entry := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
    simpa only [hrest] using h1
  have hget_prev (i : ℕ) (hi : i < consumed.length) :
      (x.2.lines.getD i default).clause = consumed[i].clause := by
    obtain ⟨rest, hrest⟩ := hpref_lines
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi.trans hcons_len), Option.getD_some]
    have h1 : (consumed ++ ([entry] ++ rest))[i]'(by simp; omega) = consumed[i] :=
      List.getElem_append_left hi
    have h2 : consumed ++ ([entry] ++ rest) = x.2.lines := by rw [← List.append_assoc, hrest]
    exact congrArg ResLine.clause (by simpa only [h2] using h1)
  have hck_all : ∀ p ∈ x.2.lines.zipIdx, validLineAt x.2.formula x.2.lines p.1 p.2 = true := by
    have hck' := hck
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at hck'
    exact hck'.1
  have hv_cur : validLineAt x.2.formula x.2.lines entry consumed.length = true :=
    hck_all (entry, consumed.length)
      (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hcons_len, hcons_eq]))
  unfold restrictResStep
  split_ifs with hsat
  · refine resFoldInvariant_keep hinv none (fun _ hj => by cases hj) fun hunsat => ?_
    obtain ⟨l, hl, hsome⟩ := List.any_eq_true.1 hsat
    exact absurd (of_decide_eq_true hsome) (hunsat l hl)
  · have hunsat_entry : ∀ l ∈ entry.clause, partialAssignOf x.1 l.1 ≠ some l.2 :=
      fun l hl heq => hsat (List.any_eq_true.2 ⟨l, hl, decide_eq_true heq⟩)
    cases hrule : entry.rule with
    | none =>
      dsimp only
      rw [validLineAt, hrule, decide_eq_true_eq] at hv_cur
      let c' := entry.clause.filter fun l => decide (partialAssignOf x.1 l.1 = none)
      refine resFoldInvariant_push (newE := ⟨c', none⟩) hinv List.filter_sublist
        (length_encResLine_bound hentry_mem List.filter_sublist (Or.inl rfl)) ?_
        (fun l hl => of_decide_eq_true (List.mem_filter.1 hl).2)
      simp only [validLineAt, decide_eq_true_eq, CNF.mem_restrictBy]
      exact ⟨entry.clause, hv_cur, hunsat_entry, rfl⟩
    | some t =>
      rcases t with ⟨⟨i₁, i₂⟩, v⟩
      dsimp only
      rw [validLineAt, hrule] at hv_cur
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_cur
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, -⟩, -⟩, hres_eq⟩ := hv_cur
      rw [hget_prev i₁ hi₁, hget_prev i₂ hi₂] at hres_eq
      exact resFoldInvariant_step_resolvent hinv hentry_mem hcons_len hrule hi₁ hi₂ hres_eq
        hunsat_entry

/-- Encoding size bound on intermediate fold states satisfying `resFoldInvariant`. -/
private theorem resFoldInvariant_size_le {x : Clause ℕ × ProofCert} {consumed : List ResLine}
    {st : ResRestrictState} (hpref : consumed <+: if checkCert x.2 then x.2.lines else [])
    (hinv : resFoldInvariant x consumed st) :
    (encResRestrictState st).length ≤
      (x.2.lines.length + 1) * (96 * (encProofCert x.2).length + 160) + 16 := by
  obtain ⟨hlen2, hlen1, hm_lt, -, hsize_e, -, -, -⟩ := hinv
  have hcons_le : consumed.length ≤ x.2.lines.length := by
    by_cases hck : checkCert x.2 = true
    · simpa only [hck, ↓reduceIte] using hpref.length_le
    · have hp := hpref.length_le
      simp only [Bool.eq_false_iff.2 hck, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hp
      omega
  have hlines_len : x.2.lines.length ≤ (encProofCert x.2).length :=
    (SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine)
      x.2.lines).trans (encProofCert_lines_length_le x.2)
  have hb₁ : (encList encResLine st.1).length ≤
      st.1.length * (2 * (20 * (encProofCert x.2).length + 32) + 1) :=
    length_encList_le encResLine st.1 hsize_e
  have hb₂ : (encList (encOption encUnary) st.2).length ≤
      st.2.length * (2 * ((encProofCert x.2).length + 1) + 1) := by
    refine length_encList_le (encOption encUnary) st.2 fun m hm => ?_
    cases m with
    | none =>
      simp only [encOption_none, List.length_nil]
      omega
    | some j =>
      have hj : j < st.1.length := hm_lt (some j) hm j rfl
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega
  have hm1 : st.1.length * (2 * (20 * (encProofCert x.2).length + 32) + 1) ≤
      x.2.lines.length * (40 * (encProofCert x.2).length + 65) :=
    Nat.mul_le_mul (hlen1.trans hcons_le) (by omega)
  have hm2 : st.2.length * (2 * ((encProofCert x.2).length + 1) + 1) ≤
      x.2.lines.length * (2 * (encProofCert x.2).length + 3) :=
    Nat.mul_le_mul (hlen2 ▸ hcons_le) (by omega)
  simp only [encResRestrictState, length_encProd]
  nlinarith

/-- **Unconditional polynomial-time restriction for `Resolution.proofSystem`**: replaying each
forward resolution step under `partialAssignOf assign` emits a valid restricted `ProofCert` in
polynomial time. -/
theorem proofSystem_hasPolyTimeRestriction : proofSystem.HasPolyTimeRestriction := by
  let checkedLines : Clause ℕ × ProofCert → List ResLine := fun x =>
    if checkCert x.2 then x.2.lines else []
  have hcheckedLines : ComputableInPolyTime checkedLines
      (encProd (encClause encNat) encProofCert) (encList encResLine) :=
    (computableInPolyTime_checkCert.comp (snd _ _)).ite'
      (encProofCert_lines_polyTime (snd _ _)) (const [])
  have hfold_pair := foldlWith_spec
    (par := Prod.fst) (list := checkedLines)
    (init := fun _ : Clause ℕ × ProofCert => (([] : List ResLine), ([] : List (Option ℕ))))
    (step := restrictResStep)
    (fst (encClause encNat) encProofCert) hcheckedLines (const ([], []))
    computableInPolyTime_restrictResStep resFoldInvariant
    (fun _ => ⟨rfl, le_rfl, by simp, fun _ hk => by simp at hk, by simp,
      by simp, by simp, fun _ hk => by simp at hk⟩)
    (fun _ _ _ _ hpref hinv => resFoldInvariant_step hpref hinv)
    (size := fun x => (x.2.lines.length + 1) * (96 * (encProofCert x.2).length + 160) + 16)
    (by
      have h1 : PolyBounded (fun x : Clause ℕ × ProofCert =>
          (encProd (encClause encNat) encProofCert x).length)
          (fun x => x.2.lines.length + 1) := by
        refine PolyBounded.of_forall_le 2 1 fun x => ?_
        have hl : x.2.lines.length ≤ (encProofCert x.2).length :=
          (SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine)
            x.2.lines).trans (encProofCert_lines_length_le x.2)
        simp only [length_encProd, pow_one]
        omega
      have h2 : PolyBounded (fun x : Clause ℕ × ProofCert =>
          (encProd (encClause encNat) encProofCert x).length)
          (fun x => 96 * (encProofCert x.2).length + 160) := by
        refine PolyBounded.of_forall_le 160 1 fun x => ?_
        simp only [length_encProd, pow_one]
        omega
      exact (h1.mul h2).add (.const 16))
    (fun _ _ _ hpref hinv => resFoldInvariant_size_le hpref hinv)
  let buildCert : Clause ℕ × ProofCert → ProofCert := fun x =>
    ⟨x.2.formula.restrictBy (partialAssignOf x.1),
      ((checkedLines x).foldl (restrictResStep x.1) ([], [])).1⟩
  have hbuildCert : ComputableInPolyTime buildCert
      (encProd (encClause encNat) encProofCert) encProofCert :=
    encProofCert_mk_polyTime
      (computableInPolyTime_restrictBy_formula.comp
        ((fst _ _).prod (encProofCert_formula_polyTime (snd _ _))))
      (hfold_pair.1.fst')
  let fallbackCert : ProofCert := ⟨[[]], [⟨[], none⟩]⟩
  let restrictProof : Clause ℕ × List Bool → List Bool := fun p =>
    let cert := proofCertDecoder.decode p.2
    if checkCert cert then encProofCert (buildCert (p.1, cert)) else encProofCert fallbackCert
  have hrestrictProof : ComputableInPolyTime restrictProof
      (encProd (encClause encNat) encBits) encBits := by
    have hcert := proofCertDecoder.computableInPolyTime.comp (snd (encClause encNat) encBits)
    exact (computableInPolyTime_checkCert.comp hcert).ite'
      (encoding_comp (hbuildCert.comp ((fst _ _).prod hcert)))
      (const (encProofCert fallbackCert))
  refine ⟨restrictProof, hrestrictProof, fun assign π => ?_⟩
  rw [proofSystem_apply, proofSystem_apply]
  dsimp only [restrictProof]
  generalize proofCertDecoder.decode π = cert
  by_cases hck : checkCert cert = true
  · simp only [hck, ↓reduceIte, proofCertDecoder.decode_enc]
    have hinv_final := hfold_pair.2 (assign, cert)
    simp only [resFoldInvariant, checkedLines, hck, ↓reduceIte] at hinv_final
    obtain ⟨_, -, -, hsub_at, -, hv1, -, hv3⟩ := hinv_final
    have hck_out : checkCert (buildCert (assign, cert)) = true := by
      have hcl_eq : checkedLines (assign, cert) = cert.lines := by
        simp only [checkedLines, hck, ↓reduceIte]
      simp only [checkCert, buildCert, hcl_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨hv1, ?_⟩
      have hck_orig := hck
      simp only [checkCert, Bool.and_eq_true, List.any_eq_true] at hck_orig
      obtain ⟨-, e₀, he₀, hempty₀⟩ := hck_orig
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he₀
      have hnil_k : cert.lines[k].clause = [] := List.isEmpty_iff.1 hempty₀
      obtain ⟨j, hj⟩ := hv3 k hk (by rw [hnil_k]; simp)
      obtain ⟨hj_lt, hsub_nil⟩ := hsub_at k hk j hj
      rw [hnil_k, List.sublist_nil] at hsub_nil
      exact ⟨_, List.getElem_mem hj_lt, List.isEmpty_iff.2 hsub_nil⟩
    simp only [evalCert, hck, hck_out, ↓reduceIte, buildCert]
  · have hfls : checkCert cert = false := Bool.eq_false_iff.2 hck
    have hck_fb : checkCert fallbackCert = true := by decide
    simp only [evalCert, hfls, hck_fb, Bool.false_eq_true, ↓reduceIte,
      proofCertDecoder.decode_enc, fallbackCert, CNF.restrictBy]
    rfl

end Cslib.Logic.PL.Resolution
