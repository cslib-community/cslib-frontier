/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation.MonotoneExtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# The Canonical Cook–Reckhow Resolution Proof System

This module packages ground propositional resolution as a canonical Cook–Reckhow refutation system
`Cslib.Logic.PL.Resolution.proofSystem : ProofSystem encCNF UNSAT`, checking forward-ordered
deduplicated resolution certificates (`Cslib.Logic.PL.Resolution.ProofCert`) in polynomial time and
falling back to `[[]]` on malformed strings.

Each resolution step in `validLineAt` checks `List.eraseDups` of `Clause.resolvent` and encodes
premise line indices in binary (`encNat`), so every resolved clause is duplicate-free with encoded
length bounded by `(encCNF φ).length` (`encClause_length_le_of_checkCert`) and every `s`-line
`CNF.IsProof` refutation compiles to an accepted bitstring of length
`O(s * (|encCNF φ| + log s))` (`exists_proof_of_refutableInSize`), avoiding exponential literal
multiplicity blowup on DAG proofs. Conversely, every accepted bitstring yields a `CNF.IsProof`
refutation with polynomially many lines (`isProof_of_checkCert`,
`exists_refutableInSize_of_proofSystem`).

We prove four unconditional structural properties of `Resolution.proofSystem`:
1. **Uniform polynomial-time interpolation** (`certInterpolantCode`,
   `computableInPolyTime_certInterpolantCode`, `ofCode_certInterpolantCode`,
   `proofSystem_hasPolyTimeInterpolation`), extracting De Morgan Craig interpolant circuits
   directly from deduplicated `ProofCert` lines in polynomial time (four gates per line,
   independent of variable indices) for arbitrary clause-partitioned CNF formulas `PartitionedCNF`
   [Krajíček][Krajicek1997], [Pudlák, Theorem 1][Pudlak1997].
2. **Non-uniform feasible interpolation** (`proofSystem_hasFeasibleInterpolation`).
3. **Uniform polynomial-time monotone interpolation** (`certMonotoneInterpolantCode`,
   `computableInPolyTime_certMonotoneInterpolantCode`, `ofCode_certMonotoneInterpolantCode`,
   `exists_polyTime_monotoneInterpolant_proofSystem`), extracting two-gate-per-line monotone
   interpolant circuits directly from deduplicated `ProofCert`s on `SplitCNFInstance` (with binary
   `shared : encNat` index bound under `SharedBounded`) when shared variables occur only positively
   in `I.left` or only negatively in `I.right` [Pudlák, Theorem 2][Pudlak1997].
4. **Closure under restrictions** (`proofSystem_closedUnderRestrictions`), bounding restricted
   certificates polynomially via proof restriction (`CNF.IsProof.restrictBy`) and polynomial-size
   deduplicated compilation (`exists_proof_of_refutableInSize`).

## Main definitions

* `Cslib.Logic.PL.Resolution.ResRule`, `Cslib.Logic.PL.Resolution.ResLine`,
  `Cslib.Logic.PL.Resolution.ProofCert`: forward-ordered deduplicated resolution certificates with
  binary (`encNat`) premise indices, `encResRule`, `encResLine`, `encProofCert`, and
  `proofCertDecoder`.
* `Cslib.Logic.PL.Resolution.validLineAt`, `Cslib.Logic.PL.Resolution.checkCert`: polynomial-time
  deduplicating resolution verifier.
* `Cslib.Logic.PL.Resolution.proofSystem`: canonical Cook-Reckhow resolution proof system on
  `UNSAT`.
* `Cslib.Logic.PL.Resolution.certInterpolantCode`: four-gate-per-line De Morgan interpolant code
  extracted directly from a deduplicated `Resolution.ProofCert` for any `PartitionedCNF`.
* `Cslib.Logic.PL.Resolution.certMonotoneInterpolantCode`: two-gate-per-line monotone interpolant
  code extracted directly from a deduplicated `Resolution.ProofCert`.

## Main results

* `Cslib.Logic.PL.Resolution.isProof_of_checkCert`,
  `Cslib.Logic.PL.Resolution.exists_checkCert_of_isProof`: line-count-preserving equivalence between
  accepted deduplicated `ProofCert`s and `CNF.IsProof` refutations, with explicit
  `O(s * (|encCNF φ| + log s))` certificate bit-length bound.
* `Cslib.Logic.PL.Resolution.encClause_length_le_of_checkCert`,
  `Cslib.Logic.PL.Resolution.resolved_clause_length_le_of_checkCert`,
  `Cslib.Logic.PL.Resolution.length_encProofCert_le_of_checkCert`: per-clause and total bit-length
  bounds for all accepted `ProofCert`s.
* `Cslib.Logic.PL.Resolution.exists_proof_of_refutableInSize`,
  `Cslib.Logic.PL.Resolution.exists_refutableInSize_of_proofSystem`: polynomial bit-size
  equivalence between `Resolution.proofSystem` and canonical set-clause `CNF.RefutableInSize`.
* `Cslib.Logic.PL.Resolution.length_certInterpolantCode`,
  `Cslib.Logic.PL.Resolution.computableInPolyTime_certInterpolantCode`,
  `Cslib.Logic.PL.Resolution.ofCode_certInterpolantCode`,
  `Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation`,
  `Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation`: unconditional uniform and
  non-uniform feasible interpolation for `Resolution.proofSystem` on arbitrary `PartitionedCNF`
  formulas [Krajicek1997], [Pudlak1997].
* `Cslib.Logic.PL.Resolution.length_certMonotoneInterpolantCode`,
  `Cslib.Logic.PL.Resolution.computableInPolyTime_certMonotoneInterpolantCode`,
  `Cslib.Logic.PL.Resolution.ofCode_certMonotoneInterpolantCode`,
  `Cslib.Logic.PL.Resolution.exists_polyTime_monotoneInterpolant_proofSystem`: deduplicated
  polynomial-time monotone feasible interpolation on `Resolution.ProofCert` and
  `Resolution.proofSystem` [Pudlak1997].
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

/-- Justification for a resolution step deriving a deduplicated clause from two earlier lines on a
pivot variable. -/
@[ext]
structure ResRule where
  /-- 0-based index of the positive-pivot premise line (`(pivot, true) ∈ c₁`). -/
  leftIdx : ℕ
  /-- 0-based index of the negative-pivot premise line (`(pivot, false) ∈ c₂`). -/
  rightIdx : ℕ
  /-- Pivot variable resolved between `leftIdx` and `rightIdx`. -/
  pivot : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResRule`, with premise indices `leftIdx`, `rightIdx` and `pivot` all
encoded in binary (`encNat`). -/
enc_structure encResRule : ResRule where
  leftIdx : encNat,
  rightIdx : encNat,
  pivot : encNat

attribute [fun_prop] encResRule_leftIdx_polyTime encResRule_rightIdx_polyTime
  encResRule_pivot_polyTime encResRule_mk_polyTime

/-- One forward-order line of a certified deduplicated resolution derivation. -/
@[ext]
structure ResLine where
  /-- Derived clause at this step. -/
  clause : Clause ℕ
  /-- `none` for an input clause of the formula; `some r` for deduplicated resolution of earlier
  lines `r.leftIdx` and `r.rightIdx` on pivot `r.pivot`. -/
  rule : Option ResRule
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResLine`. -/
enc_structure encResLine : ResLine where
  clause : (encClause encNat),
  rule : (encOption encResRule)

attribute [fun_prop] encResLine_clause_polyTime encResLine_rule_polyTime encResLine_mk_polyTime

private def resRuleDecoder : Decoder encResRule :=
  (Decoder.pair .nat (Decoder.pair .nat .nat)).map
    (fun ⟨l, r, v⟩ => ⟨l, r, v⟩) (fun r => (r.leftIdx, r.rightIdx, r.pivot))
    (fun ⟨_, _, _⟩ => rfl) (fun _ => rfl)

private def resLineDecoder : Decoder encResLine :=
  (Decoder.pair (.list (.pair .nat .bool)) (.option resRuleDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun l => (l.clause, l.rule))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Concrete certificate for a resolution refutation: the target CNF formula together with its
forward-ordered deduplicated annotated lines. -/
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

@[local fun_prop]
private theorem computableInPolyTime_resolvent_nat {α : Type} {enc : α ↪ List Bool}
    {c₁ c₂ : α → Clause ℕ} {v : α → ℕ}
    (hc₁ : ComputableInPolyTime c₁ enc (encClause encNat))
    (hc₂ : ComputableInPolyTime c₂ enc (encClause encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => (c₁ a).resolvent (c₂ a) (v a)) enc (encClause encNat) := by
  unfold Clause.resolvent
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_eraseDups_clause {α : Type} {enc : α ↪ List Bool}
    {c : α → Clause ℕ} (hc : ComputableInPolyTime c enc (encClause encNat)) :
    ComputableInPolyTime (fun a => (c a).eraseDups) enc (encClause encNat) :=
  eraseDupsByWithInput hc (ComputableInPolyTime.beq (fst _ _).snd' (snd _ _))

@[local fun_prop]
private theorem computableInPolyTime_getD_resLine {α : Type} {enc : α ↪ List Bool}
    {lines : α → List ResLine} {idx : α → ℕ}
    (hlines : ComputableInPolyTime lines enc (encList encResLine))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun a => (lines a).getD (idx a) default) enc encResLine :=
  listGetD_binary default hlines hidx

@[local fun_prop]
private theorem computableInPolyTime_lt_bin_unary {α : Type} {enc : α ↪ List Bool}
    {i j : α → ℕ} (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => decide (i a < j a)) enc encBool :=
  binary_lt' hi (unary_to_binary.comp hj)

/-- Checks whether `entry` at 0-based position `idx` of `lines` is a valid resolution step from
`φ` and earlier lines `< idx`, deduplicating the resolvent with `List.eraseDups` so literal
multiplicities never blow up along DAG derivations. -/
@[expose] def validLineAt (φ : CNF ℕ) (lines : List ResLine) (entry : ResLine) (idx : ℕ) : Bool :=
  match entry.rule with
  | none => decide (entry.clause ∈ φ)
  | some r =>
    let c₁ := (lines.getD r.leftIdx default).clause
    let c₂ := (lines.getD r.rightIdx default).clause
    decide (r.leftIdx < idx) && decide (r.rightIdx < idx) &&
      decide ((r.pivot, true) ∈ c₁) && decide ((r.pivot, false) ∈ c₂) &&
      decide ((c₁.resolvent c₂ r.pivot).eraseDups = entry.clause)

/-- Polynomial-time validity test for a resolution refutation certificate `ProofCert`. -/
@[expose] def checkCert (cert : ProofCert) : Bool :=
  (cert.lines.zipIdx.all fun p => validLineAt cert.formula cert.lines p.1 p.2) &&
    cert.lines.any fun entry => entry.clause.isEmpty

@[fun_prop]
theorem computableInPolyTime_checkCert :
    ComputableInPolyTime checkCert encProofCert encBool := by
  unfold checkCert validLineAt
  realize_ppt

/-! ### Soundness, literal invariants, and polynomial bit-length bounds -/

private theorem validLineAt_of_mem_zipIdx {φ : CNF ℕ} {lines : List ResLine}
    (h : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) {k : ℕ}
    (hk : k < lines.length) : validLineAt φ lines lines[k] k = true :=
  h (lines[k], k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))

/-- Every accepted deduplicated `ProofCert` yields a valid `CNF.IsProof` refutation of
`cert.formula` with the exact same number of lines. -/
theorem isProof_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    ∃ ls : List (Clause ℕ),
      cert.formula.IsProof ls ∧ [] ∈ ls ∧ ls.length = cert.lines.length := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := h
  have hraw : ∀ k (hk : k ≤ cert.lines.length),
      ∃ (raw : List (Clause ℕ)) (hlen : raw.length = k), cert.formula.IsProof raw.reverse ∧
        ∀ j (hj : j < k), ∀ l, l ∈ raw[j]'(by omega) ↔ l ∈ (cert.lines[j]'(by omega)).clause := by
    intro k hk
    induction k with
    | zero => exact ⟨[], rfl, .nil, fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨raw, hlen, hpf, hspec⟩ := ih (by omega)
      have hklt : k < cert.lines.length := by omega
      have hv := validLineAt_of_mem_zipIdx hall hklt
      have hstep : ∃ c, cert.formula.IsProof (c :: raw.reverse) ∧
          ∀ l, l ∈ c ↔ l ∈ cert.lines[k].clause := by
        unfold validLineAt at hv
        cases hrule : cert.lines[k].rule with
        | none =>
          exact ⟨cert.lines[k].clause, hpf.mem (by simpa [hrule] using hv), fun _ => Iff.rfl⟩
        | some r =>
          simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hres⟩ := hv
          simp only [List.getD_eq_getElem _ _ (hi₁.trans hklt),
            List.getD_eq_getElem _ _ (hi₂.trans hklt)] at hv₁ hv₂ hres
          refine ⟨(raw[r.leftIdx]'(by omega)).resolvent (raw[r.rightIdx]'(by omega)) r.pivot,
            hpf.resolvent r.pivot (List.mem_reverse.2 (List.getElem_mem _))
              (List.mem_reverse.2 (List.getElem_mem _))
              ((hspec _ hi₁ _).2 hv₁) ((hspec _ hi₂ _).2 hv₂), fun l => ?_⟩
          rw [← hres, List.mem_eraseDups, Clause.mem_resolvent, Clause.mem_resolvent,
            hspec _ hi₁, hspec _ hi₂]
      obtain ⟨c, hpf', hiff⟩ := hstep
      refine ⟨raw ++ [c], by simp [hlen], by simpa using hpf', fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · simpa only [List.getElem_append_left (hlen ▸ hlt)] using hspec j hlt
      · simpa only [← hlen, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] using hiff
  obtain ⟨raw, hlen, hpf, hspec⟩ := hraw cert.lines.length le_rfl
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hentry₀
  exact ⟨raw.reverse, hpf, List.mem_reverse.2 <|
    (List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      List.not_mem_nil (List.isEmpty_iff.1 hempty₀ ▸ hkeq ▸ (hspec k hk l).1 hl)) ▸
    List.getElem_mem (by omega), by simp [hlen]⟩

private theorem literal_mem_cnf_of_validLines {φ : CNF ℕ} {lines : List ResLine}
    (hval : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) :
    ∀ k (hk : k < lines.length), ∀ l ∈ lines[k].clause, ∃ d ∈ φ, l ∈ d := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk l hl
    have hv := validLineAt_of_mem_zipIdx hval hk
    unfold validLineAt at hv
    cases hrule : lines[k].rule with
    | none => exact ⟨lines[k].clause, by simpa [hrule] using hv, hl⟩
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, -⟩, -⟩, hres⟩ := hv
      rw [← hres, List.mem_eraseDups, Clause.mem_resolvent] at hl
      rcases hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
      · exact ih r.leftIdx hi₁ (hi₁.trans hk) l (List.getD_eq_getElem _ _ (hi₁.trans hk) ▸ hl₁)
      · exact ih r.rightIdx hi₂ (hi₂.trans hk) l (List.getD_eq_getElem _ _ (hi₂.trans hk) ▸ hl₂)

/-- Every resolved line in an accepted `ProofCert` is duplicate-free and has length at most twice
the number of distinct variables of `cert.formula`. -/
theorem resolved_clause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) (hr : e.rule.isSome = true) :
    e.clause.Nodup ∧ e.clause.length ≤ 2 * cert.formula.vars.toFinset.card := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := validLineAt_of_mem_zipIdx hall hk
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none => simp [hrule] at hr
  | some r =>
    simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hnodup : cert.lines[k].clause.Nodup := hv.2 ▸ List.nodup_eraseDups
    have hsub : cert.lines[k].clause.toFinset ⊆
        cert.formula.vars.toFinset.image (·, true) ∪
          cert.formula.vars.toFinset.image (·, false) := fun ⟨v, b⟩ hl => by
      obtain ⟨d, hd, hld⟩ :=
        literal_mem_cnf_of_validLines hall k hk (v, b) (List.mem_toFinset.1 hl)
      cases b <;> simpa using List.mem_toFinset.2 (CNF.mem_vars.2 ⟨d, hd, _, hld⟩)
    refine ⟨hnodup, ?_⟩
    rw [← List.toFinset_card_of_nodup hnodup, Nat.two_mul]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Every line (input or resolved) in an accepted `ProofCert` has encoded clause length at most
`(encCNF cert.formula).length`. -/
theorem encClause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) :
    (encClause encNat e.clause).length ≤ (encCNF cert.formula).length := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := validLineAt_of_mem_zipIdx hall hk
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none =>
    exact SizedListEncoding.length_elem_le (encA := encClause encNat)
      (encL := encList (encClause encNat)) cert.formula _ (by simpa [hrule] using hv)
  | some r =>
    simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hn : cert.lines[k].clause.Nodup := hv.2 ▸ List.nodup_eraseDups
    let w : Literal ℕ → ℕ := fun l => (encProd encNat encBool l).length
    have hsub : cert.lines[k].clause.toFinset ⊆ cert.formula.flatten.toFinset := fun l hl =>
      List.mem_toFinset.2 (List.mem_flatten.2
        (literal_mem_cnf_of_validLines hall k hk l (List.mem_toFinset.1 hl)))
    have hsum : (cert.lines[k].clause.map w).sum ≤ (cert.formula.flatten.map w).sum := by
      rw [← List.sum_toFinset w hn]
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      rw [← List.toFinset_dedup, List.sum_toFinset w (List.nodup_dedup _)]
      exact (cert.formula.flatten.dedup_sublist.map w).sum_le_sum fun _ _ => Nat.zero_le _
    have hcard : cert.lines[k].clause.length ≤ cert.formula.flatten.length :=
      List.toFinset_card_of_nodup hn ▸ (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have hflat : 2 * (cert.formula.flatten.map w).sum + cert.formula.flatten.length ≤
        (encCNF cert.formula).length := by
      induction cert.formula with
      | nil => simp
      | cons d ψ ih =>
        simp only [List.flatten_cons, List.map_append, List.sum_append, List.length_append,
          encCNF, encList_cons, length_delimit, Cslib.Encoding.length_encList, w] at ih ⊢
        omega
    simp only [encClause, Cslib.Encoding.length_encList]
    dsimp only [w] at hsum hflat
    omega

/-- **Bit-length bound for accepted `ProofCert`s**: any `s`-line accepted deduplicated certificate
for `φ` has encoded bit-length `O(s * (|encCNF φ| + log s))`, preventing exponential literal
multiplicity blowup on DAG resolution proofs. -/
theorem length_encProofCert_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    (encProofCert cert).length ≤
      2 * (encCNF cert.formula).length + 1 +
        cert.lines.length *
          (6 * (encCNF cert.formula).length + 8 * cert.lines.length.size + 9) := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  set N := (encCNF cert.formula).length
  set s := cert.lines.length
  have hline_bound : ∀ e ∈ cert.lines, (encResLine e).length ≤ 3 * N + 4 * s.size + 4 := by
    intro e he
    have hc_le : (encClause encNat e.clause).length ≤ N := encClause_length_le_of_checkCert h he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he
    have hv := validLineAt_of_mem_zipIdx hall hidx
    unfold validLineAt at hv
    cases hrule : cert.lines[idx].rule with
    | none => enc_len [encResLine_apply, hrule, encOption_none]
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hl, hr⟩, hpiv⟩, -⟩, -⟩ := hv
      have hl_len : (encNat r.leftIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hl.trans hidx).le
      have hr_len : (encNat r.rightIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hr.trans hidx).le
      have hpiv_len : (encNat r.pivot).length ≤ N :=
        (show (encNat r.pivot).length ≤ (encProd encNat encBool (r.pivot, true)).length by
          enc_len).trans
          ((SizedListEncoding.length_elem_le (encA := encProd encNat encBool)
            (encL := encList (encProd encNat encBool)) _ _
            (List.getD_eq_getElem _ _ (hl.trans hidx) ▸ hpiv)).trans
            (encClause_length_le_of_checkCert h (List.getElem_mem (hl.trans hidx))))
      enc_len [encResLine_apply, hrule, encOption_some, encResRule_apply]
  have hlist_le : (encList encResLine cert.lines).length ≤ s * (6 * N + 8 * s.size + 9) :=
    (length_encList_le encResLine cert.lines hline_bound).trans_eq (by ring)
  enc_len [encProofCert_apply]

/-! ### Completeness and polynomial bit-size compilation -/

private theorem forall_zipIdx_validLineAt_append {φ : CNF ℕ} {lines : List ResLine}
    {e : ResLine} (hold : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true)
    (hnew : validLineAt φ (lines ++ [e]) e lines.length = true) :
    ∀ p ∈ (lines ++ [e]).zipIdx, validLineAt φ (lines ++ [e]) p.1 p.2 = true := by
  rintro ⟨pe, idx⟩ hp
  obtain ⟨-, hlt_app, hpe⟩ := List.mem_zipIdx hp
  simp only [Nat.zero_add, Nat.sub_zero, List.length_append, List.length_singleton] at hlt_app hpe
  rw [hpe]
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt_app with hlt | rfl
  · rw [List.getElem_append_left hlt]
    have hv := validLineAt_of_mem_zipIdx hold hlt
    unfold validLineAt at hv ⊢
    cases hrule : lines[idx].rule with
    | none => simpa [hrule] using hv
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      rw [List.getD_append _ _ _ _ (hv.1.1.1.1.trans hlt),
        List.getD_append _ _ _ _ (hv.1.1.1.2.trans hlt)]
      exact hv
  · simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] using hnew

private theorem exists_validLines_of_isProof {φ : CNF ℕ} :
    ∀ {ls : List (Clause ℕ)}, φ.IsProof ls →
      ∃ lines : List ResLine,
        List.Forall₂ (fun e c => ∀ l, l ∈ e.clause ↔ l ∈ c) lines ls.reverse ∧
          ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true := by
  intro ls h
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | @mem ls₀ c _ hc ih =>
    obtain ⟨lines, hfor, hval⟩ := ih
    exact ⟨lines ++ [⟨c, none⟩],
      List.reverse_cons.symm ▸
        hfor.recOn (.cons (fun _ => Iff.rfl) .nil) fun h1 _ ih => .cons h1 ih,
      forall_zipIdx_validLineAt_append hval (by simp [validLineAt, hc])⟩
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨lines, hfor, hval⟩ := ih
    obtain ⟨i₁, hi₁, hc₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
    obtain ⟨i₂, hi₂, hc₂_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
    have hi₁' : i₁ < lines.length := hfor.length_eq.symm ▸ hi₁
    have hi₂' : i₂ < lines.length := hfor.length_eq.symm ▸ hi₂
    have hiff₁ : ∀ l, l ∈ lines[i₁].clause ↔ l ∈ c₁ := by
      simpa only [List.get_eq_getElem, hc₁_eq] using hfor.get hi₁' hi₁
    have hiff₂ : ∀ l, l ∈ lines[i₂].clause ↔ l ∈ c₂ := by
      simpa only [List.get_eq_getElem, hc₂_eq] using hfor.get hi₂' hi₂
    let newE : ResLine :=
      ⟨(lines[i₁].clause.resolvent lines[i₂].clause v).eraseDups, some ⟨i₁, i₂, v⟩⟩
    refine ⟨lines ++ [newE], ?_, forall_zipIdx_validLineAt_append hval ?_⟩
    · rw [List.reverse_cons]
      exact hfor.recOn (.cons (fun l => by simp [newE, Clause.mem_resolvent, hiff₁, hiff₂]) .nil)
        fun h1 _ ih => .cons h1 ih
    · simp only [newE, validLineAt, List.getD_append _ _ _ _ hi₁', List.getD_append _ _ _ _ hi₂',
        List.getD_eq_getElem _ _ hi₁', List.getD_eq_getElem _ _ hi₂', hi₁', hi₂',
        (hiff₁ _).2 hv₁, (hiff₂ _).2 hv₂, decide_true, Bool.and_self]

/-- **Polynomial-size compilation of `CNF.IsProof` into `ProofCert`**: every `s`-line `CNF.IsProof`
refutation of `φ` compiles into an accepted deduplicated `ProofCert` with the exact same number of
lines, matching literal sets on every line, and encoded bit-length
`O(s * (|encCNF φ| + log s))`. -/
theorem exists_checkCert_of_isProof {φ : CNF ℕ} {ls : List (Clause ℕ)}
    (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ lines : List ResLine,
      lines.length = ls.length ∧
      List.Forall₂ (fun e c => ∀ l, l ∈ e.clause ↔ l ∈ c) lines ls.reverse ∧
      checkCert ⟨φ, lines⟩ = true ∧
      (encProofCert ⟨φ, lines⟩).length ≤
        2 * (encCNF φ).length + 1 +
          ls.length * (6 * (encCNF φ).length + 8 * ls.length.size + 9) := by
  obtain ⟨lines, hfor, hval⟩ := exists_validLines_of_isProof h
  have hlen : lines.length = ls.length := by simpa only [List.length_reverse] using hfor.length_eq
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hnil)
  have hk' : k < lines.length := hfor.length_eq.symm ▸ hk
  have hempty : lines[k].clause = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have hiffk : ∀ l', l' ∈ lines[k].clause ↔ l' ∈ ls.reverse[k] := by
      simpa only [List.get_eq_getElem] using hfor.get hk' hk
    exact List.not_mem_nil (hkeq ▸ (hiffk l).1 hl)
  have hck : checkCert ⟨φ, lines⟩ = true := by
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨hval, lines[k], List.getElem_mem hk', List.isEmpty_iff.2 hempty⟩
  exact ⟨lines, hlen, hfor, hck, by simpa only [hlen] using length_encProofCert_le_of_checkCert hck⟩

/-- Evaluates a decoded `ProofCert` to the refuted formula if `checkCert` accepts, else `[[]]`. -/
@[expose] def evalCert (cert : ProofCert) : CNF ℕ :=
  if checkCert cert then cert.formula else [[]]

/-- **The canonical Cook–Reckhow Resolution proof system** on `UNSAT`: decodes `π` into a
deduplicated `ProofCert`, checks every resolution step in polynomial time, and falls back to `[[]]`
on invalid certificates. -/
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
      · obtain ⟨_, hproof, hnil, -⟩ := isProof_of_checkCert h
        exact (hproof.derives hnil).not_satisfiable
      · exact empty_clause_mem_UNSAT
    · obtain ⟨_, ls, hproof, hnil, _⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hφ
      obtain ⟨lines, -, -, hck, -⟩ := exists_checkCert_of_isProof hproof hnil
      refine ⟨encProofCert ⟨φ, lines⟩, ?_⟩
      simp only [evalCert, proofCertDecoder.decode_enc, hck, ↓reduceIte]

/-- Evaluates `Resolution.proofSystem` on any proof string `π`. -/
theorem proofSystem_apply (π : List Bool) :
    proofSystem π = evalCert (proofCertDecoder.decode π) := by
  rw [proofSystem]

/-- **Polynomial bit-size compilation into `Resolution.proofSystem`**: every `s`-line `CNF.IsProof`
refutation (`φ.RefutableInSize s`) compiles to an accepted proof string `π` of bit-length
`O(s * (|encCNF φ| + log s))`, proving `Resolution.proofSystem` is polynomially bit-size equivalent
to canonical set-clause Cook–Reckhow Resolution. -/
theorem exists_proof_of_refutableInSize {φ : CNF ℕ} {s : ℕ} (h : φ.RefutableInSize s) :
    ∃ π : List Bool,
      proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + s * (6 * (encCNF φ).length + 8 * s.size + 9) := by
  obtain ⟨ls, hproof, hnil, hlen⟩ := h
  obtain ⟨lines, -, -, hck, hbit⟩ := exists_checkCert_of_isProof hproof hnil
  exact ⟨encProofCert ⟨φ, lines⟩,
    by simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hck, ↓reduceIte],
    hbit.trans (Nat.add_le_add_left (Nat.mul_le_mul hlen
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left 8 (Nat.size_le_size hlen)) _) _)) _)⟩

/-- **Reverse polynomial equivalence for `Resolution.proofSystem`**: there is a fixed polynomial
`q` such that every proof string `π` yields a `CNF.IsProof` refutation of `proofSystem π` with at
most `q(|π|)` lines. -/
theorem exists_refutableInSize_of_proofSystem :
    ∃ q : Polynomial ℕ, ∀ π : List Bool, (proofSystem π).RefutableInSize (q.eval π.length) := by
  obtain ⟨qDec, hqDec⟩ :=
    proofCertDecoder.computableInPolyTime.polyBounded_length.exists_polynomial
  refine ⟨qDec + 1, fun π => ?_⟩
  let cert := proofCertDecoder.decode π
  rw [proofSystem_apply, evalCert]
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  split_ifs with hck
  · obtain ⟨ls, hpf, hnil, hlen⟩ := isProof_of_checkCert hck
    have h1 :=
      SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine) cert.lines
    have h2 : (encList encResLine cert.lines).length ≤ (encProofCert cert).length := by
      enc_len [encProofCert_apply]
    exact ⟨ls, hpf, hnil, (hlen ▸ h1.trans h2).trans ((hqDec π).trans (Nat.le_succ _))⟩
  · exact ⟨[[]], CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩

/-! ### Direct polynomial-time interpolation from deduplicated `ProofCert`s -/

private def activeCert (cert : ProofCert) : ProofCert :=
  if checkCert cert then cert else ⟨[[]], [⟨[], none⟩]⟩

/-- **Deduplicated De Morgan interpolant circuit code** ([Krajicek1997]; [Pudlák, Theorem
1][Pudlak1997]) extracted from a forward-ordered `List.eraseDups`-deduplicated
`Resolution.ProofCert` for an arbitrary clause-partitioned CNF `P : PartitionedCNF`, falling back
to a single empty-clause line when `checkCert cert = false` so total `Resolution.proofSystem`
proof bitstrings are supported. Emits four De Morgan gates per certificate line (independent of
variable indices) over the `P.sharedVars.length` occurring shared variables and selects the wire
of the first empty clause. -/
@[expose] def certInterpolantCode (P : PartitionedCNF) (cert : ProofCert) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let lines : List ResLine := if checkCert cert then cert.lines else [⟨[], none⟩]
  let n := P.sharedVars.length
  (lines.zipIdx.flatMap fun p =>
      p.1.rule.elim
        (if decide (p.1.clause ∈ P.left) then List.replicate 4 (.const false, [])
        else List.replicate 4 (.const true, []))
        fun r =>
          if decide (r.leftIdx < p.2) && decide (r.rightIdx < p.2) then
            Interpolant.resolventGates (n + 4 * p.2) (n + 4 * r.leftIdx + 3)
              (n + 4 * r.rightIdx + 3) (P.classifyVar r.pivot)
          else
            List.replicate 4 (.const false, []),
    [Interpolant.outputWire n (lines.map ResLine.clause)])

private theorem computableInPolyTime_sumMap_inl :
    ComputableInPolyTime (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
      (encSum encNat encNat) encSplitVar := by
  rw [show (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ)) =
      Sum.elim Sum.inl (fun y => Sum.inr (Sum.inl y)) from
        funext fun | .inl _ => rfl | .inr _ => rfl]
  fun_prop

private theorem computableInPolyTime_resolventGates :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × (ℕ ⊕ (ℕ ⊕ ℕ))) =>
        Interpolant.resolventGates p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNat encSplitVar))
      (encList Boolean.encGate) := by
  have heq : ∀ b x y (u : ℕ ⊕ (ℕ ⊕ ℕ)), Interpolant.resolventGates b x y u =
      u.elim
        (fun i => [(.not, [i]), (.and, [b, x]), (.and, [i, y]), (.or, [b + 1, b + 2])])
        (fun yz => yz.elim
          (fun _ => [(.const false, []), (.const false, []), (.const false, []), (.or, [x, y])])
          (fun _ =>
            [(.const false, []), (.const false, []), (.const false, []), (.and, [x, y])])) :=
    fun _ _ _ => by rintro (_ | _ | _) <;> rfl
  simp only [heq]
  realize_ppt

/-- **Deduplicated De Morgan interpolant extraction in polynomial time** ([Krajicek1997]; [Pudlák,
Theorem 1][Pudlak1997]): `Resolution.certInterpolantCode` runs in time polynomial in
`|encPartitionedCNF P| + |encProofCert cert|`. -/
theorem computableInPolyTime_certInterpolantCode :
    ComputableInPolyTime (fun p : PartitionedCNF × ProofCert => certInterpolantCode p.1 p.2)
      (encProd encPartitionedCNF encProofCert) Boolean.encCode := by
  have hrg := computableInPolyTime_resolventGates
  have hlen : ComputableInPolyTime (fun P : PartitionedCNF => P.sharedVars.length)
      encPartitionedCNF encNat :=
    unary_to_binary.comp ((length_list encNat).comp PartitionedCNF.computableInPolyTime_sharedVars)
  unfold certInterpolantCode Interpolant.outputWire Interpolant.outputWireOf
  realize_ppt

private def certLineGatesOf {Op : Type} (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (ℕ ⊕ ℕ) → List (Op × List ℕ))
    (n : ℕ) (isLeft : Clause ℕ → Bool) (varMap : ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
    (entry : ResLine) (k : ℕ) : List (Op × List ℕ) :=
  entry.rule.elim
    (if isLeft entry.clause then List.replicate s (constOp false, [])
    else List.replicate s (constOp true, []))
    fun r =>
      if decide (r.leftIdx < k) && decide (r.rightIdx < k) then
        step (n + s * k) (n + s * r.leftIdx + (s - 1))
          (n + s * r.rightIdx + (s - 1)) (varMap r.pivot)
      else
        List.replicate s (constOp false, [])

private def certGatesOf {Op : Type} (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (ℕ ⊕ ℕ) → List (Op × List ℕ))
    (n : ℕ) (isLeft : Clause ℕ → Bool) (varMap : ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
    (lines : List ResLine) : List (Op × List ℕ) :=
  lines.zipIdx.flatMap fun p => certLineGatesOf s constOp step n isLeft varMap p.1 p.2

private theorem length_certGatesOf {Op : Type} {s : ℕ} (constOp : Bool → Op)
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (ℕ ⊕ ℕ) → List (Op × List ℕ)}
    (hstep : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (n : ℕ) (isLeft : Clause ℕ → Bool) (varMap : ℕ → ℕ ⊕ (ℕ ⊕ ℕ)) (lines : List ResLine) :
    (certGatesOf s constOp step n isLeft varMap lines).length = s * lines.length := by
  have hl (p : ResLine × ℕ) :
      (certLineGatesOf s constOp step n isLeft varMap p.1 p.2).length = s := by
    unfold certLineGatesOf
    cases p.1.rule <;> dsimp only [Option.elim_none, Option.elim_some] <;> split_ifs <;>
      simp [hstep]
  simp [certGatesOf, List.length_flatMap, hl, Nat.mul_comm]

private theorem certInterpolantCode_eq (P : PartitionedCNF) (cert : ProofCert) :
    certInterpolantCode P cert =
      let lines := if checkCert cert then cert.lines else [⟨[], none⟩]
      (certGatesOf 4 Boolean.Op.const Interpolant.resolventGates P.sharedVars.length
          (fun c => decide (c ∈ P.left)) P.classifyVar lines,
        [Interpolant.outputWire P.sharedVars.length (lines.map ResLine.clause)]) :=
  rfl

/-- `certInterpolantCode` emits `4 * cert.lines.length` gates on accepted certificates (and `4`
gates on rejected ones), independent of variable indices. -/
@[simp] theorem length_certInterpolantCode (P : PartitionedCNF) (cert : ProofCert) :
    (certInterpolantCode P cert).1.length =
      4 * if checkCert cert then cert.lines.length else 1 := by
  rw [certInterpolantCode_eq]
  split_ifs <;> simp [length_certGatesOf Boolean.Op.const Interpolant.length_resolventGates]

private theorem isCodeFrom_resolventGates4 {n m w₁ w₂ : ℕ} {v : ℕ ⊕ (ℕ ⊕ ℕ)}
    (h₁ : w₁ < n + m) (h₂ : w₂ < n + m) (hv : ∀ i, v = .inl i → i < n) :
    Program.IsCodeFrom Boolean.signature n m (Interpolant.resolventGates (n + m) w₁ w₂ v) := by
  rcases v with i | _ | _
  · have hi := hv i rfl
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;> simp <;> omega
  all_goals
    refine ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, ?_⟩, trivial⟩
    simp
    omega

private theorem toCNF_relabel_natToSplitVar (I : SplitCNFInstance) :
    I.toCNF.relabel natToSplitVar = I.left.appendShared I.right := by
  simp [SplitCNFInstance.toCNF, CNF.relabel, Clause.relabel, Function.comp_def, Prod.map]

private theorem shared_lt_of_validLines {I : SplitCNFInstance} {lines : List ResLine}
    (hsb : I.SharedBounded)
    (hall : ∀ p ∈ lines.zipIdx, validLineAt I.toCNF lines p.1 p.2 = true)
    {k : ℕ} (hk : k < lines.length) {l : Literal ℕ} (hl : l ∈ lines[k].clause)
    {i : ℕ} (hi : natToSplitVar l.1 = .inl i) : i < I.shared := by
  obtain ⟨d, hd, hld⟩ := literal_mem_cnf_of_validLines hall k hk l hl
  have hmem : (.inl i, l.2) ∈ d.relabel natToSplitVar := hi ▸ List.mem_map.2 ⟨l, hld, rfl⟩
  have hd_app : d.relabel natToSplitVar ∈ I.left.appendShared I.right :=
    toCNF_relabel_natToSplitVar I ▸ List.mem_map_of_mem (f := Clause.relabel natToSplitVar) hd
  rcases List.mem_append.1 hd_app with hd' | hd' <;> obtain ⟨e, he, hde⟩ := List.mem_map.1 hd' <;>
    obtain ⟨⟨j | _, _⟩, hve, hv⟩ := List.mem_map.1 (hde ▸ hmem) <;> cases hv
  exacts [hsb.1 e he j _ hve, hsb.2 e he j _ hve]

private theorem ofCode_certGatesOf {σ : Signature} {interp : Interpretation σ Bool} {s n : ℕ}
    {constOp : Bool → σ.Op} {step : ℕ → ℕ → ℕ → ℕ ⊕ (ℕ ⊕ ℕ) → List (σ.Op × List ℕ)}
    {isLeft : Clause ℕ → Bool} {varMap : ℕ → ℕ ⊕ (ℕ ⊕ ℕ)} {formula : CNF ℕ}
    {A B : CNF (ℕ ⊕ ℕ)} {cert : ProofCert}
    {Inv : Clause (ℕ ⊕ (ℕ ⊕ ℕ)) → ((ℕ → Bool) → Bool) → Prop}
    (hs : 0 < s) (hconst : ∀ b, σ.Arity (constOp b) = 0)
    (hconst_eval : ∀ b f, interp (constOp b) f = b)
    (hstep_len : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (hstep_code : ∀ {m w₁ w₂ : ℕ} {v : ℕ ⊕ (ℕ ⊕ ℕ)},
      w₁ < n + m → w₂ < n + m → (∀ i, v = .inl i → i < n) →
        Program.IsCodeFrom σ n m (step (n + m) w₁ w₂ v))
    (hvar_inj : Function.Injective varMap)
    (hvar_lt : ∀ (k : ℕ) (_hk : k < cert.lines.length) (l : Literal ℕ),
      l ∈ cert.lines[k].clause → ∀ i, varMap l.1 = .inl i → i < n)
    (hInv_left : ∀ {c}, c ∈ formula → isLeft c = true → Inv (c.relabel varMap) (fun _ => false))
    (hInv_right : ∀ {c}, c ∈ formula → isLeft c = false → Inv (c.relabel varMap) (fun _ => true))
    (hInv_empty : ∀ {f}, Inv [] f → A.IsInterpolant B f)
    (hInv_step : ∀ {G : List (σ.Op × List ℕ)} {w₁ w₂ : ℕ} {c₁ c₂ c : Clause (ℕ ⊕ (ℕ ⊕ ℕ))}
      {v : ℕ ⊕ (ℕ ⊕ ℕ)},
      w₁ < n + G.length → w₂ < n + G.length → (∀ i, v = .inl i → i < n) →
      Program.IsCodeFrom σ n 0 (G ++ step (n + G.length) w₁ w₂ v) →
      (∀ l, l ∈ c ↔ l ∈ c₁.resolvent c₂ v) →
      Inv c₁ (Interpolant.wireValue interp n G w₁) →
      Inv c₂ (Interpolant.wireValue interp n G w₂) →
      Inv c (Interpolant.wireValue interp n (G ++ step (n + G.length) w₁ w₂ v)
        (n + G.length + (s - 1))))
    (hck : checkCert cert = true) (hform : cert.formula = formula) :
    ∃ C : Circuit σ n 1,
      Circuit.ofCode n 1 (certGatesOf s constOp step n isLeft varMap cert.lines,
        [Interpolant.outputWireOf s n (cert.lines.map ResLine.clause)]) = some C ∧
      C.size = s * cert.lines.length ∧
      A.IsInterpolant B fun a => C.eval interp (fun i => a i) 0 := by
  obtain ⟨hall, e₀, he₀, hempty₀⟩ := by
    simpa only [checkCert, hform, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] using hck
  have hwl {k m : ℕ} (hk : k < m) : n + s * k + (s - 1) < n + s * m := by
    have := Nat.mul_succ s k ▸ Nat.mul_le_mul_left s hk
    omega
  have hrep_wf (t k b) : Program.IsCodeFrom σ n k (List.replicate t (constOp b, [])) := by
    induction t generalizing k with
    | zero => trivial
    | succ _ ih => exact ⟨⟨(hconst b).symm, by simp⟩, ih (k + 1)⟩
  let gates := certGatesOf s constOp step n isLeft varMap
  let lineG := certLineGatesOf s constOp step n isLeft varMap
  let InvAt (G) (k) (hk : k < cert.lines.length) :=
    Inv (cert.lines[k].clause.relabel varMap)
      (Interpolant.wireValue interp n G (n + s * k + (s - 1)))
  have hpref (m) (hm : m ≤ cert.lines.length) :
      Program.IsCodeFrom σ n 0 (gates (cert.lines.take m)) ∧
      ∀ k (hk : k < m), InvAt (gates (cert.lines.take m)) k (hk.trans_le hm) := by
    induction m with
    | zero => exact ⟨trivial, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      have hmlt : m < cert.lines.length := hm
      obtain ⟨hcode, hprev⟩ := ih hmlt.le
      rw [show gates (cert.lines.take (m + 1)) = gates (cert.lines.take m) ++ lineG cert.lines[m] m
        by
          dsimp only [gates, lineG, certGatesOf]
          rw [List.take_succ_eq_append_getElem hmlt, List.zipIdx_append, List.flatMap_append]
          simp [List.length_take_of_le hmlt.le]]
      set Gm := gates (cert.lines.take m)
      have hlm : Gm.length = s * m := by
        simp [Gm, gates, length_certGatesOf constOp hstep_len, List.length_take_of_le hmlt.le]
      have hv := validLineAt_of_mem_zipIdx hall hmlt
      refine And.imp_right (fun (hinvm : InvAt (Gm ++ lineG cert.lines[m] m) m hmlt) k hk => ?_) ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · dsimp only [InvAt]
          rw [show Interpolant.wireValue interp n (Gm ++ lineG cert.lines[m] m)
              (n + s * k + (s - 1)) = Interpolant.wireValue interp n Gm (n + s * k + (s - 1)) from
            funext (Interpolant.wireValue_append_of_lt (hlm.symm ▸ hwl hlt))]
          exact hprev k hlt
        · exact hinvm
      dsimp only [InvAt]
      cases hrule : cert.lines[m].rule with
      | none =>
        have hmemF : cert.lines[m].clause ∈ formula := by simpa [validLineAt, hrule] using hv
        let b := !isLeft cert.lines[m].clause
        have hblk : lineG cert.lines[m] m = List.replicate s (constOp b, []) := by
          simp only [lineG, certLineGatesOf, hrule, Option.elim_none, b]
          split_ifs with h <;> simp [h]
        have hc' := (Program.isCodeFrom_append (σ := σ) 0 Gm (List.replicate s (constOp b, []))).2
          ⟨hcode, hrep_wf s _ b⟩
        rw [hblk]
        refine ⟨hc', ?_⟩
        rw [← hlm, Interpolant.wireValue_replicate_const hs hconst_eval b hc']
        cases hb : isLeft cert.lines[m].clause
        · simpa [b, hb] using hInv_right hmemF hb
        · simpa [b, hb] using hInv_left hmemF hb
      | some r =>
        obtain ⟨⟨⟨⟨h₁, h₂⟩, hp₁⟩, -⟩, hres⟩ := by
          simpa only [validLineAt, hrule, Bool.and_eq_true, decide_eq_true_eq] using hv
        simp only [List.getD_eq_getElem _ _ (h₁.trans hmlt),
          List.getD_eq_getElem _ _ (h₂.trans hmlt)] at hp₁ hres
        have hsh (i) := hvar_lt r.leftIdx (h₁.trans hmlt) (r.pivot, true) hp₁ i
        simp only [lineG, certLineGatesOf, hrule, Option.elim_some, h₁, h₂, decide_true,
          Bool.and_self, ↓reduceIte]
        have hc' := (Program.isCodeFrom_append (σ := σ) 0 Gm
            (step (n + s * m) (n + s * r.leftIdx + (s - 1))
              (n + s * r.rightIdx + (s - 1)) (varMap r.pivot))).2
          ⟨hcode, by simpa only [Nat.zero_add, hlm] using hstep_code (hwl h₁) (hwl h₂) hsh⟩
        exact ⟨hc', hlm ▸ hInv_step (hlm.symm ▸ hwl h₁) (hlm.symm ▸ hwl h₂) hsh
          (by simpa only [hlm] using hc')
          (fun ⟨v, b⟩ => by
            simp only [← hres, List.mem_eraseDups, Clause.relabel, List.mem_map,
              Clause.mem_resolvent, Prod.map_apply, id_eq, Prod.exists, ne_eq, Prod.mk.injEq]
            exact ⟨fun ⟨a, b', h, ha, hb⟩ => h.imp
                (fun ⟨hL, hp⟩ => ⟨⟨a, b', hL, ha, hb⟩, fun ⟨hv, hbt⟩ =>
                  hp ⟨hvar_inj (ha.trans hv), hb.trans hbt⟩⟩)
                (fun ⟨hR, hp⟩ => ⟨⟨a, b', hR, ha, hb⟩, fun ⟨hv, hbf⟩ =>
                  hp ⟨hvar_inj (ha.trans hv), hb.trans hbf⟩⟩),
              fun h => h.elim
                (fun ⟨⟨a, b', hL, ha, hb⟩, hp⟩ => ⟨a, b', Or.inl ⟨hL, fun ⟨ha', hbt⟩ =>
                  hp ⟨ha.symm.trans (congrArg varMap ha'), hb.symm.trans hbt⟩⟩, ha, hb⟩)
                (fun ⟨⟨a, b', hR, ha, hb⟩, hp⟩ => ⟨a, b', Or.inr ⟨hR, fun ⟨ha', hbf⟩ =>
                  hp ⟨ha.symm.trans (congrArg varMap ha'), hb.symm.trans hbf⟩⟩, ha, hb⟩)⟩)
          (hprev _ h₁) (hprev _ h₂)⟩
  exact List.length_map (f := ResLine.clause) (as := cert.lines) ▸
    Interpolant.ofCode_outputWireOf (I := interp) (A := A) (B := B)
      (clauses := cert.lines.map ResLine.clause) (Inv := fun c => Inv (c.relabel varMap)) hs
      ((List.length_map (f := ResLine.clause) (as := cert.lines)).symm ▸
        length_certGatesOf constOp hstep_len n isLeft varMap cert.lines)
      (by simpa only [List.take_length] using (hpref _ le_rfl).1)
      (List.isEmpty_iff.1 hempty₀ ▸ List.mem_map_of_mem he₀)
      (fun h0 => hInv_empty (by simpa [Clause.relabel] using h0))
      fun k hk => by simpa only [List.take_length, List.getElem_map] using
        (hpref _ le_rfl).2 k (by simpa using hk)

/-- **Soundness and linear gate bound for deduplicated De Morgan interpolant extraction**
([Krajicek1997]; [Pudlák, Theorem 1][Pudlak1997]): on any accepted deduplicated `ProofCert`
(`checkCert cert = true`) for `P.toCNF`, `certInterpolantCode P cert` decodes to a De Morgan
circuit over `P.sharedVars` of exact gate count `4 * cert.lines.length` (independent of variable
indices) computing a Craig interpolant of `P.left` and `P.right`. -/
theorem ofCode_certInterpolantCode {P : PartitionedCNF} {cert : ProofCert}
    (hck : checkCert cert = true) (hform : cert.formula = P.toCNF) :
    ∃ C : Circuit Boolean.signature P.sharedVars.length 1,
      Circuit.ofCode P.sharedVars.length 1 (certInterpolantCode P cert) = some C ∧
      C.size = 4 * cert.lines.length ∧
      P.IsInterpolant fun σ => C.eval Boolean.interpretation (fun i => σ P.sharedVars[i]) 0 := by
  let I := Boolean.interpretation
  let side (ψ : CNF ℕ) v := if decide (v ∈ ψ.vars) then .inl (P.sharedVars.idxOf v) else Sum.inr v
  have hrel (ψ : CNF ℕ) {c : Clause ℕ} (g : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
      (hg : ∀ v b, (v, b) ∈ c → P.classifyVar v = g (side ψ v)) :
      c.relabel P.classifyVar = (c.relabel (side ψ)).relabel g := by
    simp only [Clause.relabel, List.map_map]
    exact List.map_congr_left fun ⟨v, b⟩ hl => Prod.ext (hg v b hl) rfl
  rw [certInterpolantCode_eq, ite_eq_left hck]
  obtain ⟨C, hC, hsz, hint⟩ := ofCode_certGatesOf (interp := I) (constOp := .const)
    (isLeft := fun c => decide (c ∈ P.left)) (A := P.left.relabel (side P.right))
    (B := P.right.relabel (side P.left)) (Inv := fun c f => ∃ c₀, (∀ l, l ∈ c₀ ↔ l ∈ c) ∧
      (P.left.relabel (side P.right)).IsInterpolantAt (P.right.relabel (side P.left)) c₀ f)
    (by decide) (fun _ => rfl) (fun _ _ => rfl) Interpolant.length_resolventGates
    isCodeFrom_resolventGates4 P.classifyVar_injective (fun _ _ _ _ _ => P.classifyVar_eq_inl_lt)
    (fun {c} _ hcL => ⟨_, fun _ => Iff.rfl,
      hrel P.right (Sum.map id Sum.inl) (fun v b hl => by
        have hvL := CNF.mem_vars.2 ⟨c, of_decide_eq_true hcL, b, hl⟩
        by_cases hvR : v ∈ P.right.vars <;> simp [PartitionedCNF.classifyVar, side, hvL, hvR]) ▸
        CNF.isInterpolantAt_relabel_inl (List.mem_map_of_mem (of_decide_eq_true hcL))⟩)
    (fun {c} hcF hcNL =>
      have hcR := (PartitionedCNF.mem_toCNF_iff.1 hcF).resolve_left (decide_eq_false_iff_not.1 hcNL)
      ⟨_, fun _ => Iff.rfl,
        hrel P.left (Sum.map id Sum.inr) (fun v b hl => by
          have hvR := CNF.mem_vars.2 ⟨c, hcR, b, hl⟩
          by_cases hvL : v ∈ P.left.vars <;> simp [PartitionedCNF.classifyVar, side, hvL, hvR]) ▸
          CNF.isInterpolantAt_relabel_inr (List.mem_map_of_mem hcR)⟩)
    (fun ⟨_, h0, hi⟩ => ((List.eq_nil_iff_forall_not_mem.2
      fun _ hl => List.not_mem_nil ((h0 _).1 hl)) ▸ hi).isInterpolant)
    (fun {G w₁ w₂ _ _ _ v} hw₁ hw₂ hv hcode hiff ⟨c₁, h₁, hi₁⟩ ⟨c₂, h₂, hi₂⟩ => by
      refine ⟨c₁.resolvent c₂ v, fun l => by simp [hiff, Clause.mem_resolvent, h₁, h₂], ?_⟩
      rcases v with i | j | k
      · convert hi₁.resolvent_inl i hi₂ using 1
        funext a
        have blk {j op args} (hg : (Interpolant.resolventGates _ w₁ w₂ (.inl i))[j]? =
            some (op, args)) := Interpolant.wireValue_block I hcode hg a
        simp only [blk (j := 3) rfl, blk (j := 1) rfl, blk (j := 2) rfl,
          Nat.add_zero (P.sharedVars.length + G.length) ▸ blk (j := 0) rfl, I,
          Boolean.interpretation, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim,
          Fin.isValue, Fin.val_zero, Fin.val_one, Interpolant.wireValue_input (hv i rfl),
          Interpolant.wireValue_append_of_lt hw₁, Interpolant.wireValue_append_of_lt hw₂]
      · exact (funext (Interpolant.wireValue_block_two I 3 .or hcode rfl hw₁ hw₂)).symm ▸
          hi₁.resolvent_inr_inl j hi₂
      · exact (funext (Interpolant.wireValue_block_two I 3 .and hcode rfl hw₁ hw₂)).symm ▸
          hi₁.resolvent_inr_inr k hi₂)
    hck hform
  let a (σ : ℕ → Bool) (i : ℕ) := σ (P.sharedVars.getD i 0)
  have hSide (σ : ℕ → Bool) (φ ψ : CNF ℕ) (hsh : ∀ v ∈ φ.vars, v ∈ ψ.vars → v ∈ P.sharedVars) :
      (φ.relabel (side ψ)).eval (Sum.elim (a σ) σ) = φ.eval σ :=
    (CNF.eval_relabel ..).trans (CNF.eval_congr fun v hv => by
      by_cases hψ : v ∈ ψ.vars
      · simp [side, a, hψ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hsh v hv hψ))]
      · simp [side, hψ])
  have hInp (σ) : C.eval I (fun i => σ P.sharedVars[i]) 0 = C.eval I (fun i => a σ i) 0 :=
    congrArg (C.eval I · 0) (funext fun i => by simp [a, List.getD_eq_getElem?_getD])
  exact ⟨C, hC, hsz, fun σ hA => (hInp σ).trans (hint.1 _ σ
      ((hSide σ _ _ fun _ h₁ h₂ => P.mem_sharedVars.2 ⟨h₁, h₂⟩).trans hA)),
    fun σ hB => (hInp σ).trans (hint.2 _ σ
      ((hSide σ _ _ fun _ h₁ h₂ => P.mem_sharedVars.2 ⟨h₂, h₁⟩).trans hB))⟩

/-- **Unconditional polynomial-time interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]: `Resolution.proofSystem` extracts De Morgan interpolant circuits
directly from deduplicated `ProofCert`s in polynomial time (four gates per line, independent of
variable indices) for arbitrary clause-partitioned CNF formulas `PartitionedCNF`. -/
theorem proofSystem_hasPolyTimeInterpolation : proofSystem.HasPolyTimeInterpolation := by
  refine ⟨fun p => certInterpolantCode p.1 (proofCertDecoder.decode p.2),
    by
      have := computableInPolyTime_certInterpolantCode
      have := proofCertDecoder.computableInPolyTime
      realize_ppt,
    fun P π hπ => ?_⟩
  let raw := proofCertDecoder.decode π
  let cert := activeCert raw
  have hck : checkCert cert = true := by
    unfold cert activeCert
    split_ifs with h
    · exact h
    · decide
  have hform : cert.formula = P.toCNF := by
    rw [proofSystem_apply, evalCert] at hπ
    unfold cert activeCert
    split_ifs at hπ ⊢ <;> exact hπ
  have heq : certInterpolantCode P raw = certInterpolantCode P cert := by
    unfold cert activeCert
    split_ifs with h
    · rfl
    · have h0 : checkCert ⟨[[]], [⟨[], none⟩]⟩ = true := by decide
      simp only [certInterpolantCode_eq, h, h0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨C, hC, -, hint⟩ := ofCode_certInterpolantCode hck hform
  exact ⟨C, by simpa only [raw, heq] using hC, hint⟩

/-- **Unconditional feasible interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]. -/
theorem proofSystem_hasFeasibleInterpolation : proofSystem.HasFeasibleInterpolation :=
  proofSystem_hasPolyTimeInterpolation.hasFeasibleInterpolation

/-! ### Direct polynomial-time monotone interpolation from deduplicated `ProofCert`s -/

/-- **Deduplicated monotone interpolant circuit code** ([Pudlák, Theorem 2][Pudlak1997]) extracted
from a forward-ordered `List.eraseDups`-deduplicated `Resolution.ProofCert` on a structured
`SplitCNFInstance` (binary `shared : encNat` index bound under `SharedBounded`, fixed
`splitVarToNat` / `left ++ right` layout), falling back to a single empty-clause line when
`checkCert cert = false` so total `Resolution.proofSystem` proof bitstrings are supported. Emits
two monotone gates per certificate line and selects the wire of the first empty clause. -/
@[expose] def certMonotoneInterpolantCode (I : SplitCNFInstance) (cert : ProofCert) :
    List (Monotone.Op × List ℕ) × List ℕ :=
  let lines : List ResLine := if checkCert cert then cert.lines else [⟨[], none⟩]
  (lines.zipIdx.flatMap fun p =>
      p.1.rule.elim
        (if decide (p.1.clause.relabel natToSplitVar ∈ I.left.relabel (Sum.map id Sum.inl)) then
          [(.const false, []), (.const false, [])]
        else
          [(.const true, []), (.const true, [])])
        fun r =>
          if decide (r.leftIdx < p.2) && decide (r.rightIdx < p.2) then
            MonotoneInterpolant.resolventGates (MonotoneInterpolant.positive I.left)
              (I.shared + 2 * p.2) (I.shared + 2 * r.leftIdx + 1) (I.shared + 2 * r.rightIdx + 1)
              (natToSplitVar r.pivot)
          else
            [(.const false, []), (.const false, [])],
    [MonotoneInterpolant.outputWire I.shared (lines.map ResLine.clause)])

private theorem certMonotoneInterpolantCode_eq (I : SplitCNFInstance) (cert : ProofCert) :
    certMonotoneInterpolantCode I cert =
      let lines := if checkCert cert then cert.lines else [⟨[], none⟩]
      (certGatesOf 2 Monotone.Op.const
          (MonotoneInterpolant.resolventGates (MonotoneInterpolant.positive I.left))
          I.shared (fun c => decide (c.relabel natToSplitVar ∈ I.left.relabel (Sum.map id Sum.inl)))
          natToSplitVar lines,
        [MonotoneInterpolant.outputWire I.shared (lines.map ResLine.clause)]) :=
  rfl

/-- `certMonotoneInterpolantCode` emits `2 * cert.lines.length` gates on accepted certificates (and
`2` gates on rejected ones). -/
@[simp] theorem length_certMonotoneInterpolantCode (I : SplitCNFInstance) (cert : ProofCert) :
    (certMonotoneInterpolantCode I cert).1.length =
      2 * if checkCert cert then cert.lines.length else 1 := by
  rw [certMonotoneInterpolantCode_eq]
  split_ifs <;> simp [length_certGatesOf Monotone.Op.const
    MonotoneInterpolant.length_resolventGates]

private theorem computableInPolyTime_monotonePositive :
    ComputableInPolyTime (MonotoneInterpolant.positive (X := ℕ) (Y := ℕ))
      encSplitHalfCNF encBool := by
  have hr : ∀ v : ℕ ⊕ ℕ, v.isRight = v.elim (fun _ => false) (fun _ => true) := by
    rintro (_ | _) <;> rfl
  unfold MonotoneInterpolant.positive
  simp only [hr]
  realize_ppt

private theorem computableInPolyTime_monotoneResolventGates :
    ComputableInPolyTime
      (fun p : ((Bool × ℕ) × (ℕ × ℕ)) × (ℕ ⊕ (ℕ ⊕ ℕ)) =>
        MonotoneInterpolant.resolventGates p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encBool encNat) (encProd encNat encNat)) encSplitVar)
      (encList Monotone.encGate) := by
  have heq : ∀ pos b x y (u : ℕ ⊕ (ℕ ⊕ ℕ)), MonotoneInterpolant.resolventGates pos b x y u =
      u.elim
        (fun i => if pos then [(.or, [i, x]), (.and, [b, y])]
          else [(.and, [i, y]), (.or, [b, x])])
        (fun yz => yz.elim
          (fun _ => [(.const false, []), (.or, [x, y])])
          (fun _ => [(.const false, []), (.and, [x, y])])) :=
    fun _ _ _ _ => by rintro (_ | _ | _) <;> rfl
  simp only [heq]
  realize_ppt

/-- **Deduplicated monotone interpolant extraction in polynomial time**
([Pudlák, Theorem 2][Pudlak1997]): `Resolution.certMonotoneInterpolantCode` runs in time polynomial
in `|encSplitCNF I| + |encProofCert cert|` (with binary `I.shared : encNat`). Combined with
`Resolution.exists_checkCert_of_isProof` (compiling any `s`-line `CNF.IsProof` refutation into an
accepted `List.eraseDups`-deduplicated `ProofCert` of bit-length
`O(s * (|encCNF I.toCNF| + log s))`), this eliminates exponential duplicate-literal blowup on DAG
refutations. -/
theorem computableInPolyTime_certMonotoneInterpolantCode :
    ComputableInPolyTime
      (fun p : SplitCNFInstance × ProofCert => certMonotoneInterpolantCode p.1 p.2)
      (encProd encSplitCNF encProofCert) Monotone.encCode := by
  have hrelC := Clause.computableInPolyTime_relabel computableInPolyTime_natToSplitVar
  have hrelA := CNF.computableInPolyTime_relabel computableInPolyTime_sumMap_inl
  have hpos := computableInPolyTime_monotonePositive
  have hrg := computableInPolyTime_monotoneResolventGates
  unfold certMonotoneInterpolantCode MonotoneInterpolant.outputWire Interpolant.outputWireOf
  realize_ppt

/-- **Soundness and linear gate bound for deduplicated monotone interpolant extraction**
([Pudlák, Theorem 2][Pudlak1997]): on any accepted deduplicated `ProofCert`
(`checkCert cert = true`) for `I.toCNF` with `I.SharedBounded` and shared variables occurring only
positively in `I.left` or only negatively in `I.right`, `certMonotoneInterpolantCode I cert`
decodes to a monotone circuit of size `2 * cert.lines.length` computing an interpolant of `I.left`
and `I.right`. -/
theorem ofCode_certMonotoneInterpolantCode {I : SplitCNFInstance} {cert : ProofCert}
    (hsb : I.SharedBounded)
    (hpol : (∀ d ∈ I.left, ∀ i b, (.inl i, b) ∈ d → b = true) ∨
      ∀ d ∈ I.right, ∀ i b, (.inl i, b) ∈ d → b = false)
    (hck : checkCert cert = true) (hform : cert.formula = I.toCNF) :
    ∃ C : Circuit Monotone.signature I.shared 1,
      Circuit.ofCode I.shared 1 (certMonotoneInterpolantCode I cert) = some C ∧
      C.size = 2 * cert.lines.length ∧
      I.left.IsInterpolant I.right
        fun a => C.eval Monotone.interpretation (fun i => a i) 0 := by
  let pos := MonotoneInterpolant.positive I.left
  have hpos (hp : pos = true) := MonotoneInterpolant.positive_eq_true_iff.1 hp
  have hneg (hp : pos = false) := hpol.resolve_left fun h' =>
    Bool.false_ne_true (hp ▸ MonotoneInterpolant.positive_eq_true_iff.2 h')
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hck).1
  rw [certMonotoneInterpolantCode_eq, ite_eq_left hck]
  exact ofCode_certGatesOf (σ := Monotone.signature) (interp := Monotone.interpretation) (s := 2)
    (n := I.shared) (constOp := Monotone.Op.const)
    (step := MonotoneInterpolant.resolventGates pos)
    (isLeft := fun c => decide (c.relabel natToSplitVar ∈ I.left.relabel (Sum.map id Sum.inl)))
    (varMap := natToSplitVar) (formula := I.toCNF) (A := I.left) (B := I.right)
    (Inv := I.left.IsMonotoneInterpolantAt I.right pos)
    (by decide) (fun _ => rfl) (fun _ _ => rfl) MonotoneInterpolant.length_resolventGates
    MonotoneInterpolant.isCodeFrom_resolventGates natToSplitVar_injective
    (fun _ hk _ hl _ hi => shared_lt_of_validLines hsb (hform ▸ hall) hk hl hi)
    (fun _ hL => by
      obtain ⟨d, hd, hdeq⟩ := List.mem_map.1 (of_decide_eq_true hL)
      exact hdeq ▸ CNF.isMonotoneInterpolantAt_relabel_inl hpos hd)
    (fun {c} hcF hNL => by
      have hmem : c.relabel natToSplitVar ∈ I.toCNF.relabel natToSplitVar :=
        List.mem_map_of_mem hcF
      rw [toCNF_relabel_natToSplitVar] at hmem
      obtain ⟨d, hd, hdeq⟩ := List.mem_map.1
        ((List.mem_append.1 hmem).resolve_left (decide_eq_false_iff_not.1 hNL))
      exact hdeq ▸ CNF.isMonotoneInterpolantAt_relabel_inr hneg hd)
    (fun h0 => h0.isInterpolant)
    (fun hw₁ hw₂ hv hcode hiff hg₁ hg₂ =>
      (MonotoneInterpolant.isMonotoneInterpolantAt_resolventGates
        hw₁ hw₂ hv hcode hg₁ hg₂).of_subset fun l hl => (hiff l).2 hl)
    hck hform

/-- **Uniform polynomial-time monotone interpolation for `Resolution.proofSystem`**
([Pudlák, Theorem 2][Pudlak1997]): extracting via `certMonotoneInterpolantCode` and
`proofCertDecoder.decode` runs in polynomial time in `|encSplitCNF I| + |π|` (with binary
`I.shared : encNat`) and, on every `I : SplitCNFInstance` satisfying `I.SharedBounded` and either
Pudlák polarity condition and every `Resolution.proofSystem`-refutation `π` of `I.toCNF`, outputs
the `Monotone.encCode` of a monotone circuit computing an interpolant of `I.left` and `I.right`.
Note that `SplitCNFInstance.toCNF` uses the fixed `splitVarToNat` numbering and `left ++ right`
clause layout; general arbitrary-layout non-monotone interpolation is stated on `PartitionedCNF` in
`proofSystem_hasPolyTimeInterpolation`. -/
theorem exists_polyTime_monotoneInterpolant_proofSystem :
    ∃ extract : SplitCNFInstance × List Bool → List (Monotone.Op × List ℕ) × List ℕ,
      ComputableInPolyTime extract (encProd encSplitCNF encBits) Monotone.encCode ∧
      ∀ (I : SplitCNFInstance) (π : List Bool),
        I.SharedBounded →
        ((∀ d ∈ I.left, ∀ i b, (.inl i, b) ∈ d → b = true) ∨
          ∀ d ∈ I.right, ∀ i b, (.inl i, b) ∈ d → b = false) →
        proofSystem π = I.toCNF →
        ∃ C : Circuit Monotone.signature I.shared 1,
          Circuit.ofCode I.shared 1 (extract (I, π)) = some C ∧
          I.left.IsInterpolant I.right
            fun a => C.eval Monotone.interpretation (fun i => a i) 0 := by
  refine ⟨fun p => certMonotoneInterpolantCode p.1 (proofCertDecoder.decode p.2),
    by
      have := computableInPolyTime_certMonotoneInterpolantCode
      have := proofCertDecoder.computableInPolyTime
      realize_ppt,
    fun I π hsb hpol hπ => ?_⟩
  let raw := proofCertDecoder.decode π
  let cert := activeCert raw
  have hck : checkCert cert = true := by
    unfold cert activeCert
    split_ifs with h
    · exact h
    · decide
  have hform : cert.formula = I.toCNF := by
    rw [proofSystem_apply, evalCert] at hπ
    unfold cert activeCert
    split_ifs at hπ ⊢ <;> exact hπ
  have heq : certMonotoneInterpolantCode I raw = certMonotoneInterpolantCode I cert := by
    unfold cert activeCert
    split_ifs with h
    · rfl
    · have h0 : checkCert ⟨[[]], [⟨[], none⟩]⟩ = true := by decide
      simp only [certMonotoneInterpolantCode_eq, h, h0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨C, hC, -, hint⟩ := ofCode_certMonotoneInterpolantCode hsb hpol hck hform
  exact ⟨C, by simpa only [raw, heq] using hC, hint⟩

/-! ### Closure under restrictions for `Resolution.proofSystem` -/

/-- **Unconditional closure under restrictions for `Resolution.proofSystem`**: restricting a
certified resolution refutation by any partial assignment `ρ : ℕ → Option Bool` yields a valid
deduplicated `ProofCert` of `(proofSystem π).restrictBy ρ` of length bounded by a fixed polynomial
in `|π|`. -/
theorem proofSystem_closedUnderRestrictions : proofSystem.ClosedUnderRestrictions := by
  obtain ⟨qDec, hqDec⟩ :=
    proofCertDecoder.computableInPolyTime.polyBounded_length.exists_polynomial
  refine ⟨.C 14 * qDec ^ 2 + .C 11 * qDec + .C 1 + .X, fun ρ π => ?_⟩
  set cert := proofCertDecoder.decode π with hcert
  by_cases hck : checkCert cert = true
  · obtain ⟨ls, hproof, hnil, hlen_ls⟩ := isProof_of_checkCert hck
    obtain ⟨ls', hproof', hsub, ks, hks, -, hF⟩ := hproof.restrictBy ρ
    obtain ⟨c₀, hc₀, hsub₀⟩ := hsub [] hnil (by simp)
    obtain ⟨π', hπ'_eq, hπ'_len⟩ := exists_proof_of_refutableInSize
      ⟨ls', hproof', List.sublist_nil.1 hsub₀ ▸ hc₀, hF.length_eq.le.trans hks.length_le⟩
    refine ⟨π', by simp [hπ'_eq, proofSystem_apply, evalCert, ← hcert, hck], ?_⟩
    set M := (encProofCert cert).length
    have hform_le : (encCNF (cert.formula.restrictBy ρ)).length ≤ M :=
      ((length_encList_map_le _ _ fun _ _ =>
        length_encList_sublist _ List.filter_sublist).trans
        (length_encList_sublist _ List.filter_sublist)).trans
        (show (encCNF cert.formula).length ≤ (encProofCert cert).length by
          enc_len [encProofCert_apply, encCNF, encClause])
    have hls_M : ls.length ≤ M :=
      (hlen_ls ▸ SizedListEncoding.length_le (encA := encResLine)
        (encL := encList encResLine) cert.lines).trans
        (show (encList encResLine cert.lines).length ≤ (encProofCert cert).length by
          enc_len [encProofCert_apply])
    have hsize_le : ls.length.size ≤ M := (Nat.size_le.2 Nat.lt_two_pow_self).trans hls_M
    have hM_le : M ≤ qDec.eval π.length := hqDec π
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    nlinarith
  · exact ⟨π, by simp [proofSystem_apply, evalCert, ← hcert, hck, CNF.restrictBy],
      by simp [Polynomial.eval_add, Polynomial.eval_X]⟩

end Cslib.Logic.PL.Resolution
