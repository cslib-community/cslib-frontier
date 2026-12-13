/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.Core
public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.SmallBias
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Sequential initial-test search and shortened Tanner check matrices

Deterministic sequential search and shortened Tanner parity-check construction from
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1 (pp. 40–42),
giving the executable counterpart to `Cslib.BitString.exists_initialTests`. Given `n, B ≥ 1` and
`m ≤ B * n`, `initialTestsRows m B` constructs a binary matrix `A^(0)` on `m` columns with at most
`3 * n` rows of weight at most `initialRowWeightBound B m` whose `GF(2)` kernel excludes every
nonzero vector of weight below `m / greedyRowListLength B m`, in `exp(poly(B, log(m + 2)))` bit
operations and `poly(n, m, B)` working space via `Cslib.GenericRAM.IndexFold.run`.

This umbrella module re-exports the schedule and local-code core
(`CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.Core`) and small-bias / Tanner
assembly (`CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.SmallBias`), and proves
the polynomial-time and native `ComputableInO` complexity certificates.

## Main definitions

* `dG`, `ellG`, `qG`, `cG`, `hDist`, `biasDen`: Lemma 6.1 parameter schedule.
* `checkSmallBiasShifts`, `checkLocalCodeDistance`, `findSmallBiasShifts`, `findLocalCheckMatrix`:
  streaming `IndexFold.run` checkers and sequential searchers.
* `buildShortenedTannerRows`, `initialTestsRows`: shortened Tanner check-matrix assembly.
* `encLocalCodeParams`: the encoding of local check-matrix parameters `(c, d, minDist)` in unary.

## Main results

* `checkSmallBiasShifts_eq_true_iff`, `checkLocalCodeDistance_eq_true_iff`,
  `isSmallBias_findSmallBiasShifts`, `weight_le_of_findLocalCheckMatrix`: checker/searcher specs.
* `initialTestsRows_spec`, `map_ofList_initialTestsRows_spec`, `initialTestsRows_computableInO`,
  `initialTestsRows_computableInO_nmb`: unconditional Lemma 6.1 correctness and `ComputableInO`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1
* [R. M. Tanner, *A recursive approach to low complexity codes*][Tanner1981]
* [J. Naor, M. Naor, *Small-bias probability spaces*][NaorNaor1993]
-/

@[expose] public section

namespace Cslib.Complexity.InitialTestsSearch
open Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time schedule certificates -/

private abbrev encMB : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary

section
variable {α : Type} {e : α ↪ List Bool} {m B : α → ℕ}
  (hm : ComputableInPolyTime m e encUnary) (hB : ComputableInPolyTime B e encUnary)
include hm hB

/-- Polynomial-time computability of `greedyRowListLength`. -/
@[fun_prop] theorem greedyRowListLength_polyTime :
    ComputableInPolyTime (fun a => greedyRowListLength (B a) (m a)) e encUnary := by
  polytime [greedyRowListLength]

/-- Polynomial-time computability of `initialRowWeightBound`. -/
@[fun_prop] theorem initialRowWeightBound_polyTime :
    ComputableInPolyTime (fun a => initialRowWeightBound (B a) (m a)) e encUnary := by
  polytime [initialRowWeightBound]

/-- Polynomial-time computability of `dG`. -/
@[fun_prop] theorem dG_polyTime : ComputableInPolyTime (fun a => dG (m a) (B a)) e encUnary :=
  unary_min' hm (initialRowWeightBound_polyTime hm hB)

/-- Polynomial-time computability of `ellG`. -/
@[fun_prop] theorem ellG_polyTime :
    ComputableInPolyTime (fun a => ellG (m a) (B a)) e encUnary := by
  polytime [ellG]

/-- Polynomial-time computability of `qG`. -/
@[fun_prop] theorem qG_polyTime : ComputableInPolyTime (fun a => qG (m a) (B a)) e encUnary :=
  unary_pow_clog_const (by polytime) 2 2

/-- Polynomial-time computability of `cG`. -/
@[fun_prop] theorem cG_polyTime : ComputableInPolyTime (fun a => cG (m a) (B a)) e encUnary := by
  polytime [cG]

/-- Polynomial-time computability of `hDist`. -/
@[fun_prop] theorem hDist_polyTime :
    ComputableInPolyTime (fun a => hDist (m a) (B a)) e encUnary := by
  polytime [hDist]

/-- Polynomial-time computability of `biasDen`. -/
@[fun_prop] theorem biasDen_polyTime :
    ComputableInPolyTime (fun a => biasDen (m a) (B a)) e encUnary := by
  polytime [biasDen]

end

/-! ### Private `enc_structure` certificates for `IndexFold` checkers and searchers -/

private abbrev pOf := @PolyBounded.of_polynomiallyBounded

private theorem length_encList_listRows (count width : ℕ) (word : List Bool) :
    (encList encBits (listRows count width word)).length = count * (2 * width + 1) := by
  simp only [length_encList, listRows, List.map_map, Function.comp_def, encBits_apply,
    length_listRow, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- Loop state `(ctx, ok)` for streaming `allPositiveIndices` checks. -/
private structure AllIdxState (γ : Type) where
  /-- Fixed query context carried across iterations. -/
  ctx : γ
  /-- Running conjunction of test outcomes for nonzero indices seen so far. -/
  ok : Bool

section
variable {γ : Type}

/-- Bit-for-bit encoding of `AllIdxState γ` matching `encProd encCtx encBool`: framed `encCtx`
context, then `encBool` flag `ok`. -/
private enc_structure encAllIdxState (encCtx : γ ↪ List Bool) : AllIdxState γ where
  ctx : encCtx, ok : encBool

end

attribute [local fun_prop]
  encAllIdxState_ctx_polyTime encAllIdxState_ok_polyTime encAllIdxState_mk_polyTime

private abbrev allPositiveIndices {γ : Type} (width : ℕ) (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) : Bool :=
  (IndexFold.run
    (fun p : ℕ × AllIdxState γ =>
      ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
    (2 ^ width) ⟨ctx, initOk⟩).2.ok

private theorem run_allIndex_ctx {γ : Type} (test : γ → ℕ → Bool) (n : ℕ) (ctx : γ)
    (initOk : Bool) :
    (IndexFold.run
      (fun p : ℕ × AllIdxState γ =>
        ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
      n ⟨ctx, initOk⟩).2.ctx = ctx := by
  induction n with | zero => rfl | succ n ih => simp only [IndexFold.run_succ, IndexFold.step, ih]

private theorem allPositiveIndices_cert {α γ : Type} {encIn : α ↪ List Bool}
    {encCtx : γ ↪ List Bool} {f : α → Bool} (width : α → ℕ) (ctx : α → γ) (initOk : α → Bool)
    (test : γ → ℕ → Bool) (hw : ComputableInPolyTime width encIn encUnary)
    (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hinit : ComputableInPolyTime initOk encIn encBool)
    (htest : ComputableInPolyTime (fun q : γ × ℕ => test q.1 q.2)
      (encProd encCtx encNat) encBool)
    (hf : ∀ a, allPositiveIndices (width a) (ctx a) (initOk a) test = f a) :
    ∃ c : NativeCertificate f encIn encBool,
      c.FactorTimePolySpace (fun a => 2 ^ width a + 1) := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × AllIdxState γ =>
        (⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩ : AllIdxState γ))
      (encProd encNat (encAllIdxState encCtx)) (encAllIdxState encCtx) := by
    polytime
  refine ⟨_, ((((IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial (by polytime))
    (NativeCertificate.ofPolyTime_isPolynomial
      (by polytime : ComputableInPolyTime (fun a => (⟨ctx a, initOk a⟩ : AllIdxState γ))
        encIn (encAllIdxState encCtx)))
    (.ofPolyTime hbody) (K := fun _ => 1)
    (B := fun a => 2 * (encCtx (ctx a)).length + 2)
    (fun _ => le_rfl) (by growth_poly)
    (fun _ _ _ => le_rfl) fun a j _ => ?_).snd).comp_ofPolyTime
    (fun _ => Nat.succ_pos _) (r := AllIdxState.ok) (by polytime)).mono_const 1
    fun _ => by omega).congr hf⟩
  enc_len [encAllIdxState_apply, encAllIdxStateFields, run_allIndex_ctx test, encBool_apply,
    List.length_singleton]

private theorem allPositiveIndices_eq_tuple {γ γ' : Type} (width : ℕ) (ctx' : γ') (ctx : γ)
    (initOk : Bool) (test' : γ' → ℕ → Bool) (test : γ → ℕ → Bool)
    (h : ∀ i, test' ctx' i = test ctx i) :
    allPosIdxTuple width ctx' initOk test' = allPositiveIndices width ctx initOk test := by
  suffices ∀ n,
      IndexFold.run (fun (idx, c, ok) => (c, ok && (decide (idx = 0) || test' c idx)))
        n (ctx', initOk) =
      let st := (IndexFold.run
        (fun p : ℕ × AllIdxState γ =>
          ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
        n ⟨ctx, initOk⟩).2
      (n, ctx', st.ok) by
    dsimp only [allPosIdxTuple, allPositiveIndices]
    rw [this (2 ^ width)]
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [IndexFold.run_succ, ih, IndexFold.run_succ]
    dsimp only [IndexFold.step]
    rw [IndexFold.run_index, run_allIndex_ctx, h]

/-- Running witness payload `(found, best)` for sequential matrix search. -/
private structure SearchPay where
  /-- Whether a passing matrix has been found. -/
  found : Bool
  /-- First passing matrix found so far, or the all-`false` fallback matrix. -/
  best : List (List Bool)

/-- Encoding of `SearchPay` matching `encProd encBool (encList encBits)`. -/
private enc_structure encSearchPay : SearchPay where
  found : encBool, best : (encList encBits)

/-- Loop state `(query, pay)` for sequential matrix search over a fixed query `query : Q`. -/
private structure SearchState (Q : Type) where
  /-- Fixed query parameters carried through the fold. -/
  query : Q
  /-- Current search payload `(found, best)`. -/
  pay : SearchPay

section
variable {Q : Type}

/-- Encoding of `SearchState Q` matching `encProd encQ encSearchPay`. -/
private enc_structure encSearchState (encQ : Q ↪ List Bool) : SearchState Q where
  query : encQ, pay : encSearchPay

end

attribute [local fun_prop]
  encSearchState_query_polyTime encSearchState_pay_polyTime encSearchState_mk_polyTime

private abbrev searchMatrixStep {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (p : ℕ × SearchState Q) : SearchState Q :=
  let q := p.2.query
  ⟨q, if p.2.pay.found then p.2.pay else
    let cand := listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) p.1)
    if check q cand then ⟨true, cand⟩ else p.2.pay⟩

private abbrev searchMatrix {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (q : Q) : List (List Bool) :=
  (IndexFold.run (searchMatrixStep rowsOf colsOf check) (2 ^ (rowsOf q * colsOf q))
    ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2.pay.best

private theorem run_searchMatrixStep_eq_tuple {Q Q' : Type} (e : Q → Q')
    (rowsOf colsOf : Q → ℕ) (check : Q → List (List Bool) → Bool)
    (rowsOf' colsOf' : Q' → ℕ) (check' : Q' → List (List Bool) → Bool)
    (hrows : ∀ q, rowsOf' (e q) = rowsOf q) (hcols : ∀ q, colsOf' (e q) = colsOf q)
    (hcheck : ∀ q M, check' (e q) M = check q M) (n : ℕ) (q : Q) :
    let st := (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
      ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2
    IndexFold.run (searchMatrixTupleStep rowsOf' colsOf' check') n
      (e q, false, listRows (rowsOf' (e q)) (colsOf' (e q)) []) =
    (n, e st.query, st.pay.found, st.pay.best) := by
  induction n with
  | zero => simp only [IndexFold.run_zero, hrows, hcols]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [IndexFold.run_succ, ih, IndexFold.run_succ]
    have hq : (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
        ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2.query = q := by
      clear ih; induction n with
      | zero => rfl
      | succ k ihk => simp only [IndexFold.run_succ, IndexFold.step, searchMatrixStep, ihk]
    dsimp only [IndexFold.step, searchMatrixTupleStep, searchMatrixStep]
    rw [IndexFold.run_index, hq, hrows, hcols, hcheck]
    cases hfound : (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
        ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2.pay.found <;>
      simp only [hfound, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [hfound]

private theorem searchMatrix_eq_tuple {Q Q' : Type} (e : Q → Q')
    (rowsOf colsOf : Q → ℕ) (check : Q → List (List Bool) → Bool)
    (rowsOf' colsOf' : Q' → ℕ) (check' : Q' → List (List Bool) → Bool)
    (hrows : ∀ q, rowsOf' (e q) = rowsOf q) (hcols : ∀ q, colsOf' (e q) = colsOf q)
    (hcheck : ∀ q M, check' (e q) M = check q M) (q : Q) :
    searchMatrixTuple rowsOf' colsOf' check' (e q) = searchMatrix rowsOf colsOf check q := by
  dsimp only [searchMatrixTuple, searchMatrix]
  rw [run_searchMatrixStep_eq_tuple e rowsOf colsOf check rowsOf' colsOf' check'
    hrows hcols hcheck, hrows, hcols]

private theorem run_searchMatrixStep_query_best {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (n : ℕ) (q : Q) :
    let st := (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
      ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2
    st.query = q ∧ ∃ w, st.pay.best = listRows (rowsOf q) (colsOf q) w := by
  have h := run_searchMatrixStep_eq_tuple id rowsOf colsOf check rowsOf colsOf check
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) n q
  dsimp only [id_eq] at h
  have hinv := run_searchMatrixTuple_inv rowsOf colsOf check n q
  rcases hrun : IndexFold.run (searchMatrixTupleStep rowsOf colsOf check) n
      (q, false, listRows (rowsOf q) (colsOf q) []) with ⟨_, q', f, b⟩
  rw [hrun] at h hinv
  obtain ⟨hq', ⟨w, hw⟩, -⟩ := hinv
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, hq, -, hb⟩ := h
  exact ⟨hq.symm.trans hq', w, hb.symm.trans hw⟩

private theorem searchMatrix_cert {α Q : Type} {encIn : α ↪ List Bool} {encQ : Q ↪ List Bool}
    {rowsOf colsOf wCheck : Q → ℕ} {qOf : α → Q} {check : Q → List (List Bool) → Bool}
    (hq : ComputableInPolyTime qOf encIn encQ) (hrows : ComputableInPolyTime rowsOf encQ encUnary)
    (hcols : ComputableInPolyTime colsOf encQ encUnary)
    (hCheck : ∃ c : NativeCertificate (fun x : Q × List (List Bool) => check x.1 x.2)
      (encProd encQ (encList encBits)) encBool,
      c.FactorTimePolySpace (fun x => 2 ^ wCheck x.1 + 1)) :
    ∃ c : NativeCertificate
        (fun a => searchMatrix rowsOf colsOf check (qOf a)) encIn (encList encBits),
      c.FactorTimePolySpace
        (fun a => (2 ^ (rowsOf (qOf a) * colsOf (qOf a)) + 1) * (2 ^ wCheck (qOf a) + 1)) := by
  obtain ⟨_, hCheck⟩ := hCheck
  let encSt := encSearchState encQ
  let encFull := encProd encNat encSt
  let cand (p : ℕ × SearchState Q) : List (List Bool) :=
    listRows (rowsOf p.2.query) (colsOf p.2.query)
      (lowBits (rowsOf p.2.query * colsOf p.2.query) p.1)
  have hcand : ComputableInPolyTime cand encFull (encList encBits) := by polytime
  have hinit : ComputableInPolyTime
      (fun a => (⟨qOf a, ⟨false, listRows (rowsOf (qOf a)) (colsOf (qOf a)) []⟩⟩ :
        SearchState Q)) encIn encSt := by
    polytime
  have hPayStep := (((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (enc := encFull) (eβ := encProd encSearchPay (encList encBits))
      (f := fun p => (p.2.pay, cand p)) (by polytime)).mono
      fun _ => Nat.le_add_left 1 _).prod_same
    (hCheck.comp_polyPre (enc := encFull) (f := fun p => (p.2.query, cand p))
      (by polytime) fun _ => Nat.le_add_left 1 _)).comp_ofPolyTime
    (fun _ => Nat.le_add_left 1 _) (eγ := encSearchPay)
    (r := fun x : (SearchPay × List (List Bool)) × Bool =>
      if x.1.1.found then x.1.1 else if x.2 then ⟨true, x.1.2⟩ else x.1.1) (by polytime)
  have hStep := (((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (enc := encFull) (eβ := encQ) (f := fun p => p.2.query) (by polytime)).mono
      fun _ => Nat.le_add_left 1 _).prod_same hPayStep).comp_ofPolyTime
    (fun _ => Nat.le_add_left 1 _) (eγ := encSt) (r := fun x : Q × SearchPay => ⟨x.1, x.2⟩)
    (by polytime) |>.congr (f' := searchMatrixStep rowsOf colsOf check) fun _ => rfl
  let B (a : α) : ℕ :=
    2 * (encQ (qOf a)).length + 1 + (3 + rowsOf (qOf a) * (2 * colsOf (qOf a) + 1))
  have hBP : PolyBounded (fun a => (encIn a).length) B := by growth_poly
  have hB (a : α) (j : ℕ) (_ : j ≤ 2 ^ (rowsOf (qOf a) * colsOf (qOf a))) :
      (encSt (IndexFold.run (searchMatrixStep rowsOf colsOf check) j
        ⟨qOf a, ⟨false, listRows (rowsOf (qOf a)) (colsOf (qOf a)) []⟩⟩).2).length ≤ B a := by
    obtain ⟨hq_eq, ⟨w, hw⟩⟩ := run_searchMatrixStep_query_best rowsOf colsOf check j (qOf a)
    enc_len [encSt, encSearchState_apply, encSearchPay_apply, List.length_singleton, hq_eq, hw,
      length_encList_listRows, B]
  exact ⟨_, ((IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial (by polytime))
    (NativeCertificate.ofPolyTime_isPolynomial hinit) hStep
    (K := fun a => 2 ^ wCheck (qOf a) + 1) (B := B)
    (fun _ => Nat.le_add_left 1 _) hBP
    (fun a j _ => Nat.le_of_eq (congrArg (fun x => 2 ^ wCheck x + 1)
      (run_searchMatrixStep_query_best rowsOf colsOf check j (qOf a)).1)) hB).snd).comp_ofPolyTime
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (r := fun st : SearchState Q => st.pay.best) (by polytime)⟩

/-! ### Complexity certificates for small-bias, local-code, and Tanner builders -/

/-- Parameters `(ell, d, maxBiasNum, maxBiasDen)` for small-bias shift checking and search. -/
private structure BiasHdr where
  /-- Bit length of each shift row (encoded in unary). -/
  ell : ℕ
  /-- Number of shift rows (encoded in unary). -/
  d : ℕ
  /-- Numerator of the bias bound (encoded in binary). -/
  maxBiasNum : ℕ
  /-- Denominator of the bias bound (encoded in binary). -/
  maxBiasDen : ℕ

/-- Query `(hdr, shifts)` for `checkSmallBiasShifts`. -/
private structure BiasQ where
  /-- Small-bias shift parameters. -/
  hdr : BiasHdr
  /-- Candidate shift rows. -/
  shifts : List (List Bool)

/-- Encoding of `BiasHdr` matching `encProd encUnary (encProd encUnary (encProd encNat encNat))`.
-/
private enc_structure encBiasHdr : BiasHdr where
  ell : encUnary, d : encUnary, maxBiasNum : encNat, maxBiasDen : encNat

/-- Encoding of `BiasQ` matching `encProd encBiasHdr (encList encBits)`. -/
private enc_structure encBiasQ : BiasQ where
  hdr : encBiasHdr, shifts : (encList encBits)

private theorem checkSmallBiasShifts_eq_allPositiveIndices (q : BiasQ) :
    checkSmallBiasShifts q.hdr.ell q.hdr.d q.hdr.maxBiasNum q.hdr.maxBiasDen q.shifts =
      allPositiveIndices q.hdr.ell q
        ((q.shifts.length == q.hdr.d) && q.shifts.all (fun row => row.length == q.hdr.ell))
        (fun q idx =>
          let bits := lowBits q.hdr.ell idx
          let odd := q.shifts.countP (fun row => listDot row bits)
          let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
          decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d)) := by
  rw [checkSmallBiasShifts]
  exact allPositiveIndices_eq_tuple q.hdr.ell
    ((q.hdr.ell, q.hdr.d, q.hdr.maxBiasNum, q.hdr.maxBiasDen), q.shifts) q
    ((q.shifts.length == q.hdr.d) && q.shifts.all (fun row => row.length == q.hdr.ell))
    (fun _ idx =>
      let odd := q.shifts.countP (fun row => listDot row (lowBits q.hdr.ell idx))
      let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
      decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d))
    _ fun _ => rfl

private theorem checkSmallBiasShifts_cert_aux :
    ∃ c : NativeCertificate
        (fun q : BiasQ => checkSmallBiasShifts q.hdr.ell q.hdr.d q.hdr.maxBiasNum
          q.hdr.maxBiasDen q.shifts)
        encBiasQ encBool,
      c.FactorTimePolySpace (fun q => 2 ^ q.hdr.ell + 1) := by
  let testFn (q : BiasQ) (idx : ℕ) : Bool :=
    let odd := q.shifts.countP (fun row => listDot row (lowBits q.hdr.ell idx))
    let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
    decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d)
  have htest : ComputableInPolyTime (fun p : BiasQ × ℕ => testFn p.1 p.2)
      (encProd encBiasQ encNat) encBool := by
    have := @binary_le'
    polytime [testFn]
  exact allPositiveIndices_cert (fun q => q.hdr.ell) id
    (fun q => (q.shifts.length == q.hdr.d) && q.shifts.all (fun row => row.length == q.hdr.ell))
    testFn (by polytime) (.of_eq fun _ => rfl) (by polytime) htest
    fun q => (checkSmallBiasShifts_eq_allPositiveIndices q).symm

/-- Native `ComputableInO` certificate for `checkSmallBiasShifts`. -/
theorem checkSmallBiasShifts_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encQ := encProd (encProd encUnary (encProd encUnary (encProd encNat encNat)))
        (encList encBits)
      ComputableInO (fun ((ell, d, maxBiasNum, maxBiasDen), shifts) =>
          checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts) encQ encBool
        (fun q => let ((ell, _), _) := q; (2 ^ ell + 1) * pT (encQ q).length)
        (fun q => pS (encQ q).length) := by
  obtain ⟨_, h⟩ := checkSmallBiasShifts_cert_aux
  let encQ := encProd (encProd encUnary (encProd encUnary (encProd encNat encNat)))
    (encList encBits)
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encQ)
    (f := fun ((ell, d, num, den), shifts) => (⟨⟨ell, d, num, den⟩, shifts⟩ : BiasQ))
    (.of_eq fun ((_, _, _, _), _) => rfl) fun _ => Nat.le_add_left 1 _).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

/-- Plain polynomial-time certificate for `checkSmallBiasShifts` when `2 ^ ell` is poly-bounded. -/
theorem checkSmallBiasShifts_polyTime {α : Type} {encIn : α ↪ List Bool}
    {ell d maxBiasNum maxBiasDen : α → ℕ} {shifts : α → List (List Bool)}
    (hell : ComputableInPolyTime ell encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hnum : ComputableInPolyTime maxBiasNum encIn encNat)
    (hden : ComputableInPolyTime maxBiasDen encIn encNat)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hq : PolyBounded (fun a => (encIn a).length) (fun a => 2 ^ ell a)) :
    ComputableInPolyTime
      (fun a => checkSmallBiasShifts (ell a) (d a) (maxBiasNum a) (maxBiasDen a) (shifts a))
      encIn encBool := by
  obtain ⟨_, h⟩ := checkSmallBiasShifts_cert_aux
  exact (h.comp_polyPre (enc := encIn) (f := fun a =>
    (⟨⟨ell a, d a, maxBiasNum a, maxBiasDen a⟩, shifts a⟩ : BiasQ)) (by polytime) fun _ =>
      Nat.le_add_left 1 _).polyTime (hq.add (.const 1))

/-- Specialization of `checkSmallBiasShifts_polyTime` when `2 ^ ell ≤ 2 * m + 1`. -/
theorem checkSmallBiasShifts_polyTime_of_two_pow_le {α : Type} {encIn : α ↪ List Bool}
    {m ell d maxBiasNum maxBiasDen : α → ℕ} {shifts : α → List (List Bool)}
    (hm : ComputableInPolyTime m encIn encUnary) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hnum : ComputableInPolyTime maxBiasNum encIn encNat)
    (hden : ComputableInPolyTime maxBiasDen encIn encNat)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hle : ∀ a, 2 ^ ell a ≤ 2 * m a + 1) :
    ComputableInPolyTime
      (fun a => checkSmallBiasShifts (ell a) (d a) (maxBiasNum a) (maxBiasDen a) (shifts a))
      encIn encBool :=
  checkSmallBiasShifts_polyTime hell hd hnum hden hshifts
    ((((PolyBounded.const 2).mul (polyBounded hm)).add (.const 1)).mono hle)

/-- Parameters `(c, d, minDist)` of a local check matrix, all encoded in unary. -/
private structure LocalHdr where
  /-- Row count `c`. -/
  c : ℕ
  /-- Row length `d`. -/
  d : ℕ
  /-- Minimum Hamming distance `minDist`. -/
  minDist : ℕ

/-- Query `(hdr, matrix)` for `checkLocalCodeDistance`. -/
private structure LocalQ where
  /-- Local check-matrix parameters. -/
  hdr : LocalHdr
  /-- Candidate check-matrix rows. -/
  matrix : List (List Bool)

/-- Parameters `(c, d, minDist)` of a local check matrix, all in unary: the row count `c`, the row
length `d` and the required minimum distance `minDist`. The unary `c` is framed, then the unary `d`
is framed, then the unary `minDist` follows. -/
abbrev encLocalCodeParams : ℕ × ℕ × ℕ ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

/-- Encoding of `LocalHdr` matching `encLocalCodeParams`. -/
private enc_structure encLocalHdr : LocalHdr where
  c : encUnary, d : encUnary, minDist : encUnary

/-- Encoding of `LocalQ` matching `encProd encLocalHdr (encList encBits)`. -/
private enc_structure encLocalQ : LocalQ where
  hdr : encLocalHdr, matrix : (encList encBits)

private theorem checkLocalCodeDistance_eq_allPositiveIndices (q : LocalQ) :
    checkLocalCodeDistance q.hdr.c q.hdr.d q.hdr.minDist q.matrix =
      allPositiveIndices q.hdr.d q
        ((q.matrix.length == q.hdr.c) && q.matrix.all (fun row => row.length == q.hdr.d))
        (fun q idx =>
          let w := lowBits q.hdr.d idx
          !(q.matrix.all (fun row => !listDot row w)) ||
            decide (q.hdr.minDist ≤ w.count true)) := by
  rw [checkLocalCodeDistance]
  exact allPositiveIndices_eq_tuple q.hdr.d ((q.hdr.c, q.hdr.d, q.hdr.minDist), q.matrix) q
    ((q.matrix.length == q.hdr.c) && q.matrix.all (fun row => row.length == q.hdr.d))
    (fun _ idx =>
      let w := lowBits q.hdr.d idx
      !(q.matrix.all fun row => !listDot row w) || decide (q.hdr.minDist ≤ w.count true))
    _ fun _ => rfl

private theorem checkLocalCodeDistance_cert_aux :
    ∃ c : NativeCertificate
        (fun q : LocalQ => checkLocalCodeDistance q.hdr.c q.hdr.d q.hdr.minDist q.matrix)
        encLocalQ encBool,
      c.FactorTimePolySpace (fun q => 2 ^ q.hdr.d + 1) := by
  let testFn (q : LocalQ) (idx : ℕ) : Bool :=
    let w := lowBits q.hdr.d idx
    !(q.matrix.all (fun row => !listDot row w)) || decide (q.hdr.minDist ≤ w.count true)
  have htest : ComputableInPolyTime (fun p : LocalQ × ℕ => testFn p.1 p.2)
      (encProd encLocalQ encNat) encBool := by
    polytime [testFn]
  exact allPositiveIndices_cert (fun q => q.hdr.d) id
    (fun q => (q.matrix.length == q.hdr.c) && q.matrix.all (fun row => row.length == q.hdr.d))
    testFn (by polytime) (.of_eq fun _ => rfl) (by polytime) htest
    fun q => (checkLocalCodeDistance_eq_allPositiveIndices q).symm

/-- Native `ComputableInO` certificate for `checkLocalCodeDistance`. -/
theorem checkLocalCodeDistance_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encQ := encProd encLocalCodeParams (encList encBits)
      ComputableInO (fun ((c, d, minDist), H0) =>
          checkLocalCodeDistance c d minDist H0) encQ encBool
        (fun q => let ((_, d, _), _) := q; (2 ^ d + 1) * pT (encQ q).length)
        (fun q => pS (encQ q).length) := by
  obtain ⟨_, h⟩ := checkLocalCodeDistance_cert_aux
  let encQ := encProd encLocalCodeParams (encList encBits)
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encQ)
    (f := fun ((c, d, minDist), H0) => (⟨⟨c, d, minDist⟩, H0⟩ : LocalQ))
    (.of_eq fun ((_, _, _), _) => rfl) fun _ => Nat.le_add_left 1 _).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

private theorem findSmallBiasShifts_eq_searchMatrix (h : BiasHdr) :
    findSmallBiasShifts h.ell h.d h.maxBiasNum h.maxBiasDen =
      searchMatrix (fun q : BiasHdr => q.d) (fun q => q.ell)
        (fun q => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen) h :=
  searchMatrix_eq_tuple (fun q : BiasHdr => (q.ell, q.d, q.maxBiasNum, q.maxBiasDen))
    (fun q => q.d) (fun q => q.ell)
    (fun q => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen)
    (fun (_, d, _, _) => d) (fun (ell, _, _, _) => ell)
    (fun (ell, d, num, den) => checkSmallBiasShifts ell d num den)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) h

private theorem findSmallBiasShifts_cert_aux {α : Type} {encIn : α ↪ List Bool}
    (ell d num den : α → ℕ) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hnum : ComputableInPolyTime num encIn encNat)
    (hden : ComputableInPolyTime den encIn encNat) :
    ∃ c : NativeCertificate
        (fun a => findSmallBiasShifts (ell a) (d a) (num a) (den a)) encIn (encList encBits),
      c.FactorTimePolySpace (fun a => (2 ^ (d a * ell a) + 1) * (2 ^ ell a + 1)) := by
  obtain ⟨_, hCheck⟩ := checkSmallBiasShifts_cert_aux
  obtain ⟨_, h⟩ := searchMatrix_cert (wCheck := fun q : BiasHdr => q.ell)
    (qOf := fun a => (⟨ell a, d a, num a, den a⟩ : BiasHdr))
    (rowsOf := fun q : BiasHdr => q.d) (colsOf := fun q : BiasHdr => q.ell)
    (check := fun q : BiasHdr => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen)
    (by polytime) (by polytime) (by polytime)
    ⟨_, hCheck.comp_polyPre (enc := encProd encBiasHdr (encList encBits))
      (f := fun x : BiasHdr × List (List Bool) => (⟨x.1, x.2⟩ : BiasQ))
      (.of_eq fun _ => rfl) fun _ => Nat.le_add_left 1 _⟩
  exact ⟨_, h.congr fun a => (findSmallBiasShifts_eq_searchMatrix ⟨ell a, d a, num a, den a⟩).symm⟩

/-- Native `ComputableInO` certificate for `findSmallBiasShifts`. -/
theorem findSmallBiasShifts_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encH := encProd encUnary (encProd encUnary (encProd encNat encNat))
      ComputableInO
        (fun (ell, d, maxBiasNum, maxBiasDen) => findSmallBiasShifts ell d maxBiasNum maxBiasDen)
        encH (encList encBits)
        (fun p => let (ell, d, _, _) := p; (2 ^ (d * ell) + 1) * (2 ^ ell + 1) * pT (encH p).length)
        (fun p => pS (encH p).length) := by
  let encH := encProd encUnary (encProd encUnary (encProd encNat encNat))
  obtain ⟨_, h⟩ := findSmallBiasShifts_cert_aux (encIn := encBiasHdr)
    BiasHdr.ell BiasHdr.d BiasHdr.maxBiasNum BiasHdr.maxBiasDen
    (encBiasHdr_ell_polyTime .id') (encBiasHdr_d_polyTime .id')
    (encBiasHdr_maxBiasNum_polyTime .id') (encBiasHdr_maxBiasDen_polyTime .id')
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encH)
    (f := fun (ell, d, num, den) => (⟨ell, d, num, den⟩ : BiasHdr))
    (.of_eq fun (_, _, _, _) => rfl)
    fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

private theorem findLocalCheckMatrix_eq_searchMatrix (h : LocalHdr) :
    findLocalCheckMatrix h.c h.d h.minDist =
      searchMatrix (fun q : LocalHdr => q.c) (fun q => q.d)
        (fun q cand => checkLocalCodeDistance q.c q.d q.minDist cand) h :=
  searchMatrix_eq_tuple (fun q : LocalHdr => (q.c, q.d, q.minDist))
    (fun q => q.c) (fun q => q.d)
    (fun q cand => checkLocalCodeDistance q.c q.d q.minDist cand)
    (fun (c, _, _) => c) (fun (_, d, _) => d)
    (fun (c, d, minDist) cand => checkLocalCodeDistance c d minDist cand)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) h

private theorem findLocalCheckMatrix_cert_aux {α : Type} {encIn : α ↪ List Bool}
    (c d md : α → ℕ) (hc : ComputableInPolyTime c encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hmin : ComputableInPolyTime md encIn encUnary) :
    ∃ cert : NativeCertificate
        (fun a => findLocalCheckMatrix (c a) (d a) (md a)) encIn (encList encBits),
      cert.FactorTimePolySpace (fun a => (2 ^ (c a * d a) + 1) * (2 ^ d a + 1)) := by
  obtain ⟨_, hCheck⟩ := checkLocalCodeDistance_cert_aux
  obtain ⟨_, h⟩ := searchMatrix_cert (wCheck := fun q : LocalHdr => q.d)
    (qOf := fun a => (⟨c a, d a, md a⟩ : LocalHdr))
    (rowsOf := fun q => q.c) (colsOf := fun q => q.d)
    (check := fun q => checkLocalCodeDistance q.c q.d q.minDist)
    (by polytime) (by polytime) (by polytime)
    ⟨_, hCheck.comp_polyPre (enc := encProd encLocalHdr (encList encBits))
      (f := fun x : LocalHdr × List (List Bool) => (⟨x.1, x.2⟩ : LocalQ))
      (.of_eq fun _ => rfl) fun _ => Nat.le_add_left 1 _⟩
  exact ⟨_, h.congr fun a => (findLocalCheckMatrix_eq_searchMatrix ⟨c a, d a, md a⟩).symm⟩

/-- Native `ComputableInO` certificate for `findLocalCheckMatrix`. -/
theorem findLocalCheckMatrix_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encH := encLocalCodeParams
      ComputableInO (fun (c, d, minDist) => findLocalCheckMatrix c d minDist)
        encH (encList encBits)
        (fun p => let (c, d, _) := p; (2 ^ (c * d) + 1) * (2 ^ d + 1) * pT (encH p).length)
        (fun p => pS (encH p).length) := by
  obtain ⟨_, h⟩ := findLocalCheckMatrix_cert_aux (encIn := encLocalHdr)
    LocalHdr.c LocalHdr.d LocalHdr.minDist
    (encLocalHdr_c_polyTime .id') (encLocalHdr_d_polyTime .id')
    (encLocalHdr_minDist_polyTime .id')
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encLocalCodeParams)
    (f := fun (c, d, minDist) => (⟨c, d, minDist⟩ : LocalHdr))
    (.of_eq fun (_, _, _) => rfl)
    fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

/-- Plain polynomial-time certificate for `buildShortenedTannerRows` when `2 ^ ell ≤ bound`. -/
theorem buildShortenedTannerRows_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m ell d c bound : α → ℕ} {shifts H0 : α → List (List Bool)}
    (hm : ComputableInPolyTime m encIn encUnary) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hH0 : ComputableInPolyTime H0 encIn (encList encBits)) (hle : ∀ a, 2 ^ ell a ≤ bound a) :
    ComputableInPolyTime
      (fun a => buildShortenedTannerRows (m a) (ell a) (d a) (c a) (shifts a) (H0 a))
      encIn (encList encBits) := by
  have hq : ComputableInPolyTime (fun a => 2 ^ ell a) encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hell) hbound hle
  have hside (side : Bool) : ComputableInPolyTime
      (fun a => (List.range (2 ^ ell a)).flatMap fun vIdx =>
        let vBits := lowBits (ell a) vIdx
        (List.range (c a)).map fun i =>
          let aRow := (H0 a).getD i []
          (List.range (m a)).map fun e =>
            if d a == 0 then false else
              let uBits := lowBits (ell a) (e / d a)
              let port := e % d a
              let sBits := listRow (ell a) 0 ((shifts a).getD port [])
              let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
              if !(endBits.zipWith Bool.xor vBits).any id then aRow.getD port false else false)
      encIn (encList encBits) := by
    polytime
  refine ((hside false).listAppend' (hside true)).of_enc_eq fun a => ?_
  simp only [buildShortenedTannerRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem mul_two_pow_succ_le (a b : ℕ) : (2 ^ a + 1) * (2 ^ b + 1) ≤ 4 * 2 ^ (a + b) := by
  have := @Nat.one_le_two_pow a; have := @Nat.one_le_two_pow b; rw [Nat.pow_add]; nlinarith

private theorem linear_mb_le_two_pow (m B : ℕ) :
    2 * m + 2 + B ≤ 2 ^ (B + Nat.log 2 (m + 2) + 4) := by
  set X := B + Nat.log 2 (m + 2)
  have hm : m + 2 < 2 ^ (X + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [X]; omega))
  have hB : B < 2 ^ (X + 1) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [X]; omega))
  have : 2 ^ (X + 4) = 8 * 2 ^ (X + 1) := by ring
  omega

private theorem exists_pow_of_polyBounded_mb {u : ℕ × ℕ → ℕ}
    (hu : PolyBounded (fun p => (encMB p).length) u) :
    ∃ E : ℕ × ℕ → ℕ, PolyBounded (fun p => p.2 + Nat.log 2 (p.1 + 2)) E ∧ ∀ p, u p ≤ 2 ^ E p := by
  obtain ⟨c, d, hle⟩ := hu.exists_le
  refine ⟨fun p => c + d * (p.2 + Nat.log 2 (p.1 + 2) + 4), by growth_poly, fun p => ?_⟩
  have hlen : (encMB p).length + 1 = 2 * p.1 + 2 + p.2 := by enc_len [encMB]
  rw [Nat.pow_add]; refine (hle p).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le ?_)
  rw [Nat.mul_comm, Nat.pow_mul, hlen]; exact Nat.pow_le_pow_left (linear_mb_le_two_pow p.1 p.2) d

/-- Native `ComputableInO` certificate for `initialTestsRows` on unary `(m, B)`, proving pure
`2 ^ q (B + Nat.log 2 (m + 2))` time and `S (m + B)` space. -/
theorem initialTestsRows_computableInO :
    ∃ q S : ℕ → ℕ, Cslib.PolynomiallyBounded q ∧ Cslib.PolynomiallyBounded S ∧
      ComputableInO (fun p : ℕ × ℕ => initialTestsRows p.1 p.2)
        (encProd encUnary encUnary) (encList encBits)
        (fun p => 2 ^ q (p.2 + Nat.log 2 (p.1 + 2))) (fun p => S (p.1 + p.2)) := by
  let lenMB (p : ℕ × ℕ) : ℕ := (encMB p).length; let X (p : ℕ × ℕ) : ℕ := p.2 + Nat.log 2 (p.1 + 2)
  have hm_mb := fst encUnary encUnary; have hB_mb := snd encUnary encUnary
  obtain ⟨cSh, hSh0⟩ := findSmallBiasShifts_cert_aux (encIn := encMB)
    (fun p => ellG p.1 p.2) (fun p => dG p.1 p.2) (fun _ => 1) (fun p => biasDen p.1 p.2)
    (ellG_polyTime hm_mb hB_mb) (dG_polyTime hm_mb hB_mb) (.const 1)
    (unary_to_binary.comp (biasDen_polyTime hm_mb hB_mb))
  obtain ⟨cLo, hLo0⟩ := findLocalCheckMatrix_cert_aux (encIn := encMB)
    (fun p => cG p.1 p.2) (fun p => dG p.1 p.2) (fun p => hDist p.1 p.2 + 1)
    (cG_polyTime hm_mb hB_mb) (dG_polyTime hm_mb hB_mb)
    (unary_add' (hDist_polyTime hm_mb hB_mb) (.const 1))
  have hSh : cSh.ExpTimePolySpace (fun p => dG p.1 p.2 * ellG p.1 p.2 + ellG p.1 p.2) :=
    hSh0.mono_const 4 fun _ => mul_two_pow_succ_le _ _
  have hLo : cLo.ExpTimePolySpace (fun p => cG p.1 p.2 * dG p.1 p.2 + dG p.1 p.2) :=
    hLo0.mono_const 4 fun _ => mul_two_pow_succ_le _ _
  have hMid1 := fst encMB (encProd (encList encBits) (encList encBits))
  have hMid2 := snd encMB (encProd (encList encBits) (encList encBits))
  have hm_mid := hm_mb.comp' hMid1; have hB_mid := hB_mb.comp' hMid1
  have hBuild := buildShortenedTannerRows_polyTime hm_mid (ellG_polyTime hm_mid hB_mid)
    (dG_polyTime hm_mid hB_mid) (cG_polyTime hm_mid hB_mid)
    (unary_add' (unary_mul' (.const 2) hm_mid) (.const 1))
    ((fst (encList encBits) (encList encBits)).comp' hMid2)
    ((snd (encList encBits) (encList encBits)).comp' hMid2)
    (fun ((m, B), _) => qG_le_two_mul_add_one m B)
  have hFull : NativeCertificate.ExpTimePolySpace _ _ :=
    NativeCertificate.FactorTimePolySpace.congr
      (((NativeCertificate.expTimePolySpace_ofPolyTime (of_eq fun _ => rfl) (fun _ => 0)).prod
        (hSh.prod hLo)).comp_ofPolyTime hBuild)
      (f' := fun p : ℕ × ℕ => initialTestsRows p.1 p.2) fun _ => rfl
  obtain ⟨e, hcFull⟩ := hFull.computableInO
  have hpM : Cslib.PolynomiallyBounded (fun n => (n + 1) ^ e) :=
    (Cslib.PolynomiallyBounded.id.add (.const 1)).pow e
  have hLenSum : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) lenMB :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).mono fun p => by
      enc_len [lenMB, encMB]
  obtain ⟨S, hS_poly, hSpace⟩ := (pOf lenMB hpM).comp hLenSum
  obtain ⟨Ep, hEpP, hEp⟩ := exists_pow_of_polyBounded_mb (pOf lenMB hpM)
  have hB_X : PolyBounded X Prod.snd := PolyBounded.self.mono fun _ => by dsimp only [X]; omega
  have hmu_X : PolyBounded X (fun p => mu p.1) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      have := Nat.add_le_add_right (Nat.log_mono_right (by omega : p.1 ≤ p.1 + 2) (b := 2)) 1
      dsimp only [X, mu] at this ⊢; omega
  have hdG_X : PolyBounded X (fun p => dG p.1 p.2) := by
    growth_poly [fun p : ℕ × ℕ => Nat.min_le_right (64 * p.1) (initialRowWeightBound p.1 p.2)]
  obtain ⟨q, hq_poly, hEq⟩ := (show PolyBounded X
      (fun p => dG p.1 p.2 * ellG p.1 p.2 + ellG p.1 p.2 +
        (cG p.1 p.2 * dG p.1 p.2 + dG p.1 p.2) + Ep p) by
    growth_poly [ellG_le_mu, cG_le_dG_add_one])
  refine ⟨q, S, hq_poly, hS_poly, hcFull.mono_le (fun p => ?_) hSpace⟩
  refine (Nat.mul_le_mul_left _ (hEp p)).trans ?_
  rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (by have := hEq p; dsimp only [X] at this ⊢; omega)

/-- Triple-input `(n, m, B)` form of `initialTestsRows_computableInO` on unary `(n, m, B)`,
proving `n + 2 ^ q (B + Nat.log 2 (m + 2))` time (where `+ n` scans past the unary `n` prefix on
the input tape) and `S (n + m + B)` space. -/
theorem initialTestsRows_computableInO_nmb :
    ∃ q S : ℕ → ℕ, Cslib.PolynomiallyBounded q ∧ Cslib.PolynomiallyBounded S ∧
      ComputableInO (fun ((_n, m, B) : ℕ × ℕ × ℕ) => initialTestsRows m B)
        (encProd encUnary (encProd encUnary encUnary)) (encList encBits)
        (fun (n, m, B) => n + 2 ^ q (B + Nat.log 2 (m + 2))) (fun (n, m, B) => S (n + m + B)) := by
  obtain ⟨q, S, hq, hS, hcomp⟩ := initialTestsRows_computableInO
  let encNMB := encProd encUnary encMB
  let sz : ℕ × ℕ × ℕ → ℕ | (n, m, B) => n + m + B
  let cRes := (NativeCertificate.mk _ _ hcomp).comp
    (NativeCertificate.linear (ComputableInO.snd encUnary encMB))
  have hLenNMB : PolyBounded sz (fun p => (encNMB p).length) :=
    (((PolyBounded.const 4).mul PolyBounded.self).add (.const 3)).mono fun (n, m, B) => by
      enc_len [sz, encNMB, encMB]
  obtain ⟨S', hS', hSpace⟩ := hLenNMB.add ((pOf id hS).comp ((PolyBounded.self (size := sz)).mono
    (u := fun (_n, m, B) => m + B) fun (_, _, _) => by dsimp only [sz]; omega))
  let q' (X : ℕ) : ℕ := q X + (X + 5)
  refine ⟨q', S', hq.add (.add .id (.const 5)), hS',
    cRes.computes.mono 2 (fun (n, m, B) => ?_) fun (n, m, B) => ?_⟩
  · change (encNMB (n, m, B)).length + 2 ^ q (B + Nat.log 2 (m + 2)) ≤
      2 * (n + 2 ^ q' (B + Nat.log 2 (m + 2)) + 1)
    set X := B + Nat.log 2 (m + 2)
    have hlen : (encNMB (n, m, B)).length = 2 * n + (2 * m + 2 + B) := by
      enc_len [encNMB, encMB]
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : X + 4 ≤ q X + (X + 4))
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q X ≤ q X + (X + 4))
    have h3 : 2 ^ q' X = 2 * 2 ^ (q X + (X + 4)) := by dsimp only [q']; ring
    have hmb : 2 * m + 2 + B ≤ 2 ^ (X + 4) := linear_mb_le_two_pow m B
    omega
  · change (encNMB (n, m, B)).length + S (m + B) ≤ 2 * (S' (n + m + B) + 1)
    have hs : (encNMB (n, m, B)).length + S (m + B) ≤ S' (n + m + B) := hSpace (n, m, B)
    omega

end Cslib.Complexity.InitialTestsSearch
