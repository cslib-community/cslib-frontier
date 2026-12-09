/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.LowDegreeTest
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
public import Mathlib.Algebra.Field.ZMod
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-round `P^{NP}` (`PNPRounds`) and single-prime `H^m` encoded history verification

This module formalizes the fine-grained bounded-adaptive `P^{NP}` oracle hierarchy
`P^{NP}[#rounds = r, length = s]` (`Cslib.Complexity.PNPRounds`, after Ren–Williams,
ECCC TR26-118, non-peer-reviewed preprint; exact locator not verified offline), together with the
algebraic encoded-computational-history engine used by the iterative win-win tower in
`CslibFrontier/Computability/Complexity/Classes/O2P/RenWilliams/EncodedHistory.lean` and
`CslibFrontier/Computability/Complexity/Classes/O2P/RenWilliams/CanonicalTower.lean`:

1. **`PNPRounds` (`P^{NP}[#rounds = r, length = s]`):**
   polynomial-time machines executing `r(|enc a|)` adaptive rounds of parallel queries to an `NP`
   verifier whose witnesses have length `s(|enc a|)` with polynomial bounds on rounds, batch sizes,
   query lengths, and active witness length, with inclusions `P ⊆ PNPRounds 0 s`,
   `P^{NP||} ⊆ PNPRounds 1 s`, and `PNPRounds r s ⊆ P^{NP}` (`PNPRounds_subset_PNP`), general
   multi-round Buss–Hay census uniqueness (`unique_roundHistory_of_census`), and the single-table
   lex-first preimage census theorem (`lexFirstPreimage_unique_of_census`).
2. **`H^m` radix bijection, `ltBoundPoly`, and exact binary-carry sum tree (`CarrySumTree`):**
   for grid `H^m = Fin m → Fin h` and a single prime `p > 4 * h + 2`, the `B_bits`-bit binary
   carry-sum tree certifies exact integer sums `∑_{k ∈ H^m} (a k).toNat` over `ZMod p` without
   modulo wraparound, uniquely determining every sum bit and carry bit
   (`carrySumTree_complete`, `carrySumTree_sound_unique`).
3. **Single-prime `H^m` polynomial zero-check system (`zeroCheckEval`):**
   for any `E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) D`, the partial-sum polynomials
   `g_i(z, k_{< i}) = ∑_{u ∈ H} g_{i+1}(z, k_{< i} ++ [u])` with base
   `g_m(z, k) = eq_H(z, k) * E(k)` and root `g_0 = 0` verify `∀ k ∈ H^m, E(k) = 0` with perfect
   completeness, Schwartz–Zippel soundness, and **exact polynomial uniqueness**
   (`zeroCheckEval_complete`, `zeroCheckEval_sound_and_unique`).
4. **Self-corrected polynomial identity testing (`selfCorrect_identity_sound`):**
   combining `LowDegreeTest.exists_restrictDegree_hammingDist_lt_of_lineOracle`,
   `Code.card_lagrangeDecode_ne_le`, and `LowDegreeTest.card_eval_eq_zero_le_of_restrictDegree`,
   any two near-low-degree oracles whose unique nearby polynomials differ are caught by a random
   self-corrected point comparison with probability at least `1 / 2`.

## Main definitions

* `Cslib.Complexity.PNPRounds`: `P^{NP}[#rounds = r, length = s]`.
* `Cslib.Complexity.RenWilliams.radixVal`, `Cslib.Complexity.RenWilliams.radixDigits`,
  `Cslib.Complexity.RenWilliams.radixEquiv`: base-`h` bijection `(Fin m → Fin h) ≃ Fin (h ^ m)`.
* `Cslib.Complexity.RenWilliams.ltBoundPoly`: individual-degree-`(h - 1)` indicator of
  `radixVal h k < bound`.
* `Cslib.Complexity.RenWilliams.CarrySumTree`: exact binary-carry sum tree over `H^m`.
* `Cslib.Complexity.RenWilliams.eqHPoly`, `Cslib.Complexity.RenWilliams.zeroCheckEval`:
  single-prime `H^m` zero-check polynomials.

## Main results

* `Cslib.Complexity.P_subset_PNPRounds_zero`, `Cslib.Complexity.PNPParallel_subset_PNPRounds_one`,
  `Cslib.Complexity.PNPRounds_subset_PNP`.
* `Cslib.Complexity.unique_roundHistory_of_census`,
  `Cslib.Complexity.lexFirstPreimage_unique_of_census`.
* `Cslib.Complexity.RenWilliams.carrySumTree_complete`,
  `Cslib.Complexity.RenWilliams.carrySumTree_sound_unique`.
* `Cslib.Complexity.RenWilliams.zeroCheckEval_complete`,
  `Cslib.Complexity.RenWilliams.zeroCheckEval_sound_and_unique`.
* `Cslib.Complexity.RenWilliams.selfCorrect_identity_sound`.

## References

* H. Ren and R. Williams, *Near-Maximum Circuit Lower Bounds for Exponential Time with
  Merlin-Arthur Queries* (after ECCC TR26-118 / arXiv:2607.09963, non-peer-reviewed preprint;
  exact locator not verified offline)
-/

public section

namespace Cslib.Complexity

open Finset MvPolynomial Turing.MultiTapeTM Cslib.Code Cslib.Probability

/-! ### Section 1: Bounded-round `P^{NP}[#rounds = r, length = s]` and census uniqueness -/

/-- The `NP` oracle language defined by a verifier `V` at fixed witness length `s`. -/
@[expose] def npOracleAtLen (V : List Bool × List Bool → Bool) (s : ℕ) : Set (List Bool) :=
  {q | ∃ w : List Bool, w.length = s ∧ V (q, w) = true}

/-- Execute `t` adaptive rounds of parallel queries generated by `gen` against oracle `A`,
accumulating the list of Boolean answer vectors. -/
@[expose] noncomputable def runParallelRounds {α : Type} (A : Set (List Bool))
    (gen : α × List (List Bool) → List (List Bool)) (a : α) : ℕ → List (List Bool)
  | 0 => []
  | t + 1 =>
    let hist := runParallelRounds A gen a t
    let ans := (gen (a, hist)).map fun q => @decide (q ∈ A) (Classical.propDecidable _)
    hist ++ [ans]

/-- **`P^{NP}[#rounds = r, length = s]`** (after Ren–Williams, ECCC TR26-118, non-peer-reviewed
preprint; exact locator not verified offline):
problems decided in polynomial time using `r(|enc a|)` adaptive rounds of parallel queries to an
`NP` verifier `V` whose witnesses have length `s(|enc a|)`. Both `r` and the active witness length
`if r n = 0 then 0 else s n` are unary-polytime computable, and executed rounds, batch sizes,
generated query lengths, and active witness lengths are all polynomially bounded in `|enc a|`,
ensuring `PNPRounds r s enc ⊆ P^{NP}` (`PNPRounds_subset_PNP`). -/
@[expose] def PNPRounds {α : Type} (r s : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : List Bool × List Bool → Bool) (gen : α × List (List Bool) → List (List Bool))
      (dec : α × List (List Bool) → Bool)
      (pRounds pBatch pQuery pSize : Polynomial ℕ),
    ComputableInPolyTime r encUnary encUnary ∧
    ComputableInPolyTime (fun n => if r n = 0 then 0 else s n) encUnary encUnary ∧
    ComputableInPolyTime V (encProd encBits encBits) encBool ∧
    ComputableInPolyTime gen (encProd enc (encList encBits)) (encList encBits) ∧
    ComputableInPolyTime dec (encProd enc (encList encBits)) encBool ∧
    (∀ a, r (enc a).length ≤ pRounds.eval (enc a).length) ∧
    (∀ a, 0 < r (enc a).length → s (enc a).length ≤ pSize.eval (enc a).length) ∧
    (∀ a, ∀ t < r (enc a).length,
      let hist := runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t
      (gen (a, hist)).length ≤ pBatch.eval (enc a).length ∧
      ∀ q ∈ gen (a, hist), q.length ≤ pQuery.eval (enc a).length) ∧
    ∀ a, a ∈ L ↔
      dec (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a (r (enc a).length)) =
        true}

/-- Zero rounds of `NP` queries contain all of `P`. -/
theorem P_subset_PNPRounds_zero {α : Type} (s : ℕ → ℕ) (enc : α ↪ List Bool) :
    P enc ⊆ PNPRounds (fun _ => 0) s enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨fun _ => false, fun _ => [], fun p => f p.1, 0, 0, 0, 0,
    ComputableInPolyTime.const 0,
    ComputableInPolyTime.const 0,
    ComputableInPolyTime.const false,
    ComputableInPolyTime.const [],
    hf.comp (ComputableInPolyTime.fst enc (encList encBits)),
    fun _ => Nat.zero_le _,
    fun _ h => absurd h (Nat.lt_irrefl 0),
    fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun a => ?_⟩
  simpa only [runParallelRounds] using hL a

/-- Every problem in `P^{NP||}` (`Θ₂P`) lies in `PNPRounds (fun _ => 1) s` for some polynomial
witness length `s`. -/
theorem PNPParallel_subset_PNPRounds_one {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PNPParallel enc) :
    ∃ s : Polynomial ℕ, L ∈ PNPRounds (fun _ => 1) (fun n => s.eval n) enc := by
  classical
  obtain ⟨A, ⟨pA, VA, hVA, hA⟩, gen, dec, hgen, hdec, hL_spec⟩ := mem_PNPParallel.mp hL
  obtain ⟨c, d, hgen_len⟩ := hgen.polyBounded_length.exists_le
  -- Bound the maximum query length in `gen a` by `Q.eval |enc a|`, then witness length by `pA ∘ Q`.
  let Q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let s : Polynomial ℕ := pA.comp Q
  let V : List Bool × List Bool → Bool := fun p =>
    VA (p.1, p.2.take (pA.eval p.1.length))
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    unfold V
    have hq : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encProd encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hplen : ComputableInPolyTime (fun p : List Bool × List Bool => pA.eval p.1.length)
        (encProd encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp (ComputableInPolyTime.length_bits.comp hq)
    exact hVA.comp (hq.prod (ComputableInPolyTime.bitsTakeWithInput (.snd _ _) hplen))
  have hQ_eval : ∀ a, (encList encBits (gen a)).length ≤ Q.eval (enc a).length := fun a => by
    simpa only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hgen_len a
  refine ⟨s, V, fun p => gen p.1, fun p => dec (p.1, p.2.headD []), 1, Q, Q, s,
    ComputableInPolyTime.const 1,
    by simpa only [Nat.one_ne_zero, ↓reduceIte] using ComputableInPolyTime.unary_eval s,
    hV,
    hgen.comp (ComputableInPolyTime.fst enc (encList encBits)),
    hdec.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
        (ComputableInPolyTime.snd _ _))),
    fun _ => by simp,
    fun _ _ => le_rfl,
    fun a t ht => by
      have hlen : (gen a).length ≤ Q.eval (enc a).length :=
        (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
          (hQ_eval a)
      refine ⟨hlen, fun q hq => ?_⟩
      exact (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        (gen a) q hq).trans (hQ_eval a),
    fun a => ?_⟩
  rw [hL_spec a]
  simp only [runParallelRounds, List.nil_append, List.headD_cons]
  have hmap : (gen a).map (fun q => decide (q ∈ npOracleAtLen V (s.eval (enc a).length))) =
      (gen a).map (fun q => decide (q ∈ A)) := by
    refine List.map_congr_left fun q hq => ?_
    have hq_le : q.length ≤ Q.eval (enc a).length :=
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        (gen a) q hq).trans (hQ_eval a)
    have hplen_le : pA.eval q.length ≤ s.eval (enc a).length := by
      simpa only [s, Polynomial.eval_comp] using Polynomial.monotone_eval pA hq_le
    refine decide_eq_decide.mpr ?_
    rw [hA q]
    simp only [npOracleAtLen, Set.mem_ofPred_eq, encBits_apply, V]
    constructor
    · rintro ⟨w, hw, hVw⟩
      exact ⟨w.take (pA.eval q.length),
        by rw [List.length_take, hw, Nat.min_eq_left hplen_le], hVw⟩
    · rintro ⟨w, hw, hVw⟩
      refine ⟨w ++ List.replicate (s.eval (enc a).length - pA.eval q.length) false,
        by rw [List.length_append, hw, List.length_replicate]; exact Nat.add_sub_of_le hplen_le,
        ?_⟩
      rwa [List.take_left' hw]
  rw [hmap]

/-- Every problem in `PNPRounds r s enc` lies in `P^{NP}` (`⋃ A ∈ NP encBits, PWithOracle A enc`).
-/
theorem PNPRounds_subset_PNP {α : Type} (r s : ℕ → ℕ) (enc : α ↪ List Bool) :
    PNPRounds r s enc ⊆ ⋃ A ∈ NP encBits, PWithOracle A enc := by
  classical
  rintro L ⟨V, gen, dec, pRounds, pBatch, pQuery, pSize, hr, hs, hV, hgen, hdec,
    hRounds, _hSize, hBatchQuery, hL_spec⟩
  -- Build the `NP` oracle language `A = encProd encBits encUnary '' B` for fixed-length witnesses.
  let B : Set (List Bool × ℕ) :=
    {qm | ∃ w : List Bool, w.length = qm.2 ∧ V (qm.1, w) = true}
  have hB_NP : B ∈ NP (encProd encBits encUnary) := by
    let V' : (List Bool × ℕ) × List Bool → Bool := fun p => V (p.1.1, p.2.take p.1.2)
    have hV' : ComputableInPolyTime V' (encProd (encProd encBits encUnary) encBits) encBool := by
      have hq : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.1)
          (encProd (encProd encBits encUnary) encBits) encBits :=
        (ComputableInPolyTime.fst encBits encUnary).comp (ComputableInPolyTime.fst _ _)
      have hm : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.2)
          (encProd (encProd encBits encUnary) encBits) encUnary :=
        (ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.fst _ _)
      exact hV.comp (hq.prod (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd _ _) hm))
    refine mem_NP.mpr ⟨Polynomial.X, V', hV', fun qm => ?_⟩
    have hm_le : qm.2 ≤ (encProd encBits encUnary qm).length := by
      simp only [encProd_apply, List.length_append, encUnary_apply, List.length_replicate]
      omega
    simp only [B, V', Set.mem_ofPred_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨w, hw, hVw⟩
      refine ⟨w ++ List.replicate ((encProd encBits encUnary qm).length - qm.2) false,
        by rw [List.length_append, hw, List.length_replicate]; exact Nat.add_sub_of_le hm_le, ?_⟩
      rwa [List.take_left' hw]
    · rintro ⟨w, hw, hVw⟩
      exact ⟨w.take qm.2, by rw [List.length_take, hw, Nat.min_eq_left hm_le], hVw⟩
  let A : Set (List Bool) := encProd encBits encUnary '' B
  have hA_NP : A ∈ NP encBits := mem_NP_image (.pair .bits .unary) hB_NP
  refine Set.mem_iUnion₂.mpr ⟨A, hA_NP, ?_⟩
  let sEff (a : α) : ℕ := if r (enc a).length = 0 then 0 else s (enc a).length
  have hrEff : ComputableInPolyTime (fun a => r (enc a).length) enc encUnary :=
    hr.comp (ComputableInPolyTime.encoding_length enc)
  have hsEff : ComputableInPolyTime sEff enc encUnary :=
    hs.comp (ComputableInPolyTime.encoding_length enc)
  -- Deterministic word-query program simulating `r(|enc a|)` rounds against `A`.
  let queryStep (acc req : List Bool) : WordQueryComp Unit (List Bool) :=
    (fun reply => acc ++ [reply.headD false]) <$>
      (List.take 1 <$> OracleComp.query ((), req))
  let roundReqs (pair : α × List (List Bool)) : List (List Bool) :=
    ((gen pair).take (pBatch.eval (enc pair.1).length)).map fun q =>
      encProd encBits encUnary (q, sEff pair.1)
  let roundStep (a : α) (hist : List (List Bool)) : WordQueryComp Unit (List (List Bool)) :=
    (fun ans => hist ++ [ans]) <$> (roundReqs (a, hist)).foldlM queryStep []
  let program (a : α) : WordQueryComp Unit Bool :=
    (fun hist => dec (a, hist)) <$> OracleComp.iterate (r (enc a).length) (roundStep a) []
  -- Certify `roundReqs` is polynomial-time.
  have hqs_pt : ComputableInPolyTime
      (fun pair : α × List (List Bool) => (gen pair).take (pBatch.eval (enc pair.1).length))
      (encProd enc (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput hgen
      ((ComputableInPolyTime.unary_eval pBatch).comp
        ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst _ _)))
  have hpair_pt : ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => encProd encBits encUnary (p.2, sEff p.1.1))
      (encProd (encProd enc (encList encBits)) encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encProd encBits encUnary) (encOut := encBits)
      fun _ => rfl).comp
      ((ComputableInPolyTime.snd _ _).prod
        (hsEff.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hreqs_pt : ComputableInPolyTime roundReqs
      (encProd enc (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.mapWith hpair_pt (ComputableInPolyTime.id') hqs_pt
  -- Certify one single-query fold step is strict oracle PPT with growth 1.
  let queryStepP (acc req : List Bool) : WordOracleComp Unit (List Bool) :=
    (fun reply => acc ++ [reply.headD false]) <$>
      (List.take 1 <$> ProbOracleComp.query ((), req))
  have hqueryStep_interp : ∀ acc req,
      OracleComp.interpret ProbOracleComp.query (queryStep acc req) = queryStepP acc req := by
    intro acc req
    simp only [queryStep, queryStepP, OracleComp.interpret_map, OracleComp.interpret_query]
  have hqueryStep_ppt : IsOraclePPTOn (encProd encBits encBits) encBits
      (Function.uncurry queryStepP) := by
    have hq : IsOraclePPTOn (encProd encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          List.take 1 <$> ProbOracleComp.query ((), p.2)) :=
      IsOraclePPTOn.query_take () (ComputableInPolyTime.snd encBits encBits)
        (ComputableInPolyTime.const 1)
    have hpost : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => p.1.1 ++ [p.2.headD false])
        (encProd (encProd encBits encBits) encBits) encBits := by
      have hacc : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool => p.1.1)
          (encProd (encProd encBits encBits) encBits) encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.fst _ _)
      have hbit : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool => [p.2.headD false])
          (encProd (encProd encBits encBits) encBits) encBits :=
        (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) fun _ => rfl).comp
          ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.bitsAppend hacc hbit
    exact hq.map_with hpost
  have hfold_interp : ∀ (reqs : List (List Bool)) (acc : List Bool),
      OracleComp.interpret ProbOracleComp.query (reqs.foldlM queryStep acc) =
        reqs.foldlM queryStepP acc := by
    intro reqs
    induction reqs with
    | nil => intro acc; simp
    | cons req rest ih =>
      intro acc
      simp only [List.foldlM_cons, OracleComp.interpret_bind, hqueryStep_interp]
      congr 1; funext acc'; exact ih acc'
  have hfold_len : ∀ (reqs : List (List Bool)) (acc : List Bool),
      ∀ out ∈ OracleComp.support (reqs.foldlM queryStepP acc),
        out.length = acc.length + reqs.length := by
    intro reqs
    induction reqs with
    | nil =>
      intro acc out hout
      have := OracleComp.eq_of_mem_supportWith_pure hout
      subst this; simp
    | cons req rest ih =>
      intro acc out hout
      rw [List.foldlM_cons] at hout
      obtain ⟨acc', hacc', hout'⟩ := OracleComp.mem_supportWith_bind_iff.mp hout
      obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hacc'
      have hlen := ih (acc ++ [reply.headD false]) out hout'
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
  have hroundAns_ppt : IsOraclePPTOn (encProd enc (encList encBits)) encBits
      (fun pair => (roundReqs pair).foldlM queryStepP []) :=
    IsOraclePPTOn.foldlM_of_bounded_growth (fallback := []) hreqs_pt
      (ComputableInPolyTime.const []) hqueryStep_ppt (growth := 1) fun acc req next hnext => by
        obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        simp only [encBits_apply, List.length_append, List.length_singleton, le_refl]
  let roundStepP (a : α) (hist : List (List Bool)) : WordOracleComp Unit (List (List Bool)) :=
    (fun ans => hist ++ [ans]) <$> (roundReqs (a, hist)).foldlM queryStepP []
  have hroundStep_interp : ∀ a hist,
      OracleComp.interpret ProbOracleComp.query (roundStep a hist) = roundStepP a hist := by
    intro a hist
    simp only [roundStep, roundStepP, OracleComp.interpret_map, hfold_interp]
  have hroundStep_ppt : IsOraclePPTOn (encProd enc (encList encBits)) (encList encBits)
      (fun pair => roundStepP pair.1 pair.2) := by
    have hsnoc : ComputableInPolyTime
        (fun p : (α × List (List Bool)) × List Bool => p.1.2 ++ [p.2])
        (encProd (encProd enc (encList encBits)) encBits) (encList encBits) := by
      have hhist : ComputableInPolyTime
          (fun p : (α × List (List Bool)) × List Bool => p.1.2)
          (encProd (encProd enc (encList encBits)) encBits) (encList encBits) :=
        (ComputableInPolyTime.snd enc (encList encBits)).comp (ComputableInPolyTime.fst _ _)
      have hsing : ComputableInPolyTime
          (fun p : (α × List (List Bool)) × List Bool => [p.2])
          (encProd (encProd enc (encList encBits)) encBits) (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.listAppend encBits).comp (hhist.prod hsing)
    exact hroundAns_ppt.map_with hsnoc
  -- Certify the outer bounded adaptive loop via `iterateWith_spec`.
  have hsize_pb : PolyBounded (fun a => (enc a).length)
      (fun a => pRounds.eval (enc a).length * (2 * pBatch.eval (enc a).length + 1)) := by
    have hR : PolyBounded (fun a => (enc a).length) (fun a => pRounds.eval (enc a).length) :=
      ((ComputableInPolyTime.unary_eval pRounds).comp
        (ComputableInPolyTime.encoding_length enc)).polyBounded
    have hB : PolyBounded (fun a => (enc a).length) (fun a => pBatch.eval (enc a).length) :=
      ((ComputableInPolyTime.unary_eval pBatch).comp
        (ComputableInPolyTime.encoding_length enc)).polyBounded
    exact hR.mul (((PolyBounded.const 2).mul hB).add (.const 1))
  have hiter_ppt : IsOraclePPTOn enc (encList encBits)
      (fun a => OracleComp.iterate (r (enc a).length) (roundStepP a) []) :=
    (IsOraclePPTOn.iterateWith_spec hrEff (ComputableInPolyTime.const []) hroundStep_ppt
      (fun a i hist => hist.length = i ∧ ∀ row ∈ hist, row.length ≤ pBatch.eval (enc a).length)
      (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
      (fun a i hist _ ⟨hlen, hrows⟩ next hnext => by
        obtain ⟨ans, hans, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        have hans_len : ans.length = (roundReqs (a, hist)).length := by
          simpa using hfold_len (roundReqs (a, hist)) [] ans hans
        have hreqs_le : (roundReqs (a, hist)).length ≤ pBatch.eval (enc a).length := by
          simp only [roundReqs, List.length_map, List.length_take]
          exact Nat.min_le_left _ _
        refine ⟨by simp [hlen], fun row hrow => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hrow
        rcases hrow with hrow | rfl
        · exact hrows row hrow
        · omega)
      hsize_pb
      (fun a i hist hi ⟨hlen, hrows⟩ => by
        have h1 : (encList encBits hist).length ≤
            hist.length * (2 * pBatch.eval (enc a).length + 1) :=
          length_encList_le encBits hist fun row hrow => hrows row hrow
        exact h1.trans (Nat.mul_le_mul_right _ (hlen ▸ hi.trans (hRounds a))))).1
  have hprog_ppt : IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program a)) := by
    have hpost := hiter_ppt.map_with (f := fun a hist => dec (a, hist)) hdec
    have heq : (fun a => OracleComp.interpret ProbOracleComp.query (program a)) =
        (fun a => (fun hist => dec (a, hist)) <$>
          OracleComp.iterate (r (enc a).length) (roundStepP a) []) := by
      funext a
      simp only [program, OracleComp.interpret_map, OracleComp.interpret_iterate]
      congr 2; funext hist; exact hroundStep_interp a hist
    rwa [heq]
  -- Evaluate `program a` deterministically against `languageOracle A`.
  have hfold_eval : ∀ (reqs : List (List Bool)) (acc : List Bool),
      OracleComp.interpret (m := Id) (languageOracle A) (reqs.foldlM queryStep acc) =
        acc ++ reqs.map (fun req => decide (req ∈ A)) := by
    intro reqs
    induction reqs with
    | nil =>
      intro acc
      simp only [List.foldlM_nil, OracleComp.interpret_pure, List.map_nil, List.append_nil]
      rfl
    | cons req rest ih =>
      intro acc
      change OracleComp.interpret (m := Id) (languageOracle A)
        (queryStep acc req >>= fun acc' => rest.foldlM queryStep acc') = _
      rw [OracleComp.interpret_bind]
      have hq_eval : OracleComp.interpret (m := Id) (languageOracle A) (queryStep acc req) =
          acc ++ [decide (req ∈ A)] := by
        simp only [queryStep, OracleComp.interpret_map, OracleComp.interpret_query,
          languageOracle_apply]
        rfl
      change OracleComp.interpret (m := Id) (languageOracle A)
        (rest.foldlM queryStep (OracleComp.interpret (m := Id) (languageOracle A)
          (queryStep acc req))) = _
      rw [hq_eval, ih (acc ++ [decide (req ∈ A)]), List.map_cons, List.append_assoc,
        List.singleton_append]
  have hiter_eval : ∀ (a : α) (t : ℕ), t ≤ r (enc a).length →
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate t (roundStep a) []) =
      runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t := by
    intro a t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind]
      change OracleComp.interpret (m := Id) (languageOracle A)
        (roundStep a (OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate t (roundStep a) []))) = _
      rw [ih (Nat.le_of_succ_le ht)]
      simp only [roundStep, OracleComp.interpret_map, hfold_eval, List.nil_append,
        runParallelRounds]
      change runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t ++
          [(roundReqs (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t)).map
            fun req => decide (req ∈ A)] = _
      congr 2
      have htake : (gen (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t)).take
          (pBatch.eval (enc a).length) =
          gen (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a t) :=
        List.take_of_length_le (hBatchQuery a t ht).1
      have hs_eq : sEff a = s (enc a).length := by
        have hpos : r (enc a).length ≠ 0 := by omega
        simp [sEff, hpos]
      simp only [roundReqs, htake, List.map_map, Function.comp_def, hs_eq]
      refine List.map_congr_left fun q _ => decide_eq_decide.mpr ?_
      simp only [A, Set.mem_image, (encProd encBits encUnary).injective.eq_iff, exists_eq_right,
        B, Set.mem_ofPred_eq, npOracleAtLen]
  refine ⟨fun a => dec (a, runParallelRounds (npOracleAtLen V (s (enc a).length)) gen a
      (r (enc a).length)),
    ⟨program, hprog_ppt, fun a => ?_⟩, hL_spec⟩
  simp only [program, OracleComp.interpret_map]
  exact congrArg (fun hist => dec (a, hist)) (hiter_eval a (r (enc a).length) le_rfl)

/-- **Multi-round Buss–Hay census uniqueness**: in `r` adaptive rounds of parallel `NP` queries,
any sound answer history achieving at least the true YES-count `c*_t` in every round `t < r`
must equal the exact true answer history in every round. -/
theorem unique_roundHistory_of_census {α : Type} (A : Set (List Bool))
    (gen : α × List (List Bool) → List (List Bool)) (a : α) :
    ∀ (r : ℕ) (cand : List (List Bool)) (hlen : cand.length = r),
      (∀ t (ht : t < r),
        let qs := gen (a, cand.take t)
        let row := cand[t]'(hlen ▸ ht)
        row.length = qs.length ∧
        (∀ i (hi : i < qs.length), row.getD i false = true → qs[i] ∈ A) ∧
        ((runParallelRounds A gen a (t + 1)).getD t []).countP id ≤ row.countP id) →
      cand = runParallelRounds A gen a r := by
  classical
  have hlen_run : ∀ t, (runParallelRounds A gen a t).length = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [runParallelRounds, ih]
  intro r
  induction r with
  | zero =>
    intro cand hlen _
    exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    intro cand hlen hspec
    have htake_len : (cand.take r).length = r := by simp [hlen]
    have hpref : cand.take r = runParallelRounds A gen a r := by
      refine ih (cand.take r) htake_len fun t ht => ?_
      have htk : (cand.take r).take t = cand.take t := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hget : (cand.take r)[t]'(htake_len.symm ▸ ht) =
          cand[t]'(hlen ▸ Nat.lt_succ_of_lt ht) := by
        simp only [List.getElem_take]
      simpa only [htk, hget] using hspec t (Nat.lt_succ_of_lt ht)
    obtain ⟨hlast_len, hlast_sound, hlast_cnt⟩ := hspec r (Nat.lt_succ_self r)
    rw [hpref] at hlast_len hlast_sound
    set qs := gen (a, runParallelRounds A gen a r)
    set trueAns := qs.map fun q => decide (q ∈ A)
    have hrun_get : (runParallelRounds A gen a (r + 1)).getD r [] = trueAns := by
      simp only [runParallelRounds, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen_run]), hlen_run, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, qs, trueAns]
    rw [hrun_get] at hlast_cnt
    set last := cand[r]'(hlen ▸ Nat.lt_succ_self r)
    have hsubset :
        (Finset.univ.filter fun i : Fin qs.length => last.getD i.val false = true) ⊆
        (Finset.univ.filter fun i : Fin qs.length => decide (qs[i.val] ∈ A) = true) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      exact hlast_sound i.val i.isLt hi
    have hcard_eq : ∀ (bs : List Bool) (n : ℕ) (hn : bs.length = n),
        bs.countP id = (Finset.univ.filter fun i : Fin n => bs.getD i.val false = true).card := by
      intro bs n hn
      subst hn
      have h1 : ∀ (l : List Bool),
          l.countP id = ∑ i : Fin l.length, if l.getD i.val false = true then 1 else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons c rest ihc =>
          rw [List.countP_cons, ihc]
          have hsum : (∑ i : Fin (c :: rest).length,
              if (c :: rest).getD i.val false = true then 1 else 0) =
              (if c = true then 1 else 0) +
              ∑ i : Fin rest.length, if rest.getD i.val false = true then 1 else 0 := by
            rw [show (c :: rest).length = rest.length + 1 from rfl, Fin.sum_univ_succ]
            rfl
          rw [hsum]
          cases c <;> simp [Nat.add_comm]
      rw [h1, Finset.card_filter]
    have hcard_last := hcard_eq last qs.length hlast_len
    have hcard_true := hcard_eq trueAns qs.length (by simp [trueAns])
    have hge_card :
        (Finset.univ.filter fun i : Fin qs.length => decide (qs[i.val] ∈ A) = true).card ≤
        (Finset.univ.filter fun i : Fin qs.length => last.getD i.val false = true).card := by
      have hteq : (Finset.univ.filter fun i : Fin qs.length =>
          trueAns.getD i.val false = true) =
          (Finset.univ.filter fun i : Fin qs.length => decide (qs[i.val] ∈ A) = true) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, trueAns, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : i.val < (qs.map _).length), Option.getD_some,
          List.getElem_map]
      rw [← hteq]
      omega
    have hfin_eq := Finset.eq_of_subset_of_card_le hsubset hge_card
    have hlast_eq : last = trueAns := by
      refine List.ext_getElem (by simp [trueAns, hlast_len]) fun i hi₁ hi₂ => ?_
      have hiq : i < qs.length := by simpa [trueAns] using hi₂
      have hmem := congrArg (fun S => (⟨i, hiq⟩ : Fin qs.length) ∈ S) hfin_eq
      simp only [mem_filter, mem_univ, true_and, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₁, Option.getD_some] at hmem
      simp only [trueAns, List.getElem_map]
      exact Bool.eq_iff_iff.mpr (iff_of_eq hmem)
    have hsplit : cand = cand.take r ++ [last] := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ => ?_
      by_cases hir : i < r
      · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
      · obtain rfl : i = r := by omega
        rw [List.getElem_append_right (by simp [hlen])]
        simp [hlen, last]
    rw [hsplit, hpref, hlast_eq]
    rfl

/-- **Single-table lex-first preimage uniqueness via bit-by-bit census**:
if every `k : Fin bound` has a preimage under `C : (Fin nIn → Bool) → (Fin nOut → Bool)`,
`xStar k` is the lexicographically first preimage of `Y k`, and `x : Fin bound → (Fin nIn → Bool)`
is any family of valid preimages whose zero-count at every bit position `b < nIn` is at least
`#{k | xStar k b = false}`, then `x = xStar` identically! -/
theorem lexFirstPreimage_unique_of_census {bound nIn nOut : ℕ}
    (C : (Fin nIn → Bool) → (Fin nOut → Bool))
    (Y : Fin bound → (Fin nOut → Bool))
    (xStar x : Fin bound → (Fin nIn → Bool))
    (hStar_lex : ∀ (k : Fin bound) (u : Fin nIn → Bool),
      C u = Y k → ∀ b : Fin nIn,
        (∀ b' : Fin nIn, b'.val < b.val → u b' = xStar k b') →
        xStar k b = true → u b = true)
    (hx_valid : ∀ k, C (x k) = Y k)
    (hx_census : ∀ b : Fin nIn,
      #{k : Fin bound | xStar k b = false} ≤ #{k : Fin bound | x k b = false}) :
    x = xStar := by
  have hbit : ∀ (m : ℕ) (hm : m ≤ nIn),
      ∀ (b : Fin nIn), b.val < m → ∀ k : Fin bound, x k b = xStar k b := by
    intro m
    induction m with
    | zero => intro _ b hb; omega
    | succ m ih =>
      intro hm b hb
      by_cases hbm : b.val < m
      · exact ih (by omega) b hbm
      · have hbm' : b.val = m := by omega
        have hbeq : b = ⟨m, hm⟩ := Fin.ext hbm'
        subst hbeq
        have hsub : (univ.filter fun k : Fin bound => x k ⟨m, hm⟩ = false) ⊆
            (univ.filter fun k : Fin bound => xStar k ⟨m, hm⟩ = false) := by
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          by_contra hne
          have htrue : xStar k ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hne
          have hprev : ∀ b' : Fin nIn, b'.val < m → x k b' = xStar k b' := fun b' hb' =>
            ih (by omega) b' hb' k
          have := hStar_lex k (x k) (hx_valid k) ⟨m, hm⟩ hprev htrue
          exact Bool.false_ne_true (hk.symm.trans this)
        have heq_set := Finset.eq_of_subset_of_card_le hsub (hx_census ⟨m, hm⟩)
        intro k
        have hmem := congrArg (fun S => k ∈ S) heq_set
        simp only [mem_filter, mem_univ, true_and] at hmem
        cases hx0 : x k ⟨m, hm⟩ <;> cases hs0 : xStar k ⟨m, hm⟩ <;> simp_all
  funext k b
  exact hbit nIn le_rfl b b.isLt k

/-! ### Section 2: `H^m` radix bijection, `ltBoundPoly`, and exact binary-carry sum tree -/

namespace RenWilliams

/-- Base-`h` value of a grid tuple `k : Fin m → Fin h`: `∑ i, (k i).val * h ^ i.val`. -/
@[expose] def radixVal {m : ℕ} (h : ℕ) (k : Fin m → Fin h) : ℕ :=
  ∑ i : Fin m, (k i).val * h ^ i.val

/-- Base-`h` digits of `idx : ℕ` of length `m` (requiring `0 < h`). -/
@[expose] def radixDigits (h m idx : ℕ) (hh : 0 < h) : Fin m → Fin h :=
  fun i => ⟨(idx / h ^ i.val) % h, Nat.mod_lt _ hh⟩

theorem radixVal_lt {m h : ℕ} (k : Fin m → Fin h) : radixVal h k < h ^ m := by
  induction m with
  | zero => simp [radixVal]
  | succ m ih =>
    unfold radixVal
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i : Fin m => k i.castSucc)
    have hlast : (k (Fin.last m)).val + 1 ≤ h := (k (Fin.last m)).isLt
    have hpow : h ^ (m + 1) = h * h ^ m := pow_succ' h m
    dsimp only [radixVal] at hlt
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∑ i : Fin m, (k i.castSucc).val * h ^ i.val) + (k (Fin.last m)).val * h ^ m
        < h ^ m + (k (Fin.last m)).val * h ^ m := Nat.add_lt_add_right hlt _
      _ = ((k (Fin.last m)).val + 1) * h ^ m := by ring
      _ ≤ h * h ^ m := Nat.mul_le_mul_right _ hlast
      _ = h ^ (m + 1) := hpow.symm

theorem radixVal_radixDigits {h m idx : ℕ} (hh : 0 < h) (hidx : idx < h ^ m) :
    radixVal h (radixDigits h m idx hh) = idx := by
  induction m generalizing idx with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hidx
    simp [radixVal, hidx]
  | succ m ih =>
    unfold radixVal radixDigits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : idx / h < h ^ m := by
      rw [Nat.div_lt_iff_lt_mul hh]
      simpa only [pow_succ] using hidx
    have hih := ih hdiv_lt
    unfold radixVal radixDigits at hih
    have hsum : (∑ i : Fin m, (idx / h ^ (i.val + 1) % h) * h ^ (i.val + 1)) =
        (∑ i : Fin m, ((idx / h) / h ^ i.val % h) * h ^ i.val) * h := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, mul_comm h (h ^ i.val), ← pow_succ, pow_succ, mul_assoc]
    rw [hsum, hih, mul_comm (idx / h) h, add_comm, Nat.div_add_mod]

theorem radixDigits_radixVal {h m : ℕ} (hh : 0 < h) (k : Fin m → Fin h) :
    radixDigits h m (radixVal h k) hh = k := by
  induction m with
  | zero => exact funext fun i => i.elim0
  | succ m ih =>
    have hsplit : radixVal h k = (k 0).val + h * radixVal h (Fin.tail k) := by
      unfold radixVal
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    funext i
    refine Fin.cases ?_ ?_ i
    · apply Fin.ext
      simp only [radixDigits, Fin.val_zero, pow_zero, Nat.div_one, hsplit,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (k 0).isLt]
    · intro j
      have hdiv : radixVal h k / h = radixVal h (Fin.tail k) := by
        rw [hsplit, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt (k 0).isLt, zero_add]
      have hrec := congrFun (ih (Fin.tail k)) j
      apply Fin.ext
      simpa only [radixDigits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv,
        Fin.tail] using congrArg Fin.val hrec

/-- Base-`h` bijection `(Fin m → Fin h) ≃ Fin (h ^ m)`. -/
@[expose] def radixEquiv (h m : ℕ) (hh : 0 < h) : (Fin m → Fin h) ≃ Fin (h ^ m) where
  toFun k := ⟨radixVal h k, radixVal_lt k⟩
  invFun idx := radixDigits h m idx.val hh
  left_inv k := radixDigits_radixVal hh k
  right_inv idx := Fin.ext (radixVal_radixDigits hh idx.isLt)

/-- Bit `u` of `radixVal (2 ^ e) k` equals bit `u % e` of the `(u / e)`-th base-`2^e` digit. -/
theorem testBit_radixVal_two_pow {e m : ℕ} (he : 0 < e) (k : Fin m → Fin (2 ^ e))
    {u : ℕ} (hu : u < e * m) :
    (radixVal (2 ^ e) k).testBit u =
      (k ⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩).val.testBit
        (u % e) := by
  induction m generalizing u with
  | zero => simp at hu
  | succ m ih =>
    have hsplit : radixVal (2 ^ e) k =
        (k 0).val + 2 ^ e * radixVal (2 ^ e) (fun i : Fin m => k i.succ) := by
      unfold radixVal; rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have h2e : 0 < 2 ^ e := Nat.two_pow_pos e
    by_cases hlt : u < e
    · have hdiv0 : u / e = 0 := Nat.div_eq_of_lt hlt
      have hmodu : u % e = u := Nat.mod_eq_of_lt hlt
      have hk0 : (k ⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩).val =
          (k 0).val := congrArg (fun x => (k x).val) (Fin.ext hdiv0)
      rw [hk0, hmodu, hsplit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv_add : ((k 0).val + 2 ^ e * radixVal (2 ^ e) (fun i : Fin m => k i.succ)) / 2 ^ u =
          (k 0).val / 2 ^ u + 2 ^ (e - u) * radixVal (2 ^ e) (fun i : Fin m => k i.succ) := by
        have hpow : 2 ^ e = 2 ^ u * 2 ^ (e - u) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
        have hmul : 2 ^ e * radixVal (2 ^ e) (fun i : Fin m => k i.succ) =
            2 ^ u * (2 ^ (e - u) * radixVal (2 ^ e) (fun i : Fin m => k i.succ)) := by
          rw [← mul_assoc, ← hpow]
        rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos u)]
      rw [hdiv_add]
      obtain ⟨c, hc⟩ := dvd_pow_self 2 (by omega : e - u ≠ 0)
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    · have hu' : u - e < e * m := by rw [Nat.mul_succ] at hu; omega
      have hdiv_s : u / e = (u - e) / e + 1 := by
        have h1 : u = e + (u - e) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_left _ he, Nat.add_comm]
      have hmod_s : u % e = (u - e) % e := by
        have h1 : u = e + (u - e) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left]
      have hk_s : (k ⟨u / e, (Nat.div_lt_iff_lt_mul he).2 (by rw [mul_comm]; exact hu)⟩).val =
          (k (⟨(u - e) / e, (Nat.div_lt_iff_lt_mul he).2
            (by rw [mul_comm]; exact hu')⟩ : Fin m).succ).val :=
        congrArg (fun x => (k x).val) (Fin.ext hdiv_s)
      rw [hk_s, hmod_s, ← ih (fun i => k i.succ) hu', hsplit,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ u = 2 ^ e * 2 ^ (u - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ h2e,
        Nat.div_eq_of_lt (k 0).isLt, zero_add]

/-- Canonical embedding `Fin h ↪ ZMod p` when `h ≤ p`. -/
@[expose] def finEmbedZMod {h p : ℕ} (hp : h ≤ p) : Fin h ↪ ZMod p where
  toFun u := (u.val : ZMod p)
  inj' a b hab := Fin.ext <| by
    have ha : a.val < p := a.isLt.trans_le hp
    have hb : b.val < p := b.isLt.trans_le hp
    have hval := congrArg ZMod.val hab
    have : NeZero p := ⟨by omega⟩
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Exact low-degree polynomial over `ZMod p` of individual degree `≤ h - 1` evaluating on `H^m`
to `1` iff `radixVal h k < bound` and `0` otherwise. -/
@[expose] noncomputable def ltBoundPoly (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime] :
    MvPolynomial (Fin m) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  if bound ≥ h ^ m then 1
  else
    let d := radixDigits h m bound hh
    ∑ i : Fin m,
      (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val), (L (d j)).toMvPolynomial j) *
      (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val), (L u).toMvPolynomial i)

theorem ltBoundPoly_mem_restrictDegree (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime] :
    ltBoundPoly h m p bound hh hp ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (h - 1) := by
  classical
  unfold ltBoundPoly
  dsimp only
  split_ifs
  · rw [MvPolynomial.mem_restrictDegree]
    intro s hs i
    have hs0 : s = 0 := by
      by_contra hne
      have : (1 : MvPolynomial (Fin m) (ZMod p)).coeff s = 0 := by
        simp [MvPolynomial.coeff_one, Ne.symm hne]
      exact (MvPolynomial.mem_support_iff.mp hs) this
    subst hs0; simp
  · let ι := finEmbedZMod hp
    let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
    have hLdeg (u : Fin h) : (L u).natDegree ≤ h - 1 := by
      rw [Lagrange.natDegree_basis ι.injective.injOn (mem_univ u), card_univ, Fintype.card_fin]
    have hto (u : Fin h) (v : Fin m) :
        ((L u).toMvPolynomial v).degreeOf v ≤ h - 1 ∧
        ∀ w : Fin m, w ≠ v → ((L u).toMvPolynomial v).degreeOf w = 0 := by
      have hconv : ∀ (q : Polynomial (ZMod p)) (w : Fin m),
          (q.toMvPolynomial v).degreeOf w ≤ if w = v then q.natDegree else 0 := fun q w => by
        conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
        rw [map_sum]
        refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun k hk => ?_)
        rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
        refine (MvPolynomial.degreeOf_C_mul_le _ w _).trans
          ((MvPolynomial.degreeOf_pow_le w _ k).trans ?_)
        rw [MvPolynomial.degreeOf_X]
        split_ifs
        · simpa using Nat.lt_succ_iff.1 (mem_range.1 hk)
        · simp
      refine ⟨(hconv (L u) v).trans (by simpa using hLdeg u), fun w hw => ?_⟩
      exact Nat.eq_zero_of_le_zero ((hconv (L u) w).trans (by simp [hw]))
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs w
    have hdeg_le : s w ≤ (∑ i : Fin m,
        (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
          (L (radixDigits h m bound hh j)).toMvPolynomial j) *
        (∑ u ∈ univ.filter (fun u : Fin h => u.val < (radixDigits h m bound hh i).val),
          (L u).toMvPolynomial i)).degreeOf w := MvPolynomial.le_degreeOf_of_mem_support w hs
    refine hdeg_le.trans ((MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun i _ => ?_))
    refine (MvPolynomial.degreeOf_mul_le w _ _).trans ?_
    have h1 : (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
        (L (radixDigits h m bound hh j)).toMvPolynomial j).degreeOf w ≤
        if i.val < w.val then h - 1 else 0 := by
      refine (MvPolynomial.degreeOf_prod_le w _ _).trans ?_
      calc ∑ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
              ((L (radixDigits h m bound hh j)).toMvPolynomial j).degreeOf w
          ≤ ∑ j ∈ univ.filter (fun j : Fin m => i.val < j.val), if j = w then h - 1 else 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hjw
            · subst hjw; exact (hto _ _).1
            · exact ((hto _ _).2 w (Ne.symm hjw)).le
        _ = if i.val < w.val then h - 1 else 0 := by
            rw [Finset.sum_ite_eq']
            simp
    have h2 : (∑ u ∈ univ.filter (fun u : Fin h => u.val < (radixDigits h m bound hh i).val),
        (L u).toMvPolynomial i).degreeOf w ≤ if w = i then h - 1 else 0 := by
      refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ => ?_)
      split_ifs with hwi
      · subst hwi; exact (hto u w).1
      · exact ((hto u i).2 w hwi).le
    split_ifs at h1 h2 with hlt hwi
    · subst hwi; omega
    · omega
    · omega
    · omega

theorem eval_ltBoundPoly_grid (h m p bound : ℕ) (hh : 0 < h) (hp : h ≤ p) [Fact p.Prime]
    (k : Fin m → Fin h) :
    MvPolynomial.eval (fun i => finEmbedZMod hp (k i)) (ltBoundPoly h m p bound hh hp) =
      if radixVal h k < bound then 1 else 0 := by
  classical
  unfold ltBoundPoly
  dsimp only
  by_cases hbig : bound ≥ h ^ m
  · rw [ite_eq_left hbig]
    have hlt : radixVal h k < bound := (radixVal_lt k).trans_le hbig
    simp [hlt]
  · rw [ite_eq_right hbig]
    have hb_lt : bound < h ^ m := by omega
    set d := radixDigits h m bound hh
    have hd_val : radixVal h d = bound := radixVal_radixDigits hh hb_lt
    let ι := finEmbedZMod hp
    let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
    have hLeval (u v : Fin h) : (L u).eval (ι v) = if v = u then 1 else 0 := by
      by_cases huv : v = u
      · subst huv
        simp [L, Lagrange.eval_basis_self ι.injective.injOn (mem_univ v)]
      · rw [ite_eq_right huv]
        exact Lagrange.eval_basis_of_ne (Ne.symm huv) (mem_univ v)
    have hterm (i : Fin m) :
        MvPolynomial.eval (fun j => ι (k j))
          ((∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val), (L (d j)).toMvPolynomial j) *
           (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val), (L u).toMvPolynomial i)) =
        if (∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val then 1 else 0 := by
      rw [map_mul, map_prod, map_sum]
      have hp1 : (∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val),
            MvPolynomial.eval (fun r => ι (k r)) ((L (d j)).toMvPolynomial j)) =
          if ∀ j : Fin m, i.val < j.val → k j = d j then 1 else 0 := by
        have hpe : ∀ j : Fin m,
            MvPolynomial.eval (fun r => ι (k r)) ((L (d j)).toMvPolynomial j) =
              if k j = d j then 1 else 0 := fun j => by
          rw [MvPolynomial.eval_toMvPolynomial, hLeval]
        simp_rw [hpe]
        by_cases hall : ∀ j : Fin m, i.val < j.val → k j = d j
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one fun j hj => by rw [ite_eq_left (hall j (mem_filter.mp hj).2)]
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨j, hjlt, hjne⟩ := hall
          exact Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hjlt⟩) (ite_eq_right hjne)
      have hp2 : (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val),
            MvPolynomial.eval (fun r => ι (k r)) ((L u).toMvPolynomial i)) =
          if (k i).val < (d i).val then 1 else 0 := by
        have hse : ∀ u : Fin h,
            MvPolynomial.eval (fun r => ι (k r)) ((L u).toMvPolynomial i) =
              if k i = u then 1 else 0 := fun u => by
          rw [MvPolynomial.eval_toMvPolynomial, hLeval]
        simp_rw [hse]
        by_cases hlt : (k i).val < (d i).val
        · rw [ite_eq_left hlt, Finset.sum_eq_single (k i)]
          · simp
          · intro u _ hu; simp [hu.symm]
          · intro hnot
            exact absurd (mem_filter.mpr ⟨mem_univ (k i), hlt⟩) hnot
        · rw [ite_eq_right hlt]
          refine Finset.sum_eq_zero fun u hu => ?_
          have hne : k i ≠ u := fun heq => hlt (heq ▸ (mem_filter.mp hu).2)
          simp [hne]
      rw [hp1, hp2]
      by_cases h1 : ∀ j : Fin m, i.val < j.val → k j = d j
      · by_cases h2 : (k i).val < (d i).val
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 hc.2), mul_zero]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hc => h1 hc.1)]
    rw [map_sum]
    have hsum_eq :
        (∑ i : Fin m,
          MvPolynomial.eval (fun j => finEmbedZMod hp (k j))
            ((∏ j ∈ univ.filter (fun j : Fin m => i.val < j.val), (L (d j)).toMvPolynomial j) *
             (∑ u ∈ univ.filter (fun u : Fin h => u.val < (d i).val), (L u).toMvPolynomial i))) =
        ∑ i : Fin m,
          if (∀ j : Fin m,
              i.val < j.val → k j = d j) ∧ (k i).val < (d i).val then (1 : ZMod p) else 0 :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum_eq]
    -- Radix lexicographic comparison: `radixVal h k < radixVal h d` iff there is a unique highest
    -- differing digit `i` where `k i < d i`.
    have hlex : radixVal h k < radixVal h d ↔
        ∃ i : Fin m, (∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val := by
      have haux : ∀ (r : ℕ) (a b : Fin r → Fin h),
          radixVal h a < radixVal h b ↔
            ∃ i : Fin r, (∀ j : Fin r, i.val < j.val → a j = b j) ∧ (a i).val < (b i).val := by
        intro r
        induction r with
        | zero => intro a b; simp [radixVal]
        | succ r ihr =>
          intro a b
          have ha : radixVal h a =
              radixVal h (fun j : Fin r => a j.castSucc) + (a (Fin.last r)).val * h ^ r := by
            unfold radixVal; rw [Fin.sum_univ_castSucc]; simp
          have hb : radixVal h b =
              radixVal h (fun j : Fin r => b j.castSucc) + (b (Fin.last r)).val * h ^ r := by
            unfold radixVal; rw [Fin.sum_univ_castSucc]; simp
          have hal := radixVal_lt (fun j : Fin r => a j.castSucc)
          have hbl := radixVal_lt (fun j : Fin r => b j.castSucc)
          rw [ha, hb]
          by_cases htop : a (Fin.last r) = b (Fin.last r)
          · rw [htop, Nat.add_lt_add_iff_right, ihr]
            constructor
            · rintro ⟨i, hi1, hi2⟩
              refine ⟨i.castSucc, fun j hj => ?_, hi2⟩
              revert hj
              refine Fin.lastCases (fun _ => htop) (fun j' hj => hi1 j' (by simpa using hj)) j
            · rintro ⟨i, hi1, hi2⟩
              refine Fin.lastCases (fun h1 h2 => by omega) (fun i' h1 h2 =>
                ⟨i', fun j' hj' => h1 j'.castSucc (by simpa using hj'), h2⟩) i hi1 hi2
          · constructor
            · intro hlt
              have hlt_top : (a (Fin.last r)).val < (b (Fin.last r)).val := by
                by_contra hge
                have hgt : (b (Fin.last r)).val + 1 ≤ (a (Fin.last r)).val := by
                  have hne : (a (Fin.last r)).val ≠ (b (Fin.last r)).val :=
                    fun he => htop (Fin.ext he)
                  omega
                have hmul : ((b (Fin.last r)).val + 1) * h ^ r ≤ (a (Fin.last r)).val * h ^ r :=
                  Nat.mul_le_mul_right _ hgt
                rw [Nat.add_one_mul] at hmul
                omega
              exact ⟨Fin.last r, fun j hj => by have := j.isLt; simp at hj; omega, hlt_top⟩
            · rintro ⟨i, hi1, hi2⟩
              have hi_last : i = Fin.last r := by
                by_contra hne
                have hlt_r : i.val < (Fin.last r).val := by
                  have := i.isLt
                  have : i.val ≠ r := fun h => hne (Fin.ext h)
                  simp; omega
                exact htop (hi1 (Fin.last r) hlt_r)
              subst hi_last
              have hmul : ((a (Fin.last r)).val + 1) * h ^ r ≤ (b (Fin.last r)).val * h ^ r :=
                Nat.mul_le_mul_right _ hi2
              rw [Nat.add_one_mul] at hmul
              omega
      exact haux m k d
    rw [← hd_val]
    by_cases hlt : radixVal h k < radixVal h d
    · rw [ite_eq_left hlt]
      obtain ⟨i₀, hi₀1, hi₀2⟩ := hlex.mp hlt
      rw [Finset.sum_eq_single i₀]
      · exact ite_eq_left ⟨hi₀1, hi₀2⟩
      · intro i _ hne
        have hnot : ¬((∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
          · have heq := h1 i₀ hlt'
            rw [heq] at hi₀2; omega
          · have heq := hi₀1 i hgt'
            rw [heq] at h2; omega
        exact ite_eq_right hnot
      · exact fun h => absurd (mem_univ i₀) h
    · rw [ite_eq_right hlt]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬((∀ j : Fin m, i.val < j.val → k j = d j) ∧ (k i).val < (d i).val) :=
        fun h => hlt (hlex.mpr ⟨i, h⟩)
      exact ite_eq_right hnot

/-! ### Exact binary-carry sum tree over `H^m` with a single prime `p > 4 * h + 2` -/

/-- Exact binary-carry sum tree equations over `H^m` in `ZMod p` (`p > 4 * h + 2`):
at level `ℓ ≤ m`, `S ℓ u b ∈ {0, 1}` is bit `b` of `∑_{v : H^{m-ℓ}} a(u ++ v)` and
`C ℓ u b r ∈ {0, 1}` is bit `r < wC` of the base-2 carry into bit position `b` when summing `h`
children at level `ℓ + 1`. -/
structure CarrySumTree (h m B wC p : ℕ) where
  /-- Sum bits `S ℓ u b ∈ ZMod p` for level `ℓ ≤ m`, prefix `u : Fin ℓ → Fin h`, bit `b : Fin B`. -/
  S : ∀ ℓ : Fin (m + 1), (Fin ℓ.val → Fin h) → Fin B → ZMod p
  /-- Carry bits `C ℓ u b r ∈ ZMod p` for `ℓ < m`, `u : Fin ℓ → Fin h`, bit `b : Fin (B + 1)`,
  bit position `r : Fin wC`. -/
  C : ∀ ℓ : Fin m, (Fin ℓ.val → Fin h) → Fin (B + 1) → Fin wC → ZMod p

/-- Value of a binary-encoded carry `∑_{r < wC} 2^r * (C ... r)` in `ZMod p`. -/
@[expose] def CarrySumTree.carryZMod {h m B wC p : ℕ} (T : CarrySumTree h m B wC p)
    (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) : ZMod p :=
  ∑ r : Fin wC, ((2 ^ r.val : ℕ) : ZMod p) * T.C ℓ u b r

/-- Helper casting a prefix-plus-digit tuple `Fin.snoc u d : Fin (ℓ + 1) → Fin h`. -/
@[expose] def snocDigit {ℓ h : ℕ} (u : Fin ℓ → Fin h) (d : Fin h) : Fin (ℓ + 1) → Fin h :=
  Fin.snoc u d

/-- Validity predicate for a `CarrySumTree` against a Boolean leaf function
`a : (Fin m → Fin h) → Bool`: every bit is Boolean (`0` or `1`), leaves equal `a k` in bit 0
and `0` in bits `≥ 1`, boundary carries vanish, and every internal node satisfies the linear
carry equation over `ZMod p`. -/
@[expose] def CarrySumTree.Valid {h m B wC p : ℕ} (T : CarrySumTree h m B wC p)
    (a : (Fin m → Fin h) → Bool) : Prop :=
  (∀ ℓ u b, T.S ℓ u b = 0 ∨ T.S ℓ u b = 1) ∧
  (∀ ℓ u b r, T.C ℓ u b r = 0 ∨ T.C ℓ u b r = 1) ∧
  (∀ k : Fin m → Fin h, ∀ b : Fin B,
    T.S (Fin.last m) k b = if b.val = 0 then (if a k then 1 else 0) else 0) ∧
  (∀ ℓ u r, T.C ℓ u 0 r = 0 ∧ T.C ℓ u (Fin.last B) r = 0) ∧
  (∀ (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin B),
    T.S ℓ.castSucc u b + 2 * T.carryZMod ℓ u b.succ =
      T.carryZMod ℓ u b.castSucc + ∑ d : Fin h, T.S ℓ.succ (snocDigit u d) b)

/-- Integer decoded from a Boolean-valued `Fin B → ZMod p` bit vector. -/
@[expose] def bitsValNat {B p : ℕ} (v : Fin B → ZMod p) : ℕ :=
  ∑ b : Fin B, (v b).val * 2 ^ b.val

/-- Canonical partial sum `∑_{v : Fin (m - ℓ) → Fin h} a(u ++ v)` at level `ℓ ≤ m`, defined by
explicit sum over all suffix tuples `Fin (m - ℓ) → Fin h`. -/
@[expose] def exactSubtreeSum {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) : ℕ :=
  ∑ suf : Fin (m - ℓ.val) → Fin h,
    (a fun j : Fin m => if hj : j.val < ℓ.val then u ⟨j.val, hj⟩ else suf ⟨j.val - ℓ.val,
        by omega⟩).toNat

private theorem exactSubtreeSum_last {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (k : Fin m → Fin h) :
    exactSubtreeSum a (Fin.last m) k = if a k then 1 else 0 := by
  unfold exactSubtreeSum
  have hsub : m - (Fin.last m).val = 0 := by simp
  let e0 : (Fin (m - (Fin.last m).val) → Fin h) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ j => absurd j.isLt (by omega)
      left_inv := fun f => funext fun j => absurd j.isLt (by omega)
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e0 _ (fun _ => (a k).toNat) fun suf => by
    congr 2; funext j; simp [j.isLt]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  cases a k <;> rfl

private theorem exactSubtreeSum_castSucc {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin m) (u : Fin ℓ.val → Fin h) :
    exactSubtreeSum a ℓ.castSucc u = ∑ d : Fin h, exactSubtreeSum a ℓ.succ (snocDigit u d) := by
  unfold exactSubtreeSum
  let eSplit : (Fin (m - ℓ.castSucc.val) → Fin h) ≃ Fin h × (Fin (m - ℓ.succ.val) → Fin h) :=
    { toFun := fun suf => (suf ⟨0, by simp⟩,
        fun r => suf ⟨r.val + 1, by
          have := r.isLt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega⟩)
      invFun := fun pr r => if hr : r.val = 0 then pr.1 else pr.2 ⟨r.val - 1, by
        have := r.isLt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega⟩
      left_inv := fun suf => funext fun r => by
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext hr.symm
        · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨d, rest⟩ => Prod.ext (by simp) (funext fun r => by simp) }
  rw [Fintype.sum_equiv eSplit _ (fun pr =>
      (a fun j : Fin m =>
        if hj : j.val < ℓ.succ.val then (snocDigit u pr.1) ⟨j.val, hj⟩
        else pr.2 ⟨j.val - ℓ.succ.val, by omega⟩).toNat) ?_,
    Fintype.sum_prod_type]
  intro suf
  congr 2
  funext j
  by_cases h1 : j.val < ℓ.val
  · have h2 : j.val < ℓ.val + 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, snocDigit, Fin.snoc, cast_eq]
    rfl
  · by_cases h2 : j.val = ℓ.val
    · have h3 : j.val < ℓ.val + 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h3, ↓reduceDIte, snocDigit, Fin.snoc, cast_eq,
        eSplit, Equiv.coe_fn_mk]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have h3 : ¬j.val < ℓ.val + 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h3, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem exactSubtreeSum_le_pow {h m : ℕ} (a : (Fin m → Fin h) → Bool)
    (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) :
    exactSubtreeSum a ℓ u ≤ h ^ (m - ℓ.val) := by
  unfold exactSubtreeSum
  calc _ ≤ ∑ _suf : Fin (m - ℓ.val) → Fin h, 1 :=
        Finset.sum_le_sum fun suf _ => by cases a _ <;> decide
    _ = h ^ (m - ℓ.val) := by simp

private theorem exactSubtreeSum_zero_eq_sum {h m : ℕ} (a : (Fin m → Fin h) → Bool) :
    exactSubtreeSum a 0 Fin.elim0 = ∑ k : Fin m → Fin h, (a k).toNat := by
  unfold exactSubtreeSum
  let e : (Fin (m - (0 : Fin (m + 1)).val) → Fin h) ≃ (Fin m → Fin h) :=
    { toFun := fun f j => f ⟨j.val, by simp⟩
      invFun := fun k j =>
        k ⟨j.val, by have := j.isLt; simp only [Fin.val_zero, Nat.sub_zero] at this; exact this⟩
      left_inv := fun f => funext fun j => rfl
      right_inv := fun k => funext fun j => rfl }
  refine Fintype.sum_equiv e _ _ fun suf => ?_
  refine congrArg (fun k => (a k).toNat) (funext fun j => ?_)
  dsimp only [e]
  rw [dite_eq_right (by simp)]
  rfl

/-- Exact carry sequence when adding `h` natural numbers in binary. -/
@[expose] def exactCarry {h : ℕ} (vs : Fin h → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (exactCarry vs b + ∑ d : Fin h, ((vs d).testBit b).toNat) / 2

private theorem exactCarry_lt {h : ℕ} (hh : 1 ≤ h) (vs : Fin h → ℕ) :
    ∀ b, exactCarry vs b < h
  | 0 => hh
  | b + 1 => by
    have ih := exactCarry_lt hh vs b
    have hsum : ∑ d : Fin h, ((vs d).testBit b).toNat ≤ h := by
      calc ∑ d : Fin h, ((vs d).testBit b).toNat
          ≤ ∑ _d : Fin h, 1 := Finset.sum_le_sum fun d _ => by cases (vs d).testBit b <;> decide
        _ = h := by simp
    unfold exactCarry
    omega

private theorem testBit_toNat_eq_div_mod (x b : ℕ) :
    (x.testBit b).toNat = (x / 2 ^ b) % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem exactCarry_spec {h : ℕ} (vs : Fin h → ℕ) :
    ∀ b, (∑ d : Fin h, vs d) / 2 ^ b =
      exactCarry vs b + ∑ d : Fin h, (vs d) / 2 ^ b := by
  intro b
  induction b with
  | zero => simp [exactCarry]
  | succ b ih =>
    have hstep (x : ℕ) : x / 2 ^ b = 2 * (x / 2 ^ (b + 1)) + (x.testBit b).toNat := by
      have h1 : x / 2 ^ b = 2 * ((x / 2 ^ b) / 2) + (x / 2 ^ b) % 2 := (Nat.div_add_mod _ 2).symm
      have h2 : (x / 2 ^ b) / 2 = x / 2 ^ (b + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have h3 := testBit_toNat_eq_div_mod x b
      omega
    have hsum_split : ∑ d : Fin h, (vs d) / 2 ^ b =
        2 * (∑ d : Fin h, (vs d) / 2 ^ (b + 1)) + ∑ d : Fin h, ((vs d).testBit b).toNat := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => hstep (vs d)
    have htot := hstep (∑ d : Fin h, vs d)
    rw [ih, hsum_split] at htot
    have hrem : ((∑ d : Fin h, vs d).testBit b).toNat < 2 := by
      cases (∑ d : Fin h, vs d).testBit b <;> decide
    unfold exactCarry
    omega

private theorem exactCarry_bit_eq {h : ℕ} (vs : Fin h → ℕ) (b : ℕ) :
    (((∑ d : Fin h, vs d).testBit b).toNat) + 2 * exactCarry vs (b + 1) =
      exactCarry vs b + ∑ d : Fin h, ((vs d).testBit b).toNat := by
  have h1 := exactCarry_spec vs b
  have h2 := exactCarry_spec vs (b + 1)
  have hstep (x : ℕ) : x / 2 ^ b = 2 * (x / 2 ^ (b + 1)) + (x.testBit b).toNat := by
    have ha : x / 2 ^ b = 2 * ((x / 2 ^ b) / 2) + (x / 2 ^ b) % 2 := (Nat.div_add_mod _ 2).symm
    have hb : (x / 2 ^ b) / 2 = x / 2 ^ (b + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hc := testBit_toNat_eq_div_mod x b
    omega
  have hsum_split : ∑ d : Fin h, (vs d) / 2 ^ b =
      2 * (∑ d : Fin h, (vs d) / 2 ^ (b + 1)) + ∑ d : Fin h, ((vs d).testBit b).toNat := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => hstep (vs d)
  have htot := hstep (∑ d : Fin h, vs d)
  omega

/-- **Canonical honest `CarrySumTree`** for any leaf predicate `a : (Fin m → Fin h) → Bool`. -/
@[expose] def honestCarrySumTree (h m B wC p : ℕ) (a : (Fin m → Fin h) → Bool) :
    CarrySumTree h m B wC p where
  S ℓ u b := if (exactSubtreeSum a ℓ u).testBit b.val then 1 else 0
  C ℓ u b r :=
    if (exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val).testBit r.val
    then 1 else 0

/-- Binary reconstruction of `x < 2 ^ w` from its `w` low bits. -/
theorem sum_testBit_mul_two_pow {w x : ℕ} (hx : x < 2 ^ w) :
    ∑ r : Fin w, (if x.testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val = x := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : x / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul two_pos]
      simpa [pow_succ] using hx
    have hih := ih hdiv
    have htail : (∑ r : Fin w, (if x.testBit (r.val + 1) then (1 : ℕ) else 0) * 2 ^ (r.val + 1)) =
        2 * (∑ r : Fin w, (if (x / 2).testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.testBit_div_two, pow_succ']; ring
    have h0 : (if x.testBit 0 then (1 : ℕ) else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0]
      · simp [h1]
    change (if x.testBit 0 then (1 : ℕ) else 0) * 2 ^ 0 +
      ∑ r : Fin w, (if x.testBit (r.val + 1) then (1 : ℕ) else 0) * 2 ^ (r.val + 1) = x
    rw [pow_zero, mul_one, htail, hih, h0]
    have hdivmod := Nat.div_add_mod x 2
    omega

/-- **Completeness of `honestCarrySumTree`**: whenever `h ^ m < 2 ^ B` and `h ≤ 2 ^ wC`, the
canonical `honestCarrySumTree` satisfies `Valid` and its root decodes to `∑ k, (a k).toNat`. -/
theorem carrySumTree_complete {h m B wC p : ℕ} (hh : 1 ≤ h) (hB : h ^ m < 2 ^ B)
    (hwC : h ≤ 2 ^ wC) (hp : 2 ≤ p) (a : (Fin m → Fin h) → Bool) :
    (honestCarrySumTree h m B wC p a).Valid a ∧
      bitsValNat ((honestCarrySumTree h m B wC p a).S 0 Fin.elim0) =
        ∑ k : Fin m → Fin h, (a k).toNat := by
  have : NeZero p := ⟨by omega⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp
  have hcarry_eq (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) :
      (honestCarrySumTree h m B wC p a).carryZMod ℓ u b =
        (exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val : ZMod p) :=
            by
    set c := exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b.val
    have hc_lt : c < 2 ^ wC := (exactCarry_lt hh _ b.val).trans_le hwC
    have hnat := sum_testBit_mul_two_pow hc_lt
    unfold CarrySumTree.carryZMod honestCarrySumTree
    dsimp only
    calc ∑ r : Fin wC, ((2 ^ r.val : ℕ) : ZMod p) * (if c.testBit r.val then (1 : ZMod p) else 0)
        = ∑ r : Fin wC, (((if c.testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val : ℕ) : ZMod p) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          cases c.testBit r.val <;> simp
      _ = ((∑ r : Fin wC, (if c.testBit r.val then (1 : ℕ) else 0) * 2 ^ r.val : ℕ) : ZMod p) := by
          rw [Nat.cast_sum]
      _ = (c : ZMod p) := by rw [hnat]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ℓ u b
    unfold honestCarrySumTree; dsimp only
    cases (exactSubtreeSum a ℓ u).testBit b.val <;> simp
  · intro ℓ u b r
    unfold honestCarrySumTree; dsimp only
    cases (exactCarry _ b.val).testBit r.val <;> simp
  · intro k b
    change (if (exactSubtreeSum a (Fin.last m) k).testBit b.val then (1 : ZMod p) else 0) = _
    rw [exactSubtreeSum_last]
    cases a k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, ite_self]
    | true =>
      simp only [↓reduceIte]
      cases hb : b.val with
      | zero => simp
      | succ n =>
        have htb : Nat.testBit 1 (n + 1) = false := by
          rw [Nat.testBit_lt_two_pow]
          have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (by omega)
          omega
        simp [htb]
  · intro ℓ u r
    constructor
    · change (if (exactCarry _ 0).testBit r.val then (1 : ZMod p) else 0) = 0
      simp [exactCarry]
    · set vs := fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)
      have hsum_le : ∑ d : Fin h, vs d ≤ h ^ m := by
        rw [← exactSubtreeSum_castSucc]
        exact (exactSubtreeSum_le_pow a ℓ.castSucc u).trans
          (Nat.pow_le_pow_right hh (Nat.sub_le m ℓ.val))
      have hdiv0 : (∑ d : Fin h, vs d) / 2 ^ B = 0 := Nat.div_eq_of_lt (hsum_le.trans_lt hB)
      have hc0 : exactCarry vs B = 0 := by
        have := exactCarry_spec vs B
        rw [hdiv0] at this
        omega
      change (if (exactCarry vs (Fin.last B).val).testBit r.val then (1 : ZMod p) else 0) = 0
      simp [Fin.val_last, hc0]
  · intro ℓ u b
    rw [hcarry_eq, hcarry_eq]
    set vs := fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)
    have hbit := exactCarry_bit_eq vs b.val
    have hcast : (((((∑ d : Fin h, vs d).testBit b.val).toNat + 2 * exactCarry vs (b.val + 1) : ℕ) :
        ZMod p)) =
        (((exactCarry vs b.val + ∑ d : Fin h, ((vs d).testBit b.val).toNat : ℕ) : ZMod p)) :=
      congrArg Nat.cast hbit
    have hS : (honestCarrySumTree h m B wC p a).S ℓ.castSucc u b =
        ((((∑ d : Fin h, vs d).testBit b.val).toNat : ℕ) : ZMod p) := by
      change (if (exactSubtreeSum a ℓ.castSucc u).testBit b.val then (1 : ZMod p) else 0) = _
      rw [exactSubtreeSum_castSucc]
      cases (∑ d : Fin h, vs d).testBit b.val <;> simp
    have hSd (d : Fin h) : (honestCarrySumTree h m B wC p a).S ℓ.succ (snocDigit u d) b =
        ((((vs d).testBit b.val).toNat : ℕ) : ZMod p) := by
      change (if (vs d).testBit b.val then (1 : ZMod p) else 0) = _
      cases (vs d).testBit b.val <;> simp
    rw [hS]
    simp_rw [hSd]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Fin.val_succ,
      Fin.val_castSucc] using hcast
  · unfold bitsValNat
    have hlt : exactSubtreeSum a 0 Fin.elim0 < 2 ^ B := by
      have := exactSubtreeSum_le_pow a 0 Fin.elim0
      simp only [Fin.val_zero, Nat.sub_zero] at this
      exact this.trans_lt hB
    rw [← exactSubtreeSum_zero_eq_sum]
    calc ∑ b : Fin B,
            ((honestCarrySumTree h m B wC p a).S 0 Fin.elim0 b).val * 2 ^ b.val
        = ∑ b : Fin B, (if (exactSubtreeSum a 0 Fin.elim0).testBit b.val then (1 : ℕ) else 0) *
            2 ^ b.val := by
          refine Finset.sum_congr rfl fun b _ => ?_
          change (if (exactSubtreeSum a 0 Fin.elim0).testBit b.val then (1 : ZMod p) else 0).val *
            2 ^ b.val = _
          split_ifs <;> simp [h1val]
      _ = exactSubtreeSum a 0 Fin.elim0 := sum_testBit_mul_two_pow hlt

/-- **Soundness and exact uniqueness of `CarrySumTree`**:
over any prime modulus `p` with `1 + 2 * 2 ^ wC < p` and `2 ^ wC + h < p`, and `0 < B`, any
`Valid` `CarrySumTree` has root value **equal in `ℕ`** to `∑ k, (a k).toNat` AND agrees
bit-for-bit with `honestCarrySumTree` everywhere! -/
theorem carrySumTree_sound_unique {h m B wC p : ℕ} (hB0 : 0 < B)
    (hp1 : 1 + 2 * 2 ^ wC < p) (hp2 : 2 ^ wC + h < p)
    {a : (Fin m → Fin h) → Bool} {T : CarrySumTree h m B wC p}
    (hT : T.Valid a) :
    bitsValNat (T.S 0 Fin.elim0) = ∑ k : Fin m → Fin h, (a k).toNat ∧
    (∀ ℓ u b, T.S ℓ u b = (honestCarrySumTree h m B wC p a).S ℓ u b) ∧
    (∀ ℓ u b r, T.C ℓ u b r = (honestCarrySumTree h m B wC p a).C ℓ u b r) := by
  have : NeZero p := ⟨by omega⟩
  have hp2_ge : 2 ≤ p := by have := Nat.one_le_two_pow (n := wC); omega
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp2_ge
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h; have := congrArg ZMod.val h; simp [h1val] at this
  obtain ⟨hSbool, hCbool, hleaf, hCbdy, hrec⟩ := hT
  have hval_le_one {x : ZMod p} (hx : x = 0 ∨ x = 1) : x.val ≤ 1 := by
    rcases hx with rfl | rfl <;> simp [h1val]
  have htest : ∀ (N : ℕ) (v : Fin N → ZMod p), (∀ i, v i = 0 ∨ v i = 1) →
      ∀ i : Fin N, (bitsValNat v).testBit i.val = decide (v i = 1) := by
    intro N
    induction N with
    | zero => intro _ _ i; exact i.elim0
    | succ N ihN =>
      intro v hv i
      have hdecomp : bitsValNat v = (v 0).val + 2 * bitsValNat (Fin.tail v) := by
        unfold bitsValNat
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; ring
      refine Fin.cases ?_ ?_ i
      · rw [Fin.val_zero, hdecomp, Nat.testBit_zero]
        rcases hv 0 with h0 | h1
        · simp [h0, h01]
        · simp [h1, h1val]
      · intro j
        have hdiv : bitsValNat v / 2 = bitsValNat (Fin.tail v) := by
          rw [hdecomp, Nat.add_mul_div_left _ _ two_pos,
            Nat.div_eq_of_lt (by have := hval_le_one (hv 0); omega), zero_add]
        have hts : (bitsValNat v).testBit (j.val + 1) = (bitsValNat v / 2).testBit j.val :=
          (Nat.testBit_div_two (bitsValNat v) j.val).symm
        rw [Fin.val_succ, hts, hdiv]
        exact ihN (Fin.tail v) (fun r => hv r.succ) j
  have hcarry_nat (ℓ : Fin m) (u : Fin ℓ.val → Fin h) (b : Fin (B + 1)) :
      let cNat := ∑ r : Fin wC, (T.C ℓ u b r).val * 2 ^ r.val
      cNat < 2 ^ wC ∧ T.carryZMod ℓ u b = (cNat : ZMod p) := by
    intro cNat
    have hlt : cNat < 2 ^ wC := by
      have hle : cNat ≤ ∑ r : Fin wC, 2 ^ r.val :=
        Finset.sum_le_sum fun r _ => by
          have := hval_le_one (hCbool ℓ u b r); nlinarith [Nat.one_le_two_pow (n := r.val)]
      have hgeom : ∀ w, ∑ r : Fin w, 2 ^ r.val + 1 = 2 ^ w := by
        intro w
        induction w with
        | zero => simp
        | succ w ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [pow_succ']; omega
      have := hgeom wC
      omega
    refine ⟨hlt, ?_⟩
    unfold CarrySumTree.carryZMod
    rw [show (cNat : ZMod p) = ∑ r : Fin wC, (((T.C ℓ u b r).val * 2 ^ r.val : ℕ) : ZMod p) by
      simp [cNat, Nat.cast_sum]]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  have hbit_nat (ℓ' : Fin m) (u : Fin ℓ'.val → Fin h) (b : Fin B) :
      (T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ) =
        bitsValNat (T.C ℓ' u b.castSucc) + ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val := by
    have heq_z := hrec ℓ' u b
    rw [(hcarry_nat ℓ' u b.succ).2, (hcarry_nat ℓ' u b.castSucc).2] at heq_z
    have hLHS_lt : (T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ) < p := by
      have := hval_le_one (hSbool ℓ'.castSucc u b)
      have := (hcarry_nat ℓ' u b.succ).1
      dsimp only [bitsValNat]; omega
    have hRHS_lt : bitsValNat (T.C ℓ' u b.castSucc) +
        ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val < p := by
      have h1 := (hcarry_nat ℓ' u b.castSucc).1
      have h2 : ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val ≤ h := by
        calc _ ≤ ∑ _d : Fin h, 1 := Finset.sum_le_sum fun d _ =>
                hval_le_one (hSbool ℓ'.succ (snocDigit u d) b)
          _ = h := by simp
      dsimp only [bitsValNat]; omega
    have hcast_eq :
        (((T.S ℓ'.castSucc u b).val + 2 * bitsValNat (T.C ℓ' u b.succ) : ℕ) : ZMod p) =
        ((bitsValNat (T.C ℓ' u b.castSucc) +
          ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) b).val : ℕ) : ZMod p) := by
      simpa only [bitsValNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
        ZMod.natCast_zmod_val] using heq_z
    have hval_eq := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast_of_lt hLHS_lt, ZMod.val_natCast_of_lt hRHS_lt] at hval_eq
  have hlevel : ∀ (dist : ℕ) (ℓ : Fin (m + 1)), m - ℓ.val = dist → ∀ u : Fin ℓ.val → Fin h,
      bitsValNat (T.S ℓ u) = exactSubtreeSum a ℓ u ∧
      (∀ b : Fin B, T.S ℓ u b = (honestCarrySumTree h m B wC p a).S ℓ u b) := by
    intro dist
    induction dist with
    | zero =>
      intro ℓ hℓ
      have heq : ℓ = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      subst heq
      intro u
      have hS_eq (b : Fin B) : T.S (Fin.last m) u b =
          (honestCarrySumTree h m B wC p a).S (Fin.last m) u b := by
        rw [hleaf u b]
        change _ = if (exactSubtreeSum a (Fin.last m) u).testBit b.val then (1 : ZMod p) else 0
        rw [exactSubtreeSum_last]
        cases a u with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, ite_self]
        | true =>
          simp only [↓reduceIte]
          cases hb : b.val with
          | zero => simp
          | succ n =>
            have htb : Nat.testBit 1 (n + 1) = false := by
              rw [Nat.testBit_lt_two_pow]
              have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (by omega)
              omega
            simp [htb]
      refine ⟨?_, hS_eq⟩
      rw [exactSubtreeSum_last]
      unfold bitsValNat
      obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB0.ne'
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hleaf u, Nat.succ_ne_zero,
        ↓reduceIte, ZMod.val_zero, zero_mul, Finset.sum_const_zero, add_zero]
      cases a u <;> simp [h1val]
    | succ dist ih =>
      intro ℓ hℓ
      have hlt : ℓ.val < m := by omega
      let ℓ' : Fin m := ⟨ℓ.val, hlt⟩
      have hcast : ℓ = ℓ'.castSucc := Fin.ext rfl
      rw [hcast]
      intro u
      have hch (d : Fin h) := ih ℓ'.succ (by simp [ℓ']; omega) (snocDigit u d)
      have hc0 : bitsValNat (T.C ℓ' u 0) = 0 := by
        simp [bitsValNat, (hCbdy ℓ' u _).1]
      have hcB : bitsValNat (T.C ℓ' u (Fin.last B)) = 0 := by
        simp [bitsValNat, (hCbdy ℓ' u _).2]
      have htele : ∀ t (ht : t ≤ B),
          (∑ b : Fin t, (T.S ℓ'.castSucc u ⟨b.val, by omega⟩).val * 2 ^ b.val) +
            bitsValNat (T.C ℓ' u ⟨t, by omega⟩) * 2 ^ t =
          ∑ d : Fin h, ∑ b : Fin t,
            (T.S ℓ'.succ (snocDigit u d) ⟨b.val, by omega⟩).val * 2 ^ b.val := by
        intro t
        induction t with
        | zero => intro _; simp [hc0]
        | succ t iht =>
          intro ht
          have hprev := iht (by omega)
          have hb := hbit_nat ℓ' u ⟨t, by omega⟩
          have hmul :
              ((T.S ℓ'.castSucc u ⟨t, by omega⟩).val +
                2 * bitsValNat (T.C ℓ' u ⟨t + 1, by omega⟩)) * 2 ^ t =
              (bitsValNat (T.C ℓ' u ⟨t, by omega⟩) +
                ∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) ⟨t, by omega⟩).val) * 2 ^ t :=
            congrArg (· * 2 ^ t) hb
          have hsum_step : ∑ d : Fin h, ∑ b : Fin (t + 1),
                (T.S ℓ'.succ (snocDigit u d) ⟨b.val, by omega⟩).val * 2 ^ b.val =
              (∑ d : Fin h, ∑ b : Fin t,
                (T.S ℓ'.succ (snocDigit u d) ⟨b.val, by omega⟩).val * 2 ^ b.val) +
              (∑ d : Fin h, (T.S ℓ'.succ (snocDigit u d) ⟨t, by omega⟩).val) * 2 ^ t := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Fin.sum_univ_castSucc]; rfl
          rw [Fin.sum_univ_castSucc, hsum_step]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [pow_succ']
          rw [Nat.add_mul, Nat.add_mul] at hmul
          linarith
      have hsum_eq : bitsValNat (T.S ℓ'.castSucc u) = exactSubtreeSum a ℓ'.castSucc u := by
        have htB := htele B le_rfl
        have hlast_c : (⟨B, Nat.lt_succ_self B⟩ : Fin (B + 1)) = Fin.last B := rfl
        rw [hlast_c, hcB, zero_mul, add_zero] at htB
        rw [exactSubtreeSum_castSucc]
        change (∑ b : Fin B, (T.S ℓ'.castSucc u b).val * 2 ^ b.val) = _
        rw [htB]
        exact Finset.sum_congr rfl fun d _ => (hch d).1
      have hS_bit (b : Fin B) :
          T.S ℓ'.castSucc u b = (honestCarrySumTree h m B wC p a).S ℓ'.castSucc u b := by
        have hb' := htest B (T.S ℓ'.castSucc u) (hSbool ℓ'.castSucc u) b
        rw [hsum_eq] at hb'
        change _ = if (exactSubtreeSum a ℓ'.castSucc u).testBit b.val then (1 : ZMod p) else 0
        rw [hb']
        rcases hSbool ℓ'.castSucc u b with h0 | h1
        · simp [h0, h01]
        · simp [h1]
      exact ⟨hsum_eq, hS_bit⟩
  have hS_all (ℓ : Fin (m + 1)) (u : Fin ℓ.val → Fin h) (b : Fin B) :
      T.S ℓ u b = (honestCarrySumTree h m B wC p a).S ℓ u b :=
    (hlevel (m - ℓ.val) ℓ rfl u).2 b
  have hC_val (ℓ : Fin m) (u : Fin ℓ.val → Fin h) :
      ∀ (b : ℕ) (hb : b ≤ B),
        bitsValNat (T.C ℓ u ⟨b, by omega⟩) =
          exactCarry (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b := by
    intro b
    induction b with
    | zero =>
      intro _
      simp [bitsValNat, (hCbdy ℓ u _).1, exactCarry]
    | succ b ihb =>
      intro hb
      have hprev := ihb (by omega)
      have hbn := hbit_nat ℓ u ⟨b, by omega⟩
      have hS0 : (T.S ℓ.castSucc u ⟨b, by omega⟩).val =
          ((exactSubtreeSum a ℓ.castSucc u).testBit b).toNat := by
        rw [hS_all ℓ.castSucc u ⟨b, by omega⟩]
        change (if (exactSubtreeSum a ℓ.castSucc u).testBit b then (1 : ZMod p) else 0).val = _
        cases (exactSubtreeSum a ℓ.castSucc u).testBit b <;> simp [h1val]
      have hSd (d : Fin h) : (T.S ℓ.succ (snocDigit u d) ⟨b, by omega⟩).val =
          ((exactSubtreeSum a ℓ.succ (snocDigit u d)).testBit b).toNat := by
        rw [hS_all ℓ.succ (snocDigit u d) ⟨b, by omega⟩]
        change (if (exactSubtreeSum a ℓ.succ (snocDigit u d)).testBit b
          then (1 : ZMod p) else 0).val = _
        cases (exactSubtreeSum a ℓ.succ (snocDigit u d)).testBit b <;> simp [h1val]
      have hex := exactCarry_bit_eq
        (fun d : Fin h => exactSubtreeSum a ℓ.succ (snocDigit u d)) b
      rw [← exactSubtreeSum_castSucc] at hex
      rw [hS0, show (⟨b, by omega⟩ : Fin B).castSucc = ⟨b, by omega⟩ from rfl, hprev] at hbn
      simp_rw [hSd] at hbn
      change _ + 2 * bitsValNat (T.C ℓ u ⟨b + 1, by omega⟩) = _ at hbn
      omega
  refine ⟨(hlevel m 0 (by simp) Fin.elim0).1.trans (exactSubtreeSum_zero_eq_sum a), hS_all,
    fun ℓ u b r => ?_⟩
  have htr := htest wC (T.C ℓ u b) (hCbool ℓ u b) r
  have hcv := hC_val ℓ u b.val (Nat.lt_succ_iff.mp b.isLt)
  rw [show (⟨b.val, by omega⟩ : Fin (B + 1)) = b from Fin.ext rfl] at hcv
  rw [hcv] at htr
  change _ = if (exactCarry _ b.val).testBit r.val then (1 : ZMod p) else 0
  rw [htr]
  rcases hCbool ℓ u b r with h0 | h1
  · simp [h0, h01]
  · simp [h1]

/-! ### Section 3: Single-prime `H^m` polynomial zero-check system (`ZeroCheckProof`) -/

/-- Grid equality polynomial `eq_H(z, k) = ∏ i, ∑ u : Fin h, L_u(z_i) * L_u(k_i)` on
`Fin (m + m) → ZMod p`, of individual degree `≤ h - 1`. -/
@[expose] noncomputable def eqHPoly (h m p : ℕ) (hp : h ≤ p) [Fact p.Prime] :
    MvPolynomial (Fin m ⊕ Fin m) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  ∏ i : Fin m, ∑ u : Fin h,
    (L u).toMvPolynomial (Sum.inl i) * (L u).toMvPolynomial (Sum.inr i)

theorem eval_eqHPoly_grid (h m p : ℕ) (hp : h ≤ p) [Fact p.Prime]
    (z : Fin m → ZMod p) (k : Fin m → Fin h) :
    MvPolynomial.eval (Sum.elim z (fun i => finEmbedZMod hp (k i))) (eqHPoly h m p hp) =
      ∏ i : Fin m, (Lagrange.basis univ (finEmbedZMod hp) (k i)).eval (z i) := by
  classical
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun u => Lagrange.basis univ ι u
  unfold eqHPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single (k i)]
  · rw [map_mul, MvPolynomial.eval_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Lagrange.eval_basis_self ι.injective.injOn (mem_univ (k i)), mul_one]
  · intro u _ hu
    rw [map_mul, MvPolynomial.eval_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Lagrange.eval_basis_of_ne hu (mem_univ (k i)), mul_zero]
  · exact fun hnot => absurd (mem_univ (k i)) hnot

/-- Partial-sum zero-check polynomial
`g_i(z, k_{< i}) = ∑_{v : H^{m-i}} eq_H(z, k_{<i}++v) * E(k_{<i}++v)` for `0 ≤ i ≤ m`,
evaluated as a function `(Fin m → ZMod p) → (Fin i → ZMod p) → ZMod p`. -/
@[expose] noncomputable def zeroCheckEval {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1)) :
    (Fin m → ZMod p) → (Fin i.val → ZMod p) → ZMod p :=
  let ι := finEmbedZMod hp
  fun z pref =>
    ∑ suf : Fin (m - i.val) → Fin h,
      let k : Fin m → ZMod p := fun j =>
        if hj : j.val < i.val then pref ⟨j.val, hj⟩ else ι (suf ⟨j.val - i.val, by omega⟩)
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E

/-- **Completeness of `zeroCheckEval`**:
1. At `i = m`, `zeroCheckEval E (Fin.last m) z k = eval (Sum.elim z k) eqHPoly * eval k E`.
2. For `i < m`,
   `zeroCheckEval E i.castSucc z u = ∑ d : Fin h, zeroCheckEval E i.succ z (Fin.snoc u (ι d))`.
3. If `∀ k : Fin m → Fin h, eval (ι ∘ k) E = 0`, then
   `zeroCheckEval E 0 z Fin.elim0 = 0` for all `z`. -/
theorem zeroCheckEval_complete {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) :
    (∀ z k, zeroCheckEval hp E (Fin.last m) z k =
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E) ∧
    (∀ (i : Fin m) z u,
      zeroCheckEval hp E i.castSucc z u =
        ∑ d : Fin h, zeroCheckEval hp E i.succ z (Fin.snoc u (finEmbedZMod hp d))) ∧
    ((∀ k : Fin m → Fin h, MvPolynomial.eval (fun j => finEmbedZMod hp (k j)) E = 0) →
      ∀ z, zeroCheckEval hp E 0 z Fin.elim0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z k
    unfold zeroCheckEval
    have hsub : m - (Fin.last m).val = 0 := by simp
    let e0 : (Fin (m - (Fin.last m).val) → Fin h) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ j => absurd j.isLt (by omega)
        left_inv := fun f => funext fun j => absurd j.isLt (by omega)
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e0 _ (fun _ =>
        MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E) fun suf => by
      have hk : (fun j : Fin m =>
          if hj : j.val < (Fin.last m).val then k ⟨j.val, hj⟩
          else finEmbedZMod hp (suf ⟨j.val - (Fin.last m).val, by omega⟩)) = k := by
        funext j; simp [j.isLt]
      dsimp only
      rw [hk]]
    simp
  · intro i z u
    unfold zeroCheckEval
    let eSplit : (Fin (m - i.castSucc.val) → Fin h) ≃ Fin h × (Fin (m - i.succ.val) → Fin h) :=
      { toFun := fun suf =>
          (suf ⟨0, by simp⟩, fun r => suf ⟨r.val + 1, by
            have := r.isLt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega⟩)
        invFun := fun pr r =>
          if hr : r.val = 0 then pr.1 else pr.2 ⟨r.val - 1, by
            have := r.isLt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega⟩
        left_inv := fun suf => funext fun r => by
          by_cases hr : r.val = 0
          · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext hr.symm
          · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨d, rest⟩ => Prod.ext (by simp) (funext fun r => by simp) }
    rw [Fintype.sum_equiv eSplit _ (fun pr =>
        let k : Fin m → ZMod p := fun j =>
          if hj : j.val < i.succ.val then
            (Fin.snoc (α := fun _ => ZMod p) u (finEmbedZMod hp pr.1)) ⟨j.val, hj⟩
          else finEmbedZMod hp (pr.2 ⟨j.val - i.succ.val, by omega⟩)
        MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E) ?_,
      Fintype.sum_prod_type]
    intro suf
    have hk_eq : (fun j : Fin m =>
        if hj : j.val < i.castSucc.val then u ⟨j.val, hj⟩
        else finEmbedZMod hp (suf ⟨j.val - i.castSucc.val, by omega⟩)) =
      (fun j : Fin m =>
        if hj : j.val < i.succ.val then
          (Fin.snoc (α := fun _ => ZMod p) u (finEmbedZMod hp (eSplit suf).1)) ⟨j.val, hj⟩
        else finEmbedZMod hp ((eSplit suf).2 ⟨j.val - i.succ.val, by omega⟩)) := by
      funext j
      by_cases h1 : j.val < i.val
      · have h2 : j.val < i.val + 1 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, Fin.snoc, cast_eq]
        rfl
      · by_cases h2 : j.val = i.val
        · have h3 : j.val < i.val + 1 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h3, ↓reduceDIte, Fin.snoc, cast_eq,
            eSplit, Equiv.coe_fn_mk]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · have h3 : ¬j.val < i.val + 1 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h3, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
          congr 2; exact Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hk_eq]
  · intro hzero z
    unfold zeroCheckEval
    refine Finset.sum_eq_zero fun suf _ => ?_
    dsimp only
    refine mul_eq_zero_of_right _ ?_
    refine (congrArg (fun f => MvPolynomial.eval f E) (funext fun j => ?_)).trans
      (hzero (fun j => suf ⟨j.val, by simp⟩))
    rw [dite_eq_right (by simp)]
    rfl

/-- **Soundness and exact uniqueness of the `H^m` zero-check system**:
if functions `G i : (Fin m → ZMod p) → (Fin i → ZMod p) → ZMod p` satisfy the base, inductive,
and root identities everywhere, then:
1. `G i = zeroCheckEval hp E i` **identically** for every `i : Fin (m + 1)`, AND
2. `∀ k : Fin m → Fin h, MvPolynomial.eval (ι ∘ k) E = 0`! -/
theorem zeroCheckEval_sound_and_unique {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p))
    (G : ∀ i : Fin (m + 1), (Fin m → ZMod p) → (Fin i.val → ZMod p) → ZMod p)
    (hbase : ∀ z k, G (Fin.last m) z k =
      MvPolynomial.eval (Sum.elim z k) (eqHPoly h m p hp) * MvPolynomial.eval k E)
    (hstep : ∀ (i : Fin m) z u,
      G i.castSucc z u = ∑ d : Fin h, G i.succ z (Fin.snoc u (finEmbedZMod hp d)))
    (hroot : ∀ z, G 0 z Fin.elim0 = 0) :
    (∀ i z u, G i z u = zeroCheckEval hp E i z u) ∧
    (∀ k : Fin m → Fin h, MvPolynomial.eval (fun j => finEmbedZMod hp (k j)) E = 0) := by
  obtain ⟨hcb, hcs, _⟩ := zeroCheckEval_complete hp E
  have huniq : ∀ (dist : ℕ) (i : Fin (m + 1)), m - i.val = dist →
      ∀ z u, G i z u = zeroCheckEval hp E i z u := by
    intro dist
    induction dist with
    | zero =>
      intro i hi
      have heq : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      subst heq
      intro z u
      rw [hbase, hcb]
    | succ dist ih =>
      intro i hi
      have hlt : i.val < m := by omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hcast : i = i'.castSucc := Fin.ext rfl
      rw [hcast]
      intro z u
      rw [hstep i' z u, hcs i' z u]
      exact Finset.sum_congr rfl fun d _ => ih i'.succ (by simp [i']; omega) z _
  have hG_eq : ∀ i z u,
      G i z u = zeroCheckEval hp E i z u := fun i z u => huniq (m - i.val) i rfl z u
  refine ⟨hG_eq, fun k => ?_⟩
  let ι := finEmbedZMod hp
  have h0 : zeroCheckEval hp E 0 (fun j => ι (k j)) Fin.elim0 = 0 :=
    (hG_eq 0 (fun j => ι (k j)) Fin.elim0).symm.trans (hroot (fun j => ι (k j)))
  unfold zeroCheckEval at h0
  have hsum : (∑ suf : Fin (m - 0) → Fin h,
      MvPolynomial.eval (Sum.elim (fun j => ι (k j)) (fun j => ι (suf ⟨j.val, by omega⟩)))
        (eqHPoly h m p hp) *
      MvPolynomial.eval (fun j => ι (suf ⟨j.val, by omega⟩)) E) =
      MvPolynomial.eval (fun j => ι (k j)) E := by
    let k0 : Fin (m - 0) → Fin h := fun j => k ⟨j.val, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have hk_eq : (fun j : Fin m => ι (k0 ⟨j.val, by omega⟩)) = fun j => ι (k j) := rfl
      rw [hk_eq, eval_eqHPoly_grid]
      have hprod : (∏ i : Fin m, (Lagrange.basis univ ι (k i)).eval (ι (k i))) = 1 :=
        Finset.prod_eq_one fun i _ => Lagrange.eval_basis_self ι.injective.injOn (mem_univ (k i))
      rw [hprod, one_mul]
    · intro suf _ hne
      rw [eval_eqHPoly_grid]
      have hex : ∃ j : Fin m, k j ≠ suf ⟨j.val, by omega⟩ := by
        by_contra hall
        push Not at hall
        apply hne
        funext r
        exact (hall ⟨r.val, by omega⟩).symm
      obtain ⟨j, hj⟩ := hex
      have hprod0 : (∏ i : Fin m,
          (Lagrange.basis univ ι (suf ⟨i.val, by omega⟩)).eval (ι (k i))) = 0 :=
        Finset.prod_eq_zero (mem_univ j) (Lagrange.eval_basis_of_ne hj.symm (mem_univ (k j)))
      rw [hprod0, zero_mul]
    · exact fun hnot => absurd (mem_univ k0) hnot
  have h0' : (∑ suf : Fin (m - 0) → Fin h,
      MvPolynomial.eval (Sum.elim (fun j => ι (k j)) (fun j => ι (suf ⟨j.val, by omega⟩)))
        (eqHPoly h m p hp) *
      MvPolynomial.eval (fun j => ι (suf ⟨j.val, by omega⟩)) E) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun suf _ => ?_
    dsimp only
    refine congrArg₂ (· * ·)
      (congrArg (fun f => MvPolynomial.eval (Sum.elim (fun j => ι (k j)) f) (eqHPoly h m p hp))
        (funext fun j => ?_))
      (congrArg (fun f => MvPolynomial.eval f E) (funext fun j => ?_))
    · rw [dite_eq_right (by simp)]; rfl
    · rw [dite_eq_right (by simp)]; rfl
  rwa [hsum] at h0'

/-! ### Section 4: Self-corrected polynomial identity test over `F ^ n` -/

/-- **Self-corrected polynomial identity soundness**:
suppose `P₁, P₂ ∈ MvPolynomial.restrictDegree (Fin n) F D` are distinct polynomials (`P₁ ≠ P₂`)
approximated by point oracles `f₁, f₂ : (Fin n → F) → F` within Hamming distance
`< |F|^n / (10 * (n * D + 1))` over a finite field `F` with `10 * (n * D + 1) ≤ |F|`.
Then for nonzero interpolation nodes `ν : Fin (n * D + 1) ↪ F`, sampling a uniformly random
`(x, v) ∈ F^n × F^n` and comparing `lagrangeDecode ν f₁ x v = lagrangeDecode ν f₂ x v`
rejects (`≠`) on **strictly more than half** of all `(|F|^n)^2` pairs `(x, v)`! -/
theorem selfCorrect_identity_sound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n D : ℕ} (hcard : 10 * (n * D + 1) ≤ Fintype.card F)
    (ν : Fin (n * D + 1) ↪ F) (hν : ∀ i, ν i ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) F}
    (hP₁ : P₁ ∈ MvPolynomial.restrictDegree (Fin n) F D)
    (hP₂ : P₂ ∈ MvPolynomial.restrictDegree (Fin n) F D)
    (hne : P₁ ≠ P₂)
    {f₁ f₂ : (Fin n → F) → F}
    (hf₁ : 10 * (n * D + 1) * hammingDist f₁ (fun x => MvPolynomial.eval x P₁) <
      Fintype.card F ^ n)
    (hf₂ : 10 * (n * D + 1) * hammingDist f₂ (fun x => MvPolynomial.eval x P₂) <
      Fintype.card F ^ n) :
    (Fintype.card F ^ n) ^ 2 <
      2 * #{p : (Fin n → F) × (Fin n → F) |
        lagrangeDecode ν f₁ p.1 p.2 ≠ lagrangeDecode ν f₂ p.1 p.2} := by
  classical
  set q := Fintype.card F
  set M := q ^ n
  have hM_pos : 0 < M := pow_pos Fintype.card_pos n
  have hrm₁ : (fun x => MvPolynomial.eval x P₁) ∈ reedMuller F n (n * D) := by
    rw [mem_reedMuller]
    refine ⟨P₁, ?_, rfl⟩
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    calc s.sum (fun _ e => e) = ∑ i : Fin n, s i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ =>
          (MvPolynomial.mem_restrictDegree (Fin n) P₁ D).mp hP₁ s hs i
      _ = n * D := by simp
  have hrm₂ : (fun x => MvPolynomial.eval x P₂) ∈ reedMuller F n (n * D) := by
    rw [mem_reedMuller]
    refine ⟨P₂, ?_, rfl⟩
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    calc s.sum (fun _ e => e) = ∑ i : Fin n, s i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ =>
          (MvPolynomial.mem_restrictDegree (Fin n) P₂ D).mp hP₂ s hs i
      _ = n * D := by simp
  -- Count bad `(x, v)` pairs where `lagrangeDecode ν f₁ x v = lagrangeDecode ν f₂ x v`:
  -- either `eval x P₁ = eval x P₂`, or `lagrangeDecode ν f₁ x v ≠ eval x P₁`, or
  -- `lagrangeDecode ν f₂ x v ≠ eval x P₂`.
  have hPsub : P₁ - P₂ ∈ MvPolynomial.restrictDegree (Fin n) F D :=
    (MvPolynomial.restrictDegree (Fin n) F D).sub_mem hP₁ hP₂
  have hsz := card_eval_eq_zero_le_of_restrictDegree hPsub (sub_ne_zero.mpr hne)
  have hzero_le : 10 * #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} ≤ M := by
    have heq_f : #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} =
        #{x : Fin n → F | MvPolynomial.eval x (P₁ - P₂) = 0} :=
      congrArg Finset.card (Finset.filter_congr fun x _ => by simp [sub_eq_zero])
    rw [heq_f]
    cases n with
    | zero =>
      have h0 : #{x : Fin 0 → F | MvPolynomial.eval x (P₁ - P₂) = 0} = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using hsz)
      rw [h0]
      simp
    | succ m =>
      have hpow : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      calc 10 * #{x : Fin (m + 1) → F | MvPolynomial.eval x (P₁ - P₂) = 0}
          ≤ 10 * ((m + 1) * D * q ^ m) := Nat.mul_le_mul_left 10 (by simpa using hsz)
        _ = (10 * ((m + 1) * D)) * q ^ m := by ring
        _ ≤ q * q ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = M := hpow.symm
  have herr₁ (x : Fin n → F) :
      10 * #{v : Fin n → F | lagrangeDecode ν f₁ x v ≠ MvPolynomial.eval x P₁} < M := by
    have h1 := card_lagrangeDecode_ne_le ν hν hrm₁ f₁ x
    have hdist : #{y : Fin n → F | f₁ y ≠ MvPolynomial.eval y P₁} =
        hammingDist f₁ (fun y => MvPolynomial.eval y P₁) := rfl
    rw [hdist] at h1
    calc 10 * #{v | lagrangeDecode ν f₁ x v ≠ MvPolynomial.eval x P₁}
        ≤ 10 * ((n * D + 1) * hammingDist f₁ (fun y => MvPolynomial.eval y P₁)) :=
          Nat.mul_le_mul_left 10 h1
      _ = 10 * (n * D + 1) * hammingDist f₁ (fun y => MvPolynomial.eval y P₁) := by ring
      _ < M := hf₁
  have herr₂ (x : Fin n → F) :
      10 * #{v : Fin n → F | lagrangeDecode ν f₂ x v ≠ MvPolynomial.eval x P₂} < M := by
    have h1 := card_lagrangeDecode_ne_le ν hν hrm₂ f₂ x
    have hdist : #{y : Fin n → F | f₂ y ≠ MvPolynomial.eval y P₂} =
        hammingDist f₂ (fun y => MvPolynomial.eval y P₂) := rfl
    rw [hdist] at h1
    calc 10 * #{v | lagrangeDecode ν f₂ x v ≠ MvPolynomial.eval x P₂}
        ≤ 10 * ((n * D + 1) * hammingDist f₂ (fun y => MvPolynomial.eval y P₂)) :=
          Nat.mul_le_mul_left 10 h1
      _ = 10 * (n * D + 1) * hammingDist f₂ (fun y => MvPolynomial.eval y P₂) := by ring
      _ < M := hf₂
  let Bad : Finset ((Fin n → F) × (Fin n → F)) :=
    univ.filter fun p => lagrangeDecode ν f₁ p.1 p.2 = lagrangeDecode ν f₂ p.1 p.2
  have hBad_card : #Bad ≤
      #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} * M +
      (∑ x : Fin n → F, #{v : Fin n → F | lagrangeDecode ν f₁ x v ≠ MvPolynomial.eval x P₁}) +
      (∑ x : Fin n → F, #{v : Fin n → F | lagrangeDecode ν f₂ x v ≠ MvPolynomial.eval x P₂}) := by
    let B0 : Finset ((Fin n → F) × (Fin n → F)) :=
      univ.filter fun p => MvPolynomial.eval p.1 P₁ = MvPolynomial.eval p.1 P₂
    let B1 : Finset ((Fin n → F) × (Fin n → F)) :=
      univ.filter fun p => lagrangeDecode ν f₁ p.1 p.2 ≠ MvPolynomial.eval p.1 P₁
    let B2 : Finset ((Fin n → F) × (Fin n → F)) :=
      univ.filter fun p => lagrangeDecode ν f₂ p.1 p.2 ≠ MvPolynomial.eval p.1 P₂
    have hsub : Bad ⊆ (B0 ∪ B1) ∪ B2 := by
      intro p hp
      simp only [Bad, B0, B1, B2, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
      by_contra! hc
      obtain ⟨⟨h0, h1⟩, h2⟩ := hc
      exact h0 (h1.symm.trans (hp.trans h2))
    have hB0 : #B0 = #{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} * M := by
      have : B0 = (univ.filter fun x : Fin n → F =>
          MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂) ×ˢ (univ : Finset (Fin n → F)) := by
        ext ⟨x, v⟩; simp [B0]
      rw [this, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
    have hB1 : #B1 = ∑ x : Fin n → F,
        #{v : Fin n → F | lagrangeDecode ν f₁ x v ≠ MvPolynomial.eval x P₁} := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simpa [B1] using hp)
        (fun ⟨x₁, v₁⟩ _ ⟨x₂, v₂⟩ _ h => by
          have h1 : x₁ = x₂ := congrArg Sigma.fst h
          subst h1
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj h).2))
        (fun ⟨x, v⟩ h => ⟨(x, v), by simpa [B1] using h, rfl⟩)
    have hB2 : #B2 = ∑ x : Fin n → F,
        #{v : Fin n → F | lagrangeDecode ν f₂ x v ≠ MvPolynomial.eval x P₂} := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simpa [B2] using hp)
        (fun ⟨x₁, v₁⟩ _ ⟨x₂, v₂⟩ _ h => by
          have h1 : x₁ = x₂ := congrArg Sigma.fst h
          subst h1
          exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj h).2))
        (fun ⟨x, v⟩ h => ⟨(x, v), by simpa [B2] using h, rfl⟩)
    calc #Bad ≤ #((B0 ∪ B1) ∪ B2) := card_le_card hsub
      _ ≤ #(B0 ∪ B1) + #B2 := card_union_le _ _
      _ ≤ #B0 + #B1 + #B2 := Nat.add_le_add_right (card_union_le _ _) _
      _ = _ := by rw [hB0, hB1, hB2]
  have h10Bad : 10 * #Bad ≤ 3 * M ^ 2 := by
    have hs1 : 10 * ∑ x : Fin n → F,
        #{v : Fin n → F | lagrangeDecode ν f₁ x v ≠ MvPolynomial.eval x P₁} ≤ M * M := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _x : Fin n → F, M := Finset.sum_le_sum fun x _ => (herr₁ x).le
        _ = M * M := by simp [M, q]
    have hs2 : 10 * ∑ x : Fin n → F,
        #{v : Fin n → F | lagrangeDecode ν f₂ x v ≠ MvPolynomial.eval x P₂} ≤ M * M := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _x : Fin n → F, M := Finset.sum_le_sum fun x _ => (herr₂ x).le
        _ = M * M := by simp [M, q]
    have h0m : 10 * (#{x : Fin n → F | MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂} * M) ≤
        M * M := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right M hzero_le
    have := Nat.mul_le_mul_left 10 hBad_card
    rw [Nat.mul_add, Nat.mul_add] at this
    rw [pow_two]
    omega
  have hpart : #Bad + #{p : (Fin n → F) × (Fin n → F) |
      lagrangeDecode ν f₁ p.1 p.2 ≠ lagrangeDecode ν f₂ p.1 p.2} = M ^ 2 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset ((Fin n → F) × (Fin n → F))))
      (p := fun p => lagrangeDecode ν f₁ p.1 p.2 = lagrangeDecode ν f₂ p.1 p.2)
    simpa only [Bad, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_two]
      using this
  have hM2_pos : 0 < M ^ 2 := pow_pos hM_pos 2
  omega

end RenWilliams

end Cslib.Complexity

