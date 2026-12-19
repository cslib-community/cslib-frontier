/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Neo.PiCCS
public import CslibFrontier.Crypto.Protocols.ZK.Folding

import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# SuperNeo Folding Scheme, End-to-End Composition, and Constant-Norm Accumulation

Formalizes the full SuperNeo folding scheme `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS` of Nguyen & Setty
(CRYPTO 2026), *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over Small Fields*
([NguyenSetty2026], IACR ePrint 2026/242, Sections 2.2, 7.2, and 8), together with canonical
`Cslib.Crypto.Protocols.ZK.FoldingScheme` instantiations for both SuperNeo and Neo SIMD folding
and constant-norm `N`-step accumulator folding.

## Scope

1. **Full interactive SuperNeo reduction & Theorem 3 / Lemma 1 (Section 7.2, pp. 29–30)**:
   - `superNeoInteractiveReduction` composes `piCCSReduction`, `piRLCReduction`, and
     `piDECReduction` directly on `Cslib.Interactive.Reduction` and proves perfect completeness
     (`superNeoInteractiveReduction_complete`, `0` error).
   - **Lemma 1 (`piRLC_comp_piCCS_rok`)** composes `piCCS_strongReduction` (Lemma 7) and
     `piRLC_weakReduction` (Lemma 8) via `strong_weak_composition` (Theorem 12) to prove
     knowledge soundness of `Π_RLC ∘ Π_CCS : CCS(b, L)^K × CE(b, L)^k → CE(B, L)` with concrete
     error `piCCSError + (K + k) / |C_set| + ε_msis` at `ModuleSIS` norm
     `4 * T * (2 * B - 1) ≤ 8 * T * B`.
   - **Theorem 3 (`superNeo_rok`)** composes Lemma 1 with zero-error straight-line `Π_DEC`
     extraction (Theorem 13) via `rok_seq_comp` (Lemma 4) to obtain the end-to-end knowledge
     soundness bound for `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS : CCS(b, L)^K × CE(b, L)^k →
     CE(b, L)^k`.
2. **Canonical `Cslib.Crypto.Protocols.ZK.FoldingScheme` instantiations**:
   - `superNeoEvalFoldingScheme`: two-to-one public-coin RLC folding over `StrongSamplingSet`
     challenges for `CERel S hnF (q / 2 + 1) L`, proving unconditional `FoldingComplete`,
     `FoldingKSpecialSoundness 2`, `FoldingSoundness (1 / |C_set|)` in `ℝ≥0`, and iterated
     `N`-step `accumFold_invariant` and `accumFold_inst_eq_verifierFold`.
   - `neoSIMDFoldingScheme`: two-to-one Neo SIMD folding over `Negacyclic (ZMod q) d` (Section 2.2,
     bridging `neoEmbed` via `neoEmbed_evalMLE_coeff`), proving unconditional `FoldingComplete`,
     `FoldingKSpecialSoundness 2`, and `FoldingSoundness (1 / |C_set|)` in `ℝ≥0`.
3. **Constant-norm `N`-step SuperNeo accumulator folding**:
   - `SuperNeoAccum`, `SuperNeoAccumStep`, `superNeoAccumStep`, `superNeoAccumFold`,
     `superNeoAccumVerifierFold`: models iterated `Π_DEC ∘ Π_RLC ∘ Π_CCS` accumulation across an
     arbitrary list of `N` folding steps, proving that all `k_dec` accumulated `CE` instances
     preserve strict constant norm `< b` (`superNeoAccumFold_invariant`) and exact verifier
     transcript replay (`superNeoAccumFold_verifierReplay`).
4. **Concrete small-field witnesses**:
   - Inline `private example`s over `ZMod 7`, `d = 2` witnessing `piCCSSymbolicResidual_eq_zero_iff`
     (both satisfying and unsatisfying witnesses), `superNeoInteractiveReduction_complete`,
     `superNeo_rok`, `superNeoEvalFoldingScheme`, `neoSIMDFoldingScheme`, and
     `superNeoAccumFold_invariant`.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Sections 2.2, 7.2–7.5, 8.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.ZK Cslib.Interactive
open Cslib.Interactive.Spec Cslib.Probability
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Section 1: Full SuperNeo Reduction `Π_SuperNeo` (Lemma 1 & Theorem 3) -/

section SuperNeoComposition

/-- Norm comparison `4 * T * (2 * B - 1) ≤ 8 * T * B` connecting Appendix B.3's relaxed-binding
`ModuleSIS` norm to Section 8's `8 * T * B` bound. -/
theorem four_mul_T_mul_two_B_sub_one_le (T B : ℕ) : 4 * T * (2 * B - 1) ≤ 8 * T * B := by
  have h1 : 2 * B - 1 ≤ 2 * B := Nat.sub_le _ _
  calc 4 * T * (2 * B - 1) ≤ 4 * T * (2 * B) := Nat.mul_le_mul_left (4 * T) h1
    _ = 8 * T * B := by ring

/-- Protocol specification of the full composed SuperNeo reduction `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘
Π_CCS` ([NguyenSetty2026], Section 7.2, p. 29). -/
abbrev superNeoSpec (q : ℕ) (C K : Type) [CommRing K] (s d t K_inst k_inst k_dec : ℕ)
    (C_set : Finset (Negacyclic (ZMod q) d)) : Spec :=
  piCCSSpec K s d t K_inst k_inst ++
    (piRLCSpec q d C_set (K_inst + k_inst) ++ piDECSpec C K d t k_dec)

/-- **Full SuperNeo interactive reduction `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS`**
([NguyenSetty2026], Section 7.2, p. 29) on `Cslib.Interactive.Reduction`, reducing
`CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{k_dec}`. -/
noncomputable def superNeoInteractiveReduction
    {q s nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) [Nonempty {x // x ∈ C_set}] :
    Reduction OracleSpec.empty OracleSpec.empty
      (superNeoSpec q C K s d t K_inst k_inst k_dec C_set)
      (PiCCSInput q C K s nR_in d t K_inst k_inst)
      (PiCCSWit q nR_in nR_wit d K_inst k_inst)
      (Fin k_dec → CEInstance q C K s nR_in d t)
      (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q) :=
  (piCCSReduction (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst) S hnF b hd).append
    ((piRLCReduction (C := C) (K := K) (s := s) (nR_in := nR_in) (nR_wit := nR_wit) (t := t)
        (ℓ := K_inst + k_inst) C_set).append
      (piDECReduction (K := K) (k_dec := k_dec) S hnF b L))

/-- **Theorem 3 (Perfect completeness of `Π_SuperNeo`)** ([NguyenSetty2026], Section 7.2, p. 29):
for prime `q`, finite extension `K`, base `b ≥ 2`, `d > 0`, and `StrongSamplingSet q d C_set T`
satisfying `(K + k) * T * (b - 1) < b ^ k_dec`, `superNeoInteractiveReduction` is perfectly
complete (`0` error) from `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{k_dec}`. -/
theorem superNeoInteractiveReduction_complete
    {q s nR_in nR_wit d t K_inst k_inst k_dec T b : ℕ} [Fact (Nat.Prime q)]
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 2 ≤ b) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_inst) * T * (b - 1) < b ^ k_dec) :
    (superNeoInteractiveReduction (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst)
        (k_dec := k_dec) S hnF b hd L C_set).Complete World.plain
      (piCCSInputRel (K := K) S hnF b L)
      (fun us zs => ∀ i : Fin k_dec, CERel S hnF b L (us i) (zs i)) 0 := by
  have h1 := piCCS_complete (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst)
    S hnF (by omega : 0 < b) hd L
  have h2 := piRLC_complete (C := C) (K := K) (S := S) (hnF := hnF) (L := L)
    (ℓ := K_inst + k_inst) (b := b) (B := b ^ k_dec) hC hB
  have h3 := piDEC_complete (C := C) (K := K) (S := S) (hnF := hnF) (L := L) (k_dec := k_dec) hb
  have hcomp := h1.append (h2.append h3)
  simpa only [add_zero, superNeoInteractiveReduction] using hcomp

/-- **Lemma 1 (`Π_RLC ∘ Π_CCS` is a knowledge-sound interactive reduction)** ([NguyenSetty2026],
Section 7.2, p. 29): composing the strong reduction `Π_CCS` (Lemma 7) with the weak reduction
`Π_RLC` (Lemma 8) via Strong–Weak Composition (Theorem 12) yields a knowledge-sound reduction from
`CCS(b, L)^K × CE(b, L)^k` to `CE(B, L)` with exact error
`piCCSError K S d K_inst k_inst b + (K_inst + k_inst) / |C_set| + ε_msis` under `ModuleSIS` at
norm bound `4 * T * (2 * B - 1) ≤ 8 * T * B`. -/
theorem piRLC_comp_piCCS_rok
    {In St₂ : Type} {q s κ nR_in nR_wit d t K_inst k_inst T b B : ℕ} [Fact (Nat.Prime q)]
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 0 < b) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (hpt : ∀ x ∈ inDist.support, ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    (ε_msis : ℝ≥0∞)
    (hmsis : ∀ sisAdv : PMF (Fin (nR_in + nR_wit) → Fin d → ℤ),
      sisAdv.toOuterMeasure
        {v | ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * T * (2 * B - 1)) v} ≤ ε_msis) :
    KnowledgeSoundRel inDist
      (fun x w => piCCSInputRel S hnF b (ajtaiCommitLin A) (u x) w)
      (fun _ u₃ w₃ => CERel S hnF B (ajtaiCommitLin A) u₃ w₃)
      (seqRun (piCCSStageRun S b hd u P₁) (fun x u₂ st => piRLCStageRun u₂ (P₂_wit x u₂ st)))
      (piCCSError K S d K_inst k_inst b +
        ((K_inst + k_inst : ℕ) : ℝ≥0∞) / (C_set.card : ℝ≥0∞) + ε_msis) := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have hStrong := piCCS_strongReduction (B' := q / 2 + 1) S hnF hb hd (ajtaiCommitLin A)
    inDist u hpt P₁
  have hpt₂ : ∀ x ∈ inDist.support, ∀ u₂ st₂,
      (some u₂, st₂) ∈ (piCCSStageRun S b hd u P₁ x).support →
      ∀ i, (u₂.insts i).point = u₂.point := fun _ _ _ _ hm =>
    (piCCSStageRun_mem_support_props S b hd u P₁ hm).2.2
  have hWeak := piRLC_weakReduction (B := B) S hnF A hC inDist (piCCSStageRun S b hd u P₁)
    hpt₂ P₂_wit ε_msis hmsis
  exact strong_weak_composition inDist _ _ _ piRLCCommProj
    (piCCSStageRun S b hd u P₁) (fun x u₂ st => piRLCStageRun u₂ (P₂_wit x u₂ st))
    _ _ _ hStrong hWeak

/-- Stage-1+2 transcript runner `Π_RLC ∘ Π_CCS` returning `(some u₃, st₃)` for composition with
`Π_DEC` in Theorem 3 ([NguyenSetty2026], Section 7.2, p. 29). -/
noncomputable def superNeoStage12Run
    {In St₂ St₃ : Type} {q s κ nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_st : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) → PMF St₃) :
    In → PMF (Option (CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t) × Option St₃) :=
  fun x =>
    (piCCSStageRun S b hd u P₁ x).bind fun o₁ =>
      match o₁.1 with
      | none => PMF.pure (none, none)
      | some u₂ =>
        (PMF.uniformOfFintype (Fin (K_inst + k_inst) → {x // x ∈ C_set})).bind fun ρ =>
          (P₂_st x u₂ o₁.2 ρ).map fun st₃ =>
            (some (combineCEInstance (fun i => (ρ i).val) u₂.point u₂.insts), some st₃)

open Classical in
/-- Stage-3 `Π_DEC` execution against a prover outputting `(msg, option zs)`: accepts iff
`piDECAccepts b u₃ msg`, returning `(some (piDECOutputInsts b u₃ msg), ozs)`. -/
noncomputable def piDECStageRun
    {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type} [AddCommGroup C] [CommRing K]
    [Module (Negacyclic (ZMod q) d) C] (b : ℕ)
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin k_dec → CEInstance q C K s nR_in d t) ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  P₃.map fun p =>
    if piDECAccepts (q := q) (d := d) b u₃ p.1 then (some (piDECOutputInsts b u₃ p.1), p.2)
    else (none, none)

open Classical in
/-- Straight-line stage-3 witness extractor for `Π_DEC`: applies `piDECExtract b` whenever
`piDECAccepts b u₃ msg` holds and `P₃` outputs `some zs`. -/
noncomputable def piDECStageExtractor
    {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type} [AddCommGroup C] [CommRing K]
    [Module (Negacyclic (ZMod q) d) C] (b : ℕ)
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  P₃.map fun p =>
    match p.2 with
    | some zs =>
      if piDECAccepts (q := q) (d := d) b u₃ p.1 then
        some (piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
          (C := C) (K := K) (s := s) (nR_in := nR_in) (t := t) b u₃ (p.1, ()) zs)
      else none
    | none => none

/-- Deterministic soundness of `piDECStageExtractor`: every accepted `Π_DEC` output with valid
`CE(b, L)^k` witnesses deterministically reconstructs a valid `CE(b^k, L)` witness (zero error). -/
theorem piDECStageRun_extract_le
    {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 2 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {hnF : (nR_in + nR_wit) * d ≤ 2 ^ s}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    (piDECStageRun (nR_wit := nR_wit) b u₃ P₃).toOuterMeasure
        {o | ∃ us zs, o = (some us, some zs) ∧ ∀ i, CERel S hnF b L (us i) (zs i)} ≤
      ((piDECStageExtractor (nR_wit := nR_wit) b u₃ P₃).map fun ow => (some u₃, ow)).toOuterMeasure
        {o | ∃ u w, o = (some u, some w) ∧ CERel S hnF (b ^ k_dec) L u w} := by
  classical
  have hrbr := piDEC_rbrKnowledgeSound (C := C) (K := K) (S := S) (hnF := hnF) (L := L)
    (k_dec := k_dec) hb
  rcases hrbr with ⟨St, hInit, hStep⟩
  simp only [piDECStageRun, piDECStageExtractor, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.measure_mono ?_
  rintro ⟨msg, ozs⟩ ⟨us, zs, hEq, hzs⟩
  dsimp only at hEq
  by_cases hacc : piDECAccepts (q := q) (d := d) b u₃ msg
  · rw [ite_eq_left hacc] at hEq
    simp only [Prod.mk.injEq, Option.some.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨u₃, piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
      (C := C) (K := K) (s := s) (nR_in := nR_in) (t := t) b u₃ (msg, ()) zs,
      by simp [hacc], ?_⟩
    by_contra hnot
    have hfalse := (hStep u₃).2 msg ((hStep u₃).1 (hInit u₃) msg)
      ⟨piDECOutputInsts b u₃ msg, zs, ?_, hzs, hnot⟩
    · exact hfalse
    · change (if piDECAccepts (q := q) (d := d) b u₃ msg then some (piDECOutputInsts b u₃ msg)
        else none) = some (piDECOutputInsts b u₃ msg)
      exact ite_eq_left hacc
  · rw [ite_eq_right hacc] at hEq
    simp at hEq

/-- **Theorem 3 (Knowledge soundness of full `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS`)**
([NguyenSetty2026], Section 7.2, p. 29): composing `Π_RLC ∘ Π_CCS` (Lemma 1, at `B = b ^ k_dec`)
with `Π_DEC` (Theorem 13, `0` error) via sequential composition `rok_seq_comp` (Lemma 4) yields
knowledge soundness from `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{k_dec}` with exact error
`piCCSError K S d K_inst k_inst b + (K_inst + k_inst) / |C_set| + ε_msis` under `ModuleSIS` at
norm bound `4 * T * (2 * b ^ k_dec - 1) ≤ 8 * T * b ^ k_dec`. -/
theorem superNeo_rok
    {In St₂ St₃ : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec T b : ℕ}
    [Fact (Nat.Prime q)]
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 2 ≤ b) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (hpt : ∀ x ∈ inDist.support, ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_st : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) → PMF St₃)
    (P₃ : In → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t → Option St₃ →
      PMF (PiDECMsg (Fin κ → Negacyclic (ZMod q) d) K d t k_dec ×
        Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)))
    (ε_msis : ℝ≥0∞)
    (hmsis : ∀ sisAdv : PMF (Fin (nR_in + nR_wit) → Fin d → ℤ),
      sisAdv.toOuterMeasure
        {v | ModuleSIS.IsSolution (A.map Negacyclic.coeffs)
          (4 * T * (2 * b ^ k_dec - 1)) v} ≤ ε_msis) :
    KnowledgeSoundRel inDist
      (fun x w => piCCSInputRel S hnF b (ajtaiCommitLin A) (u x) w)
      (fun _ us zs => ∀ i : Fin k_dec, CERel S hnF b (ajtaiCommitLin A) (us i) (zs i))
      (seqRun (superNeoStage12Run S b hd (C_set := C_set) u P₁ P₂_st)
        (fun x u₃ st₃ => piDECStageRun (nR_wit := nR_wit) b u₃ (P₃ x u₃ st₃)))
      (piCCSError K S d K_inst k_inst b +
        ((K_inst + k_inst : ℕ) : ℝ≥0∞) / (C_set.card : ℝ≥0∞) + ε_msis) := by
  have hStage₂ : ∃ E₂ : In → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t →
      Option St₃ → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)),
      validProb inDist
        (seqRun (superNeoStage12Run S b hd (C_set := C_set) u P₁ P₂_st)
          (fun x u₃ st₃ => piDECStageRun (nR_wit := nR_wit) b u₃ (P₃ x u₃ st₃)))
        (fun _ us zs => ∀ i : Fin k_dec, CERel S hnF b (ajtaiCommitLin A) (us i) (zs i)) ≤
      validProb inDist
        (extractOracle (superNeoStage12Run S b hd (C_set := C_set) u P₁ P₂_st) E₂)
        (fun _ u₃ w₃ => CERel S hnF (b ^ k_dec) (ajtaiCommitLin A) u₃ w₃) + 0 := by
    refine ⟨fun x u₃ st₃ => piDECStageExtractor (nR_wit := nR_wit) b u₃ (P₃ x u₃ st₃), ?_⟩
    exact validProb_seqRun_le_extractOracle inDist _ _ _ _ _ 0 fun x _ u₃ st₃ _ =>
      (piDECStageRun_extract_le (S := S) (hnF := hnF) (L := ajtaiCommitLin A) hb u₃
        (P₃ x u₃ st₃)).trans (by simp)
  have hStage₁ : ∀ E₂ : In → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t →
      Option St₃ → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)),
      KnowledgeSoundRel inDist
        (fun x w => piCCSInputRel S hnF b (ajtaiCommitLin A) (u x) w)
        (fun _ u₃ w₃ => CERel S hnF (b ^ k_dec) (ajtaiCommitLin A) u₃ w₃)
        (extractOracle (superNeoStage12Run S b hd (C_set := C_set) u P₁ P₂_st) E₂)
        (piCCSError K S d K_inst k_inst b +
          ((K_inst + k_inst : ℕ) : ℝ≥0∞) / (C_set.card : ℝ≥0∞) + ε_msis) := fun E₂ => by
    let P₂_ind : In →
        PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
        St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
        PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
      fun x u₂ st₂ ρ => (P₂_st x u₂ st₂ ρ).bind fun st₃ =>
        E₂ x (combineCEInstance (fun i => (ρ i).val) u₂.point u₂.insts) (some st₃)
    have hrunEq : extractOracle (superNeoStage12Run S b hd (C_set := C_set) u P₁ P₂_st) E₂ =
        seqRun (piCCSStageRun S b hd u P₁)
          (fun x u₂ st₂ => piRLCStageRun u₂ (P₂_ind x u₂ st₂)) := by
      funext x
      simp only [extractOracle, superNeoStage12Run, seqRun, piRLCStageRun, P₂_ind, PMF.bind_bind]
      congr 1; funext ⟨ou₁, st₂⟩
      cases ou₁ with
      | none => simp
      | some u₂ =>
        simp only [pmf_norm, Function.comp_def]
    rw [hrunEq]
    exact piRLC_comp_piCCS_rok (B := b ^ k_dec) S hnF (by omega : 0 < b) hd A hC inDist u hpt
      P₁ P₂_ind ε_msis hmsis
  have hcomp := rok_seq_comp inDist _ _ _ _ _ _ 0 hStage₂ hStage₁
  simpa only [add_zero] using hcomp

end SuperNeoComposition

/-! ### Section 2: Canonical `ZK.FoldingScheme` Instantiations (SuperNeo & Neo SIMD) -/

section ZKFoldingSchemes

/-- A `CEInstance` pinned to a shared multilinear evaluation point `r : Fin s → K`. -/
abbrev CEInstanceAt (q : ℕ) (C K : Type*) [CommRing K] (s nR_in d t : ℕ) (r : Fin s → K) :=
  {u : CEInstance q C K s nR_in d t // u.point = r}

/-- **SuperNeo two-to-one evaluation folding scheme** on canonical
`Cslib.Crypto.Protocols.ZK.FoldingScheme`: folds two `CEInstanceAt`s sharing point `r` with
public-coin challenge `c ∈ C_set` into `u₁ + c • u₂` over `CERel S hnF (q / 2 + 1) L`. -/
def superNeoEvalFoldingScheme {q s nR_in nR_wit d t : ℕ} {C K : Type} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) (C_set : Finset (Negacyclic (ZMod q) d)) :
    FoldingScheme (CEInstanceAt q C K s nR_in d t r) (Fin ((nR_in + nR_wit) * d) → ZMod q)
      Unit {c : Negacyclic (ZMod q) d // c ∈ C_set} Unit where
  Rel u z := CERel S hnF (q / 2 + 1) L u.val z
  proverMsg _ _ _ _ _ := ()
  foldInstance u₁ u₂ _ c := ⟨combineCEInstance ![1, c.val] r ![u₁.val, u₂.val], rfl⟩
  foldWitness _ _ z₁ z₂ _ c := combineCEWitness ![1, c.val] ![z₁, z₂]
  foldVerify u₁ u₂ _ c u' := u' = ⟨combineCEInstance ![1, c.val] r ![u₁.val, u₂.val], rfl⟩

/-- Every element of `ZMod q` (`q > 0`) has centered absolute value strictly below `q / 2 + 1`. -/
theorem abs_valMinAbs_lt_half_succ {q : ℕ} [NeZero q] (a : ZMod q) :
    |a.valMinAbs| < ((q / 2 + 1 : ℕ) : ℤ) := by
  have hle := ZMod.natAbs_valMinAbs_le a
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.lt_succ_of_le hle

/-- **Completeness of `superNeoEvalFoldingScheme`**: folding any two valid `CE(q / 2 + 1, L)`
instances produces a valid folded instance for every challenge `c ∈ C_set`. -/
theorem superNeoEvalFoldingScheme_complete {q s nR_in nR_wit d t : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) (C_set : Finset (Negacyclic (ZMod q) d)) :
    (superNeoEvalFoldingScheme S hnF L r C_set).FoldingComplete := by
  intro u₁ u₂ z₁ z₂ h₁ h₂ _ c
  refine ⟨rfl, ceRel_linearCombo (b := q / 2 + 1) ![1, c.val] r ![u₁.val, u₂.val] ![z₁, z₂] ?_ ?_
    (fun p => abs_valMinAbs_lt_half_succ _)⟩
  · intro i; fin_cases i <;> [exact u₁.property; exact u₂.property]
  · intro i; fin_cases i <;> [exact h₁; exact h₂]

open Classical in
/-- Deterministic 2-challenge extractor for `superNeoEvalFoldingScheme`: from two transcripts at
distinct `c₀ ≠ c₁ ∈ C_set`, recovers `w₂ = (c₀ - c₁)⁻¹ • (z₀ - z₁)` and `w₁ = z₀ - c₀ • w₂`. -/
noncomputable def superNeoEvalExtract {q s nR_in nR_wit d t T : ℕ}
    {C K : Type} [CommRing K] {r : Fin s → K} {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T)
    (_u₁ _u₂ : CEInstanceAt q C K s nR_in d t r) (_msg : Unit)
    (chals : Fin 2 → {c : Negacyclic (ZMod q) d // c ∈ C_set})
    (resps : Fin 2 → FoldedPair (CEInstanceAt q C K s nR_in d t r)
      (Fin ((nR_in + nR_wit) * d) → ZMod q)) :
    WitnessPair (Fin ((nR_in + nR_wit) * d) → ZMod q) :=
  if hne : (chals 0).val ≠ (chals 1).val then
    let invΔ := unitInv (hC.diff_isUnit (chals 0).val (chals 0).property
      (chals 1).val (chals 1).property hne)
    let w₂Pack := invΔ • (packNegacyclic (resps 0).wit - packNegacyclic (resps 1).wit)
    let w₁Pack := packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack
    ⟨unpackNegacyclic w₁Pack, unpackNegacyclic w₂Pack⟩
  else ⟨0, 0⟩

/-- Inverting a 2-challenge folded `CEInstance` pair `(1, c₀)` and `(1, c₁)` with
`invΔ * (c₀ - c₁) = 1` recovers the second instance `u₂`. -/
theorem combineCEInstance_recover_snd {q s nR_in d t : ℕ} {C K : Type*}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {r : Fin s → K} {c₀ c₁ invΔ : Negacyclic (ZMod q) d}
    (hinvΔ : invΔ * (c₀ - c₁) = 1)
    (u₁ u₂ : CEInstance q C K s nR_in d t) (hu₂ : u₂.point = r) :
    combineCEInstance ![invΔ, -invΔ] r
      ![combineCEInstance ![1, c₀] r ![u₁, u₂], combineCEInstance ![1, c₁] r ![u₁, u₂]] = u₂ := by
  rcases u₂ with ⟨c₂, x₂, pt₂, yf₂, ym₂⟩
  dsimp only at hu₂; subst hu₂
  simp only [combineCEInstance, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, map_one, one_mul, map_neg, neg_smul, smul_add, smul_smul]
  have hΔK : liftNegacyclicHom q d K invΔ *
      (liftNegacyclicHom q d K c₀ - liftNegacyclicHom q d K c₁) = 1 := by
    rw [← map_sub, ← map_mul, hinvΔ, map_one]
  congr 1
  · rw [neg_mul, neg_smul, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg,
      ← sub_smul, ← mul_sub, hinvΔ, one_smul]
  · rw [← unpackNegacyclic_packNegacyclic x₂]
    refine congrArg unpackNegacyclic ?_
    simp only [packNegacyclic_unpackNegacyclic, smul_add, smul_smul]
    rw [← sub_eq_add_neg, add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub, hinvΔ, one_smul]
  · calc liftNegacyclicHom q d K invΔ *
            (u₁.evalFlat + liftNegacyclicHom q d K c₀ * yf₂) +
          -liftNegacyclicHom q d K invΔ *
            (u₁.evalFlat + liftNegacyclicHom q d K c₁ * yf₂)
        = liftNegacyclicHom q d K invΔ *
            (liftNegacyclicHom q d K c₀ - liftNegacyclicHom q d K c₁) * yf₂ := by ring
      _ = yf₂ := by rw [hΔK, one_mul]
  · funext j
    calc liftNegacyclicHom q d K invΔ *
            (u₁.evalMat j + liftNegacyclicHom q d K c₀ * ym₂ j) +
          -liftNegacyclicHom q d K invΔ *
            (u₁.evalMat j + liftNegacyclicHom q d K c₁ * ym₂ j)
        = liftNegacyclicHom q d K invΔ *
            (liftNegacyclicHom q d K c₀ - liftNegacyclicHom q d K c₁) * ym₂ j := by ring
      _ = ym₂ j := by rw [hΔK, one_mul]

/-- Subtracting `c₀ • u₂` from the folded `CEInstance` `(1, c₀) · (u₁, u₂)` recovers `u₁`. -/
theorem combineCEInstance_recover_fst {q s nR_in d t : ℕ} {C K : Type*}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {r : Fin s → K} (c₀ : Negacyclic (ZMod q) d)
    (u₁ u₂ : CEInstance q C K s nR_in d t) (hu₁ : u₁.point = r) :
    combineCEInstance ![1, -c₀] r ![combineCEInstance ![1, c₀] r ![u₁, u₂], u₂] = u₁ := by
  rcases u₁ with ⟨c₁, x₁, pt₁, yf₁, ym₁⟩
  dsimp only at hu₁; subst hu₁
  simp only [combineCEInstance, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, map_one, one_mul, map_neg, neg_smul]
  congr 1
  · rw [add_neg_cancel_right]
  · rw [← unpackNegacyclic_packNegacyclic x₁]
    refine congrArg unpackNegacyclic ?_
    simp only [packNegacyclic_unpackNegacyclic, add_neg_cancel_right]
  · ring
  · funext j; ring

/-- **Unconditional 2-special soundness of `superNeoEvalFoldingScheme`**: over any
`StrongSamplingSet`, `superNeoEvalExtract` recovers valid `CE(q / 2 + 1, L)` witnesses for both
input instances `(u₁, u₂)` from any two accepting transcripts with distinct challenges. -/
theorem superNeoEvalFoldingScheme_specialSoundness {q s nR_in nR_wit d t T : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T) :
    (superNeoEvalFoldingScheme S hnF L r C_set).FoldingKSpecialSoundness 2
      (superNeoEvalExtract (nR_wit := nR_wit) hC) := by
  intro u₁ u₂ _ chals resps hinj hacc
  have hne : (chals 0).val ≠ (chals 1).val := fun h => by
    have := hinj (Subtype.ext h); simp at this
  have h0 : CERel S hnF (q / 2 + 1) L
      (combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val]) (resps 0).wit := by
    have ⟨hv, hr⟩ := hacc 0; rw [hv] at hr; exact hr
  have h1 : CERel S hnF (q / 2 + 1) L
      (combineCEInstance ![1, (chals 1).val] r ![u₁.val, u₂.val]) (resps 1).wit := by
    have ⟨hv, hr⟩ := hacc 1; rw [hv] at hr; exact hr
  let invΔ := unitInv (hC.diff_isUnit (chals 0).val (chals 0).property
    (chals 1).val (chals 1).property hne)
  have hinvΔ : invΔ * ((chals 0).val - (chals 1).val) = 1 := unitInv_mul _
  let w₂Pack := invΔ • (packNegacyclic (resps 0).wit - packNegacyclic (resps 1).wit)
  have hw₂ : CERel S hnF (q / 2 + 1) L u₂.val (unpackNegacyclic w₂Pack) := by
    have hlin := ceRel_linearCombo (b := q / 2 + 1) ![invΔ, -invΔ] r
      ![combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val],
        combineCEInstance ![1, (chals 1).val] r ![u₁.val, u₂.val]]
      ![(resps 0).wit, (resps 1).wit]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> [exact h0; exact h1])
      (fun p => abs_valMinAbs_lt_half_succ _)
    rw [combineCEInstance_recover_snd hinvΔ u₁.val u₂.val u₂.property] at hlin
    have hweq : combineCEWitness ![invΔ, -invΔ] ![(resps 0).wit, (resps 1).wit] =
        unpackNegacyclic w₂Pack := by
      simp [combineCEWitness, w₂Pack, Fin.sum_univ_two, sub_eq_add_neg]
    rwa [hweq] at hlin
  have hw₁ : CERel S hnF (q / 2 + 1) L u₁.val
      (unpackNegacyclic (packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack)) := by
    have hlin := ceRel_linearCombo (b := q / 2 + 1) ![1, -(chals 0).val] r
      ![combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val], u₂.val]
      ![(resps 0).wit, unpackNegacyclic w₂Pack]
      (fun i => by fin_cases i <;> [rfl; exact u₂.property])
      (fun i => by fin_cases i <;> [exact h0; exact hw₂])
      (fun p => abs_valMinAbs_lt_half_succ _)
    rw [combineCEInstance_recover_fst (chals 0).val u₁.val u₂.val u₁.property] at hlin
    have hweq : combineCEWitness ![1, -(chals 0).val] ![(resps 0).wit, unpackNegacyclic w₂Pack] =
        unpackNegacyclic (packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack) := by
      simp only [combineCEWitness, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, packNegacyclic_unpackNegacyclic, neg_smul, sub_eq_add_neg]
    rwa [hweq] at hlin
  dsimp only [superNeoEvalExtract, superNeoEvalFoldingScheme]
  rw [dite_eq_left hne]
  exact ⟨hw₁, hw₂⟩

/-- **Folding soundness of `superNeoEvalFoldingScheme` in `ℝ≥0`**: unconditional error at most
`1 / |C_set|` via `ZK.FoldingScheme.kSpecialSoundness_implies_soundness`. -/
theorem superNeoEvalFoldingScheme_soundness {q s nR_in nR_wit d t T : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) :
    (superNeoEvalFoldingScheme S hnF L r C_set).FoldingSoundness
      ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) := by
  have hs := FoldingScheme.kSpecialSoundness_implies_soundness
    (superNeoEvalFoldingScheme_specialSoundness S hnF L r hC)
  simpa [Fintype.card_coe] using hs

/-- Iterated `N`-step accumulator-folding completeness and verifier replay for
`superNeoEvalFoldingScheme`. -/
theorem superNeoEvalFoldingScheme_accumFold {q s nR_in nR_wit d t : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) (C_set : Finset (Negacyclic (ZMod q) d))
    (acc : Accumulator (CEInstanceAt q C K s nR_in d t r) (Fin ((nR_in + nR_wit) * d) → ZMod q))
    (steps : List (AccumStep (CEInstanceAt q C K s nR_in d t r)
      (Fin ((nR_in + nR_wit) * d) → ZMod q) {c : Negacyclic (ZMod q) d // c ∈ C_set} Unit))
    (hacc : CERel S hnF (q / 2 + 1) L acc.inst.val acc.wit)
    (hsteps : ∀ st ∈ steps, CERel S hnF (q / 2 + 1) L st.inst.val st.wit) :
    let F := superNeoEvalFoldingScheme S hnF L r C_set
    CERel S hnF (q / 2 + 1) L (F.accumFold acc steps).inst.val (F.accumFold acc steps).wit ∧
      F.accumVerifierAccepts acc.inst (F.accumProverTranscript acc steps) ∧
      (F.accumFold acc steps).inst =
        F.accumVerifierFold acc.inst (F.accumProverTranscript acc steps) := by
  intro F
  obtain ⟨hrel, hver⟩ := FoldingScheme.accumFold_invariant
    (superNeoEvalFoldingScheme_complete S hnF L r C_set) acc steps hacc hsteps
  exact ⟨hrel, hver, F.accumFold_inst_eq_verifierFold acc steps⟩

/-- Neo SIMD linear evaluation map `w ↦ ∑_x eq(r, x) · (M_x · w)` over `Negacyclic (ZMod q) d`
([NguyenSetty2026], Section 2.2, p. 14). -/
def neoSIMDEval {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (w : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  ∑ x : Fin s → Bool,
    algebraMap (ZMod q) (Negacyclic (ZMod q) d) (indicatorWeight r x) *
      ∑ j : Fin n, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (M x j) * w j

/-- Additivity of `neoSIMDEval`. -/
@[simp, scoped grind =]
theorem neoSIMDEval_add {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (w₁ w₂ : Fin n → Negacyclic (ZMod q) d) :
    neoSIMDEval M r (w₁ + w₂) = neoSIMDEval M r w₁ + neoSIMDEval M r w₂ := by
  simp only [neoSIMDEval, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_add _ _ _)

/-- Scalar-linearity of `neoSIMDEval` over `Negacyclic (ZMod q) d`. -/
@[simp, scoped grind =]
theorem neoSIMDEval_smul {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (c : Negacyclic (ZMod q) d) (w : Fin n → Negacyclic (ZMod q) d) :
    neoSIMDEval M r (c • w) = c * neoSIMDEval M r w := by
  simp only [neoSIMDEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Committed Neo SIMD evaluation instance at point `r : Fin s → ZMod q` ([NguyenSetty2026],
Section 2.2, p. 14). -/
@[ext] structure NeoSIMDInstance (q d t : ℕ) (C : Type*) where
  /-- Ring-module commitment `L(w)`. -/
  comm : C
  /-- Claimed matrix-vector multilinear evaluations over `Negacyclic (ZMod q) d`. -/
  eval : Fin t → Negacyclic (ZMod q) d

/-- Neo SIMD committed evaluation relation: `u.comm = L w` and
`u.eval j = neoSIMDEval (M j) r w`. -/
def NeoSIMDRel {q s n d t : ℕ} {C : Type*} [AddCommGroup C] [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : NeoSIMDInstance q d t C) (w : Fin n → Negacyclic (ZMod q) d) : Prop :=
  u.comm = L w ∧ ∀ j : Fin t, u.eval j = neoSIMDEval (M j) r w

/-- **Neo parallel witness embedding into `NeoSIMDRel`** ([NguyenSetty2026], Section 2.2, p. 14):
packing `d` field witness vectors `zs : Fin d → Fin n → ZMod q` via `neoEmbed` produces a valid
`NeoSIMDRel` witness whose `ℓ`-th evaluation coefficient equals `(M_j · zs ℓ)~(r)`. -/
theorem neoSIMDRel_neoEmbed {q s n d t : ℕ} {C : Type*} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (zs : Fin d → Fin n → ZMod q) :
    let u : NeoSIMDInstance q d t C :=
      ⟨L (neoEmbed zs), fun j => neoSIMDEval (M j) r (neoEmbed zs)⟩
    NeoSIMDRel M r L u (neoEmbed zs) ∧
      ∀ j ℓ, (u.eval j).coeffs ℓ =
        MvPolynomial.eval r (multilinearExtension (ccsMatVec (M j) (zs ℓ))) :=
  ⟨⟨rfl, fun _ => rfl⟩, fun j ℓ => neoEmbed_evalMLE_coeff (M j) zs r ℓ⟩

/-- **Neo SIMD two-to-one folding scheme** on canonical `Cslib.Crypto.Protocols.ZK.FoldingScheme`
([NguyenSetty2026], Section 2.2, p. 14). -/
def neoSIMDFoldingScheme {q s n d t : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) :
    FoldingScheme (NeoSIMDInstance q d t C) (Fin n → Negacyclic (ZMod q) d)
      Unit {c : Negacyclic (ZMod q) d // c ∈ C_set} Unit where
  Rel := NeoSIMDRel M r L
  proverMsg _ _ _ _ _ := ()
  foldInstance u₁ u₂ _ c := ⟨u₁.comm + c.val • u₂.comm, fun j => u₁.eval j + c.val * u₂.eval j⟩
  foldWitness _ _ w₁ w₂ _ c := w₁ + c.val • w₂
  foldVerify u₁ u₂ _ c u' :=
    u' = ⟨u₁.comm + c.val • u₂.comm, fun j => u₁.eval j + c.val * u₂.eval j⟩

/-- **Completeness of `neoSIMDFoldingScheme`**. -/
theorem neoSIMDFoldingScheme_complete {q s n d t : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) :
    (neoSIMDFoldingScheme M r L C_set).FoldingComplete := by
  intro u₁ u₂ w₁ w₂ ⟨hc₁, he₁⟩ ⟨hc₂, he₂⟩ _ c
  refine ⟨rfl, ?_, fun j => ?_⟩
  · simp only [neoSIMDFoldingScheme, map_add, map_smul, hc₁, hc₂]
  · simp only [neoSIMDFoldingScheme, neoSIMDEval_add, neoSIMDEval_smul, he₁ j, he₂ j]

open Classical in
/-- Deterministic 2-challenge extractor for `neoSIMDFoldingScheme`. -/
noncomputable def neoSIMDExtract {q n d t T : ℕ} {C : Type}
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (_u₁ _u₂ : NeoSIMDInstance q d t C) (_msg : Unit)
    (chals : Fin 2 → {c : Negacyclic (ZMod q) d // c ∈ C_set})
    (resps : Fin 2 → FoldedPair (NeoSIMDInstance q d t C) (Fin n → Negacyclic (ZMod q) d)) :
    WitnessPair (Fin n → Negacyclic (ZMod q) d) :=
  if hne : (chals 0).val ≠ (chals 1).val then
    let invΔ := unitInv (hC.diff_isUnit (chals 0).val (chals 0).property
      (chals 1).val (chals 1).property hne)
    let w₂ := invΔ • ((resps 0).wit - (resps 1).wit)
    ⟨(resps 0).wit - (chals 0).val • w₂, w₂⟩
  else ⟨0, 0⟩

/-- **Unconditional 2-special soundness of `neoSIMDFoldingScheme`**. -/
theorem neoSIMDFoldingScheme_specialSoundness {q s n d t T : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T) :
    (neoSIMDFoldingScheme M r L C_set).FoldingKSpecialSoundness 2
      (neoSIMDExtract (n := n) hC) := by
  intro u₁ u₂ _ chals resps hinj hacc
  have hne : (chals 0).val ≠ (chals 1).val := fun h => by
    have := hinj (Subtype.ext h); simp at this
  have h0 : NeoSIMDRel M r L ⟨u₁.comm + (chals 0).val • u₂.comm,
      fun j => u₁.eval j + (chals 0).val * u₂.eval j⟩ (resps 0).wit := by
    have ⟨hv, hr⟩ := hacc 0; rw [hv] at hr; exact hr
  have h1 : NeoSIMDRel M r L ⟨u₁.comm + (chals 1).val • u₂.comm,
      fun j => u₁.eval j + (chals 1).val * u₂.eval j⟩ (resps 1).wit := by
    have ⟨hv, hr⟩ := hacc 1; rw [hv] at hr; exact hr
  let invΔ := unitInv (hC.diff_isUnit (chals 0).val (chals 0).property
    (chals 1).val (chals 1).property hne)
  have hinvΔ : invΔ * ((chals 0).val - (chals 1).val) = 1 := unitInv_mul _
  let w₂ := invΔ • ((resps 0).wit - (resps 1).wit)
  have hw₂ : NeoSIMDRel M r L u₂ w₂ := by
    refine ⟨?_, fun j => ?_⟩
    · simp only [w₂, map_smul, map_sub, ← h0.1, ← h1.1, add_sub_add_left_eq_sub, ← sub_smul,
        smul_smul, hinvΔ, one_smul]
    · simp only [w₂, neoSIMDEval_smul, sub_eq_add_neg, neoSIMDEval_add]
      have hneg : neoSIMDEval (M j) r (-(resps 1).wit) = -neoSIMDEval (M j) r (resps 1).wit := by
        simpa using neoSIMDEval_smul (M j) r (-1) (resps 1).wit
      rw [hneg, ← h0.2 j, ← h1.2 j]
      calc u₂.eval j = (invΔ * ((chals 0).val - (chals 1).val)) * u₂.eval j := by
            rw [hinvΔ, one_mul]
        _ = invΔ * (u₁.eval j + (chals 0).val * u₂.eval j +
              -(u₁.eval j + (chals 1).val * u₂.eval j)) := by ring
  have hw₁ : NeoSIMDRel M r L u₁ ((resps 0).wit - (chals 0).val • w₂) := by
    refine ⟨?_, fun j => ?_⟩
    · simp only [map_sub, map_smul, ← h0.1, ← hw₂.1, add_sub_cancel_right]
    · rw [sub_eq_add_neg, neoSIMDEval_add]
      have hneg : neoSIMDEval (M j) r (-((chals 0).val • w₂)) =
          -((chals 0).val * neoSIMDEval (M j) r w₂) := by
        simpa [neg_smul] using neoSIMDEval_smul (M j) r (-(chals 0).val) w₂
      rw [hneg, ← h0.2 j, ← hw₂.2 j]
      ring
  dsimp only [neoSIMDExtract, neoSIMDFoldingScheme]
  rw [dite_eq_left hne]
  exact ⟨hw₁, hw₂⟩

/-- **Folding soundness of `neoSIMDFoldingScheme` in `ℝ≥0`**: unconditional error `1 / |C_set|`. -/
theorem neoSIMDFoldingScheme_soundness {q s n d t T : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) :
    (neoSIMDFoldingScheme M r L C_set).FoldingSoundness ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) := by
  have hs := FoldingScheme.kSpecialSoundness_implies_soundness
    (neoSIMDFoldingScheme_specialSoundness M r L hC)
  simpa [Fintype.card_coe] using hs

end ZKFoldingSchemes

/-! ### Section 3: Constant-Norm `N`-Step SuperNeo Accumulator Folding -/

section ConstantNormAccumulator

/-- Running SuperNeo accumulator holding `k_dec` `CE` instances sharing evaluation point `point`
together with their norm-bounded witnesses (`< b`). -/
structure SuperNeoAccum (q : ℕ) (C K : Type) [CommRing K] (s nR_in nR_wit d t k_dec : ℕ) where
  /-- Shared multilinear evaluation point `r ∈ K^s`. -/
  point : Fin s → K
  /-- Accumulated `CE` instances `u_1, …, u_{k_dec}`. -/
  insts : Fin k_dec → CEInstance q C K s nR_in d t
  /-- Corresponding witness vectors `z_1, …, z_{k_dec}`. -/
  wits : Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q

/-- One prover step in iterated constant-norm SuperNeo accumulation (`Π_DEC ∘ Π_RLC ∘ Π_CCS`):
folds `K_inst` fresh `CCS` instances/witnesses into the running `k_dec`-slot accumulator. -/
structure SuperNeoAccumStep (q : ℕ) (C K : Type) [CommRing K]
    (s nR_in nR_wit d t K_inst k_dec : ℕ) (C_set : Finset (Negacyclic (ZMod q) d)) where
  /-- Fresh CCS instances folded in this step. -/
  ccsInsts : Fin K_inst → CCSInstance q C nR_in d
  /-- Fresh CCS witness suffixes. -/
  ccsWits : Fin K_inst → Fin (nR_wit * d) → ZMod q
  /-- Sumcheck evaluation point `r' ∈ K^s` sampled by `Π_CCS`. -/
  evalPoint : Fin s → K
  /-- RLC challenge vector `ρ ∈ C_set^{K_inst + k_dec}` sampled by `Π_RLC`. -/
  rlcChal : Fin (K_inst + k_dec) → {c : Negacyclic (ZMod q) d // c ∈ C_set}

/-- Verifier-visible transcript of one SuperNeo accumulation step. -/
structure SuperNeoVerifierStep (q : ℕ) (C K : Type) [CommRing K]
    (s nR_in d t K_inst k_dec : ℕ) (C_set : Finset (Negacyclic (ZMod q) d)) where
  /-- Fresh CCS instances folded in this step. -/
  ccsInsts : Fin K_inst → CCSInstance q C nR_in d
  /-- Sumcheck evaluation point `r' ∈ K^s`. -/
  evalPoint : Fin s → K
  /-- Step-3 `Π_CCS` evaluation claims at `r'`. -/
  evalMsg : PiCCSEvalMsg K d t (K_inst + k_dec)
  /-- RLC challenge vector `ρ`. -/
  rlcChal : Fin (K_inst + k_dec) → {c : Negacyclic (ZMod q) d // c ∈ C_set}
  /-- `Π_DEC` digit commitment and evaluation message. -/
  decMsg : PiDECMsg C K d t k_dec

/-- Honest `Π_DEC` prover message for a base-`b` decomposed witness vector `z`. -/
noncomputable def piDECHonestMsg {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r' : Fin s → K) (z : Fin ((nR_in + nR_wit) * d) → ZMod q) :
    PiDECMsg C K d t k_dec :=
  let zs := splitZModVec b k_dec z
  { comm := fun i => L (packNegacyclic (zs i))
    evalFlat := fun i =>
      negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF) (packNegacyclic (zs i))) r'
    evalMat := fun i j =>
      negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic (zs i))) r' }

/-- Single constant-norm SuperNeo accumulator step (`Π_DEC ∘ Π_RLC ∘ Π_CCS`). -/
noncomputable def superNeoAccumStep {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)}
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (st : SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec :=
  let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
  let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
  let zsFull := piCCSFullWits uIn wIn
  let uMid := piCCSOutputInst uIn st.evalPoint (piCCSHonestEvalMsg S hnF zsFull st.evalPoint)
  let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
  let uComb := combineCEInstance ρ st.evalPoint uMid.insts
  let zComb := combineCEWitness ρ zsFull
  let decMsg := piDECHonestMsg (k_dec := k_dec) S hnF b L st.evalPoint zComb
  ⟨st.evalPoint, piDECOutputInsts b uComb decMsg, splitZModVec b k_dec zComb⟩

/-- Iterated `N`-step constant-norm SuperNeo accumulator folding. -/
noncomputable def superNeoAccumFold {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec →
    List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) →
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec
  | acc, [] => acc
  | acc, st :: rest =>
    superNeoAccumFold S hnF b L (superNeoAccumStep S hnF b L acc st) rest

/-- Verifier-visible transcript produced by `superNeoAccumFold`. -/
noncomputable def superNeoAccumTranscript {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec →
    List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) →
    List (SuperNeoVerifierStep q C K s nR_in d t K_inst k_dec C_set)
  | _, [] => []
  | acc, st :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
    let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
    let zsFull := piCCSFullWits uIn wIn
    let evalMsg := piCCSHonestEvalMsg S hnF zsFull st.evalPoint
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
    let zComb := combineCEWitness ρ zsFull
    let decMsg := piDECHonestMsg (k_dec := k_dec) S hnF b L st.evalPoint zComb
    ⟨st.ccsInsts, st.evalPoint, evalMsg, st.rlcChal, decMsg⟩ ::
      superNeoAccumTranscript S hnF b L (superNeoAccumStep S hnF b L acc st) rest

/-- Verifier-only `N`-step SuperNeo accumulator replay over a transcript list. -/
def superNeoAccumVerifierFold {q s nR_in d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (b : ℕ) {C_set : Finset (Negacyclic (ZMod q) d)} :
    (Fin s → K) → (Fin k_dec → CEInstance q C K s nR_in d t) →
    List (SuperNeoVerifierStep q C K s nR_in d t K_inst k_dec C_set) →
    (Fin s → K) × (Fin k_dec → CEInstance q C K s nR_in d t)
  | pt, insts, [] => (pt, insts)
  | pt, insts, vt :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨vt.ccsInsts, pt, insts⟩
    let uMid := piCCSOutputInst uIn vt.evalPoint vt.evalMsg
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (vt.rlcChal i).val
    let uComb := combineCEInstance ρ vt.evalPoint uMid.insts
    superNeoAccumVerifierFold b vt.evalPoint (piDECOutputInsts b uComb vt.decMsg) rest

/-- **Single-step constant-norm invariant**: one step of `Π_DEC ∘ Π_RLC ∘ Π_CCS` preserves strict
norm `< b` on all `k_dec` accumulated `CE(b, L)` instances whenever
`(K_inst + k_dec) * T * (b - 1) < b ^ k_dec` and `2 ≤ b`. -/
theorem superNeoAccumStep_invariant {q s nR_in nR_wit d t K_inst k_dec T b : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 2 ≤ b)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_dec) * T * (b - 1) < b ^ k_dec)
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (st : SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set)
    (hpt : ∀ i, (acc.insts i).point = acc.point)
    (hacc : ∀ i, CERel S hnF b L (acc.insts i) (acc.wits i))
    (hst : ∀ i, CCSRel S b L (st.ccsInsts i) (st.ccsWits i)) :
    let acc' := superNeoAccumStep S hnF b L acc st
    (∀ i, (acc'.insts i).point = acc'.point) ∧
      ∀ i, CERel S hnF b L (acc'.insts i) (acc'.wits i) := by
  let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
  let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
  have hmid := piCCSOutputInst_rel_of_inputRel (S := S) (hnF := hnF) (b := b) (L := L)
    (u := uIn) (w := wIn) ⟨hpt, hst, hacc⟩ st.evalPoint
  let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
  have hcomb : CERel S hnF (b ^ k_dec) L
      (combineCEInstance ρ st.evalPoint
        (piCCSOutputInst uIn st.evalPoint
          (piCCSHonestEvalMsg S hnF (piCCSFullWits uIn wIn) st.evalPoint)).insts)
      (combineCEWitness ρ (piCCSFullWits uIn wIn)) :=
    ceRel_linearCombo ρ st.evalPoint _ _ hmid.1 hmid.2
      (combineCEWitness_norm_lt_of_strongSamplingSet hC ρ (fun i => (st.rlcChal i).property)
        (piCCSFullWits uIn wIn) (fun i p => (hmid.2 i).norm_lt p) hB)
  refine ⟨fun _ => rfl, fun i => ?_⟩
  refine
    { comm_eq := rfl
      pubIn_eq := ?_
      norm_lt := fun p => valMinAbs_splitZModVec_lt (by omega : 1 ≤ b) _ i p
      evalFlat_eq := rfl
      evalMat_eq := fun _ => rfl }
  funext j; ext ℓ
  have hcoord : (combineCEInstance ρ st.evalPoint
        (piCCSOutputInst uIn st.evalPoint
          (piCCSHonestEvalMsg S hnF (piCCSFullWits uIn wIn) st.evalPoint)).insts).pubIn
        (finProdFinEquiv (j, ℓ)) =
      (combineCEWitness ρ (piCCSFullWits uIn wIn))
        (finProdFinEquiv (Fin.castAdd nR_wit j, ℓ)) := by
    have hj := congrArg (fun f => (f j).coeffs ℓ) hcomb.pubIn_eq
    simpa [packNegacyclic, projInLin, unflattenPolyVec] using hj
  dsimp only [superNeoAccumStep, piDECOutputInsts, packNegacyclic, projInLin, LinearMap.coe_mk,
    AddHom.coe_mk, Negacyclic.coeffs_ofCoeffs, unflattenPolyVec, splitZModVec]
  rw [hcoord]

/-- **Constant-norm `N`-step SuperNeo accumulator invariant**: starting from any valid `CE(b, L)`
accumulator and folding an arbitrary finite list of `N = steps.length` valid `CCS(b, L)` steps
preserves strict constant norm `< b` across all `k_dec` accumulated slots with zero norm growth. -/
theorem superNeoAccumFold_invariant {q s nR_in nR_wit d t K_inst k_dec T b : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 2 ≤ b)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_dec) * T * (b - 1) < b ^ k_dec)
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (steps : List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set))
    (hpt : ∀ i, (acc.insts i).point = acc.point)
    (hacc : ∀ i, CERel S hnF b L (acc.insts i) (acc.wits i))
    (hsteps : ∀ st ∈ steps, ∀ i, CCSRel S b L (st.ccsInsts i) (st.ccsWits i)) :
    let acc' := superNeoAccumFold S hnF b L acc steps
    (∀ i, (acc'.insts i).point = acc'.point) ∧
      ∀ i, CERel S hnF b L (acc'.insts i) (acc'.wits i) := by
  induction steps generalizing acc with
  | nil => exact ⟨hpt, hacc⟩
  | cons st rest ih =>
    obtain ⟨hpt₁, hacc₁⟩ := superNeoAccumStep_invariant S hnF hb L hC hB acc st hpt hacc
      (hsteps st List.mem_cons_self)
    exact ih (superNeoAccumStep S hnF b L acc st) hpt₁ hacc₁
      (fun s hs => hsteps s (List.mem_cons_of_mem st hs))

/-- **Verifier transcript replay equivalence for `superNeoAccumFold`**: the prover's final
`(point, insts)` equals `superNeoAccumVerifierFold` replayed over `superNeoAccumTranscript`. -/
theorem superNeoAccumFold_verifierReplay {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)}
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (steps : List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set)) :
    let acc' := superNeoAccumFold S hnF b L acc steps
    (acc'.point, acc'.insts) =
      superNeoAccumVerifierFold b acc.point acc.insts
        (superNeoAccumTranscript S hnF b L acc steps) := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    simpa only [superNeoAccumFold, superNeoAccumTranscript, superNeoAccumVerifierFold,
      superNeoAccumStep] using ih (superNeoAccumStep S hnF b L acc st)

end ConstantNormAccumulator

/-! ### Section 4: Concrete Small-Field Non-Vacuity Witnesses -/

section ConcreteWitnesses

-- Concrete strong sampling set `{0, 1}` over `Negacyclic (ZMod 7) 2` with expansion factor `T = 1`,
-- witnessing `piCCSSymbolicResidual_eq_zero_iff` (both sat and unsat witnesses),
-- `superNeoInteractiveReduction_complete`, `superNeoEvalFoldingScheme`, `neoSIMDFoldingScheme`,
-- and 2-step constant-norm `superNeoAccumFold_invariant`.
private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let C_set : Finset (Negacyclic (ZMod 7) 2) := {0, 1}
    letI : Nonempty {x // x ∈ C_set} := ⟨⟨0, by simp [C_set]⟩⟩
    let S : CCSStructure (ZMod 7) 1 ((1 + 0) * 2) 1 :=
      { M := fun _ _ _ => 0, f := MvPolynomial.X 0 }
    let hnF : (1 + 0) * 2 ≤ 2 ^ 1 := by decide
    let L : (Fin (1 + 0) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
        (Fin 1 → Negacyclic (ZMod 7) 2) := LinearMap.id
    let L_simd : (Fin ((1 + 0) * 2) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
        (Fin 2 → Negacyclic (ZMod 7) 2) := LinearMap.id
    let r : Fin 1 → ZMod 7 := fun _ => 0
    let z0 : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 0
    let zBad : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 2
    let uCCS : CCSInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) 1 2 := ⟨0, z0⟩
    let uCE : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 :=
      ⟨0, z0, r, 0, fun _ => 0⟩
    let uIn : PiCCSInput 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 1 1 :=
      ⟨fun _ => uCCS, r, fun _ => uCE⟩
    StrongSamplingSet 7 2 C_set 1 ∧
      piCCSSymbolicResidual S hnF 2 uIn (fun _ => z0) = 0 ∧
      piCCSSymbolicResidual S hnF 2 uIn (fun _ => zBad) ≠ 0 ∧
      (superNeoEvalFoldingScheme S hnF L r C_set).FoldingComplete ∧
      (superNeoEvalFoldingScheme S hnF L r C_set).FoldingSoundness
        ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) ∧
      (neoSIMDFoldingScheme S.M r L_simd C_set).FoldingComplete ∧
      (neoSIMDFoldingScheme S.M r L_simd C_set).FoldingSoundness
        ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C_set : Finset (Negacyclic (ZMod 7) 2) := {0, 1}
  have : Nonempty {x // x ∈ C_set} := ⟨⟨0, by simp [C_set]⟩⟩
  let S : CCSStructure (ZMod 7) 1 ((1 + 0) * 2) 1 :=
    { M := fun _ _ _ => 0, f := MvPolynomial.X 0 }
  let hnF : (1 + 0) * 2 ≤ 2 ^ 1 := by decide
  let L : (Fin (1 + 0) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
      (Fin 1 → Negacyclic (ZMod 7) 2) := LinearMap.id
  let L_simd : (Fin ((1 + 0) * 2) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
      (Fin 2 → Negacyclic (ZMod 7) 2) := LinearMap.id
  let r : Fin 1 → ZMod 7 := fun _ => 0
  let z0 : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 0
  let zBad : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 2
  let uCCS : CCSInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) 1 2 := ⟨0, z0⟩
  let uCE : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 :=
    ⟨0, z0, r, 0, fun _ => 0⟩
  let uIn : PiCCSInput 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 1 1 :=
    ⟨fun _ => uCCS, r, fun _ => uCE⟩
  have hC : StrongSamplingSet 7 2 C_set 1 := by
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne => ?_, fun c hc v β hv i => ?_⟩
    · simp only [C_set, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hne
      · simp
      · simp
      · exact absurd rfl hne
    · simp only [C_set, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp
      · simpa using hv i
  have hpack0 : packNegacyclic z0 = (0 : Fin 1 → Negacyclic (ZMod 7) 2) := by
    ext j ℓ; simp [z0, packNegacyclic, unflattenPolyVec]
  have hsat : piCCSSymbolicResidual S hnF 2 uIn (fun _ => z0) = 0 := by
    rw [piCCSSymbolicResidual_eq_zero_iff S hnF (by omega : 0 < 2) uIn (fun _ => z0)]
    refine ⟨fun _ _ => by simp [S, ccsMatVec], fun _ _ => by simp [z0],
      fun _ => by ext ℓ; simp [uIn, uCE, hpack0, negacyclicEvalMLE_coeffs, negacyclicMatEval,
        multilinearExtension],
      fun _ _ => by ext ℓ; simp [uIn, uCE, hpack0, S, negacyclicEvalMLE_coeffs, negacyclicMatEval,
        multilinearExtension]⟩
  have hunsat : piCCSSymbolicResidual S hnF 2 uIn (fun _ => zBad) ≠ 0 := by
    intro h0
    have hnorm := ((piCCSSymbolicResidual_eq_zero_iff S hnF (by omega : 0 < 2)
      uIn (fun _ => zBad)).mp h0).2.1 0 0
    have hval : (2 : ZMod 7).valMinAbs = 2 := rfl
    simp [zBad, hval] at hnorm
  exact ⟨hC, hsat, hunsat,
    superNeoEvalFoldingScheme_complete S hnF L r C_set,
    superNeoEvalFoldingScheme_soundness S hnF L r hC,
    neoSIMDFoldingScheme_complete S.M r L_simd C_set,
    neoSIMDFoldingScheme_soundness S.M r L_simd hC⟩

-- Concrete non-vacuity check for `superNeoInteractiveReduction_complete`,
-- `superNeoAccumFold_invariant` (2 steps preserving strict constant norm `< 2`), and
-- `superNeoAccumFold_verifierReplay` over `ZMod 7`, `d = 2`, `b = 2`, `k_dec = 2`, `K_inst = 1`.
private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let C_set : Finset (Negacyclic (ZMod 7) 2) := {0, 1}
    let S : CCSStructure (ZMod 7) 1 ((1 + 0) * 2) 1 :=
      { M := fun _ _ _ => 0, f := MvPolynomial.X 0 }
    let hnF : (1 + 0) * 2 ≤ 2 ^ 1 := by decide
    let L : (Fin (1 + 0) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
        (Fin 1 → Negacyclic (ZMod 7) 2) := LinearMap.id
    let r : Fin 1 → ZMod 7 := fun _ => 0
    let z0 : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 0
    let uCCS : CCSInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) 1 2 := ⟨0, z0⟩
    let uCE : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 :=
      ⟨0, z0, r, 0, fun _ => 0⟩
    let acc : SuperNeoAccum 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 0 2 1 2 :=
      ⟨r, fun _ => uCE, fun _ => z0⟩
    let c0 : {c : Negacyclic (ZMod 7) 2 // c ∈ C_set} := ⟨1, by simp [C_set]⟩
    let st : SuperNeoAccumStep 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 0 2 1 1 2 C_set :=
      ⟨fun _ => uCCS, fun _ => Fin.elim0, r, fun _ => c0⟩
    let acc2 := superNeoAccumFold S hnF 2 L acc [st, st]
    (∀ i, CERel S hnF 2 L (acc2.insts i) (acc2.wits i)) ∧
      (acc2.point, acc2.insts) =
        superNeoAccumVerifierFold 2 acc.point acc.insts
          (superNeoAccumTranscript S hnF 2 L acc [st, st]) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C_set : Finset (Negacyclic (ZMod 7) 2) := {0, 1}
  let S : CCSStructure (ZMod 7) 1 ((1 + 0) * 2) 1 :=
    { M := fun _ _ _ => 0, f := MvPolynomial.X 0 }
  let hnF : (1 + 0) * 2 ≤ 2 ^ 1 := by decide
  let L : (Fin (1 + 0) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
      (Fin 1 → Negacyclic (ZMod 7) 2) := LinearMap.id
  let r : Fin 1 → ZMod 7 := fun _ => 0
  let z0 : Fin ((1 + 0) * 2) → ZMod 7 := fun _ => 0
  let uCCS : CCSInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) 1 2 := ⟨0, z0⟩
  let uCE : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 2 1 :=
    ⟨0, z0, r, 0, fun _ => 0⟩
  let acc : SuperNeoAccum 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 0 2 1 2 :=
    ⟨r, fun _ => uCE, fun _ => z0⟩
  let c0 : {c : Negacyclic (ZMod 7) 2 // c ∈ C_set} := ⟨1, by simp [C_set]⟩
  let st : SuperNeoAccumStep 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 1 1 0 2 1 1 2 C_set :=
    ⟨fun _ => uCCS, fun _ => Fin.elim0, r, fun _ => c0⟩
  have hC : StrongSamplingSet 7 2 C_set 1 := by
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne => ?_, fun c hc v β hv i => ?_⟩
    · simp only [C_set, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> simp_all
    · simp only [C_set, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp
      · simpa using hv i
  have hpack0 : packNegacyclic z0 = (0 : Fin 1 → Negacyclic (ZMod 7) 2) := by
    ext j ℓ
    simp [z0, packNegacyclic, unflattenPolyVec]
  have hacc : ∀ i, CERel S hnF 2 L (acc.insts i) (acc.wits i) := fun _ =>
    { comm_eq := by
        ext j ℓ
        simp [acc, uCE, z0, L, packNegacyclic, unflattenPolyVec]
      pubIn_eq := by
        ext j ℓ
        simp [acc, uCE, z0, packNegacyclic, projInLin, unflattenPolyVec]
      norm_lt := fun _ => by simp [acc, z0]
      evalFlat_eq := by
        ext ℓ
        simp [acc, uCE, hpack0, negacyclicEvalMLE_coeffs, negacyclicMatEval,
          multilinearExtension]
      evalMat_eq := fun _ => by
        ext ℓ
        simp [acc, uCE, hpack0, S, negacyclicEvalMLE_coeffs, negacyclicMatEval,
          multilinearExtension] }
  have hass : assembleWitness z0 (Fin.elim0 : Fin (0 * 2) → ZMod 7) = z0 := by
    funext p
    unfold assembleWitness
    have hp : finCongr (Nat.add_mul 1 0 2) p = Fin.castAdd (0 * 2) ⟨p.val, p.isLt⟩ := Fin.ext rfl
    rw [hp, Fin.append_left]
  have hccs : CCSRel S 2 L uCCS Fin.elim0 :=
    { comm_eq := by
        change (0 : Fin 1 → Negacyclic (ZMod 7) 2) = L (packNegacyclic (assembleWitness z0 _))
        rw [hass]
        ext j ℓ
        simp [z0, L, packNegacyclic, unflattenPolyVec]
      norm_lt := fun p => by
        change |(assembleWitness z0 (Fin.elim0 : Fin (0 * 2) → ZMod 7) p).valMinAbs| < 2
        rw [hass]
        simp [z0]
      ccs_sat := fun _ => by simp [S, ccsMatVec] }
  have hinv := superNeoAccumFold_invariant S hnF (by omega : 2 ≤ 2) L hC
    (by decide : (1 + 2) * 1 * (2 - 1) < 2 ^ 2) acc [st, st]
    (fun _ => rfl) hacc (fun s hs _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact hccs)
  exact ⟨hinv.2, superNeoAccumFold_verifierReplay S hnF 2 L acc [st, st]⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Neo
