/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Strong–Weak Interactive Reductions and Coordinate-Wise Extraction

Formalizes the interactive-reduction composition framework and coordinate-wise extractor of
Nguyen & Setty (CRYPTO 2026), *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs
over Small Fields* ([NguyenSetty2026], IACR ePrint 2026/242, Sections 4, 6, and Appendices
B.1–B.2).

## Scope

1. **Strong & weak interactive reductions and Strong–Weak Composition (Section 6, Definitions 16–18,
   Lemma 4, Theorem 12; Appendix B.1, pp. 21, 27–28, 40–42)**:
   models adaptive randomized oracle adversaries via finite `OracleTree`s with exact `PMF`
   semantics, defines concrete-error reductions of knowledge (`KnowledgeSoundRel`), weak
   interactive reductions (`WeakReductionRel`), and strong interactive reductions
   (`StrongReductionRel`), proves sequential composition (`rok_seq_comp`, Lemma 4), proves the
   **Strong–Weak Composition Theorem** (`strong_weak_composition`, Theorem 12) with exact additive
   error tracking `ε_str + ε_ext + ε_uniq`, and proves the Appendix B.2 bounded-retry uniqueness
   reduction lemma (`retryUniqueness_bound`).
2. **Special sets `SS(C, ℓ)` and Coordinate-Wise Extraction (Section 4, Definition 12, Theorem 7,
   pp. 21–22)**:
   defines coordinate-differing challenge tuples (`DiffersAt`, `IsSpecialSet`), constructs the
   exact conditional coordinate-wise extractor `coordWiseExtractor` via `PMF.filter` over any
   finite nonempty challenge set `C`, and proves **Theorem 7** (`coordWiseExtractor_sound`) with
   exact knowledge error `ℓ / |C|`.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Sections 4, 6, and
  Appendices B.1–B.2.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Strong & Weak Interactive Reductions and Strong–Weak Composition (Theorem 12) -/

section StrongWeakComposition

/-- Finite-depth adaptive randomized oracle decision tree querying an oracle of answer type `Ans`
and terminating with output in `Out` ([NguyenSetty2026], Definition 16, p. 27). -/
inductive OracleTree (Ans : Type*) (Out : Type*) where
  /-- Return a deterministic output without further oracle queries. -/
  | pure (x : Out)
  /-- Sample internal randomness from `d : PMF α` and branch. -/
  | rand {α : Type} (d : PMF α) (k : α → OracleTree Ans Out)
  /-- Query the oracle once (with fresh independent randomness) and branch on the answer. -/
  | query (k : Ans → OracleTree Ans Out)

/-- Exact `PMF` evaluation of an `OracleTree` against an independent-randomness oracle distribution
`O : PMF Ans`. -/
noncomputable def OracleTree.eval {Ans Out : Type*} : OracleTree Ans Out → PMF Ans → PMF Out
  | .pure x, _ => PMF.pure x
  | .rand d k, O => d.bind fun a => (k a).eval O
  | .query k, O => O.bind fun ans => (k ans).eval O

@[simp, scoped grind =]
theorem OracleTree.eval_pure {Ans Out : Type*} (x : Out) (O : PMF Ans) :
    (OracleTree.pure x).eval O = PMF.pure x := rfl

@[simp, scoped grind =]
theorem OracleTree.eval_rand {Ans Out : Type*} {α : Type} (d : PMF α)
    (k : α → OracleTree Ans Out) (O : PMF Ans) :
    (OracleTree.rand d k).eval O = d.bind fun a => (k a).eval O := rfl

@[simp, scoped grind =]
theorem OracleTree.eval_query {Ans Out : Type*} (k : Ans → OracleTree Ans Out) (O : PMF Ans) :
    (OracleTree.query k).eval O = O.bind fun ans => (k ans).eval O := rfl

/-- Evaluate an `OracleTree` that selects a pair of oracle-call indices `Option (ℕ × ℕ)` against a
certified oracle `O : PMF (Ans × Cert)`, exposing only `Ans` to the adversary while recording the
full `(Ans × Cert)` call history ([NguyenSetty2026], Definition 16, p. 27 & Appendix B.3, p. 53). -/
noncomputable def OracleTree.evalCert {Ans Cert : Type*} :
    OracleTree Ans (Option (ℕ × ℕ)) → PMF (Ans × Cert) → List (Ans × Cert) →
      PMF (Option ((Ans × Cert) × (Ans × Cert)))
  | .pure none, _, _ => PMF.pure none
  | .pure (some (i, j)), _, hist =>
      PMF.pure (match hist[i]?, hist[j]? with
        | some a₁, some a₂ => some (a₁, a₂)
        | _, _ => none)
  | .rand d k, O, hist => d.bind fun a => (k a).evalCert O hist
  | .query k, O, hist => O.bind fun ac => (k ac.1).evalCert O (hist ++ [ac])

/-- Evaluate a history-indexed `OracleTree` against a plain oracle `O : PMF Ans`. -/
noncomputable def OracleTree.evalHist {Ans : Type*} :
    OracleTree Ans (Option (ℕ × ℕ)) → PMF Ans → List Ans → PMF (Option (Ans × Ans))
  | .pure none, _, _ => PMF.pure none
  | .pure (some (i, j)), _, hist =>
      PMF.pure (match hist[i]?, hist[j]? with
        | some a₁, some a₂ => some (a₁, a₂)
        | _, _ => none)
  | .rand d k, O, hist => d.bind fun a => (k a).evalHist O hist
  | .query k, O, hist => O.bind fun a => (k a).evalHist O (hist ++ [a])

/-- Projecting certificates out of `OracleTree.evalCert` yields `OracleTree.evalHist` on the
projected oracle `O.map Prod.fst`. -/
theorem OracleTree.map_evalCert_eq_evalHist {Ans Cert : Type*} :
    ∀ (t : OracleTree Ans (Option (ℕ × ℕ))) (O : PMF (Ans × Cert)) (hist : List (Ans × Cert)),
      (t.evalCert O hist).map (Option.map (Prod.map Prod.fst Prod.fst)) =
        t.evalHist (O.map Prod.fst) (hist.map Prod.fst)
  | .pure none, _, _ => by simp [OracleTree.evalCert, OracleTree.evalHist]
  | .pure (some (i, j)), _, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.pure_map, List.getElem?_map]
    cases hist[i]? <;> cases hist[j]? <;> rfl
  | .rand d k, O, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.map_bind]
    exact congrArg (d.bind ·) (funext fun a => map_evalCert_eq_evalHist (k a) O hist)
  | .query k, O, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.map_bind, PMF.bind_map]
    refine congrArg (O.bind ·) (funext fun ac => ?_)
    simpa [List.map_append] using map_evalCert_eq_evalHist (k ac.1) O (hist ++ [ac])

/-- Every pair `some (p₁, p₂)` in the support of `t.evalCert O hist` (when `hist` contains only
elements of `O.support`) consists of two genuine responses `p₁, p₂ ∈ O.support`. -/
theorem OracleTree.mem_support_evalCert {Ans Cert : Type*} :
    ∀ (t : OracleTree Ans (Option (ℕ × ℕ))) (O : PMF (Ans × Cert)) (hist : List (Ans × Cert)),
      (∀ e ∈ hist, e ∈ O.support) → ∀ {p₁ p₂ : Ans × Cert},
      some (p₁, p₂) ∈ (t.evalCert O hist).support → p₁ ∈ O.support ∧ p₂ ∈ O.support
  | .pure none, _, _, _, _, _, hm => by simp [OracleTree.evalCert] at hm
  | .pure (some (i, j)), _, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_pure_iff] at hm
    cases h1 : hist[i]? with
    | none => simp only [h1] at hm; cases hm
    | some a₁ =>
      cases h2 : hist[j]? with
      | none => simp only [h1, h2] at hm; cases hm
      | some a₂ =>
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨hhist _ (List.mem_of_getElem? h1), hhist _ (List.mem_of_getElem? h2)⟩
  | .rand d k, O, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨a, _, hm'⟩
    exact mem_support_evalCert (k a) O hist hhist hm'
  | .query k, O, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨ac, hac, hm'⟩
    refine mem_support_evalCert (k ac.1) O (hist ++ [ac]) (fun e he => ?_) hm'
    simp only [List.mem_append, List.mem_singleton] at he
    exact he.elim (hhist e) (fun h => h ▸ hac)

/-- Uniqueness-breaking event ([NguyenSetty2026], Definitions 16–18, pp. 27–28): two non-`⊥`
extracted witnesses differ (`w ≠ w'`). -/
def UniquenessEvent (U W : Type*) : Set (Option ((Option U × Option W) × (Option U × Option W))) :=
  {o | ∃ u₁ w₁ u₂ w₂, o = some ((u₁, some w₁), (u₂, some w₂)) ∧ w₁ ≠ w₂}

/-- Concrete uniqueness bound on an input-indexed oracle `O : In → PMF (Option U × Option W)`:
every adaptive history-indexed uniqueness adversary ([NguyenSetty2026], Definition 16, p. 27)
breaks witness uniqueness with probability at most `ε_uniq`. -/
def UniquenessBound {In U W : Type*} (inDist : PMF In) (O : In → PMF (Option U × Option W))
    (ε_uniq : ℝ≥0∞) : Prop :=
  ∀ adv : In → OracleTree (Option U × Option W) (Option (ℕ × ℕ)),
    (inDist.bind fun x => (adv x).evalHist (O x) []).toOuterMeasure (UniquenessEvent U W) ≤ ε_uniq

/-- Two oracle families with identical output distributions on `inDist.support` share the same
uniqueness bound ([NguyenSetty2026], Appendix B.1, p. 41). -/
theorem UniquenessBound.congr {In U W : Type*} {inDist : PMF In}
    {O₁ O₂ : In → PMF (Option U × Option W)} {ε_uniq : ℝ≥0∞}
    (hEq : ∀ x ∈ inDist.support, O₁ x = O₂ x)
    (hU : UniquenessBound inDist O₁ ε_uniq) : UniquenessBound inDist O₂ ε_uniq := fun adv => by
  rw [Probability.PMF.bind_congr_on_support inDist _ (fun x => (adv x).evalHist (O₁ x) [])
    (fun x hx => by rw [hEq x hx])]
  exact hU adv

/-- Probability that an execution `run : In → PMF (Option U × Option W)` outputs a valid pair
`(some u, some w)` satisfying `rel x u w` under input distribution `inDist`. -/
noncomputable def validProb {In U W : Type*} (inDist : PMF In)
    (run : In → PMF (Option U × Option W)) (rel : In → U → W → Prop) : ℝ≥0∞ :=
  (inDist.bind fun x => (run x).map fun o => (x, o)).toOuterMeasure
    {p | ∃ u w, p.2 = (some u, some w) ∧ rel p.1 u w}

/-- Probability that an extractor `E : In → PMF (Option W)` produces a valid witness `some w`
satisfying `rel x w` under input distribution `inDist`. -/
noncomputable def extractProb {In W : Type*} (inDist : PMF In)
    (E : In → PMF (Option W)) (rel : In → W → Prop) : ℝ≥0∞ :=
  (inDist.bind fun x => (E x).map fun o => (x, o)).toOuterMeasure
    {p | ∃ w, p.2 = some w ∧ rel p.1 w}

/-- Concrete-error **knowledge soundness** of an interactive reduction from `rel₁` to `rel₂`
([NguyenSetty2026], Definition 9(ii), p. 21): there exists an extractor `E` whose extraction
probability trails `run`'s success probability by at most `ε`. -/
def KnowledgeSoundRel {In U₂ W₁ W₂ : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂ : In → U₂ → W₂ → Prop)
    (run : In → PMF (Option U₂ × Option W₂)) (ε : ℝ≥0∞) : Prop :=
  ∃ E : In → PMF (Option W₁),
    validProb inDist run rel₂ ≤ extractProb inDist E rel₁ + ε

/-- Sequential composition of stage-1 `(B' : In → PMF (Option U₂ × St₂))` and stage-2
`(P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))`. -/
noncomputable def seqRun {In U₂ St₂ U₃ W₃ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃)) :
    In → PMF (Option U₃ × Option W₃) := fun x =>
  (B' x).bind fun o =>
    match o.1 with
    | none => PMF.pure (none, none)
    | some u₂ => P₂ x u₂ o.2

/-- Compose stage-1 `B'` with a stage-2 extractor `E₂`, forming the oracle `Oweak`/`Ostr`
([NguyenSetty2026], Appendix B.1, p. 41). -/
noncomputable def extractOracle {In U₂ St₂ W₂ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂)) :
    In → PMF (Option U₂ × Option W₂) := fun x =>
  (B' x).bind fun o =>
    match o.1 with
    | none => PMF.pure (none, none)
    | some u₂ => (E₂ x u₂ o.2).map fun ow => (some u₂, ow)

/-- The instance marginal of `extractOracle B' E₂` equals the instance marginal of `B'`. -/
@[simp, scoped grind =]
theorem extractOracle_map_fst {In U₂ St₂ W₂ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂)) (x : In) :
    (extractOracle B' E₂ x).map Prod.fst = (B' x).map Prod.fst := by
  simp only [extractOracle, PMF.map_bind]
  congr 1
  funext ⟨ou, st⟩
  cases ou with
  | none => simp
  | some u₂ =>
    simp only [PMF.map_comp, Function.comp_def]
    exact PMF.map_const (E₂ x u₂ st) (some u₂)

/-- Pointwise stage-2 extraction bound lifts to `validProb (seqRun B' P₂) ≤ validProb
(extractOracle B' E₂) + ε`. -/
theorem validProb_seqRun_le_extractOracle {In U₂ St₂ U₃ W₂ W₃ : Type*} (inDist : PMF In)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂))
    (rel₂ : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop) (ε : ℝ≥0∞)
    (hpt : ∀ x ∈ inDist.support, ∀ u st, (some u, st) ∈ (B' x).support →
      (P₂ x u st).toOuterMeasure {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} ≤
        ((E₂ x u st).map fun ow => (some u, ow)).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) :
    validProb inDist (seqRun B' P₂) rel₃ ≤ validProb inDist (extractOracle B' E₂) rel₂ + ε := by
  have hstep : ∀ x ∈ inDist.support,
      (seqRun B' P₂ x).toOuterMeasure {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} ≤
        (extractOracle B' E₂ x).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε := by
    intro x hx
    simp only [seqRun, extractOracle, PMF.toOuterMeasure_bind_apply]
    calc ∑' o, B' x o * (match o.1 with
            | none => PMF.pure (none, none)
            | some u => P₂ x u o.2).toOuterMeasure
              {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃}
        ≤ ∑' o, B' x o * ((match o.1 with
            | none => PMF.pure (none, none)
            | some u => (E₂ x u o.2).map fun ow => (some u, ow)).toOuterMeasure
              {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) := by
          refine tsum_le_tsum fun ⟨ou, st⟩ => ?_
          by_cases ho : (ou, st) ∈ (B' x).support
          · cases ou with
            | none => simp
            | some u => exact mul_le_mul_right (hpt x hx u st ho) _
          · have h0 : B' x (ou, st) = 0 := by simpa [PMF.mem_support_iff] using ho
            simp [h0]
      _ = _ := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, (B' x).tsum_coe, one_mul]
  simp only [validProb, PMF.toOuterMeasure_bind_apply]
  calc ∑' x, inDist x * ((seqRun B' P₂ x).map fun o => (x, o)).toOuterMeasure
          {p | ∃ u₃ w₃, p.2 = (some u₃, some w₃) ∧ rel₃ p.1 u₃ w₃}
      = ∑' x, inDist x * (seqRun B' P₂ x).toOuterMeasure
          {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} := by
        refine tsum_congr fun x => congrArg (inDist x * ·) ?_
        rw [PMF.toOuterMeasure_map_apply]; rfl
    _ ≤ ∑' x, inDist x * ((extractOracle B' E₂ x).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ inDist.support
        · exact mul_le_mul_right (hstep x hx) _
        · have h0 : inDist x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [h0]
    _ = _ := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, inDist.tsum_coe, one_mul]
        congr 1
        refine tsum_congr fun x => congrArg (inDist x * ·) ?_
        rw [PMF.toOuterMeasure_map_apply]; rfl

/-- **Lemma 4 (Sequential composition of knowledge-sound reductions)**
([NguyenSetty2026], Section 4, p. 21): composing a stage-2 extraction bound (error `ε₂`) with a
stage-1 extraction bound (error `ε₁`) yields concrete knowledge soundness with error `ε₁ + ε₂`. -/
theorem rok_seq_comp {In U₂ St₂ U₃ W₁ W₂ W₃ : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂ : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (ε₁ ε₂ : ℝ≥0∞)
    (hStage₂ : ∃ E₂ : In → U₂ → St₂ → PMF (Option W₂),
      validProb inDist (seqRun B' P₂) rel₃ ≤
        validProb inDist (extractOracle B' E₂) rel₂ + ε₂)
    (hStage₁ : ∀ E₂ : In → U₂ → St₂ → PMF (Option W₂),
      KnowledgeSoundRel inDist rel₁ rel₂ (extractOracle B' E₂) ε₁) :
    KnowledgeSoundRel inDist rel₁ rel₃ (seqRun B' P₂) (ε₁ + ε₂) := by
  obtain ⟨E₂, hE₂⟩ := hStage₂
  obtain ⟨E₁, hE₁⟩ := hStage₁ E₂
  refine ⟨E₁, ?_⟩
  calc validProb inDist (seqRun B' P₂) rel₃
      ≤ validProb inDist (extractOracle B' E₂) rel₂ + ε₂ := hE₂
    _ ≤ (extractProb inDist E₁ rel₁ + ε₁) + ε₂ := by gcongr
    _ = extractProb inDist E₁ rel₁ + (ε₁ + ε₂) := add_assoc _ _ _

/-- **Weak interactive reduction** ([NguyenSetty2026], Definition 17, p. 27) for relations
`rel₂ ⊆ rel₂'`, target `rel₃`, and instance projection `ϕ : U₂ → C`. -/
structure WeakReductionRel {In U₂ St₂ U₃ W₂ W₃ C : Type*} (inDist : PMF In)
    (rel₂' : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop)
    (ϕ : U₂ → C)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (ε_ext ε_uniq : ℝ≥0∞) : Prop where
  /-- Extracted witness distribution `E₂` for stage 2 satisfying both extraction (i) and conditional
  uniqueness (ii) whenever stage 1 preserves `ϕ`. -/
  exists_extractor :
    ∃ E₂ : In → U₂ → St₂ → PMF (Option W₂),
      validProb inDist (seqRun B' P₂) rel₃ ≤
        validProb inDist (extractOracle B' E₂) rel₂' + ε_ext ∧
      ((∀ x ∈ inDist.support, ∀ u₂ st₂ u₂' st₂',
          (some u₂, st₂) ∈ (B' x).support → (some u₂', st₂') ∈ (B' x).support →
          ϕ u₂ = ϕ u₂') →
        UniquenessBound inDist (extractOracle B' E₂) ε_uniq)

/-- **Strong interactive reduction** ([NguyenSetty2026], Definition 18, p. 28) for relations
`rel₁`, `rel₂'` and instance projection `ϕ : U₂ → C`. -/
structure StrongReductionRel {In U₂ St₂ W₁ W₂ C : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂' : In → U₂ → W₂ → Prop)
    (ϕ : U₂ → C) (B' : In → PMF (Option U₂ × St₂)) (ε_str : ℝ≥0∞) : Prop where
  /-- Condition (i): repeated runs from the same input always agree on `ϕ(u₂)`. -/
  proj_invariant : ∀ x ∈ inDist.support, ∀ u₂ st₂ u₂' st₂',
    (some u₂, st₂) ∈ (B' x).support → (some u₂', st₂') ∈ (B' x).support → ϕ u₂ = ϕ u₂'
  /-- Condition (ii): any witness-completing oracle `Ostr` with matching instance marginal and
  bounded uniqueness advantage admits extraction into `rel₁` with error `ε_str + ε_uniq`. -/
  extract_of_uniqueness :
    ∀ (Ostr : In → PMF (Option U₂ × Option W₂)) (ε_uniq : ℝ≥0∞),
      (∀ x ∈ inDist.support, (Ostr x).map Prod.fst = (B' x).map Prod.fst) →
      UniquenessBound inDist Ostr ε_uniq →
      KnowledgeSoundRel inDist rel₁ rel₂' Ostr (ε_str + ε_uniq)

/-- **Theorem 12 (Strong–Weak Composition)** ([NguyenSetty2026], Section 6, p. 28 & Appendix B.1,
pp. 40–42): composing a strong interactive reduction `(rel₁ → rel₂', ϕ, ε_str)` with a weak
interactive reduction `(rel₂' → rel₃, ϕ, ε_ext, ε_uniq)` yields a knowledge-sound reduction
`rel₁ → rel₃` with exact concrete error `ε_str + ε_ext + ε_uniq`. -/
theorem strong_weak_composition {In U₂ St₂ U₃ W₁ W₂ W₃ C : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂' : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop)
    (ϕ : U₂ → C)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (ε_str ε_ext ε_uniq : ℝ≥0∞)
    (hStrong : StrongReductionRel inDist rel₁ rel₂' ϕ B' ε_str)
    (hWeak : WeakReductionRel inDist rel₂' rel₃ ϕ B' P₂ ε_ext ε_uniq) :
    KnowledgeSoundRel inDist rel₁ rel₃ (seqRun B' P₂) (ε_str + ε_ext + ε_uniq) := by
  obtain ⟨E₂, hExt₂, hUniq₂⟩ := hWeak.exists_extractor
  have hUniq : UniquenessBound inDist (extractOracle B' E₂) ε_uniq :=
    hUniq₂ hStrong.proj_invariant
  obtain ⟨E₁, hExt₁⟩ := hStrong.extract_of_uniqueness (extractOracle B' E₂) ε_uniq
    (fun x _ => extractOracle_map_fst B' E₂ x) hUniq
  refine ⟨E₁, ?_⟩
  calc validProb inDist (seqRun B' P₂) rel₃
      ≤ validProb inDist (extractOracle B' E₂) rel₂' + ε_ext := hExt₂
    _ ≤ (extractProb inDist E₁ rel₁ + (ε_str + ε_uniq)) + ε_ext := by gcongr
    _ = extractProb inDist E₁ rel₁ + (ε_str + ε_ext + ε_uniq) := by
        rw [add_assoc, add_assoc, add_comm ε_uniq ε_ext, ← add_assoc ε_str]

/-! #### Bounded-Retry Uniqueness Reduction (Appendix B.2 Core) -/

private theorem one_add_mul_one_sub_pow_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, (1 + (n : ℝ) * p) * (1 - p) ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_one_sub_pow_le_one p hp0 hp1 n
    have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (1 + ((n + 1 : ℕ) : ℝ) * p) * (1 - p) ≤ 1 + (n : ℝ) * p := by
      cast_nlinarith [sq_nonneg p, mul_nonneg hn0 (sq_nonneg p)]
    calc (1 + ((n + 1 : ℕ) : ℝ) * p) * (1 - p) ^ (n + 1)
        = ((1 + ((n + 1 : ℕ) : ℝ) * p) * (1 - p)) * (1 - p) ^ n := by rw [pow_succ']; ring
      _ ≤ (1 + (n : ℝ) * p) * (1 - p) ^ n := mul_le_mul_of_nonneg_right hstep hpow
      _ ≤ 1 := ih

private theorem mul_one_sub_pow_le_inv (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    p * (1 - p) ^ n ≤ 1 / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have h1 := one_add_mul_one_sub_pow_le_one p hp0 hp1 n
  rw [le_div_iff₀ hnPos]
  nlinarith

private theorem mul_geom_sum_one_sub (p : ℝ) :
    ∀ n : ℕ, p * ∑ k ∈ Finset.range n, (1 - p) ^ k = 1 - (1 - p) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, mul_geom_sum_one_sub p n, pow_succ]
    ring

/-- Finite-retry history-indexed `OracleTree` helper for Appendix B.2 step 5: starting at call
index `idx` (with query `0` already recorded in `hist`), queries the oracle up to `n` times and
selects `(0, k)` at the first response satisfying `P`. -/
def retryStep {α : Type*} (P : α → Bool) : ℕ → ℕ → OracleTree α (Option (ℕ × ℕ))
  | _, 0 => .pure none
  | idx, n + 1 => .query fun a₂ => if P a₂ then .pure (some (0, idx)) else retryStep P (idx + 1) n

/-- Finite-retry uniqueness adversary `S_uniq^{(N)}` ([NguyenSetty2026], Appendix B.2, p. 46):
draws `a₁ ← O` (index `0`); if `E a₁` holds, retries `O` up to `N` times until `P a₂` holds and
selects the call-index pair `(0, k)`. -/
def retryUniquenessTree {α : Type*} (N : ℕ) (P E : α → Bool) :
    OracleTree α (Option (ℕ × ℕ)) :=
  .query fun a₁ => if E a₁ then retryStep P 1 N else .pure none

/-- Exact probability that `retryStep P hist.length N` selects `(a₁, a₂)` with `Q a₂` (given
`hist[0]? = some a₁` and `Q ⊆ P`): equals `Pr[Q] * ∑_{k < N} (1 - Pr[P])^k`. -/
theorem toOuterMeasure_retryStep_eq {α : Type*} (O : PMF α) (P : α → Bool) (a₁ : α)
    (Q : α → Prop) (hQP : ∀ a, Q a → P a = true) :
    ∀ (N : ℕ) (hist : List α), hist[0]? = some a₁ →
      (((retryStep P hist.length N).evalHist O hist).toOuterMeasure
          {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂}).toReal =
        (O.toOuterMeasure {a | Q a}).toReal *
          ∑ k ∈ Finset.range N, (1 - (O.toOuterMeasure {a | P a = true}).toReal) ^ k
  | 0, _, _ => by simp [retryStep, OracleTree.evalHist]
  | N + 1, hist, h0 => by
    have hbind : ((retryStep P hist.length (N + 1)).evalHist O hist).toOuterMeasure
        {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂} =
        O.toOuterMeasure {a | Q a} +
          O.toOuterMeasure {a | P a = false} *
            ((retryStep P (hist.length + 1) N).evalHist O (hist ++ [a₁])).toOuterMeasure
              {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂} := by
      have hconst : ∀ a₂,
          ((retryStep P (hist.length + 1) N).evalHist O (hist ++ [a₂])).toOuterMeasure
              {o | ∃ a₃, o = some (a₁, a₃) ∧ Q a₃} =
            ((retryStep P (hist.length + 1) N).evalHist O (hist ++ [a₁])).toOuterMeasure
              {o | ∃ a₃, o = some (a₁, a₃) ∧ Q a₃} := by
        intro a₂
        have hlen₁ : (hist ++ [a₂]).length = hist.length + 1 := by simp
        have hlen₂ : (hist ++ [a₁]).length = hist.length + 1 := by simp
        have hpos : 0 < hist.length := by
          cases hist with
          | nil => simp at h0
          | cons _ _ => simp
        have h0a : (hist ++ [a₂])[0]? = some a₁ := by
          rw [List.getElem?_append_left hpos]; exact h0
        have h0b : (hist ++ [a₁])[0]? = some a₁ := by
          rw [List.getElem?_append_left hpos]; exact h0
        have heq1 := toOuterMeasure_retryStep_eq O P a₁ Q hQP N (hist ++ [a₂]) h0a
        have heq2 := toOuterMeasure_retryStep_eq O P a₁ Q hQP N (hist ++ [a₁]) h0b
        rw [hlen₁] at heq1; rw [hlen₂] at heq2
        exact (ENNReal.toReal_eq_toReal_iff' (Probability.PMF.toOuterMeasure_ne_top _ _)
          (Probability.PMF.toOuterMeasure_ne_top _ _)).mp (heq1.trans heq2.symm)
      rw [retryStep, OracleTree.evalHist, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_apply (s := {a | Q a}),
        PMF.toOuterMeasure_apply (s := {a | P a = false}),
        ← ENNReal.tsum_mul_right, ← tsum_add]
      refine tsum_congr fun a₂ => ?_
      cases hP : P a₂ with
      | true =>
        have hpos : 0 < hist.length := by
          cases hist with
          | nil => simp at h0
          | cons _ _ => simp
        have h0' : (hist ++ [a₂])[0]? = some a₁ := by
          rw [List.getElem?_append_left hpos]; exact h0
        have hlast : (hist ++ [a₂])[hist.length]? = some a₂ := by simp
        simp only [↓reduceIte, OracleTree.evalHist, h0', hlast, PMF.toOuterMeasure_pure_apply,
          Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
        have hF : a₂ ∉ {a | P a = false} := by simp [hP]
        rw [Set.indicator_of_notMem hF, zero_mul, add_zero]
        by_cases hQ : Q a₂ <;> simp [Set.indicator, hQ]
      | false =>
        have hnotQ : a₂ ∉ {a | Q a} := fun hq => by simpa [hP] using hQP a₂ hq
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Set.indicator_of_notMem hnotQ, zero_add,
          Set.indicator_of_mem (show a₂ ∈ {a | P a = false} from hP), hconst a₂]
    have hcomp : (O.toOuterMeasure {a | P a = false}).toReal =
        1 - (O.toOuterMeasure {a | P a = true}).toReal := by
      have hcompl : {a : α | P a = false} = {a : α | P a = true}ᶜ := by
        ext a; cases P a <;> simp
      rw [hcompl]
      have htot := Probability.PMF.toOuterMeasure_toReal_add_compl O {a : α | P a = true}
      linarith
    have hpos : 0 < hist.length := by
      cases hist with
      | nil => simp at h0
      | cons _ _ => simp
    have h0' : (hist ++ [a₁])[0]? = some a₁ := by rw [List.getElem?_append_left hpos]; exact h0
    have ih := toOuterMeasure_retryStep_eq O P a₁ Q hQP N (hist ++ [a₁]) h0'
    simp only [List.length_append, List.length_singleton] at ih
    rw [hbind]
    ennreal_to_real
    rw [hcomp, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

/-- Per-outcome splitting inequality for `retryStep`: for any `a₁ ∈ O.support` satisfying `E`,
`1 ≤ (1 - p)^N + ε_test * g + Pr[retryStep P 1 N breaks uniqueness]`. -/
theorem retryStep_pointwise_le {U W : Type*} (O : PMF (Option U × Option W))
    (P E : (Option U × Option W) → Bool) (ε_test : ℝ≥0∞) (htestTop : ε_test ≠ ⊤)
    (hErrSub : ∀ a, E a = true → P a = true) (hSuccSome : ∀ a, P a = true → a.2.isSome)
    (hAgree : ∀ a₁ ∈ O.support, E a₁ = true →
      O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} ≤ ε_test)
    {N : ℕ} {a₁ : Option U × Option W} (hsup : a₁ ∈ O.support) (hE : E a₁ = true) :
    let p : ℝ := (O.toOuterMeasure {a | P a = true}).toReal
    let g : ℝ := ∑ k ∈ Finset.range N, (1 - p) ^ k
    (1 : ℝ) ≤ (1 - p) ^ N + ε_test.toReal * g +
      (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W)).toReal := by
  intro p g
  have hp1 : p ≤ 1 := (ENNReal.toReal_le_toReal
    (Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
    (Probability.PMF.toOuterMeasure_le_one _ _)
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  have hpg : p * g = 1 - (1 - p) ^ N := mul_geom_sum_one_sub p N
  have hq2 := toOuterMeasure_retryStep_eq O P a₁ (fun a₂ => P a₂ = true ∧ a₂.2 ≠ a₁.2)
    (fun _ h => h.1) N [a₁] rfl
  have hqsum : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2}).toReal +
      (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 ≠ a₁.2}).toReal = p := by
    have heq : O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} +
        O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 ≠ a₁.2} =
        O.toOuterMeasure {a | P a = true} := by
      simp only [PMF.toOuterMeasure_apply, ← tsum_add]
      refine tsum_congr fun a₂ => ?_
      by_cases hS : P a₂ = true
      · by_cases he : a₂.2 = a₁.2 <;> simp [Set.indicator, hS, he]
      · simp [Set.indicator, hS]
    rw [← ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _), heq]
  have hq1_le : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2}).toReal ≤ ε_test.toReal :=
    (ENNReal.toReal_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _) htestTop).mpr
      (hAgree a₁ hsup hE)
  have hq2_le : (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure
      {o | ∃ a₂, o = some (a₁, a₂) ∧ P a₂ = true ∧ a₂.2 ≠ a₁.2}).toReal ≤
      (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W)).toReal := by
    refine (ENNReal.toReal_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _)).mpr (MeasureTheory.measure_mono ?_)
    rintro o ⟨a₂, rfl, hS₂, hne⟩
    rcases Option.isSome_iff_exists.mp (hSuccSome a₁ (hErrSub a₁ hE)) with ⟨w₁, hw₁⟩
    rcases Option.isSome_iff_exists.mp (hSuccSome a₂ hS₂) with ⟨w₂, hw₂⟩
    refine ⟨a₁.1, w₁, a₂.1, w₂, ?_, fun h => hne (by rw [hw₁, hw₂, h])⟩
    cases a₁; cases a₂; simp_all
  have hle1 : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2}).toReal * g ≤
      ε_test.toReal * g := mul_le_mul_of_nonneg_right hq1_le hg0
  have hle2 : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 ≠ a₁.2}).toReal * g ≤
      (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W)).toReal := by
    rw [← hq2]; exact hq2_le
  nlinarith

/-- Single-oracle finite-retry bound for `retryUniquenessTree` ([NguyenSetty2026], Appendix B.2,
pp. 46–48): for any oracle distribution `O` and retry cap `N ≥ 1`,
`Pr[E] ≤ ε_test + Pr[retryUniquenessTree N P E breaks uniqueness] + 1 / N`. -/
theorem retryUniqueness_pointwise {U W : Type*} (O : PMF (Option U × Option W))
    (P E : (Option U × Option W) → Bool) (ε_test : ℝ≥0∞) (htestTop : ε_test ≠ ⊤)
    (hErrSub : ∀ a, E a = true → P a = true) (hSuccSome : ∀ a, P a = true → a.2.isSome)
    (hAgree : ∀ a₁ ∈ O.support, E a₁ = true →
      O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} ≤ ε_test)
    {N : ℕ} (hN : 1 ≤ N) :
    (O.toOuterMeasure {a | E a = true}).toReal ≤
      ε_test.toReal +
        (((retryUniquenessTree N P E).evalHist O []).toOuterMeasure (UniquenessEvent U W)).toReal +
        1 / (N : ℝ) := by
  let p : ℝ := (O.toOuterMeasure {a | P a = true}).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := (ENNReal.toReal_le_toReal
    (Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
    (Probability.PMF.toOuterMeasure_le_one _ _)
  let g : ℝ := ∑ k ∈ Finset.range N, (1 - p) ^ k
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  have hpg : p * g = 1 - (1 - p) ^ N := mul_geom_sum_one_sub p N
  have ha_le_p : (O.toOuterMeasure {a | E a = true}).toReal ≤ p :=
    (ENNReal.toReal_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
      (MeasureTheory.measure_mono fun a ha => hErrSub a ha)
  have hsplit : ∀ a₁,
      (O a₁).toReal * (if E a₁ = true then (1 : ℝ) else 0) ≤
        (O a₁).toReal * (if E a₁ = true then (1 - p) ^ N + ε_test.toReal * g else 0) +
        (O a₁).toReal * ((if E a₁ = true then ((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure
            (UniquenessEvent U W) else 0)).toReal := fun a₁ => by
    by_cases hE : E a₁ = true
    · simp only [hE, ↓reduceIte, mul_one]
      by_cases hsup : a₁ ∈ O.support
      · have h1 := retryStep_pointwise_le (N := N) O P E ε_test htestTop hErrSub hSuccSome
          hAgree hsup hE
        nlinarith [ENNReal.toReal_nonneg (a := O a₁)]
      · have h0 : O a₁ = 0 := by simpa [PMF.mem_support_iff] using hsup
        simp [h0]
    · simp [hE]
  have hOsum : Summable fun a₁ => (O a₁).toReal :=
    ENNReal.summable_toReal (by rw [O.tsum_coe]; exact ENNReal.one_ne_top)
  have hsummL : Summable fun a₁ => (O a₁).toReal * (if E a₁ = true then (1 : ℝ) else 0) :=
    hOsum.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
      (fun _ => by split_ifs <;> simp [ENNReal.toReal_nonneg])
  have hsummR1 : Summable fun a₁ =>
      (O a₁).toReal * (if E a₁ = true then (1 - p) ^ N + ε_test.toReal * g else 0) :=
    (hsummL.mul_right ((1 - p) ^ N + ε_test.toReal * g)).congr fun a₁ => by
      by_cases h : E a₁ = true <;> simp [h]
  have hsummR2 : Summable fun a₁ => (O a₁).toReal * ((if E a₁ = true then
      ((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W) else 0)).toReal :=
    hOsum.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun a₁ => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        split_ifs
        · exact (ENNReal.toReal_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)
            ENNReal.one_ne_top).mpr (Probability.PMF.toOuterMeasure_le_one _ _)
        · simp))
  have hsum := (hsummL.tsum_le_tsum hsplit (hsummR1.add hsummR2)).trans_eq
    (hsummR1.tsum_add hsummR2)
  have hL : ∑' a₁, (O a₁).toReal * (if E a₁ = true then (1 : ℝ) else 0) =
      (O.toOuterMeasure {a | E a = true}).toReal := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a₁ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        by_cases h : E a₁ = true <;> simp [Set.indicator, h, PMF.coe_le_one])]
    exact tsum_congr fun a₁ => by by_cases h : E a₁ = true <;> simp [Set.indicator, h]
  have hR1 : ∑' a₁, (O a₁).toReal * (if E a₁ = true then (1 - p) ^ N + ε_test.toReal * g else 0) =
      (O.toOuterMeasure {a | E a = true}).toReal * ((1 - p) ^ N + ε_test.toReal * g) := by
    rw [← hL, ← tsum_mul_right]
    exact tsum_congr fun a₁ => by by_cases h : E a₁ = true <;> simp [h]
  have hR2 : ∑' a₁, (O a₁).toReal *
      ((if E a₁ = true then ((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure
        (UniquenessEvent U W) else 0)).toReal =
      (((retryUniquenessTree N P E).evalHist O []).toOuterMeasure
        (UniquenessEvent U W)).toReal := by
    simp only [retryUniquenessTree, OracleTree.evalHist, List.nil_append,
      PMF.toOuterMeasure_bind_apply]
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (Probability.PMF.toOuterMeasure_ne_top _ _)]
    refine tsum_congr fun a₁ => ?_
    rw [ENNReal.toReal_mul]
    by_cases h : E a₁ = true <;> simp [h, OracleTree.evalHist, UniquenessEvent]
  rw [hL, hR1, hR2] at hsum
  have hterm1 : (O.toOuterMeasure {a | E a = true}).toReal * (1 - p) ^ N ≤ 1 / (N : ℝ) :=
    (mul_le_mul_of_nonneg_right ha_le_p (pow_nonneg (by linarith) N)).trans
      (mul_one_sub_pow_le_inv p hp0 hp1 hN)
  have hterm2 :
      (O.toOuterMeasure {a | E a = true}).toReal * (ε_test.toReal * g) ≤ ε_test.toReal := by
    have h1 : (O.toOuterMeasure {a | E a = true}).toReal * g ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ha_le_p hg0
      have := pow_nonneg (show 0 ≤ 1 - p by linarith) N
      linarith
    nlinarith [ENNReal.toReal_nonneg (a := ε_test)]
  linarith

/-- **Appendix B.2 Retry-to-Uniqueness Bound** ([NguyenSetty2026], Appendix B.2, pp. 46–48):
for any oracle `O : In → PMF (Option U × Option W)` with uniqueness bound `ε_uniq`, if every
erroneous execution `a₁ ∈ Err x` (with `Err x ⊆ Succ x` and `a₁.2.isSome`) has pairwise agreement
probability `Pr[a₂ ∈ Succ x ∧ a₂.2 = a₁.2] ≤ ε_test`, then the total error probability is at most
`ε_test + ε_uniq`. -/
theorem retryUniqueness_bound {In U W : Type*} (inDist : PMF In)
    (O : In → PMF (Option U × Option W))
    (Succ Err : In → (Option U × Option W) → Prop)
    (ε_test ε_uniq : ℝ≥0∞)
    (hErrSub : ∀ x a, Err x a → Succ x a)
    (hSuccSome : ∀ x a, Succ x a → a.2.isSome)
    (hAgree : ∀ x ∈ inDist.support, ∀ a₁ ∈ (O x).support, Err x a₁ →
      (O x).toOuterMeasure {a₂ | Succ x a₂ ∧ a₂.2 = a₁.2} ≤ ε_test)
    (hUniq : UniquenessBound inDist O ε_uniq) :
    (inDist.bind fun x => (O x).map fun a => (x, a)).toOuterMeasure {p | Err p.1 p.2} ≤
      ε_test + ε_uniq := by
  classical
  rcases eq_or_ne ε_test ⊤ with rfl | htestTop
  · simp
  rcases eq_or_ne ε_uniq ⊤ with rfl | huniqTop
  · simp
  have hperN : ∀ N : ℕ, 1 ≤ N →
      (inDist.bind fun x => (O x).map fun a => (x, a)).toOuterMeasure {p | Err p.1 p.2} ≤
        ε_test + ε_uniq + (N : ℝ≥0∞)⁻¹ := by
    intro N hN
    let P : In → (Option U × Option W) → Bool := fun x a => decide (Succ x a)
    let E : In → (Option U × Option W) → Bool := fun x a => decide (Err x a)
    let adv : In → OracleTree (Option U × Option W) (Option (ℕ × ℕ)) :=
      fun x => retryUniquenessTree N (P x) (E x)
    have hptE : ∀ x ∈ inDist.support,
        (O x).toOuterMeasure {a | Err x a} ≤
          ε_test + ((adv x).evalHist (O x) []).toOuterMeasure (UniquenessEvent U W) +
            (N : ℝ≥0∞)⁻¹ := by
      intro x hx
      have hR := retryUniqueness_pointwise (O x) (P x) (E x) ε_test htestTop
        (fun a ha => by simpa [P, E] using hErrSub x a (by simpa [E] using ha))
        (fun a ha => hSuccSome x a (by simpa [P] using ha))
        (fun a₁ hsup hE => by
          simpa [P] using hAgree x hx a₁ hsup (by simpa [E] using hE)) hN
      have hEset : {a | E x a = true} = {a | Err x a} := by ext a; simp [E]
      rw [hEset] at hR
      have hNinvTop : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
      ennreal_to_real
      rw [← one_div]
      exact hR
    calc (inDist.bind fun x => (O x).map fun a => (x, a)).toOuterMeasure {p | Err p.1 p.2}
        = ∑' x, inDist x * (O x).toOuterMeasure {a | Err x a} := by
          rw [PMF.toOuterMeasure_bind_apply]
          refine tsum_congr fun x => congrArg (inDist x * ·) ?_
          rw [PMF.toOuterMeasure_map_apply]; rfl
      _ ≤ ∑' x, inDist x *
            (ε_test + ((adv x).evalHist (O x) []).toOuterMeasure (UniquenessEvent U W) +
              (N : ℝ≥0∞)⁻¹) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ inDist.support
          · exact mul_le_mul_right (hptE x hx) _
          · have h0 : inDist x = 0 := by simpa [PMF.mem_support_iff] using hx
            simp [h0]
      _ = ε_test + (inDist.bind fun x => (adv x).evalHist (O x) []).toOuterMeasure
            (UniquenessEvent U W) + (N : ℝ≥0∞)⁻¹ := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, inDist.tsum_coe, one_mul,
            PMF.toOuterMeasure_bind_apply]
      _ ≤ ε_test + ε_uniq + (N : ℝ≥0∞)⁻¹ := by have := hUniq adv; gcongr
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ0 : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
  have hinv : ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (δ : ℝ≥0∞) := by
    rw [← ENNReal.toReal_le_toReal
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))) ENNReal.coe_ne_top,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.coe_toReal, ← one_div]
    exact le_of_lt (by simpa using hN)
  exact (hperN (N + 1) (Nat.succ_le_succ (Nat.zero_le N))).trans (by gcongr)

end StrongWeakComposition

/-! ### Section 2: Special Sets `SS(C, ℓ)` and Coordinate-Wise Extraction (Theorem 7) -/

section CoordinateWiseExtraction

/-- Coordinate-`i` equivalence relation `x ≡_i y` ([NguyenSetty2026], Definition 12, p. 22):
`x` and `y` differ on coordinate `i` and agree on every other coordinate `j ≠ i`. -/
def DiffersAt {C : Type*} {ℓ : ℕ} (i : Fin ℓ) (x y : Fin ℓ → C) : Prop :=
  x i ≠ y i ∧ ∀ j : Fin ℓ, j ≠ i → x j = y j

/-- Special set membership `(c, c_1, ..., c_ℓ) ∈ SS(C, ℓ)` ([NguyenSetty2026], Definition 12,
p. 22): for every `i : Fin ℓ`, `c ≡_i c_i`. -/
def IsSpecialSet {C : Type*} {ℓ : ℕ} (c : Fin ℓ → C) (cs : Fin ℓ → Fin ℓ → C) : Prop :=
  ∀ i : Fin ℓ, DiffersAt i c (cs i)

/-- Output tuple of the coordinate-wise extractor ([NguyenSetty2026], Theorem 7, p. 22). -/
structure CoordWiseOutput (C W : Type*) (ℓ : ℕ) where
  /-- Base challenge vector `c ∈ C^ℓ`. -/
  baseChal : Fin ℓ → C
  /-- Base accepting witness `w`. -/
  baseWit : W
  /-- Forked challenge vectors `c^{(i)} ∈ C^ℓ` for each `i : Fin ℓ`. -/
  forkChal : Fin ℓ → Fin ℓ → C
  /-- Forked accepting witnesses `w^{(i)}` for each `i : Fin ℓ`. -/
  forkWit : Fin ℓ → W

/-- Independent finite-product `PMF` over `Fin n`. -/
noncomputable def pmfPi {α : Type*} : ∀ {n : ℕ}, (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, ds =>
    (ds 0).bind fun a =>
      (pmfPi (fun i => ds i.succ)).map fun rest => Fin.cons a rest

private theorem toOuterMeasure_pmfPi_exists_le {α : Type*} :
    ∀ {n : ℕ} (ds : Fin n → PMF α) (Bad : Fin n → α → Prop),
      (pmfPi ds).toOuterMeasure {f | ∃ i, Bad i (f i)} ≤
        ∑ i : Fin n, (ds i).toOuterMeasure {a | Bad i a}
  | 0, _, _ => by simp [pmfPi]
  | n + 1, ds, Bad => by
    rw [pmfPi, Fin.sum_univ_succ, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ a : α,
        ((pmfPi fun i => ds i.succ).map (Fin.cons a)).toOuterMeasure {f | ∃ i, Bad i (f i)} ≤
          Set.indicator {a | Bad 0 a} (fun _ => (1 : ℝ≥0∞)) a +
            ∑ i : Fin n, (ds i.succ).toOuterMeasure {x | Bad i.succ x} := by
      intro a
      by_cases h0 : Bad 0 a
      · rw [Set.indicator_of_mem h0]
        exact (Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
      · rw [Set.indicator_of_notMem h0, zero_add, PMF.toOuterMeasure_map_apply]
        have hsub : (Fin.cons a) ⁻¹' {f | ∃ i, Bad i (f i)} ⊆
            {g | ∃ i : Fin n, Bad i.succ (g i)} := by
          rintro g ⟨i, hi⟩
          exact Fin.cases (fun h => absurd h h0) (fun j hj => ⟨j, hj⟩) i hi
        exact (MeasureTheory.measure_mono hsub).trans
          (toOuterMeasure_pmfPi_exists_le (fun i => ds i.succ) (fun i => Bad i.succ))
    calc ∑' a, ds 0 a * ((pmfPi fun i => ds i.succ).map (Fin.cons a)).toOuterMeasure
            {f | ∃ i, Bad i (f i)}
        ≤ ∑' a, ds 0 a * (Set.indicator {a | Bad 0 a} (fun _ => (1 : ℝ≥0∞)) a +
            ∑ i : Fin n, (ds i.succ).toOuterMeasure {x | Bad i.succ x}) :=
          tsum_le_tsum fun a => mul_le_mul_right (hstep a) _
      _ = (ds 0).toOuterMeasure {a | Bad 0 a} +
            ∑ i : Fin n, (ds i.succ).toOuterMeasure {x | Bad i.succ x} := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, (ds 0).tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          exact tsum_congr fun a => by by_cases h : Bad 0 a <;> simp [Set.indicator, h]

/-- Single-coordinate line distribution `(x ← C, w ← A (update c i x))`. -/
noncomputable def lineDist {C W : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (c : Fin ℓ → C) (i : Fin ℓ) : PMF (C × W) :=
  (PMF.uniformOfFintype C).bind fun x => (A (Function.update c i x)).map fun w => (x, w)

open Classical in
/-- Inner stage of `coordWiseExtractor` for a fixed base challenge `c` using Mathlib's
`PMF.filter`. -/
noncomputable def coordWiseExtractorAt {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) (c : Fin ℓ → C) :
    PMF (Option (CoordWiseOutput C W ℓ)) :=
  (A c).bind fun w =>
    if _hV : V c w then
      if hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
          cw ∈ (lineDist A c i).support then
        (pmfPi fun i : Fin ℓ =>
          (lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} (hpos i)).map
          fun forks =>
            if ∀ i : Fin ℓ, (forks i).1 ≠ c i then
              some ⟨c, w, fun i => Function.update c i (forks i).1, fun i => (forks i).2⟩
            else none
      else PMF.pure none
    else PMF.pure none

/-- **Coordinate-wise extractor** ([NguyenSetty2026], Theorem 7, p. 22): samples a base pair
`(c, w)` uniformly, and upon acceptance `V c w`, draws an independent accepting pair `(x_i, w_i)`
via `PMF.filter` along each coordinate line `i : Fin ℓ`; outputs `some` iff every coordinate forks
(`x_i ≠ c i`). -/
noncomputable def coordWiseExtractor {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) :
    PMF (Option (CoordWiseOutput C W ℓ)) :=
  (PMF.uniformOfFintype (Fin ℓ → C)).bind (coordWiseExtractorAt A V)

/-- Every `some` output of `coordWiseExtractor` satisfies base acceptance, all `ℓ` forked
acceptances, and special-set membership `IsSpecialSet`. -/
theorem coordWiseExtractor_valid_of_mem_support {C W : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop)
    {out : CoordWiseOutput C W ℓ}
    (hmem : some out ∈ (coordWiseExtractor A V).support) :
    V out.baseChal out.baseWit ∧
    (∀ i : Fin ℓ, V (out.forkChal i) (out.forkWit i)) ∧
    IsSpecialSet out.baseChal out.forkChal := by
  classical
  simp only [coordWiseExtractor, coordWiseExtractorAt, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨c, _, w, _, hinner⟩
  by_cases hV : V c w
  · rw [dite_eq_left hV] at hinner
    by_cases hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
        cw ∈ (lineDist A c i).support
    · rw [dite_eq_left hpos, PMF.mem_support_map_iff] at hinner
      rcases hinner with ⟨forks, hforksMem, hEq⟩
      split_ifs at hEq with hdiff
      · injection hEq with hOut
        subst hOut
        refine ⟨hV, fun i => ?_, fun i => ⟨by simpa [Function.update_self] using (hdiff i).symm,
          fun j hj => by simp [Function.update_of_ne hj]⟩⟩
        have hfi : ∀ {n : ℕ} (ds : Fin n → PMF (C × W)) (f : Fin n → C × W),
            f ∈ (pmfPi ds).support → ∀ j, f j ∈ (ds j).support := by
          intro n ds
          induction n with
          | zero => intro f _ j; exact j.elim0
          | succ n ih =>
            intro f hf j
            dsimp only [pmfPi] at hf
            supp_cases hf with ⟨a, ha, rest, hrest, rfl⟩
            exact Fin.cases ha (fun k => ih (fun m => ds m.succ) rest hrest k) j
        have hmem_i := hfi _ forks hforksMem i
        rw [PMF.mem_support_filter_iff] at hmem_i
        exact hmem_i.1
    · rw [dite_eq_right hpos] at hinner; simp at hinner
  · rw [dite_eq_right hV] at hinner; simp at hinner

private theorem lineDist_exists_accept {C W : Type*} [Fintype C] [Nonempty C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) {c : Fin ℓ → C} {w : W}
    (hw : w ∈ (A c).support) (hV : V c w) (i : Fin ℓ) :
    ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2}, cw ∈ (lineDist A c i).support := by
  refine ⟨(c i, w), by simpa [Function.update_eq_self] using hV, ?_⟩
  simp only [lineDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨c i, by simp, w, by simpa [Function.update_eq_self] using hw, rfl⟩

/-- Coordinate-line self-hit averaging bound: for any function `p : (Fin ℓ → C) → ℝ≥0∞` bounded
by `1`, averaging `p(c) · (p(c) / ∑_x p(update c i x))` over uniform `c : Fin ℓ → C` is at most
`|C|⁻¹`. -/
theorem lineAvg_sum_div_le {C : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (p : (Fin ℓ → C) → ℝ≥0∞) (hp : ∀ c, p c ≤ 1) (i : Fin ℓ) :
    (∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
      (p c * ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
        (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x))))) ≤
      (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e := Equiv.piSplitAt i (fun _ : Fin ℓ => C)
  rw [Fintype.sum_equiv e _ (fun z =>
      (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
        (p (e.symm z) * ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm z) /
          (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update (e.symm z) i x)))))
      (fun c => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ rest : (j : {j : Fin ℓ // j ≠ i}) → C,
      ∑ x₀ : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
        (p (e.symm (x₀, rest)) * ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x₀, rest)) /
          (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update (e.symm (x₀, rest)) i x)))) ≤
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
    intro rest
    let denom : ℝ≥0∞ := ∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x, rest))
    have hupd : ∀ x₀ x : C, Function.update (e.symm (x₀, rest)) i x = e.symm (x, rest) := by
      intro x₀ x; apply e.injective
      refine Prod.ext (by simp [e, Equiv.piSplitAt]) ?_
      funext j
      simp [e, Equiv.piSplitAt, j.property]
    calc ∑ x₀ : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
            (p (e.symm (x₀, rest)) * ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x₀, rest)) /
              (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update (e.symm (x₀, rest)) i x))))
        ≤ ∑ x₀ : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
            ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x₀, rest)) / denom) := by
          refine Finset.sum_le_sum fun x₀ _ => ?_
          have hden : (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
              p (Function.update (e.symm (x₀, rest)) i x)) = denom :=
            Finset.sum_congr rfl fun x _ => by rw [hupd x₀ x]
          rw [hden]
          exact mul_le_mul_right (mul_le_of_le_one_left zero_le (hp _)) _
      _ ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
          rw [← Finset.mul_sum, ← ENNReal.sum_div]
          exact mul_le_of_le_one_right zero_le ENNReal.div_self_le_one
  have hpow : ∀ (a : ℝ≥0∞), a ^ ℓ = a ^ (ℓ - 1) * a := by
    intro a; cases ℓ with
    | zero => exact i.elim0
    | succ m => simp [pow_succ]
  calc ∑ rest : (j : {j : Fin ℓ // j ≠ i}) → C, ∑ x₀ : C,
        (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
          (p (e.symm (x₀, rest)) * ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x₀, rest)) /
            (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update (e.symm (x₀, rest)) i x))))
      = ∑ rest : (j : {j : Fin ℓ // j ≠ i}) → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ (ℓ - 1) *
          ∑ x₀ : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
            (p (e.symm (x₀, rest)) * ((Fintype.card C : ℝ≥0∞)⁻¹ * p (e.symm (x₀, rest)) /
              (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
                p (Function.update (e.symm (x₀, rest)) i x)))) := by
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ => by rw [hpow, mul_assoc]
    _ ≤ ∑ _rest : (j : {j : Fin ℓ // j ≠ i}) → C,
          (Fintype.card C : ℝ≥0∞)⁻¹ ^ (ℓ - 1) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun rest _ => mul_le_mul_right (hinner rest) _
    _ = (Fintype.card C : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hcardSub : Fintype.card {j : Fin ℓ // j ≠ i} = ℓ - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        have hcardRest : Fintype.card ((j : {j : Fin ℓ // j ≠ i}) → C) =
            Fintype.card C ^ (ℓ - 1) := by
          rw [Fintype.card_fun, hcardSub]
        rw [hcardRest, Nat.cast_pow, ← mul_pow,
          ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_pow, one_mul]

/-- Exact collision probability along coordinate `i` when resampling from
`(lineDist A c i).filter` conditioned on acceptance. -/
theorem filter_lineDist_hit_eq {C W : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) (c : Fin ℓ → C) (i : Fin ℓ)
    (hpos : ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
      cw ∈ (lineDist A c i).support) :
    ((lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} hpos).toOuterMeasure
        {cw | cw.1 = c i} =
      (Fintype.card C : ℝ≥0∞)⁻¹ * (A c).toOuterMeasure {w | V c w} /
        (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
          (A (Function.update c i x)).toOuterMeasure {w | V (Function.update c i x) w}) := by
  classical
  have hlineEq : (lineDist A c i).toOuterMeasure {cw | V (Function.update c i cw.1) cw.2} =
      ∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
        (A (Function.update c i x)).toOuterMeasure {w | V (Function.update c i x) w} := by
    rw [lineDist, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply]
  have hpos0 : (lineDist A c i).toOuterMeasure {cw | V (Function.update c i cw.1) cw.2} ≠ 0 := by
    obtain ⟨cw, hcwV, hcwS⟩ := hpos
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨cw, hcwS, hcwV⟩
  have hmul := Probability.PMF.toOuterMeasure_filter_mul_eq_inter (lineDist A c i)
    {cw | V (Function.update c i cw.1) cw.2} {cw | cw.1 = c i} hpos
  have hdiv : ((lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} hpos).toOuterMeasure
      {cw | cw.1 = c i} =
      (lineDist A c i).toOuterMeasure
          ({cw | V (Function.update c i cw.1) cw.2} ∩ {cw | cw.1 = c i}) /
        (lineDist A c i).toOuterMeasure {cw | V (Function.update c i cw.1) cw.2} := by
    rw [← hmul, ENNReal.mul_div_cancel_right hpos0 (Probability.PMF.toOuterMeasure_ne_top _ _)]
  rw [hdiv, ← hlineEq]
  congr 1
  rw [lineDist, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.sum_eq_single (c i)]
  · rw [PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply, Function.update_eq_self]
    congr 1
    congr 1
    ext w
    simp [Function.update_eq_self]
  · intro x _ hx
    have h0 : ((A (Function.update c i x)).map fun w => (x, w)).toOuterMeasure
        ({cw | V (Function.update c i cw.1) cw.2} ∩ {cw | cw.1 = c i}) = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      have hemp : (fun w => (x, w)) ⁻¹'
          ({cw | V (Function.update c i cw.1) cw.2} ∩ {cw | cw.1 = c i}) = ∅ := by
        ext w; simp [hx]
      rw [hemp]; simp
    simp [h0]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Per-challenge lower bound for `coordWiseExtractorAt` before averaging over `c ∈ C^ℓ`. -/
theorem coordWiseExtractor_pointwise {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) (c : Fin ℓ → C) :
    let p : (Fin ℓ → C) → ℝ≥0∞ := fun c' => (A c').toOuterMeasure {w | V c' w}
    p c ≤ (coordWiseExtractorAt A V c).toOuterMeasure {o | o.isSome} +
      p c * ∑ i : Fin ℓ, ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
        (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x))) := by
  classical
  intro p
  rw [coordWiseExtractorAt, PMF.toOuterMeasure_bind_apply]
  have hptW : ∀ w : W, Set.indicator {w | V c w} (⇑(A c)) w ≤
      A c w * (if hV : V c w then
        if hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
            cw ∈ (lineDist A c i).support then
          ((pmfPi fun i : Fin ℓ =>
            (lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} (hpos i)).map
            fun forks =>
              if ∀ i : Fin ℓ, (forks i).1 ≠ c i then
                some (CoordWiseOutput.mk c w (fun i => Function.update c i (forks i).1)
                  (fun i => (forks i).2))
              else none).toOuterMeasure {o | o.isSome}
        else (PMF.pure (none : Option (CoordWiseOutput C W ℓ))).toOuterMeasure {o | o.isSome}
      else (PMF.pure (none : Option (CoordWiseOutput C W ℓ))).toOuterMeasure {o | o.isSome}) +
      Set.indicator {w | V c w} (⇑(A c)) w *
        ∑ i : Fin ℓ, ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
          (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x))) := by
    intro w
    by_cases hV : V c w
    · by_cases hw : w ∈ (A c).support
      · have hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
            cw ∈ (lineDist A c i).support :=
          fun i => lineDist_exists_accept A V hw hV i
        rw [Set.indicator_of_mem hV, dite_eq_left hV, dite_eq_left hpos, ← mul_add]
        refine le_mul_of_one_le_right zero_le ?_
        let ds := fun i : Fin ℓ =>
          (lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} (hpos i)
        have h1 : (1 : ℝ≥0∞) ≤ (pmfPi ds).toOuterMeasure {f | ∀ i, (f i).1 ≠ c i} +
            (pmfPi ds).toOuterMeasure {f | ∃ i, (f i).1 = c i} := by
          have huniv : (Set.univ : Set (Fin ℓ → C × W)) ⊆
              {f | ∀ i, (f i).1 ≠ c i} ∪ {f | ∃ i, (f i).1 = c i} := fun f _ => by
            by_cases h : ∀ i, (f i).1 ≠ c i
            · exact Or.inl h
            · push Not at h; exact Or.inr h
          have h1univ : (1 : ℝ≥0∞) = (pmfPi ds).toOuterMeasure Set.univ := by
            rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
          exact (h1univ.trans_le (MeasureTheory.measure_mono huniv)).trans
            (MeasureTheory.measure_union_le _ _)
        have hmap : ((pmfPi ds).map fun forks =>
            if ∀ i : Fin ℓ, (forks i).1 ≠ c i then
              some (CoordWiseOutput.mk c w (fun i => Function.update c i (forks i).1)
                (fun i => (forks i).2))
            else none).toOuterMeasure {o | o.isSome} =
            (pmfPi ds).toOuterMeasure {f | ∀ i, (f i).1 ≠ c i} := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1; ext f; by_cases h : ∀ i, (f i).1 ≠ c i <;> simp [h]
        rw [hmap]
        have hbad : (pmfPi ds).toOuterMeasure {f | ∃ i, (f i).1 = c i} ≤
            ∑ i : Fin ℓ, ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
              (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x))) :=
          (toOuterMeasure_pmfPi_exists_le ds (fun i cw => cw.1 = c i)).trans_eq
            (Finset.sum_congr rfl fun i _ => filter_lineDist_hit_eq A V c i (hpos i))
        exact h1.trans (by gcongr)
      · have h0 : A c w = 0 := by simpa [PMF.mem_support_iff] using hw
        simp [Set.indicator, hV, h0]
    · simp [Set.indicator, hV]
  calc p c = ∑' w, Set.indicator {w | V c w} (⇑(A c)) w := PMF.toOuterMeasure_apply _ _
    _ ≤ ∑' w, (A c w * _ + Set.indicator {w | V c w} (⇑(A c)) w *
          ∑ i : Fin ℓ, ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
            (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x)))) :=
        tsum_le_tsum hptW
    _ = _ := by
        rw [tsum_add, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
        congr 1
        exact tsum_congr fun a => congrArg (A c a * ·) (by split_ifs <;> rfl)

/-- **Theorem 7 (Coordinate-Wise Extraction)** ([NguyenSetty2026], Section 4, p. 22):
for any finite nonempty challenge set `C`, length `ℓ`, prover `A : (Fin ℓ → C) → PMF W`, and
acceptance predicate `V : (Fin ℓ → C) → W → Prop`, the acceptance probability of `A` on a uniform
challenge `c ← C^ℓ` is bounded by the success probability of `coordWiseExtractor A V` plus
`ℓ / |C|`. -/
theorem coordWiseExtractor_sound {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) :
    ((PMF.uniformOfFintype (Fin ℓ → C)).bind fun c =>
        (A c).map fun w => (c, w)).toOuterMeasure {cw | V cw.1 cw.2} ≤
      (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
        (ℓ : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  classical
  let p : (Fin ℓ → C) → ℝ≥0∞ := fun c => (A c).toOuterMeasure {w | V c w}
  have hLHS : ((PMF.uniformOfFintype (Fin ℓ → C)).bind fun c =>
      (A c).map fun w => (c, w)).toOuterMeasure {cw | V cw.1 cw.2} =
      ∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ * p c := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ENNReal.inv_pow, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hLHS]
  calc ∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ * p c
      ≤ ∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
          ((coordWiseExtractorAt A V c).toOuterMeasure {o | o.isSome} +
            p c * ∑ i : Fin ℓ, ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
              (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x)))) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_right (coordWiseExtractor_pointwise A V c) _
    _ = (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
          ∑ i : Fin ℓ, ∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
            (p c * ((Fintype.card C : ℝ≥0∞)⁻¹ * p c /
              (∑ x : C, (Fintype.card C : ℝ≥0∞)⁻¹ * p (Function.update c i x)))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [coordWiseExtractor, PMF.toOuterMeasure_bind_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
        · rw [Finset.sum_comm]
    _ ≤ (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
          ∑ _i : Fin ℓ, (Fintype.card C : ℝ≥0∞)⁻¹ :=
        add_le_add_right (Finset.sum_le_sum fun i _ =>
          lineAvg_sum_div_le p (fun c => Probability.PMF.toOuterMeasure_le_one (A c) _) i) _
    _ = (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
          (ℓ : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
        simp [div_eq_mul_inv]

end CoordinateWiseExtraction

end Cslib.Crypto.Protocols.Neo
