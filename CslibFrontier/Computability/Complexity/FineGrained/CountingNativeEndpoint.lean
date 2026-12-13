/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsificationUniform
import CslibFrontier.Computability.Complexity.FineGrained.CountingParameterBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
public import CslibFrontier.Computability.Complexity.FineGrained.CountingEndpoint
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceExactness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared

/-!
# Native declared-variable counting and the ETH/SETH consequences

For every fixed clause-width bound `k`, this module constructs one native counter on the full
external input `(N, φ)`, encoded by `encProd encUnary encCNF`. It returns the number of satisfying
assignments on `Finset.range N` when `validDeclaredInput k N φ` holds, and zero otherwise.
The contract covers every input, including small and zero declared sizes.

Time is bounded by `c * (2 ^ (A * interpolationScale N) * (L + 1) ^ e) + c`, and independent
workspace by `a * (L + 1) ^ b`, where `L` is the original external encoded input length. The
counter, both natural-valued resource functions, and all natural constants are fixed before the
input is supplied. No leaf, branch, schedule, certificate, or semantic hypothesis remains.

The proof combines uniform counting sparsification with Anton Kovsharov's concrete bounded-
incidence branch evaluator, its native resource certificates and exactness theorem, and the
normalized sparse leaf interface. The selected validity guard avoids charging invalid-support
inputs for their occurring-support search clock. The downstream bridge charges dense relabeling
in the original CNF encoding and derives subexponential-time `k`-SAT, zero SAT exponents, `¬ETH`,
and `¬SETH`.

The quantitative bound is the interpolation-scale conclusion of Sections 3–6 and Appendices A–B
of [OpenAI2026ETH]. It does not assert the sharper Appendix D runtime from Theorem 1.1.

## Main results

* `CountingNativeEndpoint.exists_declaredCounter`: exact guarded declared counting with fixed
  native witnesses and independent time and polynomial workspace on every input.
* `CountingNativeEndpoint.decidableInSubexpTime_KSAT`: subexponential-time `k`-SAT for every `k`.
* `CountingNativeEndpoint.satExponent_eq_zero`, `CountingNativeEndpoint.not_ETH`, and
  `CountingNativeEndpoint.not_SETH`: the fine-grained complexity consequences.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Sections 3–6 and
  Appendices A–B, through the imported counting and leaf interfaces.
-/

/-! ## Parameters and original input charges -/

namespace Cslib.Complexity.CountingNativeEndpointPrep

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff)
open Cslib.Logic.PL.ClauseSet.Sparsification Turing.MultiTapeTM
open CountingSparsify SubexponentialSAT SubexponentialSAT.ReplacementParams
open SubexponentialSAT.SparseCountingScale Filter

private def width (k : ℕ) : ℕ := max 2 k
private def divisor (n : ℕ) : ℕ := BranchedSparseCNFCounter.leafSearchDivisor n
private def thresholdBase (k n : ℕ) : ℕ := BranchedSparseCNFCounter.leafThresholdBase k n
private def depthCoeff (k n : ℕ) : ℕ := countingDepthCoeff (width k) (thresholdBase k n)

private theorem two_le_width (k : ℕ) : 2 ≤ width k := le_max_left _ _
private theorem le_width (k : ℕ) : k ≤ width k := le_max_right _ _
private theorem one_le_divisor (n : ℕ) : 1 ≤ divisor n := le_max_left _ _
private theorem two_le_thresholdBase (k n : ℕ) : 2 ≤ thresholdBase k n :=
  two_le_countingThresholdBase _ _

private theorem computableInPolyTime_divisor :
    ComputableInPolyTime divisor encUnary encNat := by
  have hid : ComputableInPolyTime id encUnary encUnary := by
    polytime
  have hgroups : ComputableInPolyTime numGroups encUnary encNat :=
    ParameterCheck.computableInPolyTime_numGroups.comp
      (ComputableInPolyTime.unary_to_binary.comp hid)
  unfold divisor BranchedSparseCNFCounter.leafSearchDivisor
  exact ComputableInPolyTime.binary_max' (by fun_prop) hgroups

private theorem computableInPolyTime_thresholdBase (k : ℕ) :
    ComputableInPolyTime (thresholdBase k) encUnary encNat :=
  (computableInPolyTime_countingThresholdBase (width k)).comp computableInPolyTime_divisor

private theorem computableInPolyTime_thresholdCompare (k : ℕ) :
    ComputableInPolyTime
      (fun (n, j, count) => decide (countingThreshold (thresholdBase k n) j ≤ count))
      (encProd encUnary (encProd encUnary encUnary)) encBool :=
  computableInPolyTime_countingThreshold_le_binary.comp
    (((computableInPolyTime_thresholdBase k).comp (by polytime)).prod (by polytime))

private theorem treeBound (k n : ℕ) :
    CountingTreeBound (thresholdBase k n) (width k) (divisor n) (depthCoeff k n)
      ((by decide : 1 ≤ 2).trans (two_le_thresholdBase k n))
      ((by decide : 1 ≤ 2).trans (two_le_width k)) :=
  countingTreeBound_countingThresholdBase _ (one_le_divisor n)

private theorem polyBounded_depthCoeff_full (k : ℕ) :
    PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length)
      (fun x => depthCoeff k x.1) := by
  have hN : PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length)
      (fun x => x.1) := by growth_poly
  simpa [depthCoeff, thresholdBase, divisor, width, BranchedSparseCNFCounter.leafThresholdBase,
    BranchedSparseCNFCounter.leafSearchDivisor] using
    (polyBounded_countingDepthCoeff_numGroups (two_le_width k) hN)

end Cslib.Complexity.CountingNativeEndpointPrep

/-! ## All-input clamped round estimate -/

namespace Cslib.Complexity.SubexponentialSAT

open Filter ReplacementParams

/-- One fixed natural coefficient bounds the clamped round count, including its extra terminal
step, for every `N` and `v ≤ N`. No lower bound on `N` or `numGroups N` is assumed. -/
private theorem exists_clamped_rounds_le_interpolationScale :
    ∃ C : ℕ, 0 < C ∧ ∀ N v : ℕ, v ≤ N →
      ((2 ^ (v / max 1 (numGroups N) + 2) + 1 : ℕ) : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ ((16 : ℝ) * interpolationScale N) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (SparseCountingScale.eventually_two_le_numGroups.and
      SparseCountingScale.eventually_div_numGroups_le)
  let C : ℕ := 2 ^ (N₀ + 2) + 5
  refine ⟨C, by dsimp [C]; positivity, fun N v hv => ?_⟩
  have hscale : (1 : ℝ) ≤ (2 : ℝ) ^ ((16 : ℝ) * interpolationScale N) :=
    Real.one_le_rpow one_le_two (mul_nonneg (by norm_num) (interpolationScale_nonneg N))
  by_cases hN : N < N₀
  · have hexp : v / max 1 (numGroups N) + 2 ≤ N₀ + 2 :=
      Nat.add_le_add_right ((Nat.div_le_self _ _).trans (hv.trans hN.le)) 2
    have hrounds : 2 ^ (v / max 1 (numGroups N) + 2) + 1 ≤ C := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
      dsimp [C]
      omega
    exact (Nat.cast_le.mpr hrounds).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg C) hscale)
  · obtain ⟨hgroups, hdiv⟩ := hN₀ N (Nat.le_of_not_lt hN)
    have hclamp : max 1 (numGroups N) = numGroups N := max_eq_right (by omega)
    have hexp : ((v / max 1 (numGroups N) : ℕ) : ℝ) ≤ 16 * interpolationScale N := by
      calc
        ((v / max 1 (numGroups N) : ℕ) : ℝ) ≤ (v : ℝ) / (max 1 (numGroups N) : ℕ) :=
          Nat.cast_div_le
        _ ≤ (N : ℝ) / (numGroups N : ℝ) := by
          rw [hclamp]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)
        _ ≤ (16 : ℝ) * interpolationScale N := hdiv
    have htwo : (2 : ℝ) ^ (v / max 1 (numGroups N)) ≤
        (2 : ℝ) ^ ((16 : ℝ) * interpolationScale N) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    have hrounds : ((2 ^ (v / max 1 (numGroups N) + 2) + 1 : ℕ) : ℝ) ≤
        5 * (2 : ℝ) ^ ((16 : ℝ) * interpolationScale N) := by
      rw [Nat.pow_add]
      cast_nlinarith
    have hC : (5 : ℝ) ≤ C := Nat.cast_le.mpr (Nat.le_add_left 5 _)
    exact hrounds.trans (mul_le_mul_of_nonneg_right hC (by positivity))

end Cslib.Complexity.SubexponentialSAT

/-! ## Dense counting and SAT consequences -/

namespace Cslib.Complexity.CountingNativeEndpointConsequencesPrep

open Cslib.Logic.PL Turing.MultiTapeTM CountingSparsify SubexponentialSAT
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff)

private abbrev Input := ℕ × CNF ℕ
private abbrev encInput := encProd encUnary encCNF
private def declareInput (φ : CNF ℕ) : Input := (φ.numVars, φ)

private theorem computableInPolyTime_declareInput :
    ComputableInPolyTime declareInput encCNF encInput := by
  polytime [declareInput]

private theorem length_declareInput (φ : CNF ℕ) :
    (encInput (declareInput φ)).length + 1 ≤ 3 * ((encCNF φ).length + 1) := by
  have hn := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  enc_len [declareInput, encInput]

private theorem dense_spec {k : ℕ} {count : Input → ℕ}
    (hspec : ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0)
    {ψ : CNF ℕ} (hw : ∀ cl ∈ ψ, cl.length ≤ k)
    (hdense : ψ.vars.toFinset = Finset.range ψ.numVars) :
    count (declareInput ψ) = ψ.modelCountOn (Finset.range ψ.numVars) := by
  have hv := validDeclaredInput_eq_true_iff.mpr ⟨hw, hdense.subset⟩
  simpa only [declareInput, hv, ↓reduceIte] using hspec (declareInput ψ)

/-- Construct the common allowance needed by the existing dense-counting bridge only after
charging preparation and transferring the independent workspace bound to `encCNF`. -/
private theorem exists_common_dense_resources {count : Input → ℕ} {T S : Input → ℕ}
    (hcount : ComputableInO count encInput encNat T S) {A c e a b : ℕ}
    (hT : ∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
      (((encInput x).length : ℝ) + 1) ^ e) + c)
    (hS : ∀ x, S x ≤ a * ((encInput x).length + 1) ^ b) :
    ∃ t : CNF ℕ → ℕ, ∃ C E : ℕ,
      ComputableInO (fun φ => count (declareInput φ)) encCNF encNat t t ∧
      ∀ φ, (t φ : ℝ) ≤ C * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale φ.numVars) *
        (((encCNF φ).length : ℝ) + 1) ^ E) + C := by
  obtain ⟨d, _, hp⟩ := computableInPolyTime_declareInput.exists_degree
  have hcomp := hcount.comp hp.inO
  let P (φ : CNF ℕ) := ((encCNF φ).length + 1) ^ d + S (declareInput φ)
  have hP : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) P := by
    have hspace : PolyBounded (fun x => (encInput x).length) S := PolyBounded.of_forall_le a b hS
    dsimp only [P]
    growth_poly [computableInPolyTime_declareInput]
  obtain ⟨p, q, hP⟩ := hP.exists_le
  let t (φ : CNF ℕ) := P φ + T (declareInput φ)
  let C := p + c * 3 ^ e + c
  refine ⟨t, C, q + e, hcomp.mono_le (fun φ => ?_) (fun φ => ?_), fun φ => ?_⟩
  · dsimp only [t, P]
    omega
  · dsimp only [t, P]
    omega
  · let Y : ℝ := (encCNF φ).length + 1
    let X : ℝ := (2 : ℝ) ^ ((A : ℝ) * interpolationScale φ.numVars)
    have hY : 1 ≤ Y := by dsimp [Y]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hX : 1 ≤ X :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg A) (interpolationScale_nonneg _))
    have hYq : Y ^ q ≤ Y ^ (q + e) := pow_le_pow_right₀ hY (by omega)
    have hYe : Y ^ e ≤ Y ^ (q + e) := pow_le_pow_right₀ hY (by omega)
    have hYP : Y ^ (q + e) ≤ X * Y ^ (q + e) :=
      le_mul_of_one_le_left (by positivity) hX
    have hPr : (P φ : ℝ) ≤ p * Y ^ q := by
      dsimp only [Y]
      exact_mod_cast hP φ
    have hlen : ((encInput (declareInput φ)).length : ℝ) + 1 ≤ 3 * Y := by
      dsimp only [Y]
      exact_mod_cast length_declareInput φ
    have hpower : (((encInput (declareInput φ)).length : ℝ) + 1) ^ e ≤
        (3 : ℝ) ^ e * Y ^ (q + e) := by
      calc
        _ ≤ (3 * Y) ^ e := pow_le_pow_left₀ (by positivity) hlen e
        _ = 3 ^ e * Y ^ e := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hYe (by positivity)
    have hPfinal : (P φ : ℝ) ≤ p * (X * Y ^ (q + e)) :=
      hPr.trans (mul_le_mul_of_nonneg_left (hYq.trans hYP) (Nat.cast_nonneg p))
    have hTfinal : (T (declareInput φ) : ℝ) ≤
        (c : ℝ) * 3 ^ e * (X * Y ^ (q + e)) + c := by
      have hT' := hT (declareInput φ)
      change (T (declareInput φ) : ℝ) ≤
        c * (X * (((encInput (declareInput φ)).length : ℝ) + 1) ^ e) + c at hT'
      refine hT'.trans ?_
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpower (by positivity : 0 ≤ X)) (Nat.cast_nonneg c)
      nlinarith
    change ((P φ + T (declareInput φ) : ℕ) : ℝ) ≤ C * (X * Y ^ (q + e)) + C
    dsimp only [C]
    cast_linarith [mul_nonneg (Nat.cast_nonneg c) (by positivity : 0 ≤ X * Y ^ (q + e)),
      show (0 : ℝ) ≤ c * 3 ^ e by positivity]

private theorem KSAT_of_declared_contract {k : ℕ} {count : Input → ℕ} {T S : Input → ℕ}
    (hcount : ComputableInO count encInput encNat T S)
    (hspec : ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0) {A c e a b : ℕ}
    (hT : ∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
      (((encInput x).length : ℝ) + 1) ^ e) + c)
    (hS : ∀ x, S x ≤ a * ((encInput x).length + 1) ^ b) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars := by
  obtain ⟨t, C, E, hc, ht⟩ := exists_common_dense_resources hcount hT hS
  exact DecidableInSubexpTime.KSAT_of_dense_modelCount_interpolationScale hc
    (fun _ hw hdense => dense_spec hspec hw hdense) ht

end Cslib.Complexity.CountingNativeEndpointConsequencesPrep

/-! ## Uniform search and normalized leaf assembly -/

namespace Cslib.Complexity.CountingNativeEndpointPrep

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.ClauseSet.Sparsification Turing.MultiTapeTM Cslib.GenericRAM
open CountingSparsify SubexponentialSAT SubexponentialSAT.SparsePolyCounter
open BranchedSparseCNFCounter
open Sparsify (rounds)

/-- Generic declared join; its leaf premises are discharged by the frozen #1337 interface below. -/
private theorem exists_declared_contract_of_leaf (k : ℕ) (g : (ℕ × CNF ℕ) → ℕ)
    {t s : (ℕ × CNF ℕ) → ℕ} (hg : ComputableInO g (encProd encUnary encCNF) encNat t s)
    (hcorrect : ∀ n ψ, (∀ cl ∈ ψ, cl.length ≤ k) →
      ψ.vars.toFinset ⊆ Finset.range n → g (n, ψ) = ψ.modelCount)
    (hcap : ∀ x : (ℕ × CNF ℕ), g x ≤ 2 ^ x.2.numVars)
    (hspace : PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length) s)
    (Cₜ dₜ Aₜ : ℕ)
    (htime : ∀ x : (ℕ × CNF ℕ), x.2.length ≤ leafOccBound k x.1 * x.1 + 1 →
      (t x : ℝ) ≤ Cₜ * ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ dₜ *
        (2 : ℝ) ^ ((Aₜ : ℝ) * interpolationScale x.1)) :
    ∃ (count : (ℕ × CNF ℕ) → ℕ) (T S : (ℕ × CNF ℕ) → ℕ) (A c e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) := by
  obtain ⟨Cq, _, hq⟩ := exists_clamped_rounds_le_interpolationScale
  refine exists_declaredCounterOfSchedule k divisor (thresholdBase k) (depthCoeff k) (width k)
    interpolationScale computableInPolyTime_divisor (computableInPolyTime_thresholdCompare k)
    ((by decide : 1 ≤ 2).trans (two_le_width k)) (two_le_thresholdBase k) (le_width k)
    (treeBound k) (polyBounded_depthCoeff_full k) (fun n => interpolationScale_nonneg n)
    hg (fun n ψ hw hsub _ => hcorrect n ψ hw hsub) hcap hspace Cₜ dₜ Aₜ 16 Cq
    (fun x hlen => htime x (by
      rw [← show leafOccBound k x.1 = occBound (width k) (thresholdBase k x.1) by
        rw [leafOccBound_eq_occBound, width, thresholdBase]] at hlen
      exact hlen))
    (fun x hx => by
      have h := hq x.1 x.2.numVars (schedule_numVars_le hx)
      simp only [rounds, CNF.length_distinctVars, divisor, leafSearchDivisor] at h ⊢
      rw [Nat.cast_ofNat]
      exact h)

/-- The accepted full declared-count telescope, conditional privately only on the remaining
concrete branch evaluator obligations. No leaf, prefix, clock or final-guard premise remains. -/
private theorem exists_declared_contract (k N₀_branch : ℕ) {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space)
    (hbr_time : BranchPolylogTimeBound N₀_branch cBranch) :
    ∃ (count : (ℕ × CNF ℕ) → ℕ) (T S : (ℕ × CNF ℕ) → ℕ) (A c e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) := by
  have hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n' := by
    intro n' eqs' hf
    rw [hbranch n' eqs' hf]
    exact HeavyBranchFold.rootCount_le_two_pow n' eqs'
  obtain ⟨N₀_leaf, N₀_top, Cₜ, dₜ, Aₜ, _, ht⟩ :=
    exists_branchedSparseCNF_time_bound k N₀_branch cBranch hbound hs_br hbr_time
  let leaf := branchedSparseCNFLeafCounter k N₀_leaf N₀_top N₀_branch branchEval
  let cg := branchedSparseCNFLeafCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound
  let pad (x : (ℕ × CNF ℕ)) : (Unit × ℕ) × CNF ℕ := (((), x.1), x.2)
  have hpad : ComputableInPolyTime pad (encProd encUnary encCNF) encLeafInput := by
    unfold pad
    polytime
  obtain ⟨dPad, _, hdeg⟩ := hpad.exists_degree
  have hg := cg.computes.comp hdeg.inO
  have hspace : PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length)
      (fun x => (((encProd encUnary encCNF) x).length + 1) ^ dPad + cg.space (pad x)) := by
    have hleafSpace := polyBounded_branchedSparseCNFLeafCertificate_space k N₀_leaf N₀_top
      N₀_branch cBranch hbound hs_br
    have hlen : ∀ x, (encLeafInput (pad x)).length =
        ((encProd encUnary encCNF) x).length + 2 := by
      intro x
      enc_len [pad, encUnit_apply, encLeafInput]
    growth_poly
  let dBig := max dPad dₜ
  let Cbig := Cₜ * 3 ^ dₜ + 1
  have htime : ∀ x : (ℕ × CNF ℕ), x.2.length ≤ leafOccBound k x.1 * x.1 + 1 →
      (((((encProd encUnary encCNF) x).length + 1) ^ dPad + cg.time (pad x) : ℕ) : ℝ) ≤
        (Cbig : ℝ) * ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ dBig *
          (2 : ℝ) ^ ((Aₜ : ℝ) * interpolationScale x.1) := by
    intro x hx
    have hleaf := (ht (pad x) (by simpa [pad] using hx)).2
    have hlen : (encLeafInput (pad x)).length =
        ((encProd encUnary encCNF) x).length + 2 := by
      enc_len [pad, encUnit_apply, encLeafInput]
    set Y : ℝ := (2 : ℝ) ^ ((Aₜ : ℝ) * interpolationScale x.1)
    set L : ℝ := (((encProd encUnary encCNF) x).length : ℝ) + 1
    have hL1 : (1 : ℝ) ≤ L := by
      dsimp [L]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hY : (1 : ℝ) ≤ Y :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (interpolationScale_nonneg _))
    have h3 : ((encLeafInput (pad x)).length + 1 : ℝ) ≤ 3 * L := by
      rw [hlen, Nat.cast_add, Nat.cast_ofNat]
      dsimp [L]
      linarith
    have hreal : (cg.time (pad x) : ℝ) ≤ (Cₜ : ℝ) * (3 : ℝ) ^ dₜ * L ^ dₜ * Y := by
      refine hleaf.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc (Cₜ : ℝ) * ((encLeafInput (pad x)).length + 1) ^ dₜ
          ≤ (Cₜ : ℝ) * (3 * L) ^ dₜ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) (Nat.cast_nonneg _)
        _ = (Cₜ : ℝ) * (3 : ℝ) ^ dₜ * L ^ dₜ := by rw [mul_pow, ← mul_assoc]
    have hpadR : (((((encProd encUnary encCNF) x).length + 1) ^ dPad : ℕ) : ℝ) ≤
        L ^ dBig * Y := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact (pow_le_pow_right₀ hL1 (Nat.le_max_left _ _)).trans
        (le_mul_of_one_le_right (pow_nonneg (by linarith : (0 : ℝ) ≤ L) _) hY)
    rw [Nat.cast_add]
    refine (poly_add_rpow_le (L := L) (Y := Y) (C' := (Cₜ : ℝ) * (3 : ℝ) ^ dₜ)
        (d := dBig) (e := dₜ) hL1 (by positivity) (by positivity) (Nat.le_max_right _ _)
        hpadR hreal).trans ?_
    simp [Cbig, Y, mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact exists_declared_contract_of_leaf k (fun x => leaf (pad x)) hg
    (fun n ψ hw hsub => branchedSparseCNFLeafCounter_eq_modelCount hbranch () n ψ hw hsub)
    (fun x => branchedSparseCNFLeafCounter_le_two_pow_numVars k N₀_leaf N₀_top N₀_branch
      branchEval (pad x))
    hspace Cbig dBig Aₜ htime

end Cslib.Complexity.CountingNativeEndpointPrep

/-! ## Concrete bounded-incidence resources -/

namespace Cslib.Complexity.CountingNativeEndpointPrep

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.GenericRAM Turing.MultiTapeTM
open CountingSparsify SubexponentialSAT SubexponentialSAT.SparsePolyCounter

/-- Specialize the reviewed declared-count contract to the published native bounded-incidence
resources. Its local exactness premise is discharged by the public endpoint below. No restriction
is added to the external inputs or to the global polynomial workspace bound. -/
private theorem exists_declared_contract_of_boundedIncidence (k N₀_branch : ℕ)
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      evalBoundedIncidenceBranch (prepareBranchEvalInput (n', eqs')) =
        HeavyBranchFold.rootCount n' eqs') :
    ∃ (count : (ℕ × CNF ℕ) → ℕ) (T S : (ℕ × CNF ℕ) → ℕ) (A c e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) :=
  exists_declared_contract k N₀_branch boundedIncidenceBranchCertificate hbranch
    polyBounded_boundedIncidenceBranchCertificate_space
    (branchPolylogTimeBound_boundedIncidenceBranchCertificate N₀_branch)

end Cslib.Complexity.CountingNativeEndpointPrep

/-! ## Unconditional native endpoint -/

namespace Cslib.Complexity.CountingNativeEndpoint

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM
open SubexponentialSAT SubexponentialSAT.SparsePolyCounter

/-- For each fixed width bound, one native counter computes the exact guarded declared-variable
model count on every unary-size/CNF input. Both resource functions and all constants are fixed
before the input; time uses the interpolation scale and workspace is polynomial in the original
external encoded input length. -/
public theorem exists_declaredCounter (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (A c e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.1) *
        (((encProd encUnary encCNF x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * ((encProd encUnary encCNF x).length + 1) ^ b) :=
  CountingNativeEndpointPrep.exists_declared_contract_of_boundedIncidence k 0
    (fun _ _ hfeas => evalBoundedIncidenceBranch_eq_rootCount hfeas)

/-- Every fixed-width `k`-SAT problem is decidable in subexponential time in its number of
occurring variables, with the CNF encoded in the native model. Arbitrary variable labels are
handled by the existing dense-relabeling bridge. -/
public theorem decidableInSubexpTime_KSAT (k : ℕ) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars := by
  obtain ⟨count, T, S, A, c, e, a, b, hc, hspec, hT, hS⟩ := exists_declaredCounter k
  exact CountingNativeEndpointConsequencesPrep.KSAT_of_declared_contract hc hspec hT hS

/-- The SAT exponent vanishes for every fixed clause width. -/
public theorem satExponent_eq_zero (k : ℕ) : satExponent k = 0 :=
  satExponent_eq_zero_of_decidableInSubexpTime (decidableInSubexpTime_KSAT k)

/-- The native counting construction refutes the Exponential Time Hypothesis. -/
public theorem not_ETH : ¬ETH :=
  not_not_intro (decidableInSubexpTime_KSAT 3)

/-- The native counting construction refutes the Strong Exponential Time Hypothesis. -/
public theorem not_SETH : ¬SETH :=
  not_SETH_of_forall_decidableInSubexpTime decidableInSubexpTime_KSAT

end Cslib.Complexity.CountingNativeEndpoint
