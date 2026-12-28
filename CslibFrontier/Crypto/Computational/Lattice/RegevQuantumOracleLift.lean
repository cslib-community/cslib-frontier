/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool
public import CslibFrontier.Crypto.Computational.Lattice.RegevTorusSampler
public import CslibFrontier.Crypto.Computational.SIS.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.IIDApprox
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Pool-Fed Quantum Dual `BDD` and Uniform Seeded Torus-Sampling Budgets

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), wiring the
stateless `q`-adic lifting fold of `CslibFrontier.Crypto.Computational.Lattice.QAdicLift` to a
fixed-width unitary quantum LWE oracle (`Cslib.Crypto.QuantumLWESolverCircuit`) for pool-fed
dual-lattice `BDD` (`quantumDualBDDFromPool`), and certifying uniform coin budgets for seeded batch
fine-grid torus sampling (`exists_batchRegevTorus_seeded_budget`). This module is **not**
registered in `CslibFrontierResults/` and claims no exact theorem-level correspondence with
[Regev2009].

## Scope and model boundaries

* **Quantum oracle model:** Backed by a fixed-width unitary `QuantumLWESolverCircuit` inside
  `IsHybridQPTOn`, reusing `QAdicLift.eval_qAdicLiftProbIndexed_eq_foldlM` and
  `QAdicLift.qAdicLiftProb_succProb_ge_dual` via the dyadic `ProbComp` semantic bridge.
* **Discrete fine-grid torus samples:** Uses `sampleRegevTorus` on `ZMod (q * 2 ^ g)` rather than
  continuous torus Gaussians.

## Main definitions

* `Cslib.Crypto.quantumLiftLoopPMF`: stateless round-indexed `PMF` `q`-adic lifting fold.
* `Cslib.Crypto.quantumTorusModQFromBatch`, `Cslib.Crypto.quantumDualBDDFromPool`: pool-fed
  fine-grid torus dual-lattice `BDD` backed by a `QuantumLWESolverCircuit`.
* `Cslib.Crypto.qftGridTargetOfBits`, `Cslib.Crypto.unscaleTargetVec`,
  `Cslib.Crypto.roundStepInputQ`, `Cslib.Crypto.roundDecodeInstQ`, `Cslib.Crypto.QRoundTuple`,
  `Cslib.Crypto.encQRoundTuple`: grid-target extraction and round-context tuples.

## Main results

* `Cslib.Crypto.isHybridQPTOn_quantumDualBDDFromPool`,
  `Cslib.Crypto.quantumDualBDDFromPool_succProb_ge_of_closeTo`: unconditional `IsHybridQPTOn`
  certificate and `PMF`-general dual-`BDD` recovery bound.
* `Cslib.Crypto.qftGridTargetOfBits_encodeVec`: exact agreement between bit-level grid decoding
  and `qftGridTargetList`.
* `Cslib.Crypto.exists_batchRegevTorus_seeded_budget`: uniform seeded evaluator and coin budget for
  batch fine-grid torus sampling across all grid targets and lifting prefixes.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp Cslib.Quantum Cslib.Quantum.GateCode
open Module ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable QAdicLiftInput QuantumDGSInput
open scoped RatTable RegevScheduleInput RegevStepInput RegevStepParams RegevTorusInput

/-! ### 1. Pool-Fed Quantum-Oracle Dual `BDD` -/

section QuantumDualBDD

/-- Round-indexed `PMF` `q`-adic lifting loop matching both deferred-measurement coherent lifting
and classical-outer `IsHybridQPTOn` dual-lattice `BDD`. -/
@[expose] noncomputable def quantumLiftLoopPMF (q K : ℕ) (M : RatTable) (t₀ : List ℚ)
    (O : ℕ → List ℚ → PMF (List ℤ)) : PMF (List ℤ) :=
  (Fin.foldlM K (fun resps i =>
    (O i.val (qAdicTargetAt q M t₀ resps)).map fun raw => resps ++ [raw]) []).map
    (qAdicFinish q M t₀)

/-- Single-round fine-grid torus mod-`q` oracle consuming an explicit batch from `pool` and
invoking `O.evalPMF a`. -/
@[expose] noncomputable def quantumTorusModQFromBatch {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (basisB : IntTable) (alphaSq : ℚ) (noiseBits : ℕ)
    (batch : List (List ℤ)) (t : List ℚ) : PMF (List ℤ) :=
  let sampInp := RegevTorusInput.ofPrecision basisB (q a) (g a) (alphaSq / 2) noiseBits t
  (ProbComp.eval (batch.mapM fun z => sampleRegevTorus (pure z) sampInp)).bind (O.evalPMF a)

/-- Pool-fed dual-lattice `BDD` solver backed by a `QuantumLWESolverCircuit` `O`. -/
@[expose] noncomputable def quantumDualBDDFromPool {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (alphaSq : ℚ) (noiseBits : ℕ) (pool : List (List ℤ)) (inp : BDDInput) : PMF (List ℤ) :=
  quantumLiftLoopPMF (q a) (dualLiftRounds inp.basisB inp.distSq) (intTableDualBasis inp.basisB)
    inp.target fun i t =>
      quantumTorusModQFromBatch O a inp.basisB alphaSq noiseBits
        (BitString.listBlock (m a) pool i) t

private theorem length_encList_decodeSecretFixed_le (n q : ℕ) (bits : List Bool) :
    (encList encIntBin (decodeSecretFixed n q bits)).length ≤
      n * (2 * (lweModBits q + 1) + 1) := by
  refine (length_encList_le encIntBin _ (b := lweModBits q + 1) fun z hz => ?_).trans_eq
    (by simp [decodeSecretFixed])
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hrow
  have hlt : Turing.MultiTapeTM.ofBits (BitString.listRow (lweModBits q) j bits) <
      2 ^ lweModBits q :=
    lt_of_lt_of_le (Turing.MultiTapeTM.ofBits_lt_two_pow _)
      (Nat.pow_le_pow_right two_pos (by simp [BitString.listRow]))
  rw [length_encIntBin, Int.natAbs_natCast]
  have hsz := Nat.size_le.mpr hlt
  omega

section DualBDDHybridQPT

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc RegevTorusInput.enc

private theorem isHybridQPTOn_quantumDualBDDStep {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encA n q g m)
    (hn : ComputableInPolyTime n encA encUnary) (hq : ComputableInPolyTime q encA encNat)
    (hg : ComputableInPolyTime g encA encUnary) (hm : ComputableInPolyTime m encA encUnary)
    {ctx : β → α} {alphaSq : β → ℚ} {noiseBits : β → ℕ} {pool : β → List (List ℤ)}
    {inp : β → BDDInput}
    (hctx : ComputableInPolyTime ctx encB encA)
    (hα : ComputableInPolyTime alphaSq encB encRat)
    (hnb : ComputableInPolyTime noiseBits encB encUnary)
    (hpool : ComputableInPolyTime pool encB encDGSPool)
    (hinp : ComputableInPolyTime inp encB BDDInput.enc) :
    IsHybridQPTOn (encProd encB (encProd encUnary encDGSPool)) encDGSPool (fun
      | (b, idx, resps) =>
        (quantumTorusModQFromBatch O (ctx b) (inp b).basisB (alphaSq b) (noiseBits b)
          (BitString.listBlock (m (ctx b)) (pool b) idx)
          (qAdicTargetAt (q (ctx b)) (intTableDualBasis (inp b).basisB) (inp b).target
            resps)).map fun raw => resps ++ [raw]) := by
  let encS := encProd encB (encProd encUnary encDGSPool)
  have hM := computableInPolyTime_intTableDualBasis.comp (BDDInput.enc_basisB_polyTime hinp)
  have hb := fst encB (encProd encUnary encDGSPool)
  have hhalf : ComputableInPolyTime (fun x : β × ℕ × List (List ℤ) => alphaSq x.1 / 2)
      encS encRat := by have _ := hα.comp hb; realize_ppt
  have hmk := computableInPolyTime_regevTorusInput_ofPrecision
    (BDDInput.enc_basisB_polyTime (hinp.comp hb)) (hq.comp (hctx.comp hb)) (hg.comp (hctx.comp hb))
    hhalf (hnb.comp hb)
    (computableInPolyTime_qAdicTargetAt (hq.comp (hctx.comp hb)) (hM.comp hb)
      (BDDInput.enc_target_polyTime (hinp.comp hb)) ((snd _ _).comp (snd _ _)))
  have hbatch : ComputableInPolyTime
      (fun s : β × ℕ × List (List ℤ) => BitString.listBlock (m (ctx s.1)) (pool s.1) s.2.1)
      encS encDGSPool := by
    have _ := hm.comp (hctx.comp hb); have _ := hpool.comp hb; realize_ppt [BitString.listBlock]
  have hsingle :=
    (isPPTOn_sampleRegevTorus_input (id' (encIn := encList encIntBin)).isPPTOn).preprocess
      ((snd encS (encList encIntBin)).prod (hmk.comp (fst encS (encList encIntBin))))
  have hOeval := (O.isHybridQPTOn_evalPMF hn hq hg hm).preprocess
    ((hctx.comp (hb.comp (fst encS encLWESamples))).prod (snd encS encLWESamples))
  exact ((IsPPTOn.mapMWith hsingle hbatch).isHybridQPTOn.bind_with hOeval).map_with
    (by dsimp only [encS]; realize_ppt)

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDualBDDFromPool`. -/
theorem isHybridQPTOn_quantumDualBDDFromPool {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encA n q g m)
    (hn : ComputableInPolyTime n encA encUnary) (hq : ComputableInPolyTime q encA encNat)
    (hg : ComputableInPolyTime g encA encUnary) (hm : ComputableInPolyTime m encA encUnary)
    {ctx : β → α} {alphaSq : β → ℚ} {noiseBits : β → ℕ} {pool : β → List (List ℤ)}
    {inp : β → BDDInput}
    (hctx : ComputableInPolyTime ctx encB encA)
    (hα : ComputableInPolyTime alphaSq encB encRat)
    (hnb : ComputableInPolyTime noiseBits encB encUnary)
    (hpool : ComputableInPolyTime pool encB encDGSPool)
    (hinp : ComputableInPolyTime inp encB BDDInput.enc) :
    IsHybridQPTOn encB (encList encIntBin)
      (fun b => quantumDualBDDFromPool O (ctx b) (alphaSq b) (noiseBits b) (pool b) (inp b)) := by
  have hK := computableInPolyTime_dualLiftRounds.comp
    ((BDDInput.enc_basisB_polyTime hinp).prod (BDDInput.enc_distSq_polyTime hinp))
  have hM := computableInPolyTime_intTableDualBasis.comp (BDDInput.enc_basisB_polyTime hinp)
  let elemB (b : β) : ℕ := n (ctx b) * (2 * (lweModBits (q (ctx b)) + 1) + 1)
  have hsize : PolyBounded (fun b => (encB b).length)
      (fun b => dualLiftRounds (inp b).basisB (inp b).distSq * (2 * elemB b + 1)) := by
    have _ := hK.polyBounded; have _ := (hn.comp hctx).polyBounded
    have _ := (computableInPolyTime_lweModBits (hq.comp hctx)).polyBounded
    dsimp only [elemB]; growth_poly
  have hfold := (IsHybridQPTOn.finFoldlM_spec hK ((const ([] : List (List ℤ))).isHybridQPTOn)
    (step := fun b i resps =>
      (quantumTorusModQFromBatch O (ctx b) (inp b).basisB (alphaSq b) (noiseBits b)
        (BitString.listBlock (m (ctx b)) (pool b) i)
        (qAdicTargetAt (q (ctx b)) (intTableDualBasis (inp b).basisB) (inp b).target
          resps)).map fun raw => resps ++ [raw])
    ((isHybridQPTOn_quantumDualBDDStep O hn hq hg hm hctx hα hnb hpool hinp).congr
      fun ⟨_, _, _⟩ => rfl)
    (fun b i resps => resps.length = i ∧ ∀ v ∈ resps, (encList encIntBin v).length ≤ elemB b)
    (fun _ _ h => by simp [(PMF.mem_support_pure_iff _ _).mp h])
    (fun b i resps _ ⟨hlen, hall⟩ next hnext => by
      obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      obtain ⟨_, -, hraw'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hraw
      obtain ⟨_, -, hraw''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hraw'
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hraw''
      refine ⟨by simp [hlen], fun v hv => (List.mem_append.mp hv).elim (hall v) fun hv => ?_⟩
      rw [List.mem_singleton.mp hv]; exact length_encList_decodeSecretFixed_le ..)
    hsize (fun b i resps hi ⟨hlen, hall⟩ =>
      (length_encList_le (encList encIntBin) resps hall).trans
        (by rw [hlen]; exact Nat.mul_le_mul_right _ hi))).1
  exact (hfold.map_with
    (f := fun b resps => qAdicFinish (q (ctx b)) (intTableDualBasis (inp b).basisB)
      (inp b).target resps)
    (computableInPolyTime_qAdicFinish (hq.comp (hctx.comp (fst encB encDGSPool)))
      (hM.comp (fst encB encDGSPool))
      (BDDInput.enc_target_polyTime (hinp.comp (fst encB encDGSPool)))
      (snd encB encDGSPool))).congr fun b => by
    simp [quantumDualBDDFromPool, quantumLiftLoopPMF]

end DualBDDHybridQPT

private theorem quantumTorusModQ_singleRound_succProb_ge {α : Type} {encCtx : α ↪ List Bool}
    {nF qF gF mF : α → ℕ} (O : QuantumLWESolverCircuit encCtx nF qF gF mF) (a : α)
    {n noiseBits : ℕ} [NeZero (qF a)] (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (alphaSq : ℚ) (halphaSq : 0 < alphaSq) {r ε η δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hη0 : 0 ≤ η) (hη : √2 * (qF a : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) (ENNReal.ofReal η))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (hW : ∀ xs, ProbComp.eval (W xs) = O.evalPMF a xs)
    (hO : ∀ (s : Fin n → ZMod (qF a)) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (mF a) =>
        torusGridLWESample (qF a) (gF a) s (torusGridGaussian (qF a) (gF a) β)).bind fun X =>
        O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (qF a)) = s j}).toReal)
    (t' : Fin n → ℚ) (c' : Fin n → ℤ)
    (ht' : ‖WithLp.toLp 2 (fun i => (t' i : ℝ)) - dualLatticeVec B c'‖ ≤
      √(alphaSq : ℝ) * (qF a : ℝ) / (√2 * r)) :
    1 - (δ_lwe + (mF a : ℝ) * (η + (1 / 2 : ℝ) ^ noiseBits + 3 * ε)) ≤
      ((ProbComp.eval (regevModQOracle (mF a) (fun t =>
          sampleRegevTorus dgs (RegevTorusInput.ofPrecision (RowTable.ofMatrix B) (qF a) (gF a)
            (alphaSq / 2) noiseBits t)) W (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (qF a)) = (c' j : ZMod (qF a))}).toReal := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let e' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (t' i : ℝ)) - dualLatticeVec B c'
  have hre : r * ‖e'‖ ≤ (qF a : ℝ) * √(((alphaSq / 2 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Real.sqrt_div (Rat.cast_nonneg.mpr halphaSq.le),
      mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < √2 * r)).mp ht']
  have h1 := closeTo_eval_sampleRegevTorus_torusGridLWESample_of_mul_norm_le (intLattice B)
    (intLatticeBasis B hB) B (fun j => coe_intLatticeBasis_apply B hB j) dgs
    (RowTable.ofMatrix B) (qF a) (gF a) (alphaSq / 2) noiseBits (List.ofFn t') rfl rfl
    (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) r hr η hη0 hdgs
    (half_pos halphaSq) ⟨dualLatticeVec B c', dualLatticeVec_mem_dual hB c'⟩ e'
    (by ext i; simp [e']) ε hε hη hre
  rw [dualSecret_intLatticeBasis] at h1
  have hrep := ((h1.iid (mF a)).map List.ofFn).bind_left (O.evalPMF a)
  have hpi_eq : ((PMF.iid ((torusGridLWESample (qF a) (gF a) (fun j => (c' j : ZMod (qF a)))
        (torusGridGaussian (qF a) (gF a) √((r * ‖e'‖ / (qF a : ℝ)) ^ 2 +
          ((alphaSq / 2 : ℚ) : ℝ)))).map torusGridSampleToList) (mF a)).map List.ofFn) =
      (PMF.pi fun _ : Fin (mF a) => torusGridLWESample (qF a) (gF a)
        (fun j => (c' j : ZMod (qF a))) (torusGridGaussian (qF a) (gF a)
          √((r * ‖e'‖ / (qF a : ℝ)) ^ 2 + ((alphaSq / 2 : ℚ) : ℝ)))).map
        (fun X => List.ofFn fun i => torusGridSampleToList (X i)) := by
    rw [← PMF.iid_eq_pi, PMF.iid_map, PMF.map_comp]; rfl
  rw [← ProbComp.eval_replicate_iid, hpi_eq, PMF.bind_map, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (mF a))] at hrep
  have hd := hrep.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (qF a)) = (c' j : ZMod (qF a))}
  have hβeq : √((r * ‖e'‖ / (qF a : ℝ)) ^ 2 + ((alphaSq / 2 : ℚ) : ℝ)) =
      √((r * ‖e'‖ / (qF a : ℝ)) ^ 2 + (√(alphaSq : ℝ) / √2) ^ 2) := by
    congr 2
    rw [div_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr halphaSq.le), Real.sq_sqrt zero_le_two,
      Rat.cast_div, Rat.cast_ofNat]
  rw [hβeq] at hd
  have hβmem := regevNoiseWidth_mem_Icc (NeZero.pos (qF a)) hr
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)) (norm_nonneg e') ht'
  simp only [regevModQOracle, ProbComp.eval_bind, hW, Function.comp_def] at hd ⊢
  linarith [(abs_le.mp hd).1, hO (fun j => (c' j : ZMod (qF a))) _ hβmem]

/-- `PMF`-general dual-lattice `BDD` recovery bound for `quantumDualBDDFromPool`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches PoolBDDFromLWE)
theorem quantumDualBDDFromPool_succProb_ge_of_closeTo {α : Type} {encCtx : α ↪ List Bool}
    {nF qF gF mF : α → ℕ} (O : QuantumLWESolverCircuit encCtx nF qF gF mF) (a : α)
    {n noiseBits secParam : ℕ} [NeZero (qF a)]
    (hq : 2 ≤ qF a) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_pool δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_pool : 0 ≤ δ_pool)
    (hη : √2 * (qF a : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      √(alphaSq : ℝ) * (qF a : ℝ) / (√2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (μ_pool : PMF (List (List ℤ)))
    (hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize (mF a) (RowTable.ofMatrix B) dSq)).map List.ofFn)
      (ENNReal.ofReal δ_pool))
    (hO : ∀ (s : Fin n → ZMod (qF a)) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (mF a) =>
        torusGridLWESample (qF a) (gF a) s (torusGridGaussian (qF a) (gF a) β)).bind fun X =>
        O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (qF a)) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (mF a : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) - δ_pool ≤
      ((μ_pool.bind fun pool =>
        quantumDualBDDFromPool O a alphaSq noiseBits pool
          ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  intro K
  obtain ⟨W, hW⟩ := exists_probComp_eval_eq_quantumLWESolver O a
  let inp : BDDInput := ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩
  let liftInp : QAdicLiftInput := ⟨qF a, K, intTableDualBasis inp.basisB, inp.target⟩
  let batchModQ (batch : List (List ℤ)) (t : List ℚ) : ProbComp (List ℤ) :=
    (batch.mapM fun z => sampleRegevTorus (pure z)
      (RegevTorusInput.ofPrecision inp.basisB (qF a) (gF a) (alphaSq / 2) noiseBits t)) >>= W
  let poolAlg (pool : List (List ℤ)) : ProbComp (List ℤ) :=
    qAdicLiftProbIndexed (fun i t => batchModQ (BitString.listBlock (mF a) pool i) t) liftInp
  let dgsAlg (dgs : ProbComp (List ℤ)) : ProbComp (List ℤ) :=
    qAdicLiftProb (regevModQOracle (mF a) (fun t => sampleRegevTorus dgs
      (RegevTorusInput.ofPrecision inp.basisB (qF a) (gF a) (alphaSq / 2) noiseBits t)) W) liftInp
  have hpoolEq (pool : List (List ℤ)) :
      ProbComp.eval (poolAlg pool) = quantumDualBDDFromPool O a alphaSq noiseBits pool inp := by
    rw [eval_qAdicLiftProbIndexed_eq_foldlM (by omega), quantumDualBDDFromPool, quantumLiftLoopPMF]
    congr 2; funext resps i
    simp [batchModQ, quantumTorusModQFromBatch, ProbComp.eval_bind, hW]
  simp_rw [show (⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩ : BDDInput) = inp from rfl,
    ← hpoolEq]
  refine bind_pool_prob_ge_of_closeTo_iid _ _ μ_pool hδ_pool hpool poolAlg dgsAlg {List.ofFn c₀}
    (fun dgs => ?_) (fun dgs η hηpos hdgs => ?_)
  · have hblk : ((PMF.iid (ProbComp.eval dgs) (K * mF a)).map List.ofFn).bind
        (fun pool => ProbComp.eval (poolAlg pool)) =
        ((PMF.iid ((PMF.iid (ProbComp.eval dgs) (mF a)).map List.ofFn) K).map List.ofFn).bind
          fun bs => ProbComp.eval (qAdicLiftProbIndexed
            (fun i t => batchModQ (bs.getD i []) t) liftInp) := by
      rw [show (PMF.iid ((PMF.iid (ProbComp.eval dgs) (mF a)).map List.ofFn) K).map List.ofFn =
          (PMF.iid (PMF.iid (ProbComp.eval dgs) (mF a)) K).map
            (fun U => List.ofFn fun i => List.ofFn (U i)) by rw [PMF.iid_map, PMF.map_comp]; rfl,
        ← PMF.iid_map_block (ProbComp.eval dgs) K (mF a), PMF.map_comp, PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun v => congrArg ProbComp.eval (congrArg (qAdicLiftProbIndexed · _)
        (funext fun i => funext fun t => congrArg (batchModQ · t) ?_)))
      by_cases hi : i < K
      · simpa only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
          ↓reduceDIte, Option.getD_some] using BitString.listBlock_ofFn v ⟨i, hi⟩
      · have hle : (List.ofFn v).length ≤ i * mF a := by
          simp only [List.length_ofFn]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [BitString.listBlock, List.drop_eq_nil_of_le hle, List.take_nil,
          Function.comp_apply]
        exact (List.getD_eq_default _ _ (by simp; omega)).symm
    rw [bddPoolSize, hblk]
    refine bind_iid_eval_qAdicLiftProbIndexed _ [] _ _ (fun t => ?_) liftInp
    simp only [batchModQ, regevModQOracle, ProbComp.eval_bind, ← PMF.bind_bind]
    rw [bind_iid_eval_mapM, ← sampleRegevTorus_eq_bind]
  · let e₀ : Fin n → ℝ := fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i
    have he₀ : WithLp.toLp 2 e₀ = (WithLp.toLp 2 fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀ :=
      PiLp.ext fun _ => rfl
    have hlift := qAdicLiftProb_succProb_ge_dual (q := qF a) (K := K) (by omega) B hB t₀ c₀ e₀
      (he₀.symm ▸ hdist) (fun i => by simp [e₀, dualLatticeVec])
      (fun j => dualLiftRounds_lt_half hq B e₀ (he₀.symm ▸ hsq) j)
      (regevModQOracle (mF a) (fun t => sampleRegevTorus dgs
        (RegevTorusInput.ofPrecision inp.basisB (qF a) (gF a) (alphaSq / 2) noiseBits t)) W)
      (fun t' c' ht' => quantumTorusModQ_singleRound_succProb_ge O a B hB alphaSq halphaSq hr hε
        hηpos.le hη dgs hdgs W hW hO t' c' ht')
    rw [← intTableDualBasis_ofMatrix hB] at hlift
    linarith [hlift, show (K : ℝ) * ((mF a : ℝ) * η) =
      (bddPoolSize (mF a) (RowTable.ofMatrix B) dSq : ℝ) * η by simp [bddPoolSize, K, mul_assoc]]

end QuantumDualBDD

/-! ### 2. Grid-Target Decoding and Uniform Seeded Torus-Sampling Budgets -/

section SeededTorusBudgets

/-- Extract the rational target `qftGridTargetList M (2 ^ t) y` directly from an `n * t`-bit word.
-/
@[expose] def qftGridTargetOfBits (n t : ℕ) (M : ℤ) (yWord : List Bool) : List ℚ :=
  ((List.range n).map fun i =>
    valMinAbsResidue (2 ^ t) (Cslib.Matrix.binaryEntry 1 t yWord i 0)).map
    fun c : ℤ => (c : ℚ) / (M : ℚ)

/-- Exact agreement between `qftGridTargetOfBits` on `encodeVecModPow2 y` and `qftGridTargetList`.
-/
theorem qftGridTargetOfBits_encodeVec {n M t : ℕ} (y : Fin n → ZMod (2 ^ t)) :
    qftGridTargetOfBits n t (M : ℤ) (encodeVecModPow2 y) = qftGridTargetList M (2 ^ t) y := by
  have : NeZero (2 ^ t) := ⟨(Nat.two_pow_pos t).ne'⟩
  refine List.ext_getElem (by simp [qftGridTargetOfBits, qftGridTargetList]) fun i hi _ => ?_
  have hin : i < n := by simpa [qftGridTargetOfBits] using hi
  have hbe : Cslib.Matrix.binaryEntry 1 t (encodeVecModPow2 y) i 0 = (y ⟨i, hin⟩).val := by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 1 t _ i 0)]
    exact congrArg ZMod.val
      (Cslib.Matrix.binaryEntry_toBinary (Matrix.of fun (r : Fin n) (_ : Fin 1) => y r) ⟨i, hin⟩ 0)
  simp only [qftGridTargetOfBits, qftGridTargetList, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, hbe, valMinAbsResidue_val, Int.cast_natCast]

/-- Divide the first `basisB.numRows` coordinates of `tScaled` by `detIntTable basisB`. -/
@[expose] def unscaleTargetVec (basisB : IntTable) (tScaled : List ℚ) : List ℚ :=
  let det := detIntTable basisB
  (List.range basisB.numRows).map fun i => tScaled.getD i 0 / (det : ℚ)

/-- Round-`k` `RegevStepInput` for a `QuantumDGSInput`. -/
@[expose] def roundStepInputQ (inp : QuantumDGSInput) (k : ℕ) : RegevStepInput :=
  inp.schedule.stepInput k inp.invStepEps

/-- Round-`k` scaled-dual decoding `AffineShiftInstance`. -/
@[expose] def roundDecodeInstQ (inp : QuantumDGSInput) (k : ℕ) : AffineShiftInstance :=
  let p := regevStepParams (roundStepInputQ inp k)
  ⟨p.bitWidth, (p.gridScale : ℤ), scaledDualIntTable inp.basisB⟩

/-- Context tuple `(a, k, pool)` for round `k` of iterative quantum `DGS`. -/
abbrev QRoundTuple (α : Type) : Type := α × ℕ × List (List ℤ)

/-- Framed encoding of `QRoundTuple`. -/
abbrev encQRoundTuple {α : Type} (encCtx : α ↪ List Bool) : QRoundTuple α ↪ List Bool :=
  encProd encCtx (encProd encUnary encDGSPool)

private theorem length_encList_unscaleTargetVec_le (basisB : IntTable) (t M : ℕ)
    (yWord : List Bool) :
    (encList encRat
        (unscaleTargetVec basisB (qftGridTargetOfBits basisB.numRows t (M : ℤ) yWord))).length ≤
      basisB.numRows *
        (2 * (2 * t + (encNat M).length + (encIntBin (detIntTable basisB)).length + 10) + 1) := by
  refine (length_encList_le encRat _
    (b := 2 * t + (encNat M).length + (encIntBin (detIntTable basisB)).length + 10)
    fun x hx => ?_).trans_eq (by simp [unscaleTargetVec])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  set c : ℤ := valMinAbsResidue (2 ^ t) (Cslib.Matrix.binaryEntry 1 t yWord i 0)
  rw [show (qftGridTargetOfBits basisB.numRows t (M : ℤ) yWord).getD i 0 = (c : ℚ) / (M : ℚ) by
    simp [qftGridTargetOfBits, List.getD_eq_getElem?_getD, List.mem_range.mp hi, c],
    div_div, show (M : ℚ) * (detIntTable basisB : ℚ) =
      (((M : ℤ) * detIntTable basisB : ℤ) : ℚ) by push_cast; rfl, ← Rat.divInt_eq_div]
  refine (length_encRat_divInt_le c ((M : ℤ) * detIntTable basisB)).trans ?_
  have hc_le : c.natAbs ≤ 2 ^ t := by
    have := Cslib.Matrix.binaryEntry_lt 1 t yWord i 0
    dsimp only [c, valMinAbsResidue]; split_ifs <;> omega
  have hc_sz : c.natAbs.size ≤ t + 1 := (Nat.size_le_size hc_le).trans_eq Nat.size_pow
  have hprod_sz : ((M : ℤ) * detIntTable basisB).natAbs.size ≤
      M.size + (detIntTable basisB).natAbs.size := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.size_mul_le _ _
  rw [length_encIntBin, length_encIntBin, encNat_apply, Nat.size_eq_bits_len, length_encIntBin]
  omega

section LiftBudgetPolyTime

open QuantumDGSInput RegevStepParams IntTable RatTable

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc RegevTorusInput.enc QuantumDGSInput.enc

/-- Seeded evaluator and uniform per-round coin budget for batch `sampleRegevTorus` across all
grid targets `yWord` and all `resps` prefixes up to `dualLiftRounds`. -/
theorem exists_batchRegevTorus_seeded_budget {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary) :
    ∃ (evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ))
      (bSamp : QRoundTuple α → ℕ),
      ComputableInPolyTime (fun p => evalSamp p.1 p.2)
        (encProd (encProd encDGSPool RegevTorusInput.enc) encBits) encLWESamples ∧
      ComputableInPolyTime bSamp (encQRoundTuple encCtx) encUnary ∧
      ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (yWord : List Bool) (resps : List (List ℤ))
        (i : ℕ), resps.length ≤ dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq →
        let inp := cfg a
        let p := regevStepParams (roundStepInputQ inp k)
        let t₀ := unscaleTargetVec inp.basisB
          (qftGridTargetOfBits inp.basisB.numRows p.bitWidth (p.gridScale : ℤ) yWord)
        let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
        let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
          (inp.alphaSq / 2) inp.noiseBits ti
        let batch := BitString.listBlock inp.sampleCount pool i
        ProbComp.eval (batch.mapM fun z => sampleRegevTorus (pure z) sampInp) =
          (BitString.uniformList (bSamp (a, k, pool))).map (evalSamp (batch, sampInp)) := by
  let eR := encQRoundTuple encCtx
  obtain ⟨cS, dS, evalSamp, hevalSamp, -, hlawSamp⟩ := (IsPPTOn.mapMWith
    (program := fun p z => sampleRegevTorus (pure z) p.2)
    ((isPPTOn_sampleRegevTorus_input (id' (encIn := encList encIntBin)).isPPTOn).preprocess
      ((snd _ _).prod ((snd encDGSPool _).comp (fst _ _)))) (fst _ _)).exists_total_seeded_evaluator
  let eArg := encProd encCtx (encProd (encList encRat) (encProd (encList encIntBin) encNat))
  have hinp := hcfg.comp (fst encCtx (encProd encUnary encDGSPool))
  have hB := enc_basisB_polyTime hinp
  have hca := hcfg.comp (fst encCtx (encProd (encList encRat) (encProd (encList encIntBin) encNat)))
  obtain ⟨cR, dR, hR_le⟩ := (computableInPolyTime_regevTorusInput_ofPrecision
    (enc_basisB_polyTime hca) (enc_modulus_polyTime hca) (hgd.comp (fst encCtx _))
    (rat_div' (enc_alphaSq_polyTime hca) (const 2)) (enc_noiseBits_polyTime hca)
    (computableInPolyTime_qAdicTargetOfAccum (enc_modulus_polyTime hca)
      (computableInPolyTime_intTableDualBasis.comp (enc_basisB_polyTime hca)) ((fst _ _).comp
      (snd encCtx _)) ((fst _ _).comp ((snd _ _).comp (snd encCtx _)))
      ((snd _ _).comp ((snd _ _).comp (snd encCtx _))))).polyBounded_length.exists_le
  have hp : ComputableInPolyTime (fun r : QRoundTuple α =>
      regevStepParams (roundStepInputQ (cfg r.1) r.2.1)) eR RegevStepParams.enc := by
    have _ := computableInPolyTime_schedule
    polytime [roundStepInputQ, eR, encQRoundTuple]
  let argB (r : QRoundTuple α) : ℕ :=
    let inp := cfg r.1
    let p := regevStepParams (roundStepInputQ inp r.2.1)
    let K := dualLiftRounds inp.basisB inp.maxDualDistSq
    2 * (eR r).length + 1 + (2 * (inp.basisB.numRows * (2 * (2 * p.bitWidth +
      (encNat p.gridScale).length + (encIntBin (detIntTable inp.basisB)).length + 10) + 1)) + 1 +
      (2 * ((intTableDualBasis inp.basisB).numCols * (2 * (K * (encNat inp.modulus).length + 3) +
        1)) + 1 + (K * (encNat inp.modulus).length + 1)))
  obtain ⟨cB, dB, hB_le⟩ := (show PolyBounded (fun r : QRoundTuple α => (eR r).length) (fun r =>
      cS * (2 * (eR r).length + 1 + cR * (argB r + 1) ^ dR + 1) ^ dS) by
    have h1 := (enc_numRows_polyTime hB).polyBounded
    have h2 := (enc_bitWidth_polyTime hp).polyBounded
    have h3 := (enc_gridScale_polyTime hp).polyBounded_length
    have h4 := (computableInPolyTime_detIntTable.comp hB).polyBounded_length
    have h5 := (enc_numCols_polyTime (computableInPolyTime_intTableDualBasis.comp hB)).polyBounded
    have h6 := (computableInPolyTime_dualLiftRounds.comp
      (hB.prod (computableInPolyTime_maxDualDistSq.comp hinp))).polyBounded
    have h7 := (enc_modulus_polyTime hinp).polyBounded_length
    dsimp only [Function.comp_def, argB] at h1 h2 h3 h4 h5 h6 h7 ⊢
    growth_poly).exists_le
  refine ⟨evalSamp, fun r => cB * ((eR r).length + 1) ^ dB, hevalSamp, by
    have _ := (by polytime : ComputableInPolyTime List.length encBits encUnary).comp
      (id' (encIn := eR)).encoding_comp
    realize_ppt, fun a k pool yWord resps i hresps => ?_⟩
  intro inp p t₀ ti sampInp batch
  let arg := (a, t₀, qAdicAccum inp.modulus (intTableDualBasis inp.basisB).numCols resps,
    inp.modulus ^ resps.length)
  have harg : (eArg arg).length ≤ argB (a, k, pool) := by
    simp only [eArg, eR, encQRoundTuple, length_encProd, arg, argB, t₀, p, inp]
    linarith [length_encList_unscaleTargetVec_le inp.basisB p.bitWidth p.gridScale yWord,
      length_encList_qAdicAccum_le inp.modulus (intTableDualBasis inp.basisB).numCols
        (dualLiftRounds inp.basisB inp.maxDualDistSq) resps hresps,
      length_encNat_pow_le inp.modulus resps.length _ hresps]
  refine hlawSamp (batch, sampInp) _ ((Nat.mul_le_mul_left cS (Nat.pow_le_pow_left
    (Nat.add_le_add_right ?_ 1) dS)).trans (hB_le (a, k, pool)))
  have h2 : (RegevTorusInput.enc sampInp).length ≤ cR * (argB (a, k, pool) + 1) ^ dR :=
    (hR_le arg).trans (by gcongr)
  simp only [eR, encQRoundTuple, length_encProd, BitString.listBlock, encDGSPool, batch]
  linarith [length_encList_sublist (encList encIntBin)
    ((List.take_sublist inp.sampleCount _).trans (List.drop_sublist (i * inp.sampleCount) pool))]

end LiftBudgetPolyTime

end SeededTorusBudgets

end Cslib.Crypto

end
