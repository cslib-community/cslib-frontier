/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform quantum oracle circuit deciding Simon's decision language

When every slice `n ≥ 1` of `B : Set (List Bool)` satisfies `Cslib.QueryComplexity.SimonPromise`
(`Cslib.Complexity.IsSimonOracle B`), the unary decision language `Cslib.Complexity.simonLanguage B`
lies in `Cslib.Complexity.BQPWithOracle B encBits`
(`Cslib.Complexity.simonLanguage_mem_BQPWithOracle`).

On input `x` of length `ℓ`, one uniform oracle circuit family runs `(ℓ + 2)` parallel Simon rounds
side by side via `hadamardCodes` and `simonStepCodes`, applies a second `hadamardCodes` layer, and
compiles `1 ≤ ℓ ∧ x.all id ∧ (kernelVecBits ℓ (listRows (ℓ + 2) ℓ xs)).any id` (reusing
`Cslib.AffineDisperser.Li.kernelVecBits` for polynomial-time `𝔽₂` Gaussian elimination) into
reversible classical gates, matching the acceptance probability of `Cslib.Quantum.simonAlg`
(`simonAlg_spec`).

## Main results

* `Cslib.Complexity.simonLanguage_mem_BQPWithOracle`: `IsSimonOracle B → simonLanguage B ∈ BQP^B`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
-/

public section

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode _root_.Turing _root_.Turing.MultiTapeTM Circuits
  Circuits.Boolean AffineDisperser.Li

/-! ### `𝔽₂` kernel test via `AffineDisperser.Li.kernelVecBits` -/

private def simonHasKernel (m n : ℕ) (bits : List Bool) : Bool :=
  (kernelVecBits n (BitString.listRows m n bits)).any id

private theorem simonHasKernel_ofFn_iff {m n : ℕ} (zs : Fin m × Fin n → Bool) :
    simonHasKernel m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) = true ↔
      ∃ s : Fin n → Bool, s ≠ 0 ∧ ∀ r : Fin m, Function.curry zs r ⬝ᵥ s = false := by
  set M := BitString.listRows m n (List.ofFn (zs ∘ finProdFinEquiv.symm))
  have hM_eq : M = List.ofFn fun r : Fin m => List.ofFn (Function.curry zs r) := by
    rw [show M = BitString.listRows m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) from rfl,
      BitString.listRows_ofFn]
    refine List.ofFn_inj.mpr (funext fun r => List.ofFn_inj.mpr (funext fun j => ?_))
    simp [BitString.block]
  have hM_len : M.length = m := by rw [hM_eq, List.length_ofFn]
  have hM_mem : ∀ a ∈ M, a.length = n := by
    intro a ha
    rw [hM_eq, List.mem_ofFn] at ha
    obtain ⟨r, rfl⟩ := ha
    exact List.length_ofFn
  have hmat (r : Fin m) (j : Fin n) :
      rowsToZModMatrix m n M r j = BitString.bitEquiv.symm (Function.curry zs r j) := by
    simp only [rowsToZModMatrix, BitString.bitsToZMod, hM_eq, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, r.isLt, j.isLt, ↓reduceDIte, Option.getD_some]
  have hmul (v : Fin n → ZMod 2) (r : Fin m) :
      Matrix.mulVec (rowsToZModMatrix m n M) v r =
        BitString.bitEquiv.symm (Function.curry zs r ⬝ᵥ fun j => BitString.bitEquiv (v j)) := by
    rw [Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmat, map_mul, RingEquiv.symm_apply_apply]
  constructor
  · intro htrue
    set v := BitString.bitsToZMod n (kernelVecBits n M)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hfalse := (bitsToZModVec_eq_zero_iff (length_kernelVecBits n M)).mp hv0
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    have hv_ker := mulVec_kernelVecBits M hM_len hM_mem
    refine ⟨fun j => BitString.bitEquiv (v j), fun hs0 => hv_ne (funext fun j => ?_), fun r => ?_⟩
    · have hj : BitString.bitEquiv (v j) = false := congrFun hs0 j
      simpa [BitString.bitEquiv_symm_false] using congrArg BitString.bitEquiv.symm hj
    · have hr0 : Matrix.mulVec (rowsToZModMatrix m n M) v r = 0 := congrFun hv_ker r
      rw [hmul] at hr0
      exact BitString.bitEquiv.symm.injective (hr0.trans BitString.bitEquiv_symm_false.symm)
  · rintro ⟨s, hs_ne, hortho⟩
    let v : Fin n → ZMod 2 := fun j => BitString.bitEquiv.symm (s j)
    have hv_ne : v ≠ 0 := fun hv0 => hs_ne (funext fun j => by
      have hj := congrFun hv0 j
      exact BitString.bitEquiv.symm.injective (hj.trans BitString.bitEquiv_symm_false.symm))
    have hv_ker : Matrix.mulVec (rowsToZModMatrix m n M) v = 0 := funext fun r => by
      rw [hmul]
      have hs : (fun j => BitString.bitEquiv (v j)) = s := funext fun j =>
        BitString.bitEquiv.apply_symm_apply (s j)
      rw [hs, hortho r, BitString.bitEquiv_symm_false]
      rfl
    exact kernelVecBits_any_of_exists M hM_len hM_mem ⟨v, hv_ne, hv_ker⟩

private theorem computableInPolyTime_simonHasKernel :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => simonHasKernel x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encUnary) encBits) encBool := by
  have hrows : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool => BitString.listRows x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encUnary) encBits) (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput (by polytime) (by polytime) (by polytime)
  have hn : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => x.1.2)
      (encProd (encProd encUnary encUnary) encBits) encUnary := by polytime
  have hvec : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool =>
        kernelVecBits x.1.2 (BitString.listRows x.1.1 x.1.2 x.2))
      (encProd (encProd encUnary encUnary) encBits) encBits :=
    computableInPolyTime_kernelVecBits.comp (hn.prod hrows)
  exact ComputableInPolyTime.bitsAnyWithInput hvec (by polytime)

/-! ### Uniform Simon oracle circuit construction -/

private def simonInW (ℓ : ℕ) : ℕ := ℓ + (ℓ + 2) * ℓ

private def simonPostFn : ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
  [decide (1 ≤ ℓ) && (w.take ℓ).all id &&
    simonHasKernel (ℓ + 2) ℓ ((w.drop ℓ).take ((ℓ + 2) * ℓ))]

private theorem computableInPolyTime_simonPostFn :
    ComputableInPolyTime simonPostFn (encProd encUnary encBits) encBits := by
  let encIn := encProd encUnary encBits
  have hpos : ComputableInPolyTime (fun u : ℕ × List Bool => decide (1 ≤ u.1)) encIn encBool :=
    ComputableInPolyTime.unary_le' (.const 1) (by polytime)
  have hx : ComputableInPolyTime (fun u : ℕ × List Bool => u.2.take u.1) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime)
  have hall : ComputableInPolyTime (fun u : ℕ × List Bool => (u.2.take u.1).all id)
      encIn encBool :=
    ComputableInPolyTime.bitsAllWithInput hx (by polytime)
  have hxs : ComputableInPolyTime
      (fun u : ℕ × List Bool => (u.2.drop u.1).take ((u.1 + 2) * u.1)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (by polytime) (by polytime)) (by polytime)
  have hkern : ComputableInPolyTime
      (fun u : ℕ × List Bool =>
        simonHasKernel (u.1 + 2) u.1 ((u.2.drop u.1).take ((u.1 + 2) * u.1)))
      encIn encBool :=
    computableInPolyTime_simonHasKernel.comp (((by polytime : ComputableInPolyTime
      (fun u : ℕ × List Bool => (u.1 + 2, u.1)) encIn (encProd encUnary encUnary))).prod hxs)
  exact ComputableInPolyTime.bitsCons
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hpos hall) hkern) (.const [])

private def simonXBase (n ℓ : ℕ) : ℕ := 2 * n + 2 * ℓ + 2

private def simonYsBase (postGates : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  simonXBase n ℓ + simonInW ℓ + postGates ℓ + 1

private def simonTotalW (postGates : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  simonYsBase postGates n ℓ + (ℓ + 2) * ℓ

private def simonQueryPairs (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range (ℓ + 2)).flatMap fun r => (List.range ℓ).map fun j => (r, j)

private def simonQueryInsts (postGates : ℕ → ℕ) (n ℓ : ℕ) : OracleCircuit :=
  (simonQueryPairs ℓ).flatMap fun rj =>
    simonStepCodes ℓ (simonXBase n ℓ + ℓ) (simonYsBase postGates n ℓ) rj.1 rj.2

private def simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) (n ℓ : ℕ) : OracleCircuitDescription :=
  { width := simonTotalW postGates n ℓ
    queryWidth := 2 * ℓ + 1
    responseWidth := 1
    quantumInputWidth := 0
    outputWidth := 1
    instructions :=
      ((moveInputCodes (simonXBase n ℓ) ℓ ++
        hadamardCodes (simonXBase n ℓ + ℓ) ((ℓ + 2) * ℓ)).map
        fun g => OracleGateCode.gate (false, g)) ++
      simonQueryInsts postGates n ℓ ++
      ((hadamardCodes (simonXBase n ℓ + ℓ) ((ℓ + 2) * ℓ) ++
        compileBoolBitCodes (simonInW ℓ) (simonXBase n ℓ) (postCircuits ℓ).code).map
        fun g => OracleGateCode.gate (false, g)) }

private theorem computableInPolyTime_simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ)
    (hpostCode : ComputableInPolyTime (fun ℓ => (postCircuits ℓ).code) encUnary encCode)
    (hpostGates : ComputableInPolyTime postGates encUnary encUnary) :
    ComputableInPolyTime
      (fun sz : OracleInputSize =>
        simonCircuitDesc postCircuits postGates sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  open scoped OracleInputSize OracleCircuitDescription in
  have hℓ : ComputableInPolyTime OracleInputSize.classicalInputLength encOracleInputSize encUnary :=
    by polytime
  have hxB : ComputableInPolyTime
      (fun sz : OracleInputSize => simonXBase sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold simonXBase
    polytime
  have hinW : ComputableInPolyTime (fun sz : OracleInputSize => simonInW sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold simonInW
    polytime
  have hysB : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        simonYsBase postGates sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold simonYsBase simonXBase simonInW
    polytime
  have htotW : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        simonTotalW postGates sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold simonTotalW simonYsBase simonXBase simonInW
    polytime
  have hhad : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        hadamardCodes (simonXBase sz.securityParameter sz.classicalInputLength +
          sz.classicalInputLength) ((sz.classicalInputLength + 2) * sz.classicalInputLength))
      encOracleInputSize (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by
      unfold simonXBase
      polytime) (by polytime)
  have hpairs : ComputableInPolyTime
      (fun sz : OracleInputSize => simonQueryPairs sz.classicalInputLength)
      encOracleInputSize (encList (encProd encUnary encUnary)) := by
    unfold simonQueryPairs
    polytime
  have hstepPair : ComputableInPolyTime
      (fun p : OracleInputSize × (ℕ × ℕ) =>
        simonStepCodes p.1.classicalInputLength
          (simonXBase p.1.securityParameter p.1.classicalInputLength + p.1.classicalInputLength)
          (simonYsBase postGates p.1.securityParameter p.1.classicalInputLength) p.2.1 p.2.2)
      (encProd encOracleInputSize (encProd encUnary encUnary)) (encList encOracleGateCode) :=
    computableInPolyTime_simonStepCodes (by polytime)
      (by
        unfold simonXBase
        polytime)
      (by
        unfold simonYsBase simonXBase simonInW
        polytime)
      (by polytime) (by polytime)
  have hpost := computableInPolyTime_compileBoolBitCodes hinW hxB (hpostCode.comp hℓ)
  have hpre := computableInPolyTime_toOracleGates
    (ComputableInPolyTime.listAppend' (computableInPolyTime_moveInputCodes hxB hℓ) hhad)
  have hend := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' hhad hpost)
  have hinsts := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hpre
      (ComputableInPolyTime.flatMapWithInput
        (f := fun (sz : OracleInputSize) (rj : ℕ × ℕ) =>
          simonStepCodes sz.classicalInputLength
            (simonXBase sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
            (simonYsBase postGates sz.securityParameter sz.classicalInputLength) rj.1 rj.2)
        hpairs hstepPair))
    hend
  have hqW : ComputableInPolyTime (fun sz : OracleInputSize => 2 * sz.classicalInputLength + 1)
      encOracleInputSize encUnary := by polytime
  dsimp only [simonCircuitDesc]
  fun_prop

private theorem wellFormed_simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ) (n ℓ : ℕ) :
    (simonCircuitDesc postCircuits postGates n ℓ).WellFormed ⟨n, ℓ⟩ := by
  have hxB_ge : ℓ + 1 ≤ simonXBase n ℓ := by
    dsimp [simonXBase]
    omega
  have hxs_le : simonXBase n ℓ + ℓ + (ℓ + 2) * ℓ ≤ simonYsBase postGates n ℓ := by
    dsimp [simonYsBase, simonInW]
    omega
  have htot_ge : simonYsBase postGates n ℓ + (ℓ + 2) * ℓ ≤ simonTotalW postGates n ℓ := le_rfl
  refine ⟨by
      dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]
      omega,
    by
      dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]
      omega,
    by
      dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]
      omega,
    fun inst hinst => ?_⟩
  dsimp only [simonCircuitDesc] at hinst ⊢
  rcases List.mem_append.mp hinst with hleft | hright
  · rcases List.mem_append.mp hleft with hpre | hq
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpre
      rcases List.mem_append.mp hg with hm | hh
      · exact (isClassical_moveInputCodes hxB_ge (by omega) g hm).2
      · exact wellFormed_hadamardCodes (by omega) g hh
    · obtain ⟨⟨r, j⟩, hrj, hmem⟩ := List.mem_flatMap.mp hq
      obtain ⟨r', hr', hj'⟩ := List.mem_flatMap.mp hrj
      obtain ⟨j', hj'', heq⟩ := List.mem_map.mp hj'
      cases heq
      obtain ⟨hc1, hc2⟩ := isClassical_simonStepCodes
        (W := simonTotalW postGates n ℓ) (xsBase := simonXBase n ℓ + ℓ)
        (ysBase := simonYsBase postGates n ℓ) (List.mem_range.mp hr') (List.mem_range.mp hj'')
        (by
          dsimp [simonXBase]
          omega)
        hxs_le htot_ge
      exact wellFormed_classical_query_classical hc1 hc2 (by
        dsimp [simonTotalW, simonYsBase, simonXBase]
        omega) inst hmem
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hright
    rcases List.mem_append.mp hg with hh | hp
    · exact wellFormed_hadamardCodes (by omega) g hh
    · have hcls := isClassical_compileBoolBitCodes (W := simonTotalW postGates n ℓ)
        (inW := simonInW ℓ) (xB := simonXBase n ℓ) (postCircuits ℓ).code (by omega)
        (by
          have := hpg ℓ
          dsimp [simonTotalW, simonYsBase]
          omega)
      exact (hcls g hp).2

/-! ### Basis-state layout and query loop semantics -/

private def simonKet {W ℓ : ℕ} (x : List Bool) (xB ysB : ℕ)
    (z y : Fin ((ℓ + 2) * ℓ) → Bool) : Fin W → Bool := fun k =>
  if xB ≤ k.val ∧ k.val < xB + ℓ then x.getD (k.val - xB) false
  else if h1 : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + (ℓ + 2) * ℓ then
    z ⟨k.val - (xB + ℓ), by omega⟩
  else if h2 : ysB ≤ k.val ∧ k.val < ysB + (ℓ + 2) * ℓ then
    y ⟨k.val - ysB, by omega⟩
  else false

private theorem simonKet_injective {W ℓ xB ysB : ℕ} {x : List Bool}
    (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB) (hW : ysB + (ℓ + 2) * ℓ ≤ W) :
    Function.Injective (Function.uncurry (simonKet (W := W) (ℓ := ℓ) x xB ysB)) := by
  rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ heq
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · have h := congrFun heq ⟨xB + ℓ + t.val, by have := t.isLt; omega⟩
    simpa [simonKet, show ¬(xB + ℓ + t.val < xB + ℓ) by omega, t.isLt] using h
  · have h := congrFun heq ⟨ysB + t.val, by have := t.isLt; omega⟩
    have h1 : ¬(ysB + t.val < xB + ℓ) := by omega
    have h2 : ¬(ysB + t.val < xB + ℓ + (ℓ + 2) * ℓ) := by omega
    simpa [simonKet, h1, h2, t.isLt] using h

private noncomputable def simonFlatG (B : Set (List Bool)) (ℓ : ℕ)
    (a : Fin ((ℓ + 2) * ℓ) → Bool) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
  oracleSimonFun B ℓ (BitString.block a (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

private theorem eval_simonStepCodes_partY (B : Set (List Bool)) {W ℓ xB ysB : ℕ}
    (x : List Bool) (hxB : 2 * ℓ + 2 ≤ xB) (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB)
    (hW : ysB + (ℓ + 2) * ℓ ≤ W) (a : Fin ((ℓ + 2) * ℓ) → Bool) {r j : ℕ}
    (hr : r < ℓ + 2) (hj : j < ℓ) :
    let partY (K : ℕ) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
      if t.val < K then simonFlatG B ℓ a t else false
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
        (simonStepCodes ℓ (xB + ℓ) ysB r j))
      (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j)))) =
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j + 1))) := by
  dsimp only
  let partY (K : ℕ) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
    if t.val < K then simonFlatG B ℓ a t else false
  have hrℓ : r * ℓ + j < (ℓ + 2) * ℓ := by
    have : (r + 1) * ℓ ≤ (ℓ + 2) * ℓ := Nat.mul_le_mul_right ℓ hr
    linarith
  have hlow : ∀ p ≤ 2 * ℓ + 1,
      readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j))) p = false := by
    intro p hp
    rw [readBit_of_lt _ (by omega)]
    simp [simonKet, show ¬(xB ≤ p) by omega, show ¬(xB + ℓ ≤ p) by omega,
      show ¬(ysB ≤ p) by omega]
  have hy0 : readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j)))
      (ysB + (r * ℓ + j)) = false := by
    rw [readBit_of_lt _ (by omega)]
    simp [simonKet, show ¬(ysB + (r * ℓ + j) < xB + ℓ) by omega,
      show ¬(ysB + (r * ℓ + j) < xB + ℓ + (ℓ + 2) * ℓ) by omega, hrℓ, partY]
  rw [eval_simonStepCodes_ket B hr hj (by omega) hys hW hlow hy0]
  congr 1
  have hread_a : (fun i : Fin ℓ =>
      readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j)))
        (xB + ℓ + (r * ℓ + i.val))) =
      BitString.block a ⟨r, hr⟩ := by
    funext i
    have hi_lt : r * ℓ + i.val < (ℓ + 2) * ℓ := by
      have : (r + 1) * ℓ ≤ (ℓ + 2) * ℓ := Nat.mul_le_mul_right ℓ hr
      have := i.isLt
      linarith
    rw [readBit_of_lt _ (by omega)]
    simp only [simonKet, show ¬(xB + ℓ + (r * ℓ + i.val) < xB + ℓ) by omega, and_false, ↓reduceIte]
    rw [dite_eq_left ⟨by omega, by omega⟩, BitString.block_apply]
    congr 1
    apply Fin.ext
    dsimp [finProdFinEquiv]
    rw [Nat.add_sub_cancel_left]
    ring
  rw [hread_a]
  have hfin_eq : finProdFinEquiv.symm (⟨r * ℓ + j, hrℓ⟩ : Fin ((ℓ + 2) * ℓ)) =
      (⟨r, hr⟩, ⟨j, hj⟩) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp [finProdFinEquiv]
    ring
  funext k
  by_cases hk : k.val = ysB + (r * ℓ + j)
  · rw [show k = ⟨ysB + (r * ℓ + j), by omega⟩ from Fin.ext hk, Function.update_self]
    simp only [simonKet, show ¬(ysB + (r * ℓ + j) < xB + ℓ) by omega,
      show ¬(ysB + (r * ℓ + j) < xB + ℓ + (ℓ + 2) * ℓ) by omega, and_false, ↓reduceIte,
      ↓reduceDIte]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, Nat.lt_succ_self, ↓reduceIte, simonFlatG, hfin_eq]
  · rw [Function.update_of_ne (Fin.ne_of_val_ne hk)]
    dsimp only [simonKet]
    by_cases c1 : xB ≤ k.val ∧ k.val < xB + ℓ
    · rw [ite_eq_left c1, ite_eq_left c1]
    · rw [ite_eq_right c1, ite_eq_right c1]
      by_cases c2 : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + (ℓ + 2) * ℓ
      · rw [dite_eq_left c2, dite_eq_left c2]
      · rw [dite_eq_right c2, dite_eq_right c2]
        by_cases c3 : ysB ≤ k.val ∧ k.val < ysB + (ℓ + 2) * ℓ
        · rw [dite_eq_left c3, dite_eq_left c3]
          dsimp only [partY]
          have hiff : (k.val - ysB < r * ℓ + j) ↔ (k.val - ysB < r * ℓ + j + 1) := by omega
          by_cases hlt' : k.val - ysB < r * ℓ + j
          · rw [ite_eq_left hlt', ite_eq_left (hiff.mp hlt')]
          · rw [ite_eq_right hlt', ite_eq_right (mt hiff.mpr hlt')]
        · rw [dite_eq_right c3, dite_eq_right c3]

private theorem eval_simonQueryInsts_ket (B : Set (List Bool)) (postGates : ℕ → ℕ)
    {ℓ : ℕ} (x : List Bool) (a : Fin ((ℓ + 2) * ℓ) → Bool) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
        (simonQueryInsts postGates 0 ℓ))
      (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a 0)) =
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (simonFlatG B ℓ a)) := by
  dsimp only
  set W := simonTotalW postGates 0 ℓ
  set xB := simonXBase 0 ℓ
  set ysB := simonYsBase postGates 0 ℓ
  set H := languageOracleTable B (2 * ℓ + 1) 1
  let partY (K : ℕ) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
    if t.val < K then simonFlatG B ℓ a t else false
  have hrow_step (r : ℕ) (hr : r < ℓ + 2) (J : ℕ) (hJ : J ≤ ℓ) :
      Circuit.eval
        (OracleCircuit.toCircuit W H
          (((List.range J).map fun j => (r, j)).flatMap fun rj =>
            simonStepCodes ℓ (xB + ℓ) ysB rj.1 rj.2))
        (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ)))) =
        ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + J))) := by
    induction J with
    | zero => simp [OracleCircuit.toCircuit]
    | succ J ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append,
        OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append, ih (by omega)]
      simpa only [List.map_singleton, List.flatMap_singleton, Nat.add_assoc] using
        eval_simonStepCodes_partY B (W := W) (ℓ := ℓ) (xB := xB) (ysB := ysB) x
          (by unfold xB simonXBase; omega) (by unfold ysB simonYsBase simonInW; omega)
          (by unfold W simonTotalW; omega) a hr (by omega)
  have hall_rows (R : ℕ) (hR : R ≤ ℓ + 2) :
      Quantum.Circuit.eval
        (OracleCircuit.toCircuit W H
          (((List.range R).flatMap fun r => (List.range ℓ).map fun j => (r, j)).flatMap
            fun rj => simonStepCodes ℓ (xB + ℓ) ysB rj.1 rj.2))
        (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY 0))) =
        ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (R * ℓ))) := by
    induction R with
    | zero => simp [OracleCircuit.toCircuit]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append,
        OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append, ih (by omega)]
      simpa [Nat.succ_mul] using hrow_step R (by omega) ℓ le_rfl
  have h0 : partY 0 = 0 := funext fun t => by simp [partY, Bool.zero_eq_false]
  have hm_end : partY ((ℓ + 2) * ℓ) = simonFlatG B ℓ a := funext fun t => by simp [partY, t.isLt]
  simpa [simonQueryInsts, simonQueryPairs, h0, hm_end] using hall_rows (ℓ + 2) le_rfl

private theorem mem_accepting_simonPost_iff
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (hpostEval : ∀ (ℓ : ℕ) (w : Fin (simonInW ℓ) → Bool) (j : Fin 1),
      (postCircuits ℓ).eval Circuits.Boolean.interpretation w j =
        (simonPostFn (ℓ, List.ofFn w)).getD j.val false)
    (postGates : ℕ → ℕ) (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ)
    {ℓ : ℕ} (x : List Bool) (hx : x.length = ℓ) (z y : Fin ((ℓ + 2) * ℓ) → Bool) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    classicalRun (compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code)
      (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) ∈ accepting W ↔
      (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn z)) = true := by
  dsimp only
  set W := simonTotalW postGates 0 ℓ
  set xB := simonXBase 0 ℓ
  set ysB := simonYsBase postGates 0 ℓ
  set code := (postCircuits ℓ).code
  have hz_le : xB + (simonInW ℓ + code.1.length + 1) ≤ W := by
    have := hpg ℓ
    unfold W simonTotalW simonYsBase code
    omega
  have hxB_le_ysB : xB ≤ ysB := by unfold ysB simonYsBase; omega
  let w : List Bool := x ++ List.ofFn z
  have hw_len : w.length = simonInW ℓ := by simp [w, simonInW, hx]
  have hlow : ∀ p < xB,
      readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) p = false := fun p hp => by
    rw [readBit_of_lt _ (by omega)]
    simp [simonKet, show ¬(xB ≤ p) by omega, show ¬(xB + ℓ ≤ p) by omega,
      show ¬(ysB ≤ p) by omega]
  have hblk : ∀ p, xB ≤ p → p < xB + (simonInW ℓ + code.1.length + 1) →
      readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) p = w.getD (p - xB) false := by
    intro p hp1 hp2
    rw [readBit_of_lt _ (by omega)]
    have hnot_ys : ¬(ysB ≤ p) := by
      have := hpg ℓ
      dsimp only [code] at hp2
      unfold ysB simonYsBase at ⊢
      omega
    by_cases hp_x : p < xB + ℓ
    · simp only [simonKet, hp1, hp_x, and_self, ↓reduceIte, w, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · by_cases hp_xs : p < xB + ℓ + (ℓ + 2) * ℓ
      · simp only [simonKet, hp_x, and_false, ↓reduceIte]
        rw [dite_eq_left ⟨by omega, hp_xs⟩]
        simp only [w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hx, show p - xB - ℓ = p - (xB + ℓ) by omega,
          List.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
      · simp only [simonKet, hp_x, hp_xs, hnot_ys, and_false, false_and, ↓reduceIte, ↓reduceDIte]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hw_len]; unfold simonInW; omega), Option.getD_none]
  rw [mem_accepting_classicalRun_compileBoolBitCodes (postCircuits ℓ)
    (by unfold xB simonXBase; omega) hz_le hw_len hlow hblk, hpostEval]
  have hwFin : (List.ofFn fun i : Fin (simonInW ℓ) => w[i.val]'(by rw [hw_len]; exact i.isLt)) =
      w := by
    apply List.ext_getElem (by simp [hw_len])
    intro i _ _
    simp
  rw [hwFin]
  have hz_len : (List.ofFn z).length = (ℓ + 2) * ℓ := List.length_ofFn
  dsimp only [simonPostFn, w]
  rw [List.take_left' hx, List.drop_left' hx, List.take_of_length_le hz_len.le]
  rfl

private theorem simonAcceptProb_eq_simonAlg {B : Set (List Bool)} {ℓ : ℕ} {x : List Bool}
    (hℓ_pos : 1 ≤ ℓ) (hall_true : ∀ b ∈ x, b = true)
    (W xB ysB : ℕ) (ψ₂ : Qubits W)
    (hψ₂_ket : ∀ z y : Fin ((ℓ + 2) * ℓ) → Bool,
      ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ) *
          ∑ a with simonFlatG B ℓ a = y, ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ)) :
    let N := Fintype.card ((Fin ℓ → Bool) × Fin ℓ)
    let E : Fin N ≃ (Fin ℓ → Bool) × Fin ℓ := (Fintype.equivFin _).symm
    let i₀ : Fin N := ⟨0, Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩⟩
    let X := QueryComplexity.simonInput E (oracleSimonFun B ℓ)
    (∑ zy : (Fin ((ℓ + 2) * ℓ) → Bool) × (Fin ((ℓ + 2) * ℓ) → Bool),
      if (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn zy.1)) = true then
        ‖ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB zy.1 zy.2)‖ ^ 2
      else 0) =
    measureProb (run (simonAlg (ℓ + 2) E i₀) (simonInit i₀) X ((ℓ + 2) * ℓ))
      (simonAccept (ℓ + 2) ℓ) := by
  classical
  dsimp only
  set N := Fintype.card ((Fin ℓ → Bool) × Fin ℓ)
  set E : Fin N ≃ (Fin ℓ → Bool) × Fin ℓ := (Fintype.equivFin _).symm
  set i₀ : Fin N := ⟨0, Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩⟩
  set X := QueryComplexity.simonInput E (oracleSimonFun B ℓ)
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
  let eFlat : (Fin (ℓ + 2) × Fin ℓ → Bool) ≃ (Fin ((ℓ + 2) * ℓ) → Bool) :=
    Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)
  have heFlat_dot (u v : Fin (ℓ + 2) × Fin ℓ → Bool) : eFlat u ⬝ᵥ eFlat v = u ⬝ᵥ v :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  have heFlat_G (u : Fin (ℓ + 2) × Fin ℓ → Bool) :
      simonFlatG B ℓ (eFlat u) = eFlat (simonG E X u) := by
    funext t
    have hg : eFlat (simonG E X u) t =
        oracleSimonFun B ℓ (Function.curry u (finProdFinEquiv.symm t).1)
          (finProdFinEquiv.symm t).2 := by
      change simonG E X u (finProdFinEquiv.symm t) = _
      rw [simonG_apply, QueryComplexity.simonFun_simonInput]
    rw [hg]
    dsimp only [simonFlatG]
    congr 2
    funext i
    simp [BitString.block, eFlat, Function.curry]
  have hc_eq : c = (((Real.sqrt (2 ^ Fintype.card (Fin (ℓ + 2) × Fin ℓ)))⁻¹ : ℝ) : ℂ) := by
    have hsqrt_pow (k : ℕ) : ((Real.sqrt 2)⁻¹ : ℝ) ^ k = (Real.sqrt (2 ^ k))⁻¹ := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), mul_inv, ih]
    simpa only [c, Complex.ofReal_pow, Fintype.card_prod, Fintype.card_fin] using
      congrArg Complex.ofReal (hsqrt_pow ((ℓ + 2) * ℓ))
  have hamp_eq (u v : Fin (ℓ + 2) × Fin ℓ → Bool) :
      ψ₂.ofLp (simonKet (W := W) x xB ysB (eFlat u) (eFlat v)) =
        (run (simonAlg (ℓ + 2) E i₀) (simonInit i₀) X ((ℓ + 2) * ℓ)).ofLp (i₀, false, ⟨u, v⟩) := by
    rw [hψ₂_ket, run_simonAlg_apply, ite_eq_left ⟨rfl, rfl⟩, ← hc_eq]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eFlat.symm _ _ fun a => ?_
    have ha_eq : eFlat (eFlat.symm a) = a := eFlat.apply_symm_apply a
    have hg_iff : simonFlatG B ℓ a = eFlat v ↔ simonG E X (eFlat.symm a) = v := by
      conv_lhs => rw [← ha_eq]
      rw [heFlat_G, eFlat.apply_eq_iff_eq]
    have hdot_eq : a ⬝ᵥ eFlat u = eFlat.symm a ⬝ᵥ u := by
      conv_lhs => rw [← ha_eq]
      exact heFlat_dot _ _
    simp only [hg_iff, hdot_eq]
  have hall_id : x.all id = true := List.all_eq_true.mpr hall_true
  simp only [decide_eq_true hℓ_pos, hall_id, Bool.true_and]
  set ψS := run (simonAlg (ℓ + 2) E i₀) (simonInit i₀) X ((ℓ + 2) * ℓ)
  have hS_split :
      measureProb ψS (simonAccept (ℓ + 2) ℓ) =
        ∑ uv : (Fin (ℓ + 2) × Fin ℓ → Bool) × (Fin (ℓ + 2) × Fin ℓ → Bool),
          if (i₀, false, ⟨uv.1, uv.2⟩) ∈ simonAccept (ℓ + 2) ℓ then
            ‖ψS.ofLp (i₀, false, ⟨uv.1, uv.2⟩)‖ ^ 2
          else 0 := by
    have hfilt : (univ.filter fun p => p ∈ simonAccept (N := N) (ℓ + 2) ℓ) =
        simonAccept (N := N) (ℓ + 2) ℓ := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
    rw [measureProb, ← hfilt, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_eq_single i₀ fun i hi =>
        Finset.sum_eq_zero fun ⟨b, w⟩ _ => by simp [ψS, run_simonAlg_apply, hi],
      Fintype.sum_prod_type, Fintype.sum_eq_single false fun b hb =>
        Finset.sum_eq_zero fun w _ => by simp [ψS, run_simonAlg_apply, hb]]
    let eW : SimonWork (ℓ + 2) ℓ ≃
        (Fin (ℓ + 2) × Fin ℓ → Bool) × (Fin (ℓ + 2) × Fin ℓ → Bool) :=
      ⟨fun w => (w.xs, w.ys), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    exact Fintype.sum_equiv eW _ _ fun ⟨_, _⟩ => by simp only [eW, Equiv.coe_fn_mk, hfilt]
  rw [hS_split]
  refine Fintype.sum_equiv (Equiv.prodCongr eFlat.symm eFlat.symm) _ _ fun ⟨z, y⟩ => ?_
  obtain ⟨u, rfl⟩ := eFlat.surjective z
  obtain ⟨v, rfl⟩ := eFlat.surjective y
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply]
  have hkern_iff : simonHasKernel (ℓ + 2) ℓ (List.ofFn (eFlat u)) = true ↔
      (i₀, false, (⟨u, v⟩ : SimonWork (ℓ + 2) ℓ)) ∈ simonAccept (ℓ + 2) ℓ := by
    rw [mem_simonAccept]
    exact simonHasKernel_ofFn_iff u
  by_cases hk : (i₀, false, (⟨u, v⟩ : SimonWork (ℓ + 2) ℓ)) ∈ simonAccept (ℓ + 2) ℓ
  · rw [ite_eq_left (hkern_iff.mpr hk), ite_eq_left hk, hamp_eq]
  · rw [ite_eq_right (mt hkern_iff.mp hk), ite_eq_right hk]

private noncomputable def simonPostState (B : Set (List Bool)) {W ℓ : ℕ}
    (x : List Bool) (xB ysB : ℕ) : Qubits W :=
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
  ∑ a : Fin ((ℓ + 2) * ℓ) → Bool, c • ∑ z : Fin ((ℓ + 2) * ℓ) → Bool,
    (((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c) •
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB z (simonFlatG B ℓ a))

private theorem simonPostState_apply (B : Set (List Bool)) {W ℓ : ℕ}
    (x : List Bool) (xB ysB : ℕ) (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB)
    (hW : ysB + (ℓ + 2) * ℓ ≤ W) (z y : Fin ((ℓ + 2) * ℓ) → Bool) :
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
    (simonPostState B (W := W) (ℓ := ℓ) x xB ysB).ofLp
        (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) =
      c * c * ∑ a with simonFlatG B ℓ a = y, ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
  classical
  dsimp only [simonPostState]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
  have hinj := simonKet_injective (W := W) (ℓ := ℓ) (x := x) (xB := xB) (ysB := ysB) hys hW
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  have hinner (a : Fin ((ℓ + 2) * ℓ) → Bool) :
      (∑ z' : Fin ((ℓ + 2) * ℓ) → Bool,
        (((BitString.signVal (a ⬝ᵥ z') : ℝ) : ℂ) * c) *
          if simonKet (W := W) (ℓ := ℓ) x xB ysB z y =
              simonKet (W := W) (ℓ := ℓ) x xB ysB z' (simonFlatG B ℓ a)
          then (1 : ℂ) else 0) =
      if simonFlatG B ℓ a = y then ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c else 0 := by
    rw [Finset.sum_eq_single z]
    · by_cases hy : simonFlatG B ℓ a = y
      · rw [hy]
        simp
      · have hne : simonKet (W := W) (ℓ := ℓ) x xB ysB z y ≠
            simonKet (W := W) (ℓ := ℓ) x xB ysB z (simonFlatG B ℓ a) := fun h =>
          hy (Prod.mk.inj (@hinj (z, y) (z, simonFlatG B ℓ a) h)).2.symm
        simp [hy, hne]
    · intro z' _ hz'
      have hne : simonKet (W := W) (ℓ := ℓ) x xB ysB z y ≠
          simonKet (W := W) (ℓ := ℓ) x xB ysB z' (simonFlatG B ℓ a) := fun h =>
        hz' (Prod.mk.inj (@hinj (z, y) (z', simonFlatG B ℓ a) h)).1.symm
      simp [hne]
    · simp
  simp only [hinner, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private theorem eval_simonCircuitDesc_eq (B : Set (List Bool))
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) {ℓ : ℕ} (x : List Bool) (hx : x.length = ℓ) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    let H := languageOracleTable B (2 * ℓ + 1) 1
    let pc := compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code
    Circuit.eval (OracleCircuit.toCircuit W H
        (simonCircuitDesc postCircuits postGates 0 ℓ).instructions)
      (ket (inputState W (false :: x))) =
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes W pc)
        (simonPostState B (W := W) (ℓ := ℓ) x xB ysB) := by
  classical
  dsimp only
  set W := simonTotalW postGates 0 ℓ
  set xB := simonXBase 0 ℓ
  set ysB := simonYsBase postGates 0 ℓ
  set H := languageOracleTable B (2 * ℓ + 1) 1
  have hxsW : (xB + ℓ) + (ℓ + 2) * ℓ ≤ W := by
    unfold W simonTotalW simonYsBase simonInW
    omega
  have h1xB : ℓ + 1 ≤ xB := by
    unfold xB simonXBase
    omega
  have hmove_ket :
      classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x)) =
        simonKet (W := W) (ℓ := ℓ) x xB ysB 0 0 := by
    refine funext fun k => ?_
    rw [← readBit_fin (classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x))) k,
      classicalRun_moveInputCodes h1xB (by omega) hx k.val]
    dsimp only [simonKet, Pi.zero_apply, Bool.zero_eq_false]
    split_ifs <;> rfl
  have hglue_ket (a z y : Fin ((ℓ + 2) * ℓ) → Bool) :
      glue (blockEmb (xB + ℓ) hxsW) z (simonKet (W := W) (ℓ := ℓ) x xB ysB a y) =
        simonKet (W := W) (ℓ := ℓ) x xB ysB z y := by
    funext k
    rw [glue_blockEmb_apply hxsW]
    by_cases hk : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + (ℓ + 2) * ℓ
    · rw [dite_eq_left hk]
      simp only [simonKet, show ¬(k.val < xB + ℓ) by omega, and_false, ↓reduceIte]
      rw [dite_eq_left hk]
    · rw [dite_eq_right hk]
      dsimp only [simonKet]
      split_ifs <;> rfl
  have hcomp_ket (a y : Fin ((ℓ + 2) * ℓ) → Bool) :
      simonKet (W := W) (ℓ := ℓ) x xB ysB a y ∘ blockEmb (xB + ℓ) hxsW = a := by
    funext t
    have hk : (blockEmb (xB + ℓ) hxsW t : ℕ) = xB + ℓ + t.val := by
      rw [blockEmb_apply_val]
      omega
    simp only [Function.comp_apply, simonKet, hk, show ¬(xB + ℓ + t.val < xB + ℓ) by omega,
      and_false, ↓reduceIte]
    rw [dite_eq_left ⟨by omega, by have := t.isLt; omega⟩]
    exact congrArg a (Fin.ext (by dsimp; omega))
  set pc := compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code
  dsimp only [simonCircuitDesc]
  rw [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
    Quantum.Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Quantum.Circuit.ofCodes_append, Quantum.Circuit.eval_append]
  change Circuit.eval (Circuit.ofCodes W pc) _ =
    Circuit.eval (Circuit.ofCodes W pc) (simonPostState B (W := W) (ℓ := ℓ) x xB ysB)
  congr 1
  rw [Quantum.Circuit.eval_ofCodes_ket (isClassical_moveInputCodes h1xB (by omega)), hmove_ket,
    eval_hadamardCodes_ket hxsW (simonKet (W := W) (ℓ := ℓ) x xB ysB 0 0) fun i =>
      congrFun (hcomp_ket 0 0) i]
  have hq_ket (a : Fin ((ℓ + 2) * ℓ) → Bool) :
      Circuit.eval (OracleCircuit.toCircuit W H (simonQueryInsts postGates 0 ℓ))
        (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a 0)) =
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (simonFlatG B ℓ a)) :=
    eval_simonQueryInsts_ket B postGates x a
  have hhad_ket (a : Fin ((ℓ + 2) * ℓ) → Bool) :
      Circuit.eval (Circuit.ofCodes W (hadamardCodes (simonXBase 0 ℓ + ℓ) ((ℓ + 2) * ℓ)))
        (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (simonFlatG B ℓ a))) =
      ∑ z : Fin ((ℓ + 2) * ℓ) → Bool,
        (((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)) •
          ket (simonKet (W := W) (ℓ := ℓ) x xB ysB z (simonFlatG B ℓ a)) := by
    rw [show simonXBase 0 ℓ = xB from rfl, eval_hadamardCodes_ket_signVal hxsW, hcomp_ket]
    simp_rw [hglue_ket]
  simp only [map_sum, map_smul]
  simp_rw [hglue_ket, hq_ket, hhad_ket]
  rfl

private theorem simonPrePost_acceptProb_eq
    (F : UniformOracleCircuitFamily) (B : Set (List Bool))
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ)
    (hF_desc : ∀ n ℓ, F.description n ℓ = simonCircuitDesc postCircuits postGates n ℓ)
    (hpostEval : ∀ (ℓ : ℕ) (w : Fin (simonInW ℓ) → Bool) (j : Fin 1),
      (postCircuits ℓ).eval Circuits.Boolean.interpretation w j =
        (simonPostFn (ℓ, List.ofFn w)).getD j.val false)
    (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ)
    {ℓ : ℕ} (x : List Bool) (hx : x.length = ℓ) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    let ψ₂ := simonPostState B (W := W) (ℓ := ℓ) x xB ysB
    F.languageAcceptProb B x =
      ∑ zy : (Fin ((ℓ + 2) * ℓ) → Bool) × (Fin ((ℓ + 2) * ℓ) → Bool),
        if (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn zy.1)) = true then
          ‖ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB zy.1 zy.2)‖ ^ 2
        else 0 := by
  classical
  dsimp only
  set W := simonTotalW postGates 0 ℓ
  set xB := simonXBase 0 ℓ
  set ysB := simonYsBase postGates 0 ℓ
  set H := languageOracleTable B (2 * ℓ + 1) 1
  have hys_le : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB := by
    unfold ysB simonYsBase simonInW
    omega
  have hW_le : ysB + (ℓ + 2) * ℓ ≤ W := le_rfl
  set ψ₂ := simonPostState B (W := W) (ℓ := ℓ) x xB ysB
  set pc := compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code
  have hpc_cls : IsClassical W pc :=
    isClassical_compileBoolBitCodes (postCircuits ℓ).code (by unfold xB simonXBase; omega)
      (by have := hpg ℓ; unfold W simonTotalW simonYsBase; omega)
  have hψ₂_off (Y : Fin W → Bool) (hnot : ∀ z y, Y ≠ simonKet (W := W) (ℓ := ℓ) x xB ysB z y) :
      ψ₂.ofLp Y = 0 := by
    simp only [ψ₂, simonPostState, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, ket_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (hnot z (simonFlatG B ℓ a)), mul_zero],
      mul_zero]
  rw [F.languageAcceptProb_eq, F.languageRun_eq]
  have hdesc0 : F.description 0 x.length = simonCircuitDesc postCircuits postGates 0 ℓ := by
    rw [hx]
    exact hF_desc 0 ℓ
  have hacc_rew :
      ∀ (D : OracleCircuitDescription) (hD : D = simonCircuitDesc postCircuits postGates 0 ℓ),
        measureProb (Circuit.eval (OracleCircuit.toCircuit D.width
            (languageOracleTable B D.queryWidth D.responseWidth) D.instructions)
          (ket (inputState D.width (false :: x)))) (accepting D.width) =
        measureProb (Circuit.eval (OracleCircuit.toCircuit W H
            (simonCircuitDesc postCircuits postGates 0 ℓ).instructions)
          (ket (inputState W (false :: x)))) (accepting W) := by
    intro D hD
    subst hD
    rfl
  rw [hacc_rew _ hdesc0, eval_simonCircuitDesc_eq B postCircuits postGates x hx,
    Quantum.Circuit.measureProb_eval_ofCodes hpc_cls]
  set img := Finset.univ.image (Function.uncurry (simonKet (W := W) (ℓ := ℓ) x xB ysB))
  rw [← Finset.sum_subset (Finset.subset_univ img) fun Y _ hY => by
    rw [hψ₂_off Y fun z y h => hY (Finset.mem_image.mpr ⟨(z, y), Finset.mem_univ _, h.symm⟩)]
    simp]
  rw [Finset.sum_image fun _ _ _ _ h => simonKet_injective hys_le hW_le h]
  refine Finset.sum_congr rfl fun ⟨z, y⟩ _ => ?_
  exact if_congr (mem_accepting_simonPost_iff postCircuits hpostEval postGates hpg x hx z y) rfl rfl

/-- **Simon's quantum algorithm in `BQPWithOracle`** [Simon][Simon1997]: for every Simon promise
oracle `B`, `simonLanguage B ∈ BQPWithOracle B encBits`. -/
theorem simonLanguage_mem_BQPWithOracle {B : Set (List Bool)} (hB : IsSimonOracle B) :
    simonLanguage B ∈ BQPWithOracle B encBits := by
  classical
  have hinW_pt : ComputableInPolyTime simonInW encUnary encUnary := by
    unfold simonInW
    polytime
  obtain ⟨postCircuits, hpostCode, hpostEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := simonInW) (m := fun _ => 1) hinW_pt (.const 1) computableInPolyTime_simonPostFn
  obtain ⟨postGates, hpg_eq, hpostGates_pt⟩ : ∃ postGates : ℕ → ℕ,
      (∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ) ∧
      ComputableInPolyTime postGates encUnary encUnary :=
    ⟨fun ℓ => (postCircuits ℓ).code.1.length, fun _ => rfl, by
      have := hpostCode.fst'
      polytime⟩
  let F : UniformOracleCircuitFamily :=
    { description n ℓ := simonCircuitDesc postCircuits postGates n ℓ
      computableInPolyTime_description :=
        computableInPolyTime_simonCircuitDesc postCircuits postGates hpostCode hpostGates_pt
      wellFormed n ℓ := wellFormed_simonCircuitDesc postCircuits postGates hpg_eq n ℓ }
  rw [mem_BQPWithOracle]
  refine ⟨F, fun x => ?_⟩
  dsimp only [encBits_apply]
  set ℓ := x.length with hℓ_def
  set W := simonTotalW postGates 0 ℓ
  set xB := simonXBase 0 ℓ
  set ysB := simonYsBase postGates 0 ℓ
  have hprob_eq := simonPrePost_acceptProb_eq F B postCircuits postGates (fun _ _ => rfl)
    hpostEval hpg_eq x hℓ_def.symm
  by_cases hvalid : (∀ b ∈ x, b = true) ∧ 1 ≤ ℓ
  · obtain ⟨hall_true, hℓ_pos⟩ := hvalid
    obtain ⟨s, hs_prom⟩ := hB ℓ hℓ_pos
    have hmem_iff : x ∈ simonLanguage B ↔ s ≠ 0 := by
      rw [simonLanguage, Set.mem_ofPred_eq, and_iff_right hall_true, and_iff_right hℓ_pos]
      exact not_injective_iff_ne_zero_of_simonPromise hs_prom
    have hprob_simon := hprob_eq.trans
      (simonAcceptProb_eq_simonAlg hℓ_pos hall_true W xB ysB
        (simonPostState B (W := W) (ℓ := ℓ) x xB ysB)
        (simonPostState_apply B x xB ysB (by unfold ysB simonYsBase simonInW; omega) le_rfl))
    let N := Fintype.card ((Fin ℓ → Bool) × Fin ℓ)
    let E : Fin N ≃ (Fin ℓ → Bool) × Fin ℓ := (Fintype.equivFin _).symm
    let i₀ : Fin N := ⟨0, Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩⟩
    let X := QueryComplexity.simonInput E (oracleSimonFun B ℓ)
    have hspec := (simonAlg_spec E i₀).2 X s
      (by simpa only [X, QueryComplexity.simonFun_simonInput] using hs_prom)
    rw [← hprob_simon] at hspec
    rw [hmem_iff]
    by_cases hs0 : s = 0
    · simp only [hs0, ne_eq, not_true_eq_false, IsEmpty.forall_iff, not_false_eq_true,
        forall_true_left, true_and]
      simp only [hs0, ne_eq, not_true_eq_false, decide_false, BitString.bitVal_false, sub_zero,
        abs_of_nonneg (F.languageAcceptProb_nonneg B x)] at hspec
      linarith
    · simp only [hs0, ne_eq, not_false_eq_true, forall_true_left, not_true_eq_false,
        IsEmpty.forall_iff, and_true]
      simp only [hs0, ne_eq, not_false_eq_true, decide_true, BitString.bitVal_true] at hspec
      linarith [abs_lt.mp hspec]
  · have hcond_false : (decide (1 ≤ ℓ) && x.all id) = false := by
      by_cases h1 : 1 ≤ ℓ
      · have hall_f : x.all id = false :=
          Bool.eq_false_iff.mpr fun ha => hvalid ⟨fun b hb => List.all_eq_true.mp ha b hb, h1⟩
        simp [h1, hall_f]
      · simp [h1]
    have hprob_zero : F.languageAcceptProb B x = 0 := by
      rw [hprob_eq, hcond_false]
      simp
    exact ⟨fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hvalid, fun _ => by linarith⟩

end Cslib.Complexity
