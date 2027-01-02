/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.BitString.TaShmaSmallBiasExec
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.SmallBias.TaShma.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Polynomial-time indexed evaluation of Ta-Shma's small-bias spaces and near-GV codes

Concrete polynomial-time indexed single-bit, `k`-bit sample-word, and generator-matrix-entry
evaluation for Ta-Shma's `s`-wide replacement small-bias spaces (`TaShmaParams.sample`,
`taShmaFixedAlpha`, `taShmaNearOptimal`) and their induced `(ZMod 2)`-linear codes
(`linearMapZModEquiv ... (sampleCode ...)`): `taShmaParamsBitExec`, `taShmaOfPrecisionBitExec`,
`taShmaSampleBitExec`, `taShmaSampleWordExec`, and `taShmaInvEpsBitExec` match their definitions
and generator-matrix entries bit-for-bit, with `computableInPolyTime_taShmaInvEpsBitExec` taking
unary `bitLen = k` and binary `(invEps, sampleIdx, coordIdx)` in `poly(k, log(1/ε), log N)` time.

Compared against [Ta-Shma, Definition 5 and Claim 23, pp. 9 and 22][TaShma2017], this certifies
concrete indexed single-bit / generator-entry evaluation (and `k`-bit word evaluation via
`computableInPolyTime_taShmaSampleWordExec`) for the powered Gabber-Galil + `TrinomialField` +
zero-padded Justesen instantiation with unary `k`. Whole-support / full-generator-matrix
enumeration in `poly(N, k)` time (Definition 5 *explicit*), binary-`k` `poly(log k, log(1/ε))`
evaluation (Definition 5 *fully explicit*), and abstract Claim 23 explicitness preservation over
arbitrary components remain open.

## Main definitions

* `Cslib.BitString.TaShmaParamsQuery`, `encTaShmaParamsQuery`, `taShmaParamsStep`,
  `taShmaParamsBitWithSizes`, `taShmaParamsBitExec`.
* `Cslib.BitString.TaShmaOfPrecisionQuery`, `encTaShmaOfPrecisionQuery`,
  `taShmaOfPrecisionBitExec`.
* `Cslib.BitString.TaShmaSampleQuery`, `encTaShmaSampleQuery`, `taShmaSampleBitExec`,
  `TaShmaWordQuery`, `encTaShmaWordQuery`, `taShmaSampleWordExec`, `TaShmaInvEpsQuery`,
  `encTaShmaInvEpsQuery`, `taShmaInvEpsBitExec`.

## Main results

* `taShmaParams_step_eq`, `taShmaParamsBitExec_eq`, `computableInPolyTime_taShmaParamsBitWithSizes`,
  `computableInPolyTime_taShmaParamsBitExec`.
* `taShmaOfPrecisionBitExec_eq`, `taShmaOfPrecisionBitExec_eq_fixedAlpha`,
  `taShmaOfPrecisionBitExec_eq_fixedAlphaGeneratorEntry`,
  `computableInPolyTime_taShmaOfPrecisionBitExec`.
* `taShmaSampleBitExec_eq`, `taShmaSampleBitExec_eq_generatorEntry`,
  `computableInPolyTime_taShmaSampleBitExec`, `taShmaSampleWordExec_eq`,
  `computableInPolyTime_taShmaSampleWordExec`.
* `taShmaInvEpsBitExec_eq_nearOptimal`, `taShmaInvEpsBitExec_ceil_eq`,
  `taShmaInvEpsBitExec_eq_generatorEntry`, `computableInPolyTime_taShmaInvEpsBitExec`.

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 1 (Theorems 1-2, pp. 2 and 8), Section 2 (Definition 5, p. 9), and Section 5
  (Claim 23, p. 22).
* Builds on `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure` and
  `CslibFrontier.Foundations.Data.BitString.ZModSpace` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog`
  (OpenAI, Samuel Schlesinger, Anton Kovsharov),
  `CslibFrontier.Computability.PolyTime.BitString.TaShmaSmallBiasExec`,
  `CslibFrontier.Probability.SmallBias.TaShma.Construction`, `PolyTime.BitString`,
  `PolyTime.Nat.Div`, and `PolyTime.Nat.Log` (Samuel Schlesinger), and transitively
  `PolyTime.Nat.Binary`, `PolyTime.Nat.BinaryDiv` (Samuel Schlesinger, Karn Seth),
  `PolyTime.Nat.Sqrt` (Anton Kovsharov), `Foundations.Data.BitString.Binary`
  (Samuel Schlesinger, Renfei Zhou), and `Probability.SmallBias.Code` (Christian Reitwiessner).
-/

public section

namespace Cslib.BitString

open Cslib Cslib.BinaryField Cslib.RotationMap
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

section QueryRecords

/-- Query record for `taShmaParamsBitExec`. -/
@[ext]
structure TaShmaParamsQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- `s`-wide replacement width `s` (`encUnary`). -/
  width : ℕ
  /-- `TrinomialField` half-degree `r_T = 3 ^ u` (`encUnary`). -/
  halfDeg : ℕ
  /-- Number of full `s`-step cycles (`encUnary`). -/
  cycles : ℕ
  /-- Sample index `idx < p.supportSize` (`encNat`). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `TaShmaParamsQuery`. -/
enc_structure encTaShmaParamsQuery : TaShmaParamsQuery where
  bitLen : encUnary, width : encUnary, halfDeg : encUnary, cycles : encUnary,
  sampleIdx : encNat, coordIdx : encNat

/-- Query record for `taShmaOfPrecisionBitExec`. -/
@[ext]
structure TaShmaOfPrecisionQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- `s`-wide replacement width `s` (`encUnary`). -/
  width : ℕ
  /-- Dyadic target precision `L` (`encUnary`). -/
  precision : ℕ
  /-- Sample index `idx` (`encNat`). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `TaShmaOfPrecisionQuery`. -/
enc_structure encTaShmaOfPrecisionQuery : TaShmaOfPrecisionQuery where
  bitLen : encUnary, width : encUnary, precision : encUnary, sampleIdx : encNat, coordIdx : encNat

/-- Query record for `taShmaSampleBitExec`. -/
@[ext]
structure TaShmaSampleQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Dyadic target precision `L` (`encUnary`). -/
  precision : ℕ
  /-- Sample index `idx` (`encNat`). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `TaShmaSampleQuery`. -/
enc_structure encTaShmaSampleQuery : TaShmaSampleQuery where
  bitLen : encUnary, precision : encUnary, sampleIdx : encNat, coordIdx : encNat

/-- Query record for `taShmaSampleWordExec`. -/
@[ext]
structure TaShmaWordQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Dyadic target precision `L` (`encUnary`). -/
  precision : ℕ
  /-- Sample index `idx` (`encNat`). -/
  sampleIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `TaShmaWordQuery`. -/
enc_structure encTaShmaWordQuery : TaShmaWordQuery where
  bitLen : encUnary, precision : encUnary, sampleIdx : encNat

/-- Indexed single-bit / generator-entry query record for `taShmaInvEpsBitExec`: unary
`bitLen = k` and binary `(invEps, sampleIdx, coordIdx)` where `invEps = ⌈1 / ε⌉`, giving
`poly(k, log(1/ε), log N)` evaluation (rather than binary-`k` `poly(log k, log(1/ε))` full
explicitness). -/
@[ext]
structure TaShmaInvEpsQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Inverse-bias bound `invEps = ⌈1 / ε⌉` (`encNat`, binary). -/
  invEps : ℕ
  /-- Sample index `idx` (`encNat`, binary). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`, binary). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `TaShmaInvEpsQuery`. -/
enc_structure encTaShmaInvEpsQuery : TaShmaInvEpsQuery where
  bitLen : encUnary, invEps : encNat, sampleIdx : encNat, coordIdx : encNat

end QueryRecords

section TaShmaParamsExec

/-- Single step of the executable `s`-wide replacement parity walk. -/
@[expose] def taShmaParamsStep (jTab : List (List (List Bool)))
    (jDeg jSize m0 κ₀ ewSize m1 s rT rOuter stepsCode i : ℕ)
    (st : (ℕ × ℕ) × List Bool × Bool) (r : ℕ) : (ℕ × ℕ) × List Bool × Bool :=
  let (v, cloud, acc) := st
  let dT := 2 * rT
  let m := 3 * rOuter
  let cloud' := cloud.zipWith Bool.xor
    (trinomialPoweringWord rT (s * m) (lowBits (2 * dT) (stepsCode >>> (2 * dT * r))))
  let j := r % s
  let lbl := (cloud'.drop (j * m)).take m
  let v' := gabberGalilPowExec m1 v lbl
  let cloud'' := cloud'.take (j * m) ++ outerLocalInvExec rOuter lbl ++ cloud'.drop ((j + 1) * m)
  (v', cloud'', xor acc (expanderWalkSmallBiasBitWithTable jTab jDeg jSize m0 κ₀
    ((v'.1 * m1 + v'.2) % ewSize) i))

/-- Executable single-bit evaluator for `TaShmaParams.sample` taking precomputed `ewSize` and
grid side `m1` at half-degree `rT = 3 ^ u`. -/
@[expose] def taShmaParamsBitWithSizes (k s rT cycles ewSize m1 idx i : ℕ) : Bool :=
  let dT := 2 * rT
  let κ₀ := 2 * dT + 3
  let rOuter := 17 * κ₀
  let m := 3 * rOuter
  let t := cycles * s
  let jDeg := justesenDeg (justesenScale k)
  let jTab := fieldTable jDeg
  let jSize := justesenStarterSize k
  let m0 := expanderWalkGridSide k
  let stepsBlock := 2 ^ (2 * dT * t)
  let initCode := idx / stepsBlock
  let cloudBlock := 2 ^ (m * s)
  let vCode := initCode / cloudBlock
  let v0 := if m1 = 0 then (0, 0) else (vCode / m1, vCode % m1)
  let initBit := expanderWalkSmallBiasBitWithTable jTab jDeg jSize m0 κ₀
    ((v0.1 * m1 + v0.2) % ewSize) i
  let (_, tail) := (List.range t).foldl
    (taShmaParamsStep jTab jDeg jSize m0 κ₀ ewSize m1 s rT rOuter (idx % stepsBlock) i)
    (v0, lowBits (s * m) (initCode % cloudBlock), initBit)
  tail.2

/-- Executable single-bit evaluator for `TaShmaParams.sample` parameterized by half-degree
`rT = 3 ^ p.trinomialLevel`. -/
@[expose] def taShmaParamsBitExec (k s rT cycles idx i : ℕ) : Bool :=
  let κ₀ := 2 * (2 * rT) + 3
  let ewSize := expanderWalkSmallBiasSize k κ₀
  taShmaParamsBitWithSizes k s rT cycles ewSize (modPadGridSide (2 ^ κ₀) ewSize) idx i

/-- `List.ofFn b` equals the `3 * p.outerPower`-bit label word of `p.outerLabelEquiv.symm b`. -/
private theorem ofFn_outerLabel_eq_lowBits (p : TaShmaParams) (b : BitString p.outerLabelBits) :
    List.ofFn b = lowBits (3 * p.outerPower)
      (gabberGalilPowLabelEquiv p.outerPower (p.outerLabelEquiv.symm b)).val := by
  rw [lowBits_eq_ofFn_equivFin_symm]
  exact congrArg List.ofFn (p.outerLabelEquiv.apply_symm_apply b).symm

/-- Replacing the `j`-th `m`-bit chunk of `List.ofFn (blocksEquiv.symm a)` with `List.ofFn newB`
matches `Function.update a j newB`. -/
private theorem replaceBlock_ofFn_blocksEquiv {s m : ℕ}
    (a : Fin s → BitString m) (j : Fin s) (newB : BitString m) :
    let cloud := List.ofFn (blocksEquiv.symm a)
    cloud.take (j.val * m) ++ List.ofFn newB ++ cloud.drop ((j.val + 1) * m) =
      List.ofFn (blocksEquiv.symm (Function.update a j newB)) := by
  have hsplit : ∀ (l : List (List Bool)) (k : ℕ), (∀ x ∈ l, x.length = m) →
      l.flatten.take (k * m) = (l.take k).flatten ∧
      l.flatten.drop (k * m) = (l.drop k).flatten := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rintro (_ | k) hlen
      · simp
      · obtain ⟨ht, hd⟩ := ih k fun y hy => hlen y (List.mem_cons_of_mem _ hy)
        have hx := hlen x List.mem_cons_self
        simp [List.flatten_cons, Nat.succ_mul, Nat.add_comm, List.take_append, List.drop_append,
          hx, ht, hd]
  let L := List.ofFn fun i : Fin s => List.ofFn (a i)
  have hL : ∀ x ∈ L, x.length = m := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact List.length_ofFn
  have hupd : (List.ofFn fun i : Fin s => List.ofFn (Function.update a j newB i)) =
      L.take j.val ++ [List.ofFn newB] ++ L.drop (j.val + 1) := by
    have hj : j.val < L.length := by simpa only [L, List.length_ofFn] using j.isLt
    rw [List.append_assoc, List.singleton_append, ← List.set_eq_take_cons_drop _ hj]
    refine List.ext_getElem (by simp [L]) fun p h1 _ => ?_
    by_cases hjp : j.val = p
    · subst hjp
      simp [L]
    · simp [L, Function.update_apply, Fin.ext_iff, hjp, Ne.symm hjp]
  dsimp only
  rw [ofFn_blocksEquiv_symm, ofFn_blocksEquiv_symm, hupd, (hsplit L j.val hL).1,
    (hsplit L (j.val + 1) hL).2, List.flatten_append, List.flatten_append, List.flatten_singleton]

/-- Updating the `j`-th `m`-bit chunk of a flattened cloud by `outerLocalInvExec` matches
`coordInv p.outerLocalInv j a`. -/
private theorem update_cloud_outerLocalInv_eq (p : TaShmaParams)
    (a : Fin p.width → BitString p.outerLabelBits) (j : Fin p.width) :
    let m := p.outerLabelBits
    let cloud := List.ofFn (blocksEquiv.symm a)
    let lbl := (cloud.drop (j.val * m)).take m
    cloud.take (j.val * m) ++ outerLocalInvExec p.outerPower lbl ++ cloud.drop ((j.val + 1) * m) =
      List.ofFn (blocksEquiv.symm (coordInv p.outerLocalInv j a)) := by
  have hblk : ((List.ofFn (blocksEquiv.symm a)).drop (j.val * p.outerLabelBits)).take
      p.outerLabelBits = List.ofFn (a j) := by
    simpa only [listBlock, block_blocksEquiv_symm] using listBlock_ofFn (blocksEquiv.symm a) j
  dsimp only
  rw [hblk, ofFn_outerLabel_eq_lowBits, outerLocalInvExec_eq, lowBits_eq_ofFn_equivFin_symm]
  exact replaceBlock_ofFn_blocksEquiv a j (p.outerLocalInv (a j))

/-- Unpacking the initial vertex and cloud of `p.seedEquiv idx`. -/
private theorem taShmaSeedEquiv_unpack_init (p : TaShmaParams) (idx : Fin p.supportSize) :
    let init := (p.seedEquiv idx).1
    let v := init.1
    let cloud := init.2
    let initCode := idx.val / 2 ^ (2 * p.trinomialDeg * p.walkSteps)
    (initCode / 2 ^ (p.outerLabelBits * p.width) / p.gridSide,
      initCode / 2 ^ (p.outerLabelBits * p.width) % p.gridSide) = (v.1.val, v.2.val) ∧
    lowBits (p.width * p.outerLabelBits) (initCode % 2 ^ (p.outerLabelBits * p.width)) =
      List.ofFn (blocksEquiv.symm cloud) := by
  let idx' : Fin ((p.gridSide * p.gridSide * (2 ^ p.outerLabelBits) ^ p.width) *
      p.innerDeg ^ p.walkSteps) := idx
  have hsteps : p.innerDeg ^ p.walkSteps = 2 ^ (2 * p.trinomialDeg * p.walkSteps) :=
    (Nat.pow_mul 2 _ _).symm
  have hcloud : (2 ^ p.outerLabelBits) ^ p.width = 2 ^ (p.outerLabelBits * p.width) :=
    (Nat.pow_mul 2 _ _).symm
  refine ⟨?_, ?_⟩
  · have hvCode : (idx.val / 2 ^ (2 * p.trinomialDeg * p.walkSteps)) /
        2 ^ (p.outerLabelBits * p.width) =
        (p.seedEquiv idx).1.1.1.val * p.gridSide + (p.seedEquiv idx).1.1.2.val := by
      rw [← val_zmodProdEquivFin, ← hcloud, ← hsteps]
      change _ = ((zmodProdEquivFin p.gridSide) ((zmodProdEquivFin p.gridSide).symm
        (finProdFinEquiv.symm (finProdFinEquiv.symm idx').1).1)).val
      rw [Equiv.apply_symm_apply]
      rfl
    have hlt2 := (p.seedEquiv idx).1.1.2.val_lt
    rw [hvCode, Prod.mk.injEq]
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ p.gridSide_pos,
        Nat.div_eq_of_lt hlt2, zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]⟩
  · refine List.ext_getElem (by simp only [length_lowBits, List.length_ofFn]) fun pos h1 _ => ?_
    have hpos : pos < p.width * p.outerLabelBits := by simpa only [length_lowBits] using h1
    have hrm : pos % p.outerLabelBits < p.outerLabelBits :=
      (finProdFinEquiv.symm (⟨pos, hpos⟩ : Fin (p.width * p.outerLabelBits))).2.isLt
    have hq2 (a : Fin p.width) (b : Fin p.outerLabelBits) :
        (p.seedEquiv idx).1.2 a b =
          (((idx.val / p.innerDeg ^ p.walkSteps) % (2 ^ p.outerLabelBits) ^ p.width) /
            (2 ^ p.outerLabelBits) ^ a.val % 2 ^ p.outerLabelBits).testBit b.val := by
      change ((equivFin p.outerLabelBits).symm (finFunctionFinEquiv.symm
        (finProdFinEquiv.symm (finProdFinEquiv.symm idx').1).2 a)) b = _
      rw [equivFin_symm_apply]
      rfl
    simp only [lowBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      blocksEquiv_symm_apply, hq2, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    rw [hsteps, hcloud]
    symm
    rw [Nat.testBit_mod_two_pow, decide_eq_true hrm, Bool.true_and, ← Nat.pow_mul,
      Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod,
      ← Nat.testBit_eq_decide_div_mod_eq]

/-- Unpacking step `r` of `p.seedEquiv idx`. -/
private theorem taShmaSeedEquiv_unpack_step (p : TaShmaParams) (idx : Fin p.supportSize)
    (r : Fin p.walkSteps) :
    lowBits (2 * p.trinomialDeg)
        ((idx.val % 2 ^ (2 * p.trinomialDeg * p.walkSteps)) >>> (2 * p.trinomialDeg * r.val)) =
      lowBits (2 * p.trinomialDeg) ((p.seedEquiv idx).2 r).val := by
  have hsteps : p.innerDeg ^ p.walkSteps = 2 ^ (2 * p.trinomialDeg * p.walkSteps) := by
    simp only [TaShmaParams.innerDeg, ← Nat.pow_mul]
  rw [lowBits_shiftRight_mul]
  refine congrArg (lowBits (2 * p.trinomialDeg)) ?_
  change (idx.val % 2 ^ (2 * p.trinomialDeg * p.walkSteps)) /
      (2 ^ (2 * p.trinomialDeg)) ^ r.val % 2 ^ (2 * p.trinomialDeg) =
    (idx.val % p.innerDeg ^ p.walkSteps) / p.innerDeg ^ r.val % p.innerDeg
  rw [hsteps]
  rfl

/-- `expanderWalkSmallBiasBitWithTable` at `(v.1 * p.gridSide + v.2) % ewSize` equals
`p.baseSample v i`. -/
private theorem taShmaBaseSample_exec_eq (p : TaShmaParams)
    (v : ZMod p.gridSide × ZMod p.gridSide) (i : Fin p.bitLen) :
    expanderWalkSmallBiasBitWithTable (fieldTable (justesenDeg (justesenScale p.bitLen)))
      (justesenDeg (justesenScale p.bitLen)) (justesenStarterSize p.bitLen)
      (expanderWalkGridSide p.bitLen) p.starterPrecision
      ((v.1.val * p.gridSide + v.2.val) %
        expanderWalkSmallBiasSize p.bitLen p.starterPrecision) i.val = p.baseSample v i := by
  rw [TaShmaParams.baseSample_eq, congrFun (modPadGridSample_apply p.padFactor
    (expanderWalkSmallBias p.bitLen p.starterPrecision) v) i]
  let g := modPadGridSide p.padFactor (expanderWalkSmallBiasSize p.bitLen p.starterPrecision)
  let x := (v.1.val * g + v.2.val) % expanderWalkSmallBiasSize p.bitLen p.starterPrecision
  have hidx : (v.1.val * p.gridSide + v.2.val) %
      expanderWalkSmallBiasSize p.bitLen p.starterPrecision = x :=
    congrArg (fun m => (v.1.val * m + v.2.val) %
      expanderWalkSmallBiasSize p.bitLen p.starterPrecision) (rfl : p.gridSide = g)
  rw [hidx]
  exact expanderWalkSmallBiasBitWithTable_eq p.bitLen p.starterPrecision
    ⟨x, Nat.mod_lt _ (expanderWalkSmallBiasSize_pos p.bitLen p.starterPrecision)⟩ i

/-- Generic congruence for `taShmaParamsStep` keeping `ewSize` abstract. -/
private theorem taShmaParamsStep_eq_of {jTab : List (List (List Bool))}
    {jDeg jSize m0 κ₀ ewSize m1 s rT rOuter stepsCode i r : ℕ} {v v' : ℕ × ℕ}
    {cloud cloud' cloud'' : List Bool} {acc : Bool}
    (hc' : cloud.zipWith Bool.xor (trinomialPoweringWord rT (s * (3 * rOuter))
        (lowBits (2 * (2 * rT)) (stepsCode >>> (2 * (2 * rT) * r)))) = cloud')
    (hv' : gabberGalilPowExec m1 v
        ((cloud'.drop (r % s * (3 * rOuter))).take (3 * rOuter)) = v')
    (hc'' : cloud'.take (r % s * (3 * rOuter)) ++
        outerLocalInvExec rOuter ((cloud'.drop (r % s * (3 * rOuter))).take (3 * rOuter)) ++
        cloud'.drop ((r % s + 1) * (3 * rOuter)) = cloud'') :
    taShmaParamsStep jTab jDeg jSize m0 κ₀ ewSize m1 s rT rOuter stepsCode i (v, cloud, acc) r =
      (v', cloud'', xor acc (expanderWalkSmallBiasBitWithTable jTab jDeg jSize m0 κ₀
        ((v'.1 * m1 + v'.2) % ewSize) i)) := by
  dsimp only [taShmaParamsStep]
  rw [hc', hv', hc'']

/-- One-step agreement between `taShmaParamsStep` and `sWideWalkAt`. -/
theorem taShmaParams_step_eq (p : TaShmaParams) (hw : 0 < p.width)
    (idx : Fin p.supportSize) (i : Fin p.bitLen) (n : ℕ) (hn : n < p.walkSteps) (acc : Bool) :
    let sys := p.sWideSystem hw
    let (init, steps) := p.seedEquiv idx
    let ((vx, vy), cloud) := sWideWalkAt sys init steps n
    let ((vx', vy'), cloud') := sWideWalkAt sys init steps (n + 1)
    taShmaParamsStep (fieldTable (justesenDeg (justesenScale p.bitLen)))
        (justesenDeg (justesenScale p.bitLen)) (justesenStarterSize p.bitLen)
        (expanderWalkGridSide p.bitLen) p.starterPrecision
        (expanderWalkSmallBiasSize p.bitLen p.starterPrecision) p.gridSide p.width
        (3 ^ p.trinomialLevel) p.outerPower
        (idx.val % 2 ^ (2 * p.trinomialDeg * p.walkSteps)) i.val
        ((vx.val, vy.val), List.ofFn (blocksEquiv.symm cloud), acc) n =
      ((vx'.val, vy'.val), List.ofFn (blocksEquiv.symm cloud'),
        xor acc (p.baseSample (sWidePath sys init steps ⟨n + 1, by omega⟩) i)) := by
  dsimp only
  let sys := p.sWideSystem hw
  let q := p.seedEquiv idx
  let w := sWideWalkAt sys q.1 q.2 n
  let j : Fin p.width := ⟨n % p.width, Nat.mod_lt n hw⟩
  let a' := p.innerGraph.neighbor w.2 (q.2 ⟨n, hn⟩)
  have hcloud' : (List.ofFn (blocksEquiv.symm w.2)).zipWith Bool.xor
      (trinomialPoweringWord (3 ^ p.trinomialLevel) (p.width * (3 * p.outerPower))
        (lowBits (2 * (2 * 3 ^ p.trinomialLevel))
          ((idx.val % 2 ^ (2 * p.trinomialDeg * p.walkSteps)) >>>
            (2 * (2 * 3 ^ p.trinomialLevel) * n)))) =
      List.ofFn (blocksEquiv.symm a') := by
    rw [show 2 * 3 ^ p.trinomialLevel = p.trinomialDeg from rfl,
      show 3 * p.outerPower = p.outerLabelBits from rfl, taShmaSeedEquiv_unpack_step p idx ⟨n, hn⟩]
    dsimp only [a']
    rw [TaShmaParams.innerGraph_eq]
    exact trinomialInnerCayley_zipWith_xor_eq p.trinomialLevel p.width p.outerLabelBits w.2
      (q.2 ⟨n, hn⟩)
  have hstepW : sWideWalkAt sys q.1 q.2 (n + 1) =
      (p.outerGraph.neighbor w.1 (a' j), coordInv p.outerLocalInv j a') := by
    rw [sWideWalkAt_succ_of_lt sys q.1 q.2 hn]
    simp only [sys, TaShmaParams.sWideSystem_outer, TaShmaParams.sWideSystem_localInv,
      TaShmaParams.sWideSystem_inner, sWideTransition, sWideStep]
    rfl
  have hv' : gabberGalilPowExec p.gridSide (w.1.1.val, w.1.2.val)
      (((List.ofFn (blocksEquiv.symm a')).drop (n % p.width * (3 * p.outerPower))).take
        (3 * p.outerPower)) =
      ((p.outerGraph.neighbor w.1 (a' j)).1.val, (p.outerGraph.neighbor w.1 (a' j)).2.val) := by
    have hblk : ((List.ofFn (blocksEquiv.symm a')).drop (j.val * p.outerLabelBits)).take
        p.outerLabelBits = List.ofFn (a' j) := by
      simpa only [listBlock, block_blocksEquiv_symm] using listBlock_ofFn (blocksEquiv.symm a') j
    rw [show n % p.width = j.val from rfl, show 3 * p.outerPower = p.outerLabelBits from rfl,
      hblk, ofFn_outerLabel_eq_lowBits p (a' j), gabberGalilPowExec_eq]
    exact congrArg (fun v : ZMod p.gridSide × ZMod p.gridSide => (v.1.val, v.2.val))
      (neighbor_relabel ((gabberGalil p.gridSide).pow p.outerPower) p.outerLabelEquiv w.1
        (a' j)).symm
  have h3 := (taShmaBaseSample_exec_eq p (p.outerGraph.neighbor w.1 (a' j)) i).trans <|
    congrArg (fun v => p.baseSample v i) (show p.outerGraph.neighbor w.1 (a' j) =
      sWidePath sys q.1 q.2 ⟨n + 1, by omega⟩ by simp only [sWidePath, hstepW])
  exact (taShmaParamsStep_eq_of hcloud' hv' (update_cloud_outerLocalInv_eq p a' j)).trans
    (congrArg₂ Prod.mk (by rw [hstepW])
      (congrArg₂ Prod.mk (by rw [hstepW]) (congrArg (xor acc) h3)))

/-- Generic unfolding of `taShmaParamsBitExec` keeping `ewSize` and `m1` abstract at call sites. -/
private theorem taShmaParamsBitExec_eq_foldl {k s rT cycles idx i dT κ₀ rOuter m t ewSize m1 : ℕ}
    (hdT : 2 * rT = dT) (hκ₀ : 2 * dT + 3 = κ₀) (hrOut : 17 * κ₀ = rOuter)
    (hm : 3 * rOuter = m) (ht : cycles * s = t) (hew : expanderWalkSmallBiasSize k κ₀ = ewSize)
    (hm1 : modPadGridSide (2 ^ κ₀) ewSize = m1) (hm1_ne : m1 ≠ 0) :
    let initCode := idx / 2 ^ (2 * dT * t)
    let v0 := (initCode / 2 ^ (m * s) / m1, initCode / 2 ^ (m * s) % m1)
    let cloud0 := lowBits (s * m) (initCode % 2 ^ (m * s))
    let initBit := expanderWalkSmallBiasBitWithTable (fieldTable (justesenDeg (justesenScale k)))
      (justesenDeg (justesenScale k)) (justesenStarterSize k) (expanderWalkGridSide k) κ₀
      ((v0.1 * m1 + v0.2) % ewSize) i
    taShmaParamsBitExec k s rT cycles idx i =
      ((List.range t).foldl (taShmaParamsStep (fieldTable (justesenDeg (justesenScale k)))
        (justesenDeg (justesenScale k)) (justesenStarterSize k) (expanderWalkGridSide k) κ₀
        ewSize m1 s rT rOuter (idx % 2 ^ (2 * dT * t)) i) (v0, cloud0, initBit)).2.2 := by
  subst hdT hκ₀ hrOut hm ht hew hm1
  dsimp only [taShmaParamsBitExec, taShmaParamsBitWithSizes]
  rw [ite_eq_right hm1_ne]

/-- **`taShmaParamsBitExec` matches `TaShmaParams.sample` bit-for-bit** at `rT = 3 ^ u`. -/
theorem taShmaParamsBitExec_eq (p : TaShmaParams) (hw : 0 < p.width) (idx : Fin p.supportSize)
    (i : Fin p.bitLen) :
    taShmaParamsBitExec p.bitLen p.width (3 ^ p.trinomialLevel) p.cycles idx.val i.val =
      p.sample hw idx i := by
  let sys := p.sWideSystem hw
  let q := p.seedEquiv idx
  let ewSize := expanderWalkSmallBiasSize p.bitLen p.starterPrecision
  let step := taShmaParamsStep (fieldTable (justesenDeg (justesenScale p.bitLen)))
    (justesenDeg (justesenScale p.bitLen)) (justesenStarterSize p.bitLen)
    (expanderWalkGridSide p.bitLen) p.starterPrecision ewSize p.gridSide p.width
    (3 ^ p.trinomialLevel) p.outerPower (idx.val % 2 ^ (2 * p.trinomialDeg * p.walkSteps)) i.val
  have hdef := taShmaParamsBitExec_eq_foldl (k := p.bitLen) (s := p.width)
    (rT := 3 ^ p.trinomialLevel) (cycles := p.cycles) (idx := idx.val) (i := i.val)
    (dT := p.trinomialDeg) (κ₀ := p.starterPrecision) (rOuter := p.outerPower)
    (m := p.outerLabelBits) (t := p.walkSteps) (ewSize := ewSize) (m1 := p.gridSide)
    rfl rfl rfl rfl rfl rfl rfl p.gridSide_pos.ne'
  obtain ⟨hv0, hcloud0⟩ := taShmaSeedEquiv_unpack_init p idx
  have hinit' := (congrArg (fun v : ℕ × ℕ => expanderWalkSmallBiasBitWithTable
      (fieldTable (justesenDeg (justesenScale p.bitLen))) (justesenDeg (justesenScale p.bitLen))
      (justesenStarterSize p.bitLen) (expanderWalkGridSide p.bitLen) p.starterPrecision
      ((v.1 * p.gridSide + v.2) % ewSize) i.val) hv0).trans
      (taShmaBaseSample_exec_eq p q.1.1 i)
  have hstate := congrArg₂ Prod.mk hv0 (congrArg₂ Prod.mk hcloud0 hinit')
  have hfold : ∀ n (hn : n ≤ p.walkSteps),
      (List.range n).foldl step ((q.1.1.1.val, q.1.1.2.val),
          List.ofFn (blocksEquiv.symm q.1.2), p.baseSample q.1.1 i) =
      let w := sWideWalkAt sys q.1 q.2 n
      ((w.1.1.val, w.1.2.val), List.ofFn (blocksEquiv.symm w.2),
        ∑ r : Fin (n + 1), p.baseSample (sWidePath sys q.1 q.2 ⟨r.val, by omega⟩) i) := by
    intro n
    induction n with
    | zero => exact fun _ => by simp [sWideWalkAt, sWidePath]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      refine (taShmaParams_step_eq p hw idx i n (by omega) _).trans ?_
      refine Prod.ext rfl (Prod.ext rfl ?_)
      symm
      rw [Fin.sum_univ_castSucc, Bool.add_eq_xor]
      rfl
  refine hdef.trans ((congrArg (fun st => ((List.range p.walkSteps).foldl step st).2.2)
    hstate).trans ((congrArg (fun x => x.2.2) (hfold p.walkSteps le_rfl)).trans ?_))
  rw [TaShmaParams.sample_apply, sWideParityWalk]
  exact (Finset.sum_apply i Finset.univ fun r : Fin (p.walkSteps + 1) =>
    p.baseSample (sWidePath sys q.1 q.2 r)).symm

/-- Composable polynomial-time certificate for `expanderWalkSmallBiasSize` on unary `(k, κ)`. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkSmallBiasSize {α : Type} {encIn : α ↪ List Bool}
    {k κ : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hκ : ComputableInPolyTime κ encIn encUnary) :
    ComputableInPolyTime (fun a => expanderWalkSmallBiasSize (k a) (κ a)) encIn encNat := by
  have hm0 : ComputableInPolyTime (fun a => expanderWalkGridSide (k a)) encIn encNat :=
    computableInPolyTime_modPadGridSide (const 512) (computableInPolyTime_justesenStarterSize hk)
  have hexp := unary_mul' (const (3 * expanderWalkPower)) (unary_mul' (const 510) hκ)
  refine (binary_mul' (binary_mul' hm0 hm0) (binary_two_pow.comp hexp)).of_enc_eq fun a => ?_
  refine congrArg encNat ?_
  rw [expanderWalkSmallBiasSize, expanderWalkSteps, ← Nat.pow_mul]
  rfl

/-- Internal parameter bundle for the `s`-wide walk loop in `taShmaParamsBitExec`. -/
private structure TaShmaLoopPar where
  jTab : List (List (List Bool))
  jDeg : ℕ
  jSize : ℕ
  m0 : ℕ
  κ₀ : ℕ
  ewSize : ℕ
  m1 : ℕ
  width : ℕ
  halfDeg : ℕ
  outerPower : ℕ
  stepsCode : ℕ
  coordIdx : ℕ

private enc_structure encTaShmaLoopPar : TaShmaLoopPar where
  jTab : encTable, jDeg : encUnary, jSize : encNat, m0 : encNat, κ₀ : encUnary,
  ewSize : encNat, m1 : encNat, width : encUnary, halfDeg : encUnary,
  outerPower : encUnary, stepsCode : encNat, coordIdx : encNat

/-- Bundled step wrapper for `taShmaParamsStep`. -/
private def taShmaLoopStep (par : TaShmaLoopPar) :
    (ℕ × ℕ) × List Bool × Bool → ℕ → (ℕ × ℕ) × List Bool × Bool :=
  taShmaParamsStep par.jTab par.jDeg par.jSize par.m0 par.κ₀ par.ewSize par.m1 par.width
    par.halfDeg par.outerPower par.stepsCode par.coordIdx

/-- Single-step polynomial-time certificate for `taShmaLoopStep`. -/
private theorem computableInPolyTime_taShmaLoopStep :
    ComputableInPolyTime
      (fun q : (TaShmaLoopPar × ((ℕ × ℕ) × List Bool × Bool)) × ℕ =>
        taShmaLoopStep q.1.1 q.1.2 q.2)
      (encProd (encProd encTaShmaLoopPar
        (encProd (encProd encNat encNat) (encProd encBits encBool))) encUnary)
      (encProd (encProd encNat encNat) (encProd encBits encBool)) := by
  let encS := encProd (encProd encNat encNat) (encProd encBits encBool)
  have hp := (fst (encProd encTaShmaLoopPar encS) encUnary).fst'
  have hst := (fst (encProd encTaShmaLoopPar encS) encUnary).snd'
  have hr := snd (encProd encTaShmaLoopPar encS) encUnary
  have hm1 := encTaShmaLoopPar_m1_polyTime hp
  have hs := encTaShmaLoopPar_width_polyTime hp
  have hrT := encTaShmaLoopPar_halfDeg_polyTime hp
  have hrOut := encTaShmaLoopPar_outerPower_polyTime hp
  have h2dT := unary_mul' (const 2) (unary_mul' (const 2) hrT)
  have hm := unary_mul' (const 3) hrOut
  have hcloud' := bitsZipWithInput Bool.xor hst.snd'.fst'
    (computableInPolyTime_trinomialPoweringWord' hrT (unary_mul' hs hm)
      (bitsLow h2dT (binary_shiftRight' (encTaShmaLoopPar_stepsCode_polyTime hp)
        (unary_to_binary.comp (unary_mul' h2dT hr)))))
  have hj := unary_mod' hr hs
  have hjm := unary_mul' hj hm
  have hlbl := bitsTakeWithInput (bitsDropWithInput hcloud' hjm) hm
  have hv' := computableInPolyTime_gabberGalilPowExec' hm1 hst.fst'.fst' hst.fst'.snd' hlbl
  have hcloud'' := bitsAppend (bitsAppend (bitsTakeWithInput hcloud' hjm)
      (computableInPolyTime_outerLocalInvExec' hrOut hlbl))
    (bitsDropWithInput hcloud' (unary_mul' (unary_add' hj (const 1)) hm))
  have hbit := computableInPolyTime_expanderWalkSmallBiasBitWithTable
    (encTaShmaLoopPar_jTab_polyTime hp) (encTaShmaLoopPar_jDeg_polyTime hp)
    (encTaShmaLoopPar_jSize_polyTime hp) (encTaShmaLoopPar_m0_polyTime hp)
    (encTaShmaLoopPar_κ₀_polyTime hp)
    (binary_mod' (binary_add' (binary_mul' hv'.fst' hm1) hv'.snd')
      (encTaShmaLoopPar_ewSize_polyTime hp)) (encTaShmaLoopPar_coordIdx_polyTime hp)
  exact hv'.prod (hcloud''.prod (((of_finite (fun p : Bool × Bool => xor p.1 p.2) :
    ComputableInPolyTime _ (encProd encBool encBool) encBool)).comp (hst.snd'.snd'.prod hbit)))

/-- State-size preservation for one step of `taShmaLoopStep` whenever `r < cycles * par.width`. -/
private theorem taShmaLoopStep_inv (par : TaShmaLoopPar) (st : (ℕ × ℕ) × List Bool × Bool)
    {cycles idx r : ℕ} (hr : r < cycles * par.width)
    (hlen : st.2.1.length = par.width * (3 * par.outerPower)) :
    let res := taShmaLoopStep par st r
    res.1.1 ≤ max par.m1 idx ∧ res.1.2 ≤ max par.m1 idx ∧
      res.2.1.length = par.width * (3 * par.outerPower) := by
  have hw : 0 < par.width := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hr
  have hmul := Nat.mul_le_mul_right (3 * par.outerPower) (Nat.mod_lt r hw)
  refine ⟨(gabberGalilPowExec_le _ _ _).1.trans (le_max_left _ _),
    (gabberGalilPowExec_le _ _ _).2.trans (le_max_left _ _), ?_⟩
  simp only [taShmaLoopStep, taShmaParamsStep, List.length_append, List.length_take,
    List.length_drop, length_outerLocalInvExec, List.length_zipWith,
    length_trinomialPoweringWord, hlen, min_self, Nat.add_one_mul] at hmul ⊢
  omega

/-- Encoded-state length bound for the `s`-wide walk loop state. -/
private theorem taShmaLoopState_encLength_le {m1 idx cLen : ℕ}
    {st : (ℕ × ℕ) × List Bool × Bool}
    (hst : st.1.1 ≤ max m1 idx ∧ st.1.2 ≤ max m1 idx ∧ st.2.1.length = cLen) :
    (encProd (encProd encNat encNat) (encProd encBits encBool) st).length ≤
      6 * m1.size + 6 * idx.size + 2 * cLen + 24 := by
  have s1 := Nat.size_le_size hst.1
  have s2 := Nat.size_le_size hst.2.1
  have hm : (max m1 idx).size ≤ m1.size + idx.size := by grind
  simp only [length_encProd, encNat_apply, encBits_apply, encBool_apply,
    List.length_singleton, hst.2.2, Nat.size_eq_bits_len] at s1 s2 hm ⊢
  omega

/-- Initial-state invariant for the `s`-wide walk loop in `taShmaParamsBitExec`. -/
private theorem taShmaLoopInit_inv (m1 vCode idx len cloudCode : ℕ) (hv : vCode ≤ idx) :
    let v0 := if m1 = 0 then (0, 0) else (vCode / m1, vCode % m1)
    v0.1 ≤ max m1 idx ∧ v0.2 ≤ max m1 idx ∧ (lowBits len cloudCode).length = len := by
  split_ifs with hm0
  · exact ⟨Nat.zero_le _, Nat.zero_le _, length_lowBits _ _⟩
  · exact ⟨(Nat.div_le_self _ _).trans (hv.trans (le_max_right _ _)),
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)).le.trans (le_max_left _ _), length_lowBits _ _⟩

/-- Composable polynomial-time certificate for `taShmaParamsBitWithSizes` with abstract binary
sizes `(ewSize, m1)`. -/
@[fun_prop]
theorem computableInPolyTime_taShmaParamsBitWithSizes {α : Type} {encIn : α ↪ List Bool}
    {k s rT cycles ewSize m1 idx i : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hrT : ComputableInPolyTime rT encIn encUnary)
    (hcycles : ComputableInPolyTime cycles encIn encUnary)
    (hewSize : ComputableInPolyTime ewSize encIn encNat)
    (hm1 : ComputableInPolyTime m1 encIn encNat)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a => taShmaParamsBitWithSizes (k a) (s a) (rT a) (cycles a) (ewSize a) (m1 a)
        (idx a) (i a)) encIn encBool := by
  let encS := encProd (encProd encNat encNat) (encProd encBits encBool)
  have hdT := unary_mul' (const 2) hrT
  have hκ₀ := unary_add' (unary_mul' (const 2) hdT) (const 3)
  have hrOut := unary_mul' (const 17) hκ₀
  have hm := unary_mul' (const 3) hrOut
  have ht := unary_mul' hcycles hs
  have hjDeg := computableInPolyTime_justesenDeg hk
  have hjTab := computableInPolyTime_justesenFieldTable hk
  have hjSize := computableInPolyTime_justesenStarterSize hk
  have hm0 := computableInPolyTime_modPadGridSide (const 512) hjSize
  have hstepsBlock := binary_two_pow.comp (unary_mul' (unary_mul' (const 2) hdT) ht)
  have hinitCode := binary_div' hidx hstepsBlock
  have hcloudBlock := binary_two_pow.comp (unary_mul' hm hs)
  have hvCode := binary_div' hinitCode hcloudBlock
  have hv0 := (decide_eq' hm1 (const 0)).ite_decide (const (0, 0))
    ((binary_div' hvCode hm1).prod (binary_mod' hvCode hm1))
  have hinitBit := computableInPolyTime_expanderWalkSmallBiasBitWithTable hjTab hjDeg hjSize hm0
    hκ₀ (binary_mod' (binary_add' (binary_mul' hv0.fst' hm1) hv0.snd') hewSize) hi
  have hpar := encTaShmaLoopPar_mk_polyTime hjTab hjDeg hjSize hm0 hκ₀ hewSize hm1 hs hrT hrOut
    (binary_mod' hidx hstepsBlock) hi
  exact ((foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encS)
    (encP := encTaShmaLoopPar) (step := taShmaLoopStep) hpar (range.comp ht)
    (hv0.prod ((bitsLow (unary_mul' hs hm) (binary_mod' hinitCode hcloudBlock)).prod hinitBit))
    computableInPolyTime_taShmaLoopStep
    (fun a _ st => st.1.1 ≤ max (m1 a) (idx a) ∧ st.1.2 ≤ max (m1 a) (idx a) ∧
      st.2.1.length = s a * (3 * (17 * (2 * (2 * rT a) + 3))))
    (fun a => taShmaLoopInit_inv (m1 a) _ (idx a) _ _
      ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
    (fun _ _ st r hrMem hst => taShmaLoopStep_inv _ st
      (List.mem_range.mp (hrMem.subset (List.mem_append_right _ (List.mem_singleton_self r))))
      hst.2.2)
    (((((PolyBounded.const 6).mul (binary_size.comp hm1).polyBounded).add
      ((PolyBounded.const 6).mul (binary_size.comp hidx).polyBounded)).add
      ((PolyBounded.const 2).mul (unary_mul' hs hm).polyBounded)).add (.const 24))
    (fun _ _ _ _ hst => taShmaLoopState_encLength_le hst)).1).snd'.snd'.of_enc_eq fun _ => by
    dsimp only [taShmaParamsBitWithSizes, taShmaLoopStep, expanderWalkGridSide, Function.comp_apply]

/-- Composable polynomial-time certificate for `taShmaParamsBitExec` on unary
`(k, s, rT, cycles)` and binary `(idx, i)`. -/
@[fun_prop]
theorem computableInPolyTime_taShmaParamsBitExec' {α : Type} {encIn : α ↪ List Bool}
    {k s rT cycles idx i : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hrT : ComputableInPolyTime rT encIn encUnary)
    (hcycles : ComputableInPolyTime cycles encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a => taShmaParamsBitExec (k a) (s a) (rT a) (cycles a) (idx a) (i a))
      encIn encBool := by
  have hκ₀ := unary_add' (unary_mul' (const 2) (unary_mul' (const 2) hrT)) (const 3)
  have hewSize := computableInPolyTime_expanderWalkSmallBiasSize hk hκ₀
  have hq : ComputableInPolyTime (fun a => 2 ^ (2 * (2 * rT a) + 3)) encIn encNat :=
    (binary_two_pow.comp hκ₀).of_enc_eq fun _ => rfl
  exact computableInPolyTime_taShmaParamsBitWithSizes hk hs hrT hcycles hewSize
    (computableInPolyTime_modPadGridSide hq hewSize) hidx hi

/-- **`taShmaParamsBitExec` is computable in polynomial time** on `TaShmaParamsQuery`. -/
theorem computableInPolyTime_taShmaParamsBitExec :
    ComputableInPolyTime (fun q : TaShmaParamsQuery =>
        taShmaParamsBitExec q.bitLen q.width q.halfDeg q.cycles q.sampleIdx q.coordIdx)
      encTaShmaParamsQuery encBool :=
  computableInPolyTime_taShmaParamsBitExec' (encTaShmaParamsQuery_bitLen_polyTime id')
    (encTaShmaParamsQuery_width_polyTime id') (encTaShmaParamsQuery_halfDeg_polyTime id')
    (encTaShmaParamsQuery_cycles_polyTime id') (encTaShmaParamsQuery_sampleIdx_polyTime id')
    (encTaShmaParamsQuery_coordIdx_polyTime id')

end TaShmaParamsExec

section TaShmaHighLevelExec

/-- Executable single-bit evaluator for `(TaShmaParams.ofPrecision k s L).sample` and
`taShmaFixedAlpha k ε α`. -/
@[expose] def taShmaOfPrecisionBitExec (k s L idx i : ℕ) : Bool :=
  let rT := 3 ^ TaShmaParams.trinomialLevelFor s
  let g := (s - 3) * (2 * rT)
  let cycles := (L + g - 1) / g
  taShmaParamsBitExec k s rT cycles idx i

/-- **`taShmaOfPrecisionBitExec` matches `(TaShmaParams.ofPrecision k s L).sample` bit-for-bit.** -/
theorem taShmaOfPrecisionBitExec_eq (k : ℕ) {s : ℕ} (hs : 0 < s) (L : ℕ)
    (idx : Fin (TaShmaParams.ofPrecision k s L).supportSize) (i : Fin k) :
    taShmaOfPrecisionBitExec k s L idx.val i.val =
      (TaShmaParams.ofPrecision k s L).sample (TaShmaParams.ofPrecision_width_pos k hs L) idx i :=
  taShmaParamsBitExec_eq (TaShmaParams.ofPrecision k s L)
    (TaShmaParams.ofPrecision_width_pos k hs L) idx i

/-- **`taShmaOfPrecisionBitExec` matches `taShmaFixedAlpha` bit-for-bit.** -/
theorem taShmaOfPrecisionBitExec_eq_fixedAlpha (k : ℕ) (ε α : ℝ)
    (idx : Fin (taShmaFixedAlphaSize k ε α)) (i : Fin k) :
    taShmaOfPrecisionBitExec k (taShmaFixedAlphaWidth α) (expanderWalkPrecision ε) idx.val i.val =
      taShmaFixedAlpha k ε α idx i := by
  rw [taShmaFixedAlpha_apply]
  exact taShmaOfPrecisionBitExec_eq k
    (Nat.lt_of_lt_of_le (by decide) (four_le_taShmaFixedAlphaWidth α))
    (expanderWalkPrecision ε) (idx.cast (taShmaFixedAlphaSize_eq k ε α)) i

/-- Composable polynomial-time certificate for `taShmaOfPrecisionBitExec` on unary `(k, s, L)` and
binary `(idx, i)`. -/
@[fun_prop]
theorem computableInPolyTime_taShmaOfPrecisionBitExec' {α : Type} {encIn : α ↪ List Bool}
    {k s L idx i : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a => taShmaOfPrecisionBitExec (k a) (s a) (L a) (idx a) (i a)) encIn encBool := by
  have hrT : ComputableInPolyTime (fun a => 3 ^ TaShmaParams.trinomialLevelFor (s a))
      encIn encUnary :=
    unary_pow_clog_const
      (unary_mul' (unary_mul' (const 3) hs) (unary_add' ((unary_clog_const 2).comp hs) (const 8)))
      3 3
  have hg := unary_mul' (unary_sub' hs (const 3)) (unary_mul' (const 2) hrT)
  exact computableInPolyTime_taShmaParamsBitExec' hk hs hrT
    (unary_div' (unary_sub' (unary_add' hL hg) (const 1)) hg) hidx hi

/-- **`taShmaOfPrecisionBitExec` is computable in polynomial time** on `TaShmaOfPrecisionQuery`. -/
theorem computableInPolyTime_taShmaOfPrecisionBitExec :
    ComputableInPolyTime (fun q : TaShmaOfPrecisionQuery =>
        taShmaOfPrecisionBitExec q.bitLen q.width q.precision q.sampleIdx q.coordIdx)
      encTaShmaOfPrecisionQuery encBool :=
  computableInPolyTime_taShmaOfPrecisionBitExec' (encTaShmaOfPrecisionQuery_bitLen_polyTime id')
    (encTaShmaOfPrecisionQuery_width_polyTime id')
    (encTaShmaOfPrecisionQuery_precision_polyTime id')
    (encTaShmaOfPrecisionQuery_sampleIdx_polyTime id')
    (encTaShmaOfPrecisionQuery_coordIdx_polyTime id')

/-- Executable single-bit evaluator for `taShmaNearOptimal k L`. -/
@[expose] def taShmaSampleBitExec (k L idx i : ℕ) : Bool :=
  if L < 1024 then
    expanderWalkSmallBiasBitExec k L idx i
  else
    taShmaOfPrecisionBitExec k (taShmaOptimalWidth L) L idx i

/-- Unfolding `taShmaSampleBitExec` in the constant-precision regime `L < 1024`. -/
@[simp, scoped grind =]
theorem taShmaSampleBitExec_of_lt {k L : ℕ} (h : L < 1024) (idx i : ℕ) :
    taShmaSampleBitExec k L idx i = expanderWalkSmallBiasBitExec k L idx i := by
  simp only [taShmaSampleBitExec, h, ↓reduceIte]

/-- Unfolding `taShmaSampleBitExec` in the asymptotic regime `1024 ≤ L`. -/
@[simp, scoped grind =]
theorem taShmaSampleBitExec_of_le {k L : ℕ} (h : 1024 ≤ L) (idx i : ℕ) :
    taShmaSampleBitExec k L idx i = taShmaOfPrecisionBitExec k (taShmaOptimalWidth L) L idx i := by
  simp only [taShmaSampleBitExec, Nat.not_lt.mpr h, ↓reduceIte]

/-- **`taShmaSampleBitExec` matches `taShmaNearOptimal` bit-for-bit.** -/
theorem taShmaSampleBitExec_eq (k L : ℕ) (idx : Fin (taShmaNearOptimalSize k L)) (i : Fin k) :
    taShmaSampleBitExec k L idx.val i.val = taShmaNearOptimal k L idx i := by
  by_cases h : L < 1024
  · rw [taShmaSampleBitExec_of_lt h, taShmaNearOptimal_of_lt h]
    have heq := expanderWalkSmallBiasBitExec_eq k L
      (idx.cast (by simp only [taShmaNearOptimalSize, h, ↓reduceIte])) i
    rwa [Fin.val_cast] at heq
  · have hle : 1024 ≤ L := Nat.le_of_not_lt h
    rw [taShmaSampleBitExec_of_le hle, taShmaNearOptimal_of_le hle]
    have heq := taShmaOfPrecisionBitExec_eq k
      (Nat.lt_of_lt_of_le (by decide) (four_le_taShmaOptimalWidth L)) L
      (idx.cast (by simp only [taShmaNearOptimalSize, h, ↓reduceIte])) i
    rwa [Fin.val_cast] at heq

/-- Executable full-word evaluator for `taShmaNearOptimal k L`. -/
@[expose] def taShmaSampleWordExec (k L idx : ℕ) : List Bool :=
  (List.range k).map fun i => taShmaSampleBitExec k L idx i

/-- `taShmaSampleWordExec k L idx` always has length `k`. -/
@[simp, scoped grind =]
theorem length_taShmaSampleWordExec (k L idx : ℕ) : (taShmaSampleWordExec k L idx).length = k := by
  simp only [taShmaSampleWordExec, List.length_map, List.length_range]

/-- **`taShmaSampleWordExec` matches `taShmaNearOptimal` bit-for-bit.** -/
theorem taShmaSampleWordExec_eq (k L : ℕ) (idx : Fin (taShmaNearOptimalSize k L)) :
    taShmaSampleWordExec k L idx.val = List.ofFn (taShmaNearOptimal k L idx) := by
  apply List.ext_getElem (by simp only [length_taShmaSampleWordExec, List.length_ofFn])
  intro i h1 h2
  simp only [taShmaSampleWordExec, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact taShmaSampleBitExec_eq k L idx ⟨i, by simpa only [List.length_ofFn] using h2⟩

/-- Executable single-bit evaluator for `taShmaNearOptimal` taking binary `invEps = ⌈1 / ε⌉`,
setting `L = Nat.clog 2 invEps`. -/
@[expose] def taShmaInvEpsBitExec (k invEps idx i : ℕ) : Bool :=
  taShmaSampleBitExec k (Nat.clog 2 invEps) idx i

/-- Unfolding formula for `taShmaInvEpsBitExec`. -/
@[simp, scoped grind =]
theorem taShmaInvEpsBitExec_eq (k invEps idx i : ℕ) :
    taShmaInvEpsBitExec k invEps idx i = taShmaSampleBitExec k (Nat.clog 2 invEps) idx i := rfl

/-- **`taShmaInvEpsBitExec` matches `taShmaNearOptimal k (Nat.clog 2 invEps)` bit-for-bit.** -/
theorem taShmaInvEpsBitExec_eq_nearOptimal (k invEps : ℕ)
    (idx : Fin (taShmaNearOptimalSize k (Nat.clog 2 invEps))) (i : Fin k) :
    taShmaInvEpsBitExec k invEps idx.val i.val =
      taShmaNearOptimal k (Nat.clog 2 invEps) idx i :=
  taShmaSampleBitExec_eq k (Nat.clog 2 invEps) idx i

/-- **`taShmaInvEpsBitExec` at `invEps = ⌈ε⁻¹⌉₊` matches
`taShmaNearOptimal k (expanderWalkPrecision ε)` bit-for-bit.** -/
theorem taShmaInvEpsBitExec_ceil_eq (k : ℕ) (ε : ℝ)
    (idx : Fin (taShmaNearOptimalSize k (expanderWalkPrecision ε))) (i : Fin k) :
    taShmaInvEpsBitExec k ⌈ε⁻¹⌉₊ idx.val i.val =
      taShmaNearOptimal k (expanderWalkPrecision ε) idx i := by
  rw [taShmaInvEpsBitExec_eq, ← expanderWalkPrecision_eq ε]
  exact taShmaSampleBitExec_eq k (expanderWalkPrecision ε) idx i

/-- Reading the `(idx, i)` generator-matrix entry of `sampleLinearCode G` recovers `G idx i`. -/
private theorem bitEquiv_sampleCode_single {σ : Type*} {k : ℕ} (G : σ → BitString k) (idx : σ)
    (i : Fin k) :
    bitEquiv (linearMapZModEquiv (Fin k) σ (sampleCode G) (Pi.single i 1) idx) = G idx i := by
  rw [linearMapZModEquiv_apply, toZModSpace_apply, bitEquiv.apply_symm_apply]
  have hsingle : (toZModSpace (Fin k)).symm (Pi.single i (1 : ZMod 2)) = Pi.single i true := by
    funext j
    simp only [toZModSpace_symm_apply, Pi.single_apply]
    split_ifs <;> rfl
  rw [hsingle, sampleCode_single]

/-- **Indexed generator-matrix entry agreement for `taShmaBalancedCode`**: `taShmaSampleBitExec`
computes the exact `(idx, i)` generator-matrix entry of `taShmaBalancedCode k L`. -/
theorem taShmaSampleBitExec_eq_generatorEntry (k L : ℕ) (idx : Fin (taShmaNearOptimalSize k L))
    (i : Fin k) :
    bitEquiv (linearMapZModEquiv (Fin k) (Fin (taShmaNearOptimalSize k L))
      (sampleCode (taShmaNearOptimal k L)) (Pi.single i 1) idx) =
      taShmaSampleBitExec k L idx.val i.val :=
  (bitEquiv_sampleCode_single (taShmaNearOptimal k L) idx i).trans
    (taShmaSampleBitExec_eq k L idx i).symm

/-- **Binary-`⌈1 / ε⌉` indexed generator-matrix entry agreement for `taShmaBalancedCode`**:
`taShmaInvEpsBitExec` computes the exact `(idx, i)` generator-matrix entry of
`taShmaBalancedCode k (Nat.clog 2 invEps)`. -/
theorem taShmaInvEpsBitExec_eq_generatorEntry (k invEps : ℕ)
    (idx : Fin (taShmaNearOptimalSize k (Nat.clog 2 invEps))) (i : Fin k) :
    bitEquiv (linearMapZModEquiv (Fin k) (Fin (taShmaNearOptimalSize k (Nat.clog 2 invEps)))
      (sampleCode (taShmaNearOptimal k (Nat.clog 2 invEps))) (Pi.single i 1) idx) =
      taShmaInvEpsBitExec k invEps idx.val i.val :=
  (bitEquiv_sampleCode_single (taShmaNearOptimal k (Nat.clog 2 invEps)) idx i).trans
    (taShmaInvEpsBitExec_eq_nearOptimal k invEps idx i).symm

/-- **Indexed generator-matrix entry agreement for `taShmaFixedAlphaCode`**:
`taShmaOfPrecisionBitExec` computes the exact `(idx, i)` generator-matrix entry of
`taShmaFixedAlphaCode k ε α`. -/
theorem taShmaOfPrecisionBitExec_eq_fixedAlphaGeneratorEntry (k : ℕ) (ε α : ℝ)
    (idx : Fin (taShmaFixedAlphaSize k ε α)) (i : Fin k) :
    bitEquiv (linearMapZModEquiv (Fin k) (Fin (taShmaFixedAlphaSize k ε α))
      (sampleCode (taShmaFixedAlpha k ε α)) (Pi.single i 1) idx) =
      taShmaOfPrecisionBitExec k (taShmaFixedAlphaWidth α) (expanderWalkPrecision ε)
        idx.val i.val :=
  (bitEquiv_sampleCode_single (taShmaFixedAlpha k ε α) idx i).trans
    (taShmaOfPrecisionBitExec_eq_fixedAlpha k ε α idx i).symm

/-- Polynomial-time certificate for `taShmaOptimalWidth` on unary `L`. -/
@[fun_prop]
theorem computableInPolyTime_taShmaOptimalWidth :
    ComputableInPolyTime taShmaOptimalWidth encUnary encUnary := by
  have he := (unary_div_const 3).comp
    (unary_log_two.comp (unary_div' id' (unary_max.comp ((const 1).prod (unary_clog_const 2)))))
  have hpow : ComputableInPolyTime
      (fun L => 2 ^ (Nat.log 2 (L / max 1 (Nat.clog 2 L)) / 3)) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp he) (unary_add' id' (const 1)) fun L => by
      rcases Nat.eq_zero_or_pos (L / max 1 (Nat.clog 2 L)) with h0 | hpos
      · rw [h0, Nat.log_zero_right, Nat.zero_div, pow_zero]
        omega
      · exact ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans
          (Nat.pow_log_le_self 2 hpos.ne')).trans ((Nat.div_le_self L _).trans (Nat.le_succ L))
  exact unary_max.comp ((const 4).prod hpow)

/-- Composable polynomial-time certificate for `expanderWalkSmallBiasBitExec`. -/
private theorem computableInPolyTime_expanderWalkSmallBiasBitExec' {α : Type}
    {encIn : α ↪ List Bool} {k κ idx i : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => expanderWalkSmallBiasBitExec (k a) (κ a) (idx a) (i a))
      encIn encBool :=
  let hjSize := computableInPolyTime_justesenStarterSize hk
  computableInPolyTime_expanderWalkSmallBiasBitWithTable
    (computableInPolyTime_justesenFieldTable hk) (computableInPolyTime_justesenDeg hk) hjSize
    (computableInPolyTime_modPadGridSide (const 512) hjSize) hκ hidx hi

/-- Composable polynomial-time certificate for `taShmaSampleBitExec` on unary `(k, L)` and binary
`(idx, i)`. -/
@[fun_prop]
theorem computableInPolyTime_taShmaSampleBitExec' {α : Type} {encIn : α ↪ List Bool}
    {k L idx i : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => taShmaSampleBitExec (k a) (L a) (idx a) (i a))
      encIn encBool :=
  ((unary_lt' hL (const 1024)).ite_decide
    (computableInPolyTime_expanderWalkSmallBiasBitExec' hk hL hidx hi)
    (computableInPolyTime_taShmaOfPrecisionBitExec' hk
      (computableInPolyTime_taShmaOptimalWidth.comp hL) hL hidx hi)).of_enc_eq fun _ => by
    dsimp only [taShmaSampleBitExec, Function.comp_apply]

/-- **`taShmaSampleBitExec` is computable in polynomial time** on `TaShmaSampleQuery`. -/
theorem computableInPolyTime_taShmaSampleBitExec :
    ComputableInPolyTime (fun q : TaShmaSampleQuery =>
        taShmaSampleBitExec q.bitLen q.precision q.sampleIdx q.coordIdx)
      encTaShmaSampleQuery encBool :=
  computableInPolyTime_taShmaSampleBitExec' (encTaShmaSampleQuery_bitLen_polyTime id')
    (encTaShmaSampleQuery_precision_polyTime id') (encTaShmaSampleQuery_sampleIdx_polyTime id')
    (encTaShmaSampleQuery_coordIdx_polyTime id')

/-- **`taShmaSampleWordExec` is computable in polynomial time** on `TaShmaWordQuery`. -/
theorem computableInPolyTime_taShmaSampleWordExec :
    ComputableInPolyTime
      (fun q : TaShmaWordQuery => taShmaSampleWordExec q.bitLen q.precision q.sampleIdx)
      encTaShmaWordQuery encBits := by
  have hk := encTaShmaWordQuery_bitLen_polyTime id'
  unfold taShmaSampleWordExec
  refine mapToBitsWithInput (range.comp hk) ?_
  have hq := fst encTaShmaWordQuery encUnary
  exact computableInPolyTime_taShmaSampleBitExec' (hk.comp hq)
    ((encTaShmaWordQuery_precision_polyTime id').comp hq)
    ((encTaShmaWordQuery_sampleIdx_polyTime id').comp hq)
    (unary_to_binary.comp (snd encTaShmaWordQuery encUnary))

/-- **Polynomial-time indexed single-bit and generator-entry evaluation for Ta-Shma's near-optimal
small-bias space and near-GV balanced code**: `taShmaInvEpsBitExec` is computable in deterministic
polynomial time in unary `bitLen = k` and binary `(invEps, sampleIdx, coordIdx)`, i.e. time
`poly(k, log(1/ε), log N)` for the concrete powered Gabber-Galil + `TrinomialField` + zero-padded
Justesen instantiation. Compared with [Ta-Shma, Definition 5 and Claim 23, pp. 9 and 22]
[TaShma2017], full whole-support / full-generator-matrix enumeration in `poly(N, k)` time,
binary-`k` `poly(log k, log(1/ε))` full explicitness, and abstract Claim 23 preservation remain
open. -/
theorem computableInPolyTime_taShmaInvEpsBitExec :
    ComputableInPolyTime (fun q : TaShmaInvEpsQuery =>
        taShmaInvEpsBitExec q.bitLen q.invEps q.sampleIdx q.coordIdx)
      encTaShmaInvEpsQuery encBool :=
  computableInPolyTime_taShmaSampleBitExec' (encTaShmaInvEpsQuery_bitLen_polyTime id')
    (binary_clog_two.comp (encTaShmaInvEpsQuery_invEps_polyTime id'))
    (encTaShmaInvEpsQuery_sampleIdx_polyTime id') (encTaShmaInvEpsQuery_coordIdx_polyTime id')

end TaShmaHighLevelExec

section Witnesses

/-- Concrete non-vacuity, generator-matrix agreement, and encoding-injectivity witnesses. -/
private example :
    taShmaOptimalWidth 0 = 4 ∧ taShmaOptimalWidth 1024 = 4 ∧
    (taShmaSampleWordExec 3 0 0).length = 3 ∧
    (∀ idx : Fin (taShmaNearOptimalSize 1 0),
      bitEquiv (linearMapZModEquiv (Fin 1) (Fin (taShmaNearOptimalSize 1 0))
        (sampleCode (taShmaNearOptimal 1 0)) (Pi.single 0 1) idx) =
        taShmaSampleBitExec 1 0 idx.val 0) ∧
    (∀ idx : Fin (taShmaNearOptimalSize 1 1024),
      taShmaSampleBitExec 1 1024 idx.val 0 = taShmaNearOptimal 1 1024 idx 0) ∧
    (∀ idx : Fin (taShmaNearOptimalSize 1 (Nat.clog 2 4)),
      bitEquiv (linearMapZModEquiv (Fin 1) (Fin (taShmaNearOptimalSize 1 (Nat.clog 2 4)))
        (sampleCode (taShmaNearOptimal 1 (Nat.clog 2 4))) (Pi.single 0 1) idx) =
        taShmaInvEpsBitExec 1 4 idx.val 0) ∧
    (∀ idx : Fin (taShmaFixedAlphaSize 1 (1 / 2) 1),
      bitEquiv (linearMapZModEquiv (Fin 1) (Fin (taShmaFixedAlphaSize 1 (1 / 2) 1))
        (sampleCode (taShmaFixedAlpha 1 (1 / 2) 1)) (Pi.single 0 1) idx) =
        taShmaOfPrecisionBitExec 1 (taShmaFixedAlphaWidth 1)
          (expanderWalkPrecision (1 / 2)) idx.val 0) ∧
    encTaShmaParamsQuery ⟨1, 4, 1, 1, 0, 0⟩ ≠ encTaShmaParamsQuery ⟨2, 4, 1, 1, 0, 0⟩ ∧
    encTaShmaOfPrecisionQuery ⟨1, 4, 0, 0, 0⟩ ≠ encTaShmaOfPrecisionQuery ⟨1, 5, 0, 0, 0⟩ ∧
    encTaShmaSampleQuery ⟨1, 0, 0, 0⟩ ≠ encTaShmaSampleQuery ⟨1, 1, 0, 0⟩ ∧
    encTaShmaWordQuery ⟨1, 0, 0⟩ ≠ encTaShmaWordQuery ⟨2, 0, 0⟩ ∧
    encTaShmaInvEpsQuery ⟨1, 2, 0, 0⟩ ≠ encTaShmaInvEpsQuery ⟨1, 4, 0, 0⟩ := by
  refine ⟨by decide, by decide, by simp,
    fun idx => taShmaSampleBitExec_eq_generatorEntry 1 0 idx 0,
    fun idx => taShmaSampleBitExec_eq 1 1024 idx 0,
    fun idx => taShmaInvEpsBitExec_eq_generatorEntry 1 4 idx 0,
    fun idx => taShmaOfPrecisionBitExec_eq_fixedAlphaGeneratorEntry 1 (1 / 2) 1 idx 0,
    (fun h => by cases encTaShmaParamsQuery.injective h),
    (fun h => by cases encTaShmaOfPrecisionQuery.injective h),
    (fun h => by cases encTaShmaSampleQuery.injective h),
    (fun h => by cases encTaShmaWordQuery.injective h),
    (fun h => by cases encTaShmaInvEpsQuery.injective h)⟩

end Witnesses

end Cslib.BitString
