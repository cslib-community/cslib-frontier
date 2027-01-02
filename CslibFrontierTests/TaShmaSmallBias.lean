/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (executable decide and enc_structure checks)

import CslibFrontier.Computability.PolyTime.BitString.TaShmaSmallBias

/-!
# Executable `decide` and `enc_structure` wire-layout checks for Ta-Shma small-bias modules

Permanent executable checks verifying:
* concrete `decide` evaluations on `gabberGalil 3` local inversion, 2-step `gabberGalilPowExec` /
  `outerLocalInvExec` round-trips, and small `s = 2` `s`-wide replacement walks (`sWideStep`,
  `sWidePath`, `sWideLabelSeq`);
* concrete `decide` evaluations of `trinomialPoweringWord`, `justesenStarterBitWithTable`, and
  `taShmaParamsStep`;
* exact right-nested `encProd` wire-format preservation ("encoded words unchanged") and concrete
  bit-word evaluations for all ten M5 `enc_structure` query records.
-/

namespace CslibFrontierTests.TaShmaSmallBias

open Cslib Cslib.RotationMap Cslib.BitString Turing.MultiTapeTM

section GabberGalilAndSWideDecide

-- Exhaustive `decide` verification on all 9 * 8 = 72 darts of `gabberGalil 3`:
-- return label equals `(i.1, !i.2)` independent of vertex and rotation is involutive.
example :
    ∀ v : ZMod 3 × ZMod 3, ∀ i : Fin 4 × Bool,
      ((gabberGalil 3).rot (v, i)).2 = (i.1, !i.2) ∧
      (gabberGalil 3).rot ((gabberGalil 3).rot (v, i)) = (v, i) := by
  decide

-- Exhaustive `decide` round-trip over all 64 packed 6-bit 2-step labels at vertex `(1, 2)` mod 3:
-- forward `gabberGalilPowExec` followed by `outerLocalInvExec` returns to `(1, 2)`, and a
-- concrete non-trivial 2-step walk moves `(1, 2)` to a distinct vertex `(0, 2)`.
example :
    (∀ b0 b1 b2 b3 b4 b5 : Bool,
      let steps := [b0, b1, b2, b3, b4, b5]
      gabberGalilPowExec 3 (gabberGalilPowExec 3 (1, 2) steps) (outerLocalInvExec 2 steps) =
        (1, 2)) ∧
    gabberGalilPowExec 3 (1, 2) [false, false, false, false, true, false] = (0, 2) ∧
    outerLocalInvExec 2 [false, false, false, false, true, false] =
      [true, true, false, true, false, false] := by
  decide

-- Concrete `decide` evaluation on an `s = 2` `SWideSystem` over `gabberGalil 2` with a
-- non-trivial coordinatewise `Bool`-step inner cloud: checks `sWideStep` involution, a 3-step
-- `sWidePath` trace across distinct torus vertices, and `sWideLabelSeq` evolution.
example :
    let flipInnerCloud : RotationMap (Fin 2 → Fin 4 × Bool) Bool :=
      { rot := fun p =>
          (fun j => if j = (if p.2 then 1 else 0) then ((p.1 j).1, !(p.1 j).2) else p.1 j, p.2)
        rot_involutive := by
          rintro ⟨a, b⟩
          refine Prod.ext (funext fun j => ?_) rfl
          cases b <;> fin_cases j <;> simp }
    let smallSWideSys : SWideSystem (ZMod 2 × ZMod 2) (Fin 4 × Bool) Bool 2 :=
      { outer := gabberGalil 2
        localInv := Prod.map id (!·)
        hasLocalInversion := hasLocalInversion_gabberGalil 2
        inner := flipInnerCloud
        width_pos := by omega }
    let a0 : Fin 2 → Fin 4 × Bool := ![((0 : Fin 4), false), ((2 : Fin 4), true)]
    let p0 : (ZMod 2 × ZMod 2) × (Fin 2 → Fin 4 × Bool) := ((0, 1), a0)
    let steps : Fin 3 → Bool := ![false, true, false]
    let seq := sWideLabelSeq smallSWideSys.inner smallSWideSys.localInv (by omega) 0 a0 steps
    sWideStep smallSWideSys.outer smallSWideSys.localInv 0
        (sWideStep smallSWideSys.outer smallSWideSys.localInv 0 p0) = p0 ∧
      sWideStep smallSWideSys.outer smallSWideSys.localInv 1
        (sWideStep smallSWideSys.outer smallSWideSys.localInv 1 p0) = p0 ∧
      sWidePath smallSWideSys p0 steps 0 = (0, 1) ∧
      sWidePath smallSWideSys p0 steps 1 = (1, 1) ∧
      sWidePath smallSWideSys p0 steps 2 = (1, 0) ∧
      sWidePath smallSWideSys p0 steps 3 = (1, 0) ∧
      seq 0 = ((0 : Fin 4), true) ∧
      seq 1 = ((2 : Fin 4), false) ∧
      seq 2 = ((0 : Fin 4), true) := by
  decide

-- Concrete `decide` checks on executable M5 building blocks: `trinomialPoweringWord` over GF(4),
-- `justesenStarterBitWithTable` at the zero-modulus guard and a tiny degree-2 GF(4) table, and
-- one `taShmaParamsStep` update at small parameters (`s = 2`, `rT = 1`, `m1 = 3`).
example :
    let gf4Tab : List (List (List Bool)) :=
      [[[true, false], [false, true]], [[false, true], [true, true]]]
    trinomialPoweringWord 1 6 [false, true, true, false] =
        [true, false, true, true, false, true] ∧
      justesenStarterBitWithTable [] 0 0 0 = false ∧
      justesenStarterBitWithTable gf4Tab 2 0 0 = true ∧
      justesenStarterBitWithTable gf4Tab 2 1 0 = false ∧
      justesenStarterBitWithTable gf4Tab 2 12 0 = false ∧
      taShmaParamsStep gf4Tab 2 24 2 0 2 3 2 1 1 5 0
        ((1, 2), [false, false, false, true, false, false], false) 0 =
        ((1, 0), [false, true, true, false, true, true], false) := by
  decide

end GabberGalilAndSWideDecide

section EncStructureChecks

-- Wire-format preservation ("encoded words unchanged") for all five query `enc_structure`s in
-- `TaShmaSmallBiasExec.lean` against explicit right-nested `encProd` tuples.
example (q1 : GabberGalilPowQuery) (q2 : TrinomialPoweringQuery)
    (q3 : JustesenStarterQuery) (q4 : JustesenStarterWordQuery) (q5 : ExpanderWalkQuery) :
    encGabberGalilPowQuery q1 =
        encProd encNat (encProd encNat (encProd encNat encBits))
          (q1.modulus, q1.vertexX, q1.vertexY, q1.stepBits) ∧
      encTrinomialPoweringQuery q2 =
        encProd encUnary (encProd encUnary encBits) (q2.halfDeg, q2.outLen, q2.seed) ∧
      encJustesenStarterQuery q3 =
        encProd encUnary (encProd encNat encNat) (q3.bitLen, q3.sampleIdx, q3.coordIdx) ∧
      encJustesenStarterWordQuery q4 =
        encProd encUnary encNat (q4.bitLen, q4.sampleIdx) ∧
      encExpanderWalkQuery q5 =
        encProd encUnary (encProd encUnary (encProd encNat encNat))
          (q5.bitLen, q5.precision, q5.sampleIdx, q5.coordIdx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact encGabberGalilPowQuery_apply q1
  · exact encTrinomialPoweringQuery_apply q2
  · exact encJustesenStarterQuery_apply q3
  · exact encJustesenStarterWordQuery_apply q4
  · exact encExpanderWalkQuery_apply q5

-- Wire-format preservation ("encoded words unchanged") for all five query `enc_structure`s in
-- `TaShmaSmallBias.lean` against explicit right-nested `encProd` tuples.
example (q1 : TaShmaParamsQuery) (q2 : TaShmaOfPrecisionQuery)
    (q3 : TaShmaSampleQuery) (q4 : TaShmaWordQuery) (q5 : TaShmaInvEpsQuery) :
    encTaShmaParamsQuery q1 =
        encProd encUnary (encProd encUnary (encProd encUnary
          (encProd encUnary (encProd encNat encNat))))
          (q1.bitLen, q1.width, q1.halfDeg, q1.cycles, q1.sampleIdx, q1.coordIdx) ∧
      encTaShmaOfPrecisionQuery q2 =
        encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat encNat)))
          (q2.bitLen, q2.width, q2.precision, q2.sampleIdx, q2.coordIdx) ∧
      encTaShmaSampleQuery q3 =
        encProd encUnary (encProd encUnary (encProd encNat encNat))
          (q3.bitLen, q3.precision, q3.sampleIdx, q3.coordIdx) ∧
      encTaShmaWordQuery q4 =
        encProd encUnary (encProd encUnary encNat) (q4.bitLen, q4.precision, q4.sampleIdx) ∧
      encTaShmaInvEpsQuery q5 =
        encProd encUnary (encProd encNat (encProd encNat encNat))
          (q5.bitLen, q5.invEps, q5.sampleIdx, q5.coordIdx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact encTaShmaParamsQuery_apply q1
  · exact encTaShmaOfPrecisionQuery_apply q2
  · exact encTaShmaSampleQuery_apply q3
  · exact encTaShmaWordQuery_apply q4
  · exact encTaShmaInvEpsQuery_apply q5

-- Concrete `decide` checks verifying binary vs unary encoding-length scaling (`invEps = 16` takes
-- strictly fewer encoded bits in binary `encTaShmaInvEpsQuery` than unary `encTaShmaSampleQuery`)
-- and concrete non-collision of encoded query bit-words.
example :
    (encTaShmaInvEpsQuery ⟨1, 16, 0, 0⟩).length < (encTaShmaSampleQuery ⟨1, 16, 0, 0⟩).length ∧
      encTaShmaInvEpsQuery ⟨2, 8, 5, 1⟩ ≠ encTaShmaInvEpsQuery ⟨2, 9, 5, 1⟩ ∧
      encTaShmaWordQuery ⟨3, 2, 7⟩ ≠ encTaShmaWordQuery ⟨3, 2, 8⟩ ∧
      encGabberGalilPowQuery ⟨3, 1, 2, [true, false]⟩ ≠
        encGabberGalilPowQuery ⟨3, 1, 2, [true, true]⟩ := by
  decide

end EncStructureChecks

end CslibFrontierTests.TaShmaSmallBias
