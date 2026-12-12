/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.SpectralComposition
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.DoublyExpSchedule
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.ExplicitTower
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.ShiftRegisterObstruction

/-!
# Spectrally-scheduled INW generator for mixing permutation ROBPs and regular transpose blowup

Root module re-exporting the four submodules of the unconditional `O(log n)`-seed
Impagliazzo–Nisan–Wigderson (INW) pseudorandom generator for arbitrary-width (`w ≤ n`) spectrally
mixing permutation read-once branching programs (`ReadOnceProgram.IsPermutation`), together with the
exact `w / 2` regular non-permutation transpose-energy obstruction:

1. `CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.SpectralComposition`:
   doubly-stochastic matrix algebra (`IsDoublyStochastic`), `1^⊥`-operator norm submultiplicativity,
   spectral-to-fooling conversion, and width-free permutation expander-mixing composition.
2. `CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.DoublyExpSchedule`:
   doubly-exponential spectral schedule (`HasDoublyExpSchedule`), `INW.Tower` induction,
   binary `b`-block mixing predicate (`IsBlockMixing`, `IsBlockMixingPermRealization`,
   `IsBlockMixingPermTest`), and `Generator.Secure` fooling bounds.
3. `CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.ExplicitTower`:
   unconditional `O(log n)`-seed instantiation via powered lazy shear-translation expanders
   (`explicitMixingTower`, `seedBits_explicitMixingTower_le`,
   `explicitMixingTower_logSeed_fools_mixingPermROBP`, `secure_explicitMixingTower`).
4. `CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.ShiftRegisterObstruction`:
   forward `ℓ²`-energy conservation for all regular ROBPs
   (`expect_normSq_fnMat_mulVec_of_isRegular`) contrasted with the exact `w / 2` transpose-energy
   blowup of `shiftRegisterROBP k` on `parityUnitVec k` (`shiftRegisterROBP_transpose_energy_eq`).

## Main definitions

* `Cslib.Crypto.PRG.INW.IsDoublyStochastic`, `Cslib.Crypto.PRG.INW.BilinearBoundOnZeroSum`,
  `Cslib.Crypto.PRG.INW.fnMat`, `Cslib.Crypto.PRG.INW.inwStepMat`, `Cslib.Crypto.PRG.INW.expectMat`.
* `Cslib.Crypto.PRG.INW.HasDoublyExpSchedule`, `Cslib.Crypto.PRG.INW.IsBlockMixing`,
  `Cslib.Crypto.PRG.INW.IsBlockMixingPermRealization`, `Cslib.Crypto.PRG.INW.IsBlockMixingPermTest`,
  `Cslib.Crypto.PRG.INW.Tower.bitGenerator`.
* `Cslib.Crypto.PRG.INW.explicitLogScale`, `Cslib.Crypto.PRG.INW.explicitMixingTower`.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP`, `Cslib.Crypto.PRG.INW.parityUnitVec`.

## Main results

* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm`,
  `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm`.
* `Cslib.Crypto.PRG.INW.abs_dens_eval_blocks_sub_le_of_isStepMixing`,
  `Cslib.Crypto.PRG.INW.abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`,
  `Cslib.Crypto.PRG.INW.secure_bitGenerator_of_isBlockMixing`.
* `Cslib.Crypto.PRG.INW.seedBits_explicitMixingTower_le`,
  `Cslib.Crypto.PRG.INW.explicitMixingTower_logSeed_fools_mixingPermROBP`,
  `Cslib.Crypto.PRG.INW.secure_explicitMixingTower`.
* `Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular`,
  `Cslib.Crypto.PRG.INW.shiftRegisterROBP_isRegular`,
  `Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq`.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/
