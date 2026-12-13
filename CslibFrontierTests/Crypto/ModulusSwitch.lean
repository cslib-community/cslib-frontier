/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch.CenteredBinomial
import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch.Failure
import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch.Native
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for Module-LWE Modulus Switching

Concrete boundary, parity, native execution, and decryption-failure witnesses for:
1. Canonical lifts, negative half-ties, non-additivity, and negacyclic carry wraparound.
2. Native `ZMod.modulusSwitchResidue` and `modulusSwitchRows` (128-bit, zero modulus, ragged rows).
3. Switched decryption correctness across modulus parities and strict failure boundaries (`p = 2`,
   `p = 1`, and threshold distance `-4` vs `-3`).
4. Sampled CBD switching: zero failure at `η = 1`, positive failure witnesses at `q = 32 → 16`
   (`η = 2`) and at the smallest growing CBD family member `q = 64 → 32` (`η = 8`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ModulusSwitch

open Cslib Cslib.Crypto Probability ProbComp Turing.MultiTapeTM
open scoped Matrix ENNReal

/-! ### 1. Ties, non-additivity, native residue execution, and negacyclic carry -/

-- Negative ties round towards `+∞`; rounding is not additive (`modulusSwitch 3 (1 + 1) ≠ 1 + 1`).
example : (5 : ZMod 10).valMinAbs = 5 := by decide

example : ZMod.modulusSwitch 3 (-5 : ZMod 10) = 2 ∧
    ZMod.modulusSwitch 3 (5 : ZMod 10) = 2 ∧
    ZMod.modulusSwitch 3 ((1 : ZMod 10) + 1) ≠
      ZMod.modulusSwitch 3 (1 : ZMod 10) + ZMod.modulusSwitch 3 (1 : ZMod 10) := by
  norm_num [ZMod.modulusSwitch, round_eq,
    show (-5 : ZMod 10).valMinAbs = 5 by decide,
    show (5 : ZMod 10).valMinAbs = 5 by decide,
    show (1 : ZMod 10).valMinAbs = 1 by decide,
    show (2 : ZMod 10).valMinAbs = 2 by decide]

-- Native integer residue and ragged-row execution including 128-bit and zero-modulus edges.
example : ZMod.modulusSwitchResidue 10 3 (-5) = 2 ∧
    ZMod.modulusSwitchResidue 10 3 (-25) = 2 ∧
    ZMod.modulusSwitchResidue 10 6 (-3) = 4 ∧
    ZMod.modulusSwitchResidue 1 6 (-123) = 0 ∧
    ZMod.modulusSwitchResidue 10 1 7 = 0 ∧
    ZMod.modulusSwitchResidue (2 ^ 128) (2 ^ 80) (-(2 ^ 127)) = 2 ^ 79 ∧
    ZMod.modulusSwitchResidue 0 6 (-5) = 0 ∧
    ZMod.modulusSwitchResidue 10 0 (-5) = 0 ∧
    modulusSwitchRows 10 6 [[], [1, 4, 7], [], [5]] = [[], [1, 2, 4], [], [3]] ∧
    modulusSwitchRows 10 6 [] = [] := by decide

private theorem ct_exec {k n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (ciphertext : ModuleLWECiphertext k n q) :
    moduleLWEModulusSwitch p ciphertext =
      (fun j i => (ZMod.modulusSwitchResidue q p (ciphertext.1 j i).val : ZMod p),
       fun i => (ZMod.modulusSwitchResidue q p (ciphertext.2 i).val : ZMod p)) := by
  have h (x : ZMod q) :
      ZMod.modulusSwitch p x = (ZMod.modulusSwitchResidue q p (x.val : ℤ) : ZMod p) := by
    let : NeZero q := ⟨hq.ne'⟩; let : NeZero p := ⟨hp.ne'⟩
    rw [ZMod.modulusSwitchResidue_eq_val hq hp]; simp
  simp only [moduleLWEModulusSwitch, h]

-- Negacyclic wraparound ciphertext with nonzero carry `(0, 11) = (0, 1) + 10*(0, 1)`.
example :
    let ct : ModuleLWECiphertext 1 2 10 := (![![4, -3]], ![1, 4])
    let s : Fin 1 → Fin 2 → ℤ := ![![1, -1]]
    ct.2 - innerPoly ct.1 (fun j i => (s j i : ZMod 10)) = ![0, 1] ∧
      (moduleLWEModulusSwitch 6 ct).2 -
        innerPoly (moduleLWEModulusSwitch 6 ct).1 (fun j i => (s j i : ZMod 6)) = ![1, 0] := by
  dsimp only
  rw [ct_exec (by decide) (by decide)]
  decide

/-! ### 2. Correctness across parities and strict failure boundaries -/

private def secret (q : ℕ) : Fin 1 → Fin 2 → ZMod q := ![![1, -1]]
private def encCt (q : ℕ) : ModuleLWECiphertext 1 2 q :=
  moduleLWEEncrypt (moduleLWEKeyGen (!![![7, 5]]) (secret q) (![![1, 0]]))
    (![![1, 0]]) 0 (![0, -1]) (![true, false])

-- All four parity pairs `(32,16), (32,17), (31,16), (31,17)` decrypt honestly; `p = 1` collapses.
example :
    moduleLWEDecrypt (secret 16) (moduleLWEModulusSwitch 16 (encCt 32)) = ![true, false] ∧
    moduleLWEDecrypt (secret 17) (moduleLWEModulusSwitch 17 (encCt 32)) = ![true, false] ∧
    moduleLWEDecrypt (secret 16) (moduleLWEModulusSwitch 16 (encCt 31)) = ![true, false] ∧
    moduleLWEDecrypt (secret 17) (moduleLWEModulusSwitch 17 (encCt 31)) = ![true, false] ∧
    moduleLWEDecrypt (secret 1) (moduleLWEModulusSwitch 1 (encCt 32)) = ![false, false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ct_exec (by decide) (by decide)]; decide)

-- Positivity alone is insufficient (`q = 8 → p = 2`); strict decoder threshold `-4` vs `-3`.
example :
    let bad : ModuleLWECiphertext 1 1 8 := (![![1]], ![6])
    moduleLWEDecrypt (![![2]]) bad = ![true] ∧
      moduleLWEDecrypt (![![2]]) (moduleLWEModulusSwitch 2 bad) = ![false] ∧
      decodePolyMsg (encodePolyMsg 16 ![true] + ![-4]) = ![false] ∧
      decodePolyMsg (encodePolyMsg 16 ![true] + ![-3]) = ![true] := by
  dsimp only
  rw [ct_exec (by decide) (by decide)]
  decide

/-! ### 3. Sampled CBD switching: zero failure (`η = 1`) and positive failure witnesses -/

private noncomputable def cbdView (k η : ℕ) :=
  let noise : PMF (Fin 1 → ZMod (2 ^ k)) := PMF.pi fun _ => LWE.noiseLaw k η
  let secrets : PMF (Fin 1 → Fin 1 → ZMod (2 ^ k)) :=
    PMF.pi fun _ => PMF.pi fun _ => LWE.noiseLaw k 1
  do
    let s ← secrets
    let view ← encryptionViewOfKeyLaw
      (moduleLWEPublicKeyLaw 1 1 (2 ^ k) noise (PMF.pure s)) noise ![true] secrets
    pure (s, view)

private def cbdFailure (k : ℕ) : Set ((Fin 1 → Fin 1 → ZMod (2 ^ k)) ×
    (ModuleLWEPublicKey 1 1 (2 ^ k) × ModuleLWECiphertext 1 1 (2 ^ k))) :=
  {out | moduleLWEDecrypt
    (fun j i => (SIS.liftCentered (out.1 j) i : ZMod (2 ^ (k - 1))))
    (moduleLWEModulusSwitch (2 ^ (k - 1)) out.2.2) ≠ ![true]}

private theorem mem_cbdView_support (k η : ℕ) (hη : 0 < k) :
    let key : ModuleLWEPublicKey 1 1 (2 ^ k) :=
      moduleLWEKeyGen (!![![1]]) (![![-1]]) (![![(η : ZMod (2 ^ k))]])
    let ct : ModuleLWECiphertext 1 1 (2 ^ k) :=
      moduleLWEEncrypt key (![![1]]) (![![(η : ZMod (2 ^ k))]]) (![(η : ZMod (2 ^ k))]) ![true]
    ((![![-1]], (key, ct)) : (Fin 1 → Fin 1 → ZMod (2 ^ k)) ×
      (ModuleLWEPublicKey 1 1 (2 ^ k) × ModuleLWECiphertext 1 1 (2 ^ k))) ∈
      (cbdView k η).support := by
  have _ := hη
  have hmem (w : ℕ) (z : ℤ) (hz : z.natAbs ≤ w) :
      (![(z : ZMod (2 ^ k))] : Fin 1 → ZMod (2 ^ k)) ∈
        (PMF.pi fun _ : Fin 1 => LWE.noiseLaw k w).support := by
    rw [PMF.mem_support_pi_iff]; intro i; fin_cases i
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨z, (mem_support_sampleCenteredBinomial_iff w z).mpr hz, rfl⟩
  have hsec (z : ℤ) (hz : z.natAbs ≤ 1) :
      (![![(z : ZMod (2 ^ k))]] : Fin 1 → Fin 1 → ZMod (2 ^ k)) ∈
        (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => LWE.noiseLaw k 1).support := by
    rw [PMF.mem_support_pi_iff]; intro j; fin_cases j; exact hmem 1 z hz
  have he : (![(η : ZMod (2 ^ k))] : Fin 1 → ZMod (2 ^ k)) ∈
      (PMF.pi fun _ : Fin 1 => LWE.noiseLaw k η).support := by
    simpa using hmem η (η : ℤ) (by omega)
  simp only [cbdView, encryptionViewOfKeyLaw, moduleLWEPublicKeyLaw,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨![![-1]], by simpa using hsec (-1) (by decide),
    !![![1]], PMF.mem_support_uniformOfFintype _,
    ![![(η : ZMod (2 ^ k))]], ?_, ![![1]], by simpa using hsec 1 (by decide),
    ![(η : ZMod (2 ^ k))], he, ![![(η : ZMod (2 ^ k))]], ?_, rfl⟩ <;>
  · rw [PMF.mem_support_pi_iff]; intro j; fin_cases j; exact he

-- Width-1 errors at `q = 32 → 16` have zero failure; width-2 has positive failure.
example : (cbdView 5 1).toOuterMeasure (cbdFailure 5) = 0 := by
  unfold cbdView cbdFailure
  apply le_antisymm _ zero_le
  let noise5 : PMF (Fin 1 → ZMod 32) := PMF.pi fun _ => LWE.noiseLaw 5 1
  let secrets5 : PMF (Fin 1 → Fin 1 → ZMod 32) := PMF.pi fun _ => noise5
  have hsec {s : Fin 1 → Fin 1 → ZMod 32} (hs : s ∈ secrets5.support) :
      ModuleSIS.inInfNormBound 1 s :=
    moduleLWECenteredBinomial_inInfNormBound (by decide) hs
  have htail : noise5.toOuterMeasure {e | ¬ SIS.inInfNormBound 1 e} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro e he hbad; apply hbad; intro i
    obtain ⟨z, hz, hzi⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_pi_iff _ _).mp he i)
    have hb := (mem_support_sampleCenteredBinomial_iff 1 z).mp hz
    have hlift : (z : ZMod 32).valMinAbs = z :=
      (ZMod.valMinAbs_spec (z : ZMod 32) z).mpr ⟨rfl, by omega, by omega⟩
    rw [← hzi, hlift, Int.abs_eq_natAbs]; exact_mod_cast hb
  have h := toOuterMeasure_moduleLWEModulusSwitch_failure_le
    (k := 1) (n := 1) (q := 32) (p := 16) (Bs := 1) (Br := 1) (Be := 1) (Bp := 3)
    (by decide) noise5 ![true] secrets5 secrets5
    (fun _ => hsec) (fun _ => hsec) (by norm_num)
  rw [htail, mul_zero] at h
  exact h

-- Positive failure witnesses at `q = 32 → 16` (`η = 2`) and growing CBD `q = 64 → 32` (`η = 8`).
example : 0 < ((cbdView 5 2).toOuterMeasure (cbdFailure 5)).toReal ∧
    0 < ((cbdView 6 8).toOuterMeasure (cbdFailure 6)).toReal := by
  constructor <;> rw [PMF.toOuterMeasure_toReal_pos_iff]
  · refine ⟨_, ?_, mem_cbdView_support 5 2 (by decide)⟩
    change moduleLWEDecrypt
      (fun j i => (SIS.liftCentered ((![![-1]] : Fin 1 → Fin 1 → ZMod 32) j) i : ZMod 16))
      (moduleLWEModulusSwitch 16 _) ≠ ![true]
    rw [ct_exec (by decide) (by decide)]; decide
  · refine ⟨_, ?_, mem_cbdView_support 6 8 (by decide)⟩
    change moduleLWEDecrypt
      (fun j i => (SIS.liftCentered ((![![-1]] : Fin 1 → Fin 1 → ZMod 64) j) i : ZMod 32))
      (moduleLWEModulusSwitch 32 _) ≠ ![true]
    rw [ct_exec (by decide) (by decide)]; decide

end CslibFrontierTests.Crypto.ModulusSwitch
