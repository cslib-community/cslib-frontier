/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.ForkPass
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Computational ROM security of designated-verifier signatures under discrete log

This module proves that the native word-level Fiat–Shamir Schnorr OR-proof designated-verifier
signature scheme (`dvsNativeROMScheme`) is EUF-CMA secure in the random-oracle model under
`PrimeOrderGroupFamily.DiscreteLog` alone, with zero new hardness assumptions:

```
theorem DiscreteLog.eufCma_dvsNativeROMScheme
    (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n))
```

## Reduction architecture

1. **Statistical key/signing transport (`closeTo_eufCmaGame_dvsNativeROMScheme`)**: moves the
   adaptive word EUF-CMA game from `dvsNativeROMScheme` (`dvsNativeKeyGen` and `dvsSampledRand`)
   to ideal `dvsIdealKeyGen` and uniform `Rand q` within `(3 * Qs + 2) / 2 ^ n`.
2. **Adaptive RO programming & witness-indistinguishable transcript simulation**: replaces the lazy
   signing oracle by `overwriteProgramHandler` within `Qs * (Qs + Qro) / q` (`δ = 1 / q`), and
   matches `overwriteProgramHandler` with the secret-free simulated transcript law
   `dvsIdealTranscript`. `ForkingReduction.toReal_le_add_sqrt_fork_of_le` then bounds the
   forging probability via the two-pass forking success probability.
3. **Random-branch discrete-log reduction (`dvsForkingAdversary`)**: given a discrete-log
   challenge `(d, pkU)`, flips a uniform branch bit `side`, samples `otherSk ← F.sampleExp n d`,
   places `pkU` in `pkS` (`side = false`) or `pkV` (`side = true`), runs `dvsForkPass` twice on
   secret-free `dvsSimulatedTranscript`s and spliced answer banks, and extracts from the branch
   carrying `pkU` via `extractNat`. By `DesignatedVerifierSig.extract_eq_sk_of_fork`, any valid
   fork extracts a discrete logarithm for either `pkS` or `pkV`, so the fair coin succeeds with
   probability at least half the idealized fork probability (up to `(1 + 6 * B) / 2 ^ n` sampling
   error).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsIdealTranscript`, `dvsSampledTranscript`,
  `dvsSimulatedTranscript`: ideal, fair-coin typed, and native strict-PPT simulated transcripts.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsForkOutput`, `dvsForkingAdversary`: native branch-random
  two-pass forking discrete-logarithm adversary.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsSimulatedTranscript`,
  `isPPTOn_dvsForkingAdversary`: uniform strict-PPT certificates for the simulator and reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_dvsNativeROMScheme`: ROM EUF-CMA
  security of `dvsNativeROMScheme` under `F.DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsROMSign_simSign_le`: adaptive interactive
  non-transferability bound against arbitrary signing/oracle distinguishers.

## Scope

This module is an unregistered step extending `Cslib.Crypto.Protocols.DesignatedVerifierSig` to a
word-level ROM scheme (`dvsNativeROMScheme`) with discrete-log EUF-CMA security and adaptive
interactive non-transferability. Strong designated-verifier privacy when the verifier's secret key
is exposed to a passive verifier-simulation test is captured statistically by
`dvsROMSimSign` / `advantage_dvsROMSign_simSign_le`, rather than a separate CCA-style oracle game.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2.2 (Theorem 19.7, Lemma 19.8) and 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature Protocols.SigmaProtocol
  Protocols.DesignatedVerifierSig Interactive
open scoped ENNReal NNReal

/-! ### 1. Simulated transcript distributions and strict-PPT sampler -/

variable (F : PrimeOrderGroupFamily)

private noncomputable def uniformDVSTranscript (d : F.Desc) (m : ℕ) (pkSWord pkVWord : List Bool)
    (cLaw : PMF (BitString m)) (scLaw : PMF (ZMod (F.order d))) : PMF (DVSForkTranscript m) :=
  cLaw.bind fun c =>
    scLaw.bind fun c1 =>
      scLaw.bind fun s1 =>
        scLaw.map fun s2 =>
          let c1' := F.encScalar d c1
          let s1' := F.encScalar d s1
          let s2' := F.encScalar d s2
          let c2 := (ofBits (List.ofFn c) : ZMod (F.order d)) - c1
          let c2' := F.encScalar d c2
          let r1 := F.schnorrRecoverCommitBits (d, pkSWord, c1', s1')
          let r2 := F.schnorrRecoverCommitBits (d, pkVWord, c2', s2')
          ⟨pkSWord, pkVWord, r1, r2, c, encDVSSigWord ⟨c1', s1', c2', s2'⟩⟩

/-- Ideal secret-free DVS transcript distribution with uniform `m`-bit challenge and uniform
scalars `c₁, s₁, s₂ : ZMod (F.order d)`. -/
private noncomputable def dvsIdealTranscript (d : F.Desc) (m : ℕ) (pkSWord pkVWord : List Bool) :
    PMF (DVSForkTranscript m) :=
  uniformDVSTranscript F d m pkSWord pkVWord
    (PMF.uniformOfFintype (BitString m)) (PMF.uniformOfFintype (ZMod (F.order d)))

/-- Fair-coin typed DVS transcript distribution using `F.sampleExp n d` for `c₁, s₁, s₂`. -/
private noncomputable def dvsSampledTranscript (n : ℕ) (d : F.Desc) (m : ℕ)
    (pkSWord pkVWord : List Bool) : PMF (DVSForkTranscript m) :=
  uniformDVSTranscript F d m pkSWord pkVWord
    (PMF.uniformOfFintype (BitString m))
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))

/-- `dvsSampledTranscript` is within statistical distance `3 / 2 ^ n` of `dvsIdealTranscript`. -/
private theorem closeTo_dvsSampledTranscript (n : ℕ) (d : F.Desc) (m : ℕ)
    (pkSWord pkVWord : List Bool) :
    CloseTo (dvsIdealTranscript F d m pkSWord pkVWord)
      (dvsSampledTranscript F n d m pkSWord pkVWord) (3 / 2 ^ n : ℝ≥0) := by
  unfold dvsIdealTranscript dvsSampledTranscript uniformDVSTranscript
  have h1 := F.closeTo_uniform_sampleExp n d
  refine CloseTo.bind_right _ fun c _ => ?_
  have h23 : ∀ c1 : ZMod (F.order d), CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun s1 =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun s2 =>
          (⟨pkSWord, pkVWord,
            F.schnorrRecoverCommitBits (d, pkSWord, F.encScalar d c1, F.encScalar d s1),
            F.schnorrRecoverCommitBits (d, pkVWord,
              F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - c1), F.encScalar d s2),
            c, encDVSSigWord ⟨F.encScalar d c1, F.encScalar d s1,
              F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - c1),
              F.encScalar d s2⟩⟩ : DVSForkTranscript m))
      (((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun s1 =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun s2 =>
          (⟨pkSWord, pkVWord,
            F.schnorrRecoverCommitBits (d, pkSWord, F.encScalar d c1, F.encScalar d s1),
            F.schnorrRecoverCommitBits (d, pkVWord,
              F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - c1), F.encScalar d s2),
            c, encDVSSigWord ⟨F.encScalar d c1, F.encScalar d s1,
              F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - c1),
              F.encScalar d s2⟩⟩ : DVSForkTranscript m))
      (2 / 2 ^ n : ℝ≥0) := fun c1 => by
    have hsum : (↑(2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = ↑(1 / 2 ^ n : ℝ≥0) + ↑(1 / 2 ^ n : ℝ≥0) := by
      rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
    rw [hsum]
    exact h1.bind fun s1 _ => h1.map _
  have hsum : (↑(3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = ↑(1 / 2 ^ n : ℝ≥0) + ↑(2 / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_add, ← add_div]
    norm_num
  rw [hsum]
  exact h1.bind fun c1 _ => h23 c1

/-- Finishes a simulated DVS transcript word record from sampled `cBits, c₁, s₁, s₂`. -/
noncomputable def dvsSimulatedTranscriptFinish (F : PrimeOrderGroupFamily)
    (d : F.Desc) (pkSWord pkVWord cBits : List Bool) (c1 s1 s2 : ℕ) : DVSWordTranscript :=
  let c1' := (c1 % F.order d).bits
  let s1' := (s1 % F.order d).bits
  let s2' := (s2 % F.order d).bits
  let c2' := dvsScalarSubBits (F.order d) (ofBits cBits) (c1 % F.order d)
  let r1 := F.schnorrRecoverCommitBits (d, pkSWord, c1', s1')
  let r2 := F.schnorrRecoverCommitBits (d, pkVWord, c2', s2')
  ⟨r1, r2, cBits, encDVSSigWord ⟨c1', s1', c2', s2'⟩⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsSimulatedTranscriptFinish (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ =>
        dvsSimulatedTranscriptFinish F x.1 x.2.1 x.2.2.1 x.2.2.2.1
          x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
        (encProd encNat (encProd encNat encNat))))))
      encDVSWordTranscript := by
  let encIn := encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
    (encProd encNat (encProd encNat encNat)))))
  have hBits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hd : ComputableInPolyTime
      (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ => x.1)
      encIn F.encDesc := by polytime
  have hq : ComputableInPolyTime
      (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ => F.order x.1)
      encIn encNat := (by fun_prop : ComputableInPolyTime F.order F.encDesc encNat).comp hd
  have hMod : ∀ {f : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ → ℕ},
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime
        (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ => f x % F.order x.1)
        encIn encNat := fun {f} hf => ComputableInPolyTime.binary_mod.comp (hf.prod hq)
  have hm1 := hMod (f := fun x => x.2.2.2.2.1) (by polytime)
  have hm2 := hMod (f := fun x => x.2.2.2.2.2.1) (by polytime)
  have hm3 := hMod (f := fun x => x.2.2.2.2.2.2) (by polytime)
  have hc : ComputableInPolyTime
      (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ => x.2.2.2.1)
      encIn encBits := by polytime
  have hc2 :=
    computableInPolyTime_dvsScalarSubBits hq (ComputableInPolyTime.bitsToNat.comp hc) hm1
  have hr1 := F.computableInPolyTime_schnorrRecoverCommitBits.comp
    (hd.prod ((by polytime : ComputableInPolyTime (fun x : _ => x.2.1) encIn encBits).prod
      ((hBits.comp hm1).prod (hBits.comp hm2))))
  have hr2 := F.computableInPolyTime_schnorrRecoverCommitBits.comp
    (hd.prod ((by polytime : ComputableInPolyTime (fun x : _ => x.2.2.1) encIn encBits).prod
      (hc2.prod (hBits.comp hm3))))
  have hsig : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool × List Bool =>
        encDVSSigWord ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
      (encProd encBits (encProd encBits (encProd encBits encBits))) encBits := by fun_prop
  have htr : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool × List Bool =>
        (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : DVSWordTranscript))
      (encProd encBits (encProd encBits (encProd encBits encBits)))
      encDVSWordTranscript := by fun_prop
  exact htr.comp (hr1.prod (hr2.prod (hc.prod
    (hsig.comp ((hBits.comp hm1).prod ((hBits.comp hm2).prod (hc2.prod (hBits.comp hm3))))))))

/-- Native strict-PPT DVS transcript simulator: samples `c` (`w` fair bits) and `c₁, s₁, s₂` via
`F.sampleExp n d`, without any secret key. -/
noncomputable def dvsSimulatedTranscript (n : ℕ) (d : F.Desc) (pkSWord pkVWord : List Bool)
    (w : ℕ) : ProbComp DVSWordTranscript := do
  let cBits ← BitString.sampleList w
  let c1 ← F.sampleExp n d
  let s1 ← F.sampleExp n d
  let s2 ← F.sampleExp n d
  return dvsSimulatedTranscriptFinish F d pkSWord pkVWord cBits c1 s1 s2

/-- `dvsSimulatedTranscript` runs in strict probabilistic polynomial time. -/
@[local fun_prop]
theorem isPPTOn_dvsSimulatedTranscript (F : PrimeOrderGroupFamily) :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encUnary))))
      encDVSWordTranscript
      (fun x => dvsSimulatedTranscript F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold dvsSimulatedTranscript
  ppt

private theorem eval_dvsSimulatedTranscript (n : ℕ) (d : F.Desc) (pkSWord pkVWord : List Bool)
    (w : ℕ) :
    (dvsSimulatedTranscript F n d pkSWord pkVWord w).eval =
      (dvsSampledTranscript F n d w pkSWord pkVWord).map DVSForkTranscript.toWord := by
  unfold dvsSimulatedTranscript dvsSimulatedTranscriptFinish dvsSampledTranscript
    uniformDVSTranscript
  rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map,
    PMF.map_bind]
  congr 1; funext c
  dsimp only [Function.comp_def]
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext c1
  dsimp only [Function.comp_def]
  rw [ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext s1
  dsimp only [Function.comp_def]
  rw [ProbComp.eval_bind, PMF.map_comp, PMF.map_comp]
  simp only [ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext s2
  dsimp only [Function.comp_def]
  have hc2 : dvsScalarSubBits (F.order d) (ofBits (List.ofFn c)) (c1 % F.order d) =
      F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - (c1 : ZMod (F.order d))) := by
    rw [← ZMod.val_natCast (n := F.order d) c1, dvsScalarSubBits_eq_zmod_sub]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply]
  simp [DVSForkTranscript.toWord, hc2, PrimeOrderGroupFamily.encScalar,
    encNat_apply, ZMod.val_natCast]

private theorem closeTo_dvsSimulatedTranscript_replicate (n : ℕ) (d : F.Desc)
    (pkSWord pkVWord : List Bool) (w B : ℕ) :
    CloseTo
      ((PMF.iid (dvsIdealTranscript F d w pkSWord pkVWord) B).map
        fun trs => List.map DVSForkTranscript.toWord (List.ofFn trs))
      (ProbComp.eval (OracleComp.replicate B (dvsSimulatedTranscript F n d pkSWord pkVWord w)))
      (3 * B / 2 ^ n : ℝ≥0) := by
  have h1 := (closeTo_dvsSampledTranscript F n d w pkSWord pkVWord).map DVSForkTranscript.toWord
  rw [← eval_dvsSimulatedTranscript F n d pkSWord pkVWord w] at h1
  have hr := CloseTo.iid_replicate h1 B
  have heq : (↑B : ℝ≥0∞) * ↑(3 / 2 ^ n : ℝ≥0) = ↑(3 * B / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    congr 1
    ring
  rw [heq, PMF.iid_map, PMF.map_comp] at hr
  simp only [List.map_ofFn]
  simpa only [Function.comp_def] using hr

/-! ### 2. Adaptive RO programming and forking reduction -/

private def dvsQueryPoint (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkSWord pkVWord msg : List Bool) (rand : Protocols.DesignatedVerifierSig.Rand (F.order d)) :
    List Bool :=
  let r1 := F.schnorrCommitBits (d, F.encScalar d rand.r)
  let r2 :=
    F.schnorrRecoverCommitBits (d, pkVWord, F.encScalar d rand.cSim, F.encScalar d rand.sSim)
  encDVSHashQuery ⟨pkSWord, pkVWord, r1, r2, msg⟩

private theorem prob_dvsQueryPoint_row_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkSWord pkVWord msg q : List Bool) (cSim sSim : ZMod (F.order d)) :
    (PMF.map (fun r : ZMod (F.order d) => dvsQueryPoint F d pkSWord pkVWord msg ⟨r, cSim, sSim⟩)
      (PMF.uniformOfFintype (ZMod (F.order d)))) q ≤ (1 / F.order d : ℝ≥0∞) := by
  have hinj : Function.Injective (fun r : ZMod (F.order d) =>
      dvsQueryPoint F d pkSWord pkVWord msg ⟨r, cSim, sSim⟩) := by
    intro r₁ r₂ h
    have h' := DVSHashQuery.mk.inj (encDVSHashQuery.injective h)
    have hs : F.encode d (r₁ • F.generator d) = F.encode d (r₂ • F.generator d) := by
      simpa only [F.schnorrCommitBits_encScalar] using h'.2.2.1
    have hg : (r₁ - r₂) • F.generator d = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact F.encode_injective d hs
    have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
    rcases smul_eq_zero.mp hg with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (F.generator_ne_zero d)
  rw [PMF.map_apply]
  by_cases hex : ∃ r, q = dvsQueryPoint F d pkSWord pkVWord msg ⟨r, cSim, sSim⟩
  · rcases hex with ⟨r₀, rfl⟩
    rw [tsum_eq_single r₀]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro r hr
      split_ifs with h
      · exact absurd (hinj h.symm) hr
      · rfl
  · have h0 : ∀ r, q ≠ dvsQueryPoint F d pkSWord pkVWord msg ⟨r, cSim, sSim⟩ := fun r h =>
      hex ⟨r, h⟩
    simp [h0]

private theorem prob_dvsQueryPoint_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkSWord pkVWord msg q : List Bool) :
    (PMF.map (dvsQueryPoint F d pkSWord pkVWord msg)
      (PMF.uniformOfFintype (Protocols.DesignatedVerifierSig.Rand (F.order d)))) q ≤
      (1 / F.order d : ℝ≥0∞) := by
  let e : Protocols.DesignatedVerifierSig.Rand (F.order d) ≃
      ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) :=
    { toFun := fun r => (r.r, r.cSim, r.sSim)
      invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp,
    ← PMF.uniformOfFintype_prod (ZMod (F.order d)) (ZMod (F.order d) × ZMod (F.order d)),
    PMF.map_bind]
  conv_lhs =>
    arg 1; arg 2; ext r
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))) x * (1 / F.order d : ℝ≥0∞))
      fun x => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans ?_
  · simpa only [← PMF.bind_pure_comp, Function.comp_def, Equiv.symm, Equiv.coe_fn_mk, e] using
      prob_dvsQueryPoint_row_le F d pkSWord pkVWord msg q x.1 x.2
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem handler_dvs_eq_lazy (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS : ZMod (F.order d)) (pkVWord : List Bool) (keyLaw : PMF (List Bool × List Bool)) :
    let pkSWord := F.encode d (skS • F.generator d)
    let sk : DVSSecretKey := ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    Protocols.ROMSignature.handler
        (F.dvsEncodedROMScheme d w keyLaw (PMF.uniformOfFintype _)) (encDVSSecretKey sk) =
      @Cslib.RandomOracle.lazyProgramHandler _ _ _ _ _ _
        (@instBEqOfDecidableEq _ inferInstance)
        (PMF.uniformOfFintype (BitString w)) (fun _ => true) (fun _ h => by simp at h)
        (fun _ => PMF.uniformOfFintype _) (dvsQueryPoint F d pkSWord pkVWord)
        (fun msg rand c log => (F.dvsSignWords d sk msg rand (List.ofFn c), msg :: log)) := by
  intro pkSWord sk
  funext q st
  cases q with
  | inl msg =>
    rcases st with ⟨cache, log⟩
    have hdec : dvsSKDecoder.decode (encDVSSecretKey sk) = sk := dvsSKDecoder.decode_enc sk
    unfold PrimeOrderGroupFamily.dvsEncodedROMScheme
    simp only [Protocols.ROMSignature.handler, hdec, Cslib.RandomOracle.lazyProgramHandler,
      ↓reduceDIte, dvsQueryPoint]
    congr 1; funext rand
    simp only [OracleComp.run_interpret_map, OracleComp.run_interpret_query,
      Protocols.ROMSignature.oracle]
    dsimp only [Functor.map, Bind.bind, Pure.pure]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  | inr pt =>
    rcases st with ⟨cache, log⟩
    rfl

private theorem dvsSignWords_eq_ideal (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS : ZMod (F.order d)) (pkVWord msg : List Bool) (c : BitString w)
    (c1 s1 s2 : ZMod (F.order d)) :
    let pkSWord := F.encode d (skS • F.generator d)
    let sk : DVSSecretKey := ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    let c2 := (ofBits (List.ofFn c) : ZMod (F.order d)) - c1
    let rand : Protocols.DesignatedVerifierSig.Rand (F.order d) := ⟨s1 - c1 * skS, c2, s2⟩
    dvsQueryPoint F d pkSWord pkVWord msg rand =
      encDVSHashQuery ⟨pkSWord, pkVWord,
        F.schnorrRecoverCommitBits (d, pkSWord, F.encScalar d c1, F.encScalar d s1),
        F.schnorrRecoverCommitBits (d, pkVWord, F.encScalar d c2, F.encScalar d s2), msg⟩ ∧
    F.dvsSignWords d sk msg rand (List.ofFn c) =
      encDVSSigWord ⟨F.encScalar d c1, F.encScalar d s1, F.encScalar d c2, F.encScalar d s2⟩ := by
  intro pkSWord sk c2 rand
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hval : ∀ a : ZMod (F.order d), (ofBits (F.encScalar d a) : ZMod (F.order d)) = a := by
    intro a
    change (ofBits a.val.bits : ZMod (F.order d)) = a
    rw [ofBits_bits, ZMod.natCast_zmod_val]
  have hr1 : F.schnorrCommitBits (d, F.encScalar d (s1 - c1 * skS)) =
      F.schnorrRecoverCommitBits (d, pkSWord, F.encScalar d c1, F.encScalar d s1) := by
    rw [F.schnorrCommitBits_encScalar, F.schnorrRecoverCommitBits_encode, hval s1, hval c1]
    congr 1
    rw [sub_smul, mul_smul]
  have hc1 : dvsScalarSubBits (F.order d) (ofBits (List.ofFn c)) c2.val = F.encScalar d c1 := by
    rw [dvsScalarSubBits_eq_zmod_sub]
    have hsub : (ofBits (List.ofFn c) : ZMod (F.order d)) - c2 = c1 := by
      dsimp only [c2]; ring
    rw [hsub]; rfl
  have hs1 : F.schnorrRespondBits (d, sk.skSWord, F.encScalar d (s1 - c1 * skS),
      F.encScalar d c1) = F.encScalar d s1 := by
    change F.schnorrRespondBits (d, F.encScalar d skS, F.encScalar d (s1 - c1 * skS),
      F.encScalar d c1) = F.encScalar d s1
    rw [F.schnorrRespondBits_encScalar, hval c1]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · simp [dvsQueryPoint, rand, hr1]
  · simp [PrimeOrderGroupFamily.dvsSignWords, rand, hc1, hs1]

private noncomputable def dvsIdealSignStep (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (pkSWord pkVWord msg : List Bool) (st : List (List Bool × BitString w) × List (List Bool)) :
    PMF (List Bool × List (List Bool × BitString w) × List (List Bool)) :=
  (dvsIdealTranscript F d w pkSWord pkVWord).bind fun tr =>
    PMF.pure (((dvsSigner w).step tr msg).1,
      Protocols.SigmaProtocol.ForkingReduction.recordGame st ((dvsSigner w).step tr msg).2)

private noncomputable def dvsOverwriteOracle (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (pkSWord pkVWord : List Bool) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString w) × List (List Bool)) PMF
        (Protocols.ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w) q)
  | Sum.inl msg => dvsIdealSignStep F d w pkSWord pkVWord msg
  | Sum.inr pt => Protocols.SigmaProtocol.ForkingReduction.gameHandler (dvsSigner w)
      (dvsSigner w).fallback (Sum.inr pt)

private def dvsOverwriteEquiv (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS : ZMod (F.order d)) :
    (BitString w × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      (Protocols.DesignatedVerifierSig.Rand (F.order d) × BitString w) where
  toFun x :=
    (⟨x.2.2.1 - x.2.1 * skS, (ofBits (List.ofFn x.1) : ZMod (F.order d)) - x.2.1, x.2.2.2⟩, x.1)
  invFun y :=
    let c1 := (ofBits (List.ofFn y.2) : ZMod (F.order d)) - y.1.cSim
    (y.2, c1, y.1.r + c1 * skS, y.1.sSim)
  left_inv x := by
    rcases x with ⟨c, c1, s1, s2⟩
    exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) rfl))
  right_inv y := by
    rcases y with ⟨⟨r, cSim, sSim⟩, c⟩
    refine Prod.ext ?_ rfl
    simp only [Protocols.DesignatedVerifierSig.Rand.mk.injEq]
    exact ⟨by ring, by ring, trivial⟩

private theorem overwrite_dvs_left (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS : ZMod (F.order d)) (pkVWord msg : List Bool)
    (cache : List (List Bool × BitString w)) (log : List (List Bool)) :
    let pkSWord := F.encode d (skS • F.generator d)
    let sk : DVSSecretKey := ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    ((PMF.uniformOfFintype (Protocols.DesignatedVerifierSig.Rand (F.order d))).bind fun rand =>
        (PMF.uniformOfFintype (BitString w)).bind fun c =>
          PMF.pure (F.dvsSignWords d sk msg rand (List.ofFn c),
            (dvsQueryPoint F d pkSWord pkVWord msg rand, c) :: cache, msg :: log)) =
      (PMF.uniformOfFintype
          (BitString w × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun x =>
          let y := dvsOverwriteEquiv F d w skS x
          (F.dvsSignWords d sk msg y.1 (List.ofFn y.2),
            (dvsQueryPoint F d pkSWord pkVWord msg y.1, y.2) :: cache, msg :: log) := by
  intro pkSWord sk
  let G : Protocols.DesignatedVerifierSig.Rand (F.order d) × BitString w →
      List Bool × List (List Bool × BitString w) × List (List Bool) := fun y =>
    (F.dvsSignWords d sk msg y.1 (List.ofFn y.2),
      (dvsQueryPoint F d pkSWord pkVWord msg y.1, y.2) :: cache, msg :: log)
  have hP := congrArg (PMF.map G)
    (PMF.uniformOfFintype_prod (Protocols.DesignatedVerifierSig.Rand (F.order d)) (BitString w))
  rw [← PMF.uniformOfFintype_map_equiv (dvsOverwriteEquiv F d w skS), PMF.map_comp] at hP
  simp only [PMF.map_bind, PMF.map_comp] at hP
  simpa only [G, ← PMF.bind_pure_comp, Function.comp_def] using hP

private theorem overwrite_dvs_right (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (pkSWord pkVWord msg : List Bool)
    (cache : List (List Bool × BitString w)) (log : List (List Bool)) :
    dvsIdealSignStep F d w pkSWord pkVWord msg (cache, log) =
      (PMF.uniformOfFintype
          (BitString w × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun x =>
          let c := x.1; let c1 := x.2.1; let s1 := x.2.2.1; let s2 := x.2.2.2
          let c2 := (ofBits (List.ofFn c) : ZMod (F.order d)) - c1
          let r1 := F.schnorrRecoverCommitBits (d, pkSWord, F.encScalar d c1, F.encScalar d s1)
          let r2 := F.schnorrRecoverCommitBits (d, pkVWord, F.encScalar d c2, F.encScalar d s2)
          let sw := encDVSSigWord
            ⟨F.encScalar d c1, F.encScalar d s1, F.encScalar d c2, F.encScalar d s2⟩
          (sw, (encDVSHashQuery ⟨pkSWord, pkVWord, r1, r2, msg⟩, c) :: cache, msg :: log) := by
  unfold dvsIdealSignStep dvsIdealTranscript uniformDVSTranscript
  rw [← PMF.uniformOfFintype_prod (BitString w)
    (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))]
  conv_rhs => rw [PMF.map_bind]
  simp only [PMF.bind_bind]
  congr 1; funext c
  rw [PMF.map_comp,
    ← PMF.uniformOfFintype_prod (ZMod (F.order d)) (ZMod (F.order d) × ZMod (F.order d))]
  conv_rhs => rw [PMF.map_bind]
  congr 1; funext c1
  rw [PMF.map_comp, ← PMF.uniformOfFintype_prod (ZMod (F.order d)) (ZMod (F.order d))]
  conv_rhs => rw [PMF.map_bind]
  congr 1; funext s1
  rw [PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1

private theorem overwrite_dvs_eq_gameHandler (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS : ZMod (F.order d)) (pkVWord : List Bool) :
    let pkSWord := F.encode d (skS • F.generator d)
    let sk : DVSSecretKey := ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    ∀ q st,
      @Cslib.RandomOracle.overwriteProgramHandler _ _ _ _ _ _
          (PMF.uniformOfFintype (BitString w)) (fun _ => true) (fun _ h => by simp at h)
          (fun _ => PMF.uniformOfFintype _) (dvsQueryPoint F d pkSWord pkVWord)
          (fun msg rand c log => (F.dvsSignWords d sk msg rand (List.ofFn c), msg :: log))
          (@instBEqOfDecidableEq _ inferInstance) q st =
        dvsOverwriteOracle F d w pkSWord pkVWord q st := by
  intro pkSWord sk q st
  rcases st with ⟨cache, log⟩
  cases q with
  | inr pt => rfl
  | inl msg =>
    simp only [Cslib.RandomOracle.overwriteProgramHandler, ↓reduceDIte, dvsOverwriteOracle]
    change ((PMF.uniformOfFintype _).bind fun rand =>
        (PMF.uniformOfFintype (BitString w)).bind fun c =>
          PMF.pure (F.dvsSignWords d sk msg rand (List.ofFn c),
            (dvsQueryPoint F d pkSWord pkVWord msg rand, c) :: cache, msg :: log)) = _
    rw [overwrite_dvs_left, overwrite_dvs_right]
    congr 1; funext ⟨c, c1, s1, s2⟩
    rcases dvsSignWords_eq_ideal F d w skS pkVWord msg c c1 s1 s2 with ⟨hq, hs⟩
    simp only [dvsOverwriteEquiv, Equiv.coe_fn_mk]
    rw [hq, hs]

private theorem run_interpret_withSampleList_iid {M Point Sig C State S α : Type}
    (μ : PMF S) (s₀ : S)
    (f : S → (q : M ⊕ Point) → StateT State PMF (Protocols.ROMSignature.ForgerSpec M Point Sig C q))
    (oracle : (q : M ⊕ Point) →
      StateT State PMF (Protocols.ROMSignature.ForgerSpec M Point Sig C q))
    (h_inl : ∀ msg st, oracle (Sum.inl msg) st = μ.bind fun s => f s (Sum.inl msg) st)
    (h_inr : ∀ pt st s, f s (Sum.inr pt) st = oracle (Sum.inr pt) st)
    {program : OracleComp (Protocols.ROMSignature.ForgerSpec M Point Sig C) α} {B : ℕ}
    (hb : program.IsQueryBounded B) (st : State) :
    (PMF.iid μ B).bind
        (fun trs =>
          ((OracleComp.interpret (OracleComp.withSampleList s₀ f) program).run
            (st, List.ofFn trs)).map fun r => (r.1, r.2.1)) =
      (OracleComp.interpret oracle program).run st := by
  induction hb generalizing st with
  | pure a n =>
    simp only [OracleComp.run_interpret_pure, ← PMF.bind_pure_comp]
    have h1 : ∀ trs : Fin n → S,
        ((pure (a, st, List.ofFn trs) : PMF _).bind (PMF.pure ∘ fun r => (r.1, r.2.1))) =
          PMF.pure (a, st) := fun _ => PMF.pure_bind _ _
    simp_rw [h1, PMF.bind_const]
    rfl
  | liftBind q cont n h ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.withSampleList]
    rw [show PMF.iid μ (n + 1) = μ.bind fun head => (PMF.iid μ n).map (Fin.cons head) from rfl,
      PMF.bind_bind]
    conv_lhs =>
      arg 2; ext s
      rw [PMF.bind_map]
    simp only [Function.comp_def, List.ofFn_cons, List.headD_cons, List.tail_cons]
    dsimp only [Functor.map, Bind.bind]
    simp only [PMF.bind_bind, Function.comp_def, PMF.map_bind]
    have hstep : ∀ s, ((f s q st).bind fun x =>
        (PMF.iid μ n).bind fun tail =>
          PMF.map (fun r => (r.1, r.2.1))
            ((OracleComp.interpret (OracleComp.withSampleList s₀ f) (cont x.1)).run
              (x.2, List.ofFn tail))) =
        (f s q st).bind fun x => (OracleComp.interpret oracle (cont x.1)).run x.2 := by
      intro s
      congr 1; funext ⟨a, st'⟩
      exact ih a st'
    cases q with
    | inl msg =>
      rw [h_inl msg st, PMF.bind_bind]
      congr 1; funext s
      rw [PMF.bind_comm]
      simpa only [PMF.pure_bind] using hstep s
    | inr pt =>
      simp_rw [h_inr pt st]
      rw [PMF.bind_comm]
      have hcomm : ((PMF.iid μ n).bind fun tail =>
          (oracle (Sum.inr pt) st).bind fun x =>
            PMF.map (fun r => (r.1, r.2.1))
              ((OracleComp.interpret (OracleComp.withSampleList s₀ f) (cont x.1)).run
                (x.2, List.ofFn tail))) =
          (oracle (Sum.inr pt) st).bind fun x =>
            (OracleComp.interpret oracle (cont x.1)).run x.2 := by
        rw [PMF.bind_comm]
        congr 1; funext ⟨a, st'⟩
        exact ih a st'
      simpa only [PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.bind_const] using hcomm

private noncomputable def dvsOverwriteGame (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (A : Protocols.ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString w)) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
      A.coins.bind fun coins =>
        let pkSWord := F.encode d (skS • F.generator d)
        let pkVWord := F.encode d (skV • F.generator d)
        let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
        ((OracleComp.interpret (dvsOverwriteOracle F d w pkSWord pkVWord)
            (A.forge pkWord coins)).run ([], [])).bind fun forged => do
          let verified ← (OracleComp.interpret (Protocols.ROMSignature.oracle (BitString w))
            ((F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
              (PMF.uniformOfFintype _)).verify pkWord forged.1.1 forged.1.2)).run forged.2.1
          pure (verified.1 && !forged.2.2.contains forged.1.1)

private noncomputable def dvsIdealForkFirst (F : PrimeOrderGroupFamily) (d : F.Desc) (w B : ℕ)
    {Coins : Type} (coins : PMF Coins) :
    PMF (List Bool × Coins × (Fin B → DVSForkTranscript w)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
      coins.bind fun c =>
        let pkSWord := F.encode d (skS • F.generator d)
        let pkVWord := F.encode d (skV • F.generator d)
        (PMF.iid (dvsIdealTranscript F d w pkSWord pkVWord) B).map fun trs =>
          (encDVSPublicKey ⟨pkSWord, pkVWord⟩, c, trs)

private theorem closeTo_eufCma_idealKey_dvsOverwrite (F : PrimeOrderGroupFamily) (d : F.Desc)
    (w Qs B : ℕ)
    (A : Protocols.ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString w))
    (hc : A.CallBounded Qs B) (hq : ∀ pk coins, (A.forge pk coins).IsQueryBounded B) :
    CloseTo
      (Protocols.ROMSignature.eufCmaGame
        (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A)
      (dvsOverwriteGame F d w A) (↑(Qs * B) * (1 / F.order d : ℝ≥0∞)) := by
  unfold Protocols.ROMSignature.eufCmaGame dvsOverwriteGame
  dsimp only [Bind.bind]
  have hkg : (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
      (PMF.uniformOfFintype (Protocols.DesignatedVerifierSig.Rand (F.order d)))).keyGen =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
          (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩,
            encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) := rfl
  rw [hkg]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine CloseTo.bind_right _ fun skS _ => ?_
  refine CloseTo.bind_right _ fun skV _ => CloseTo.bind_right _ fun coins _ => ?_
  dsimp only
  let pkSWord := F.encode d (skS • F.generator d)
  let pkVWord := F.encode d (skV • F.generator d)
  let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
  have hcs : (Protocols.ROMSignature.signingCost (M := List Bool) (Query := List Bool)) =
      Sum.elim (fun _ => 1) (fun _ => 0) := funext fun q => by cases q <;> rfl
  have hcb := (hc pkWord coins).1
  rw [hcs] at hcb
  let ow := @Cslib.RandomOracle.overwriteProgramHandler _ _ _ _ _ _
    (PMF.uniformOfFintype (BitString w)) (fun _ => true) (fun _ h => by simp at h)
    (fun _ => PMF.uniformOfFintype _) (dvsQueryPoint F d pkSWord pkVWord)
    (fun msg rand c log => (F.dvsSignWords d ⟨F.encScalar d skS, pkSWord, pkVWord⟩ msg rand
      (List.ofFn c), msg :: log)) (@instBEqOfDecidableEq _ inferInstance)
  have hProg :=
    @Cslib.RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded
      _ _ _ _ _ _ _ (@instBEqOfDecidableEq _ inferInstance) inferInstance
      (PMF.uniformOfFintype (BitString w)) (fun _ => true) (fun _ h => by simp at h)
      (fun _ => PMF.uniformOfFintype _) (dvsQueryPoint F d pkSWord pkVWord)
      (fun msg rand c log => (F.dvsSignWords d ⟨F.encScalar d skS, pkSWord, pkVWord⟩ msg rand
        (List.ofFn c), msg :: log))
      (1 / F.order d : ℝ≥0∞)
      (fun msg _ q => prob_dvsQueryPoint_le F d pkSWord pkVWord msg q)
      (A.forge pkWord coins) Qs B
      hcb (hq pkWord coins) [] []
  rw [← handler_dvs_eq_lazy F d w skS pkVWord (F.dvsIdealKeyGen d)] at hProg
  have hOwFn : ow = dvsOverwriteOracle F d w pkSWord pkVWord :=
    funext fun q => funext fun st => overwrite_dvs_eq_gameHandler F d w skS pkVWord q st
  change CloseTo _ ((OracleComp.interpret ow (A.forge pkWord coins)).run ([], [])) _ at hProg
  rw [hOwFn] at hProg
  dsimp only [pkSWord, pkVWord, pkWord] at hProg
  rw [List.length_nil, zero_add] at hProg
  have hbeq : ∀ (l : List (List Bool)) (x : List Bool),
      @List.contains (List Bool) (@instBEqOfDecidableEq _ inferInstance) l x =
        l.contains x := fun _ _ => by simp
  simp only [hbeq]
  exact hProg.bind_left fun forged =>
    ((OracleComp.interpret (Protocols.ROMSignature.oracle (BitString w))
      ((F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
        (PMF.uniformOfFintype _)).verify (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
          F.encode d (skV • F.generator d)⟩) forged.1.1 forged.1.2)).run forged.2.1).bind
      fun verified => pure (verified.1 && !forged.2.2.contains forged.1.1)

private theorem finishGame_dvsCheck_eq_verify (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (pkWord msg sigWord : List Bool) (cache : List (List Bool × BitString w))
    (log : List (List Bool)) :
    let pk := dvsPKDecoder.decode pkWord
    let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode sigWord)
    Protocols.SigmaProtocol.ForkingReduction.finishGame (F.dvsCheck d w pkWord)
        ((msg, r, sigWord), cache, log) =
      ((OracleComp.interpret (Protocols.ROMSignature.oracle (BitString w))
          ((F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
            (PMF.uniformOfFintype _)).verify pkWord msg sigWord)).run cache).bind
        fun verified => pure (verified.1 && !log.contains msg) := by
  intro pk r
  unfold Protocols.SigmaProtocol.ForkingReduction.finishGame PrimeOrderGroupFamily.dvsCheck
    PrimeOrderGroupFamily.dvsEncodedROMScheme
  simp only [OracleComp.run_interpret_map, OracleComp.run_interpret_query]
  have hbeq : (F.dvsCommitWords d (dvsPKDecoder.decode pkWord).pkSWord
      (dvsPKDecoder.decode pkWord).pkVWord (dvsSigWordDecoder.decode sigWord) == r) = true :=
    beq_self_eq_true _
  rw [hbeq]
  change ((Protocols.ROMSignature.oracle (BitString w) _ cache).bind fun x =>
      PMF.pure (true && F.dvsVerifyBits d sigWord (List.ofFn x.1) && !log.contains msg)) =
    ((PMF.map (Prod.map (fun c => F.dvsVerifyBits d sigWord (List.ofFn c)) id)
      (Protocols.ROMSignature.oracle (BitString w) _ cache)).bind
        fun verified => pure (verified.1 && !log.contains msg))
  rw [PMF.bind_map]
  rfl

private theorem dvsOverwriteGame_eq_program (F : PrimeOrderGroupFamily) (d : F.Desc) (w B : ℕ)
    (A : Protocols.ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString w))
    (hq : ∀ pk coins, (A.forge pk coins).IsQueryBounded B) :
    dvsOverwriteGame F d w A =
      (dvsIdealForkFirst F d w B A.coins).bind fun s =>
        PMF.map (fun x => x.1.2.won)
          ((OracleComp.interpret OracleComp.countingUniform
            (Protocols.SigmaProtocol.ForkingReduction.program (dvsSigner w)
              (F.dvsCheck d w s.1) (F.dvsDecodedForger d A s.1 s.2.1)
              (List.ofFn s.2.2))).run 0) := by
  unfold dvsOverwriteGame dvsIdealForkFirst
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext skS
  congr 1; funext skV
  congr 1; funext coins
  let pkSWord := F.encode d (skS • F.generator d)
  let pkVWord := F.encode d (skV • F.generator d)
  let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
  have hrun := run_interpret_withSampleList_iid (dvsIdealTranscript F d w pkSWord pkVWord)
    (dvsSigner w).fallback (Protocols.SigmaProtocol.ForkingReduction.gameHandler (dvsSigner w))
    (dvsOverwriteOracle F d w pkSWord pkVWord)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (hq pkWord coins) ([], [])
  rw [← hrun, PMF.bind_bind]
  conv_lhs =>
    arg 2; ext trs
    rw [PMF.bind_map]
  conv_rhs =>
    arg 2; ext trs
    rw [Protocols.SigmaProtocol.ForkingReduction.map_run_program]
    dsimp only [PrimeOrderGroupFamily.dvsDecodedForger]
    rw [OracleComp.run_interpret_map]
    dsimp only [Functor.map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map]
  congr 1; funext trs
  congr 1; funext r
  exact (finishGame_dvsCheck_eq_verify F d w pkWord r.1.1 r.1.2 r.2.1.1 r.2.1.2).symm

private theorem eufCma_idealKey_le_fork (F : PrimeOrderGroupFamily) (d : F.Desc) (w Qs B : ℕ)
    (A : Protocols.ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString w))
    (hc : A.CallBounded Qs B) (hq : ∀ pk coins, (A.forge pk coins).IsQueryBounded B)
    (default : BitString w) :
    (Protocols.ROMSignature.eufCmaGame
        (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A true).toReal ≤
      (B + 1 : ℝ) / 2 ^ w +
        √((B + 1 : ℝ) *
          ((PMF.map Option.isSome
            (Cslib.Probability.Forking.fork (dvsIdealForkFirst F d w B A.coins)
              (OracleComp.forkingAlgorithm default (B + 1) fun s =>
                Protocols.SigmaProtocol.ForkingReduction.program (dvsSigner w)
                  (F.dvsCheck d w s.1) (F.dvsDecodedForger d A s.1 s.2.1)
                  (List.ofFn s.2.2)))) true).toReal) +
        (Qs * B : ℝ) / F.order d := by
  have hclose := closeTo_eufCma_idealKey_dvsOverwrite F d w Qs B A hc hq
  rw [dvsOverwriteGame_eq_program F d w B A hq] at hclose
  have hle : (Protocols.ROMSignature.eufCmaGame
        (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A) true ≤
      ((dvsIdealForkFirst F d w B A.coins).bind fun s =>
        PMF.map (fun x => x.1.2.won)
          ((OracleComp.interpret OracleComp.countingUniform
            (Protocols.SigmaProtocol.ForkingReduction.program (dvsSigner w)
              (F.dvsCheck d w s.1) (F.dvsDecodedForger d A s.1 s.2.1)
              (List.ofFn s.2.2))).run 0)) true +
        (↑(Qs * B) * (1 / F.order d : ℝ≥0∞)) := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using hclose {true}
  have hne : (↑(Qs * B) * (1 / F.order d : ℝ≥0∞)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    simp [(F.prime_order d).ne_zero]
  have hfork_ne : (PMF.map Option.isSome
      (Cslib.Probability.Forking.fork (dvsIdealForkFirst F d w B A.coins)
        (OracleComp.forkingAlgorithm default (B + 1) fun s =>
          Protocols.SigmaProtocol.ForkingReduction.program (dvsSigner w)
            (F.dvsCheck d w s.1) (F.dvsDecodedForger d A s.1 s.2.1)
            (List.ofFn s.2.2)))) true ≠ ⊤ := PMF.apply_ne_top _ _
  have hfr := Protocols.SigmaProtocol.ForkingReduction.toReal_le_add_sqrt_fork_of_le
    (dvsIdealForkFirst F d w B A.coins) (dvsSigner w) (fun s => F.dvsCheck d w s.1)
    (fun s => F.dvsRejectsProgrammed d w s.1)
    (fun s => F.dvsDecodedForger d A s.1 s.2.1) (fun s => List.ofFn s.2.2)
    (fun s => (F.callBounded_dvsDecodedForger d hc s.1 s.2.1).2) hne hle le_rfl hfork_ne
  have hcard : (Fintype.card (BitString w) : ℝ) = 2 ^ w := by
    simp [BitString, Fintype.card_bool]
  have heps : (↑(Qs * B) * (1 / F.order d : ℝ≥0∞)).toReal = (Qs * B : ℝ) / F.order d := by
    simp [ENNReal.toReal_mul, div_eq_mul_inv]
  simpa only [hcard, heps, Nat.cast_add, Nat.cast_one] using hfr

/-! ### 3. Discrete-log forking reduction and EUF-CMA security -/

private theorem ofBits_lt_two_pow (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    have hcons : ofBits (b :: l) = b.toNat + 2 * ofBits l := by
      cases b <;> simp [ofBits, Nat.bit]; ring
    rw [hcons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem ofBits_eq_ofBits_of_length {l₁ l₂ : List Bool}
    (h : ofBits l₁ = ofBits l₂) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hc₁ : ofBits (a :: l₁) = a.toNat + 2 * ofBits l₁ := by
        cases a <;> simp [ofBits, Nat.bit]; ring
      have hc₂ : ofBits (b :: l₂) = b.toNat + 2 * ofBits l₂ := by
        cases b <;> simp [ofBits, Nat.bit]; ring
      rw [hc₁, hc₂] at h
      cases a <;> cases b
      · refine congrArg₂ List.cons rfl
          (ih (by simp only [Bool.toNat_false, zero_add] at h; omega) hlen)
      · exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
      · exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
      · refine congrArg₂ List.cons rfl (ih (by simp only [Bool.toNat_true] at h; omega) hlen)

private theorem card_bitString_zmod_eq_le (q w : ℕ) [NeZero q] (target : ZMod q) :
    ((Finset.univ.filter fun c : BitString w =>
        (ofBits (List.ofFn c) : ZMod q) = target).card : ℝ≥0∞) ≤
      (2 ^ w : ℝ≥0∞) / q + 1 := by
  let S := Finset.univ.filter fun c : BitString w => (ofBits (List.ofFn c) : ZMod q) = target
  have hcard : S.card ≤ (Finset.range (2 ^ w / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun c => ofBits (List.ofFn c) / q) ?_ ?_
    · intro c _
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : ofBits (List.ofFn c) < 2 ^ w := by
        simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c)
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
    · intro c₁ hc₁ c₂ hc₂ hdiv
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      dsimp only at hdiv
      have hm : ofBits (List.ofFn c₁) % q = ofBits (List.ofFn c₂) % q := by
        have h1 := congrArg ZMod.val hc₁
        have h2 := congrArg ZMod.val hc₂
        simpa [ZMod.val_natCast] using h1.trans h2.symm
      have heq : ofBits (List.ofFn c₁) = ofBits (List.ofFn c₂) := by
        rw [← Nat.div_add_mod (ofBits (List.ofFn c₁)) q,
          ← Nat.div_add_mod (ofBits (List.ofFn c₂)) q, hdiv, hm]
      exact List.ofFn_injective
        (ofBits_eq_ofBits_of_length heq (by simp only [List.length_ofFn]))
  rw [Finset.card_range] at hcard
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hdiv : ((2 ^ w / q : ℕ) : ℝ≥0∞) ≤ (2 ^ w : ℝ≥0∞) / q := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top q))]
    exact_mod_cast Nat.div_mul_le_self (2 ^ w) q
  calc
    (S.card : ℝ≥0∞) ≤ ((2 ^ w / q + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
    _ = ((2 ^ w / q : ℕ) : ℝ≥0∞) + 1 := by simp
    _ ≤ (2 ^ w : ℝ≥0∞) / q + 1 := by gcongr

private theorem bad_dvsChallenge_le (q w : ℕ) [NeZero q] (c : BitString w) :
    (PMF.map (fun c' => decide ((ofBits (List.ofFn c) : ZMod q) =
        (ofBits (List.ofFn c') : ZMod q)))
      (PMF.uniformOfFintype (BitString w))) true ≤ (1 / q + 1 / 2 ^ w : ℝ≥0∞) := by
  let p : BitString w → Bool := fun c' =>
    decide ((ofBits (List.ofFn c) : ZMod q) = (ofBits (List.ofFn c') : ZMod q))
  have hcard : (Fintype.card (BitString w) : ℝ≥0∞) = 2 ^ w := by
    simp [BitString, Fintype.card_bool]
  have hp : (PMF.map p (PMF.uniformOfFintype (BitString w))) true =
      ((Finset.univ.filter fun c' => p c' = true).card : ℝ≥0∞) / 2 ^ w := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, hcard, eq_comm (a := true), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hfilt : (Finset.univ.filter fun c' : BitString w => p c' = true) =
      Finset.univ.filter fun c' : BitString w =>
        (ofBits (List.ofFn c') : ZMod q) = (ofBits (List.ofFn c) : ZMod q) := by
    ext c'; simp [p, eq_comm]
  rw [hp, hfilt]
  calc
    ((Finset.univ.filter fun c' : BitString w =>
        (ofBits (List.ofFn c') : ZMod q) = (ofBits (List.ofFn c) : ZMod q)).card : ℝ≥0∞) / 2 ^ w
      ≤ ((2 ^ w : ℝ≥0∞) / q + 1) / 2 ^ w :=
        ENNReal.div_le_div_right (card_bitString_zmod_eq_le q w _) (2 ^ w)
    _ = 1 / q + 1 / 2 ^ w := by
        have h2w : (2 ^ w : ℝ≥0∞) ≠ 0 := pow_ne_zero w two_ne_zero
        have htop : (2 ^ w : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
        simp only [div_eq_mul_inv, add_mul, mul_assoc]
        rw [mul_comm (q : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel h2w htop, one_mul,
          one_mul]

/-- Deterministic extraction function applied by `dvsForkingAdversary` after two `dvsForkPass` runs.
Selects `(c₁, s₁)` when `side = false` (challenge placed in `pkS`) and `(c₂, s₂)` when
`side = true` (challenge placed in `pkV`). -/
@[expose] def dvsForkOutput (F : PrimeOrderGroupFamily) (d : F.Desc) (side : Bool)
    (res₁ res₂ : ℕ × List Bool × List Bool) : List Bool :=
  let (_, _, sigWord₁) := res₁
  let (_, _, sigWord₂) := res₂
  let s₁ := dvsSigWordDecoder.decode sigWord₁
  let s₂ := dvsSigWordDecoder.decode sigWord₂
  if side then
    Nat.bits (extractNat (F.order d)
      (ofBits s₁.c2Word) (ofBits s₁.s2Word) (ofBits s₂.c2Word) (ofBits s₂.s2Word))
  else
    Nat.bits (extractNat (F.order d)
      (ofBits s₁.c1Word) (ofBits s₁.s1Word) (ofBits s₂.c1Word) (ofBits s₂.s1Word))

@[local fun_prop]
private theorem computableInPolyTime_dvsSigWord_fields :
    ComputableInPolyTime (fun s : DVSSigWord => (s.c1Word, s.s1Word, s.c2Word, s.s2Word))
      encDVSSigWord (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  ComputableInPolyTime.of_eq
    (f := fun s : DVSSigWord => (s.c1Word, s.s1Word, s.c2Word, s.s2Word))
    (encIn := encDVSSigWord)
    (encOut := encProd encBits (encProd encBits (encProd encBits encBits))) fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_dvsForkOutput (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.Desc × Bool × (ℕ × List Bool × List Bool) × (ℕ × List Bool × List Bool) =>
        F.dvsForkOutput x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd F.encDesc (encProd encBool (encProd
        (encProd encUnary (encProd encBits encBits))
        (encProd encUnary (encProd encBits encBits)))))
      encBits := by
  let encR := encProd encUnary (encProd encBits encBits)
  let encIn := encProd F.encDesc (encProd encBool (encProd encR encR))
  have hBits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hOf : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  have hd : ComputableInPolyTime (fun x : _ => x.1) encIn F.encDesc := by polytime
  have hs : ComputableInPolyTime (fun x : _ => x.2.1) encIn Encoding.encBool := by polytime
  have hDec₁ : ComputableInPolyTime
      (fun x : _ => dvsSigWordDecoder.decode x.2.2.1.2.2) encIn encDVSSigWord := by polytime
  have hDec₂ : ComputableInPolyTime
      (fun x : _ => dvsSigWordDecoder.decode x.2.2.2.2.2) encIn encDVSSigWord := by polytime
  have hF₁ := computableInPolyTime_dvsSigWord_fields.comp hDec₁
  have hF₂ := computableInPolyTime_dvsSigWord_fields.comp hDec₂
  have hc₁ := (ComputableInPolyTime.fst _ _).comp hF₁
  have hs₁ := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hF₁
  have hc₂ := ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hF₁
  have hs₂ := ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hF₁
  have hc₁' := (ComputableInPolyTime.fst _ _).comp hF₂
  have hs₁' := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hF₂
  have hc₂' := ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hF₂
  have hs₂' := ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hF₂
  have hExt₁ := F.computableInPolyTime_extractNat hd
    (hOf.comp hc₁) (hOf.comp hs₁) (hOf.comp hc₁') (hOf.comp hs₁')
  have hExt₂ := F.computableInPolyTime_extractNat hd
    (hOf.comp hc₂) (hOf.comp hs₂) (hOf.comp hc₂') (hOf.comp hs₂')
  unfold dvsForkOutput
  exact ComputableInPolyTime.ite hs (hBits.comp hExt₂) (hBits.comp hExt₁)

/-- Probabilistic polynomial-time discrete-logarithm reduction from a saved-coin ROM DVS forger
machine. Flips an internal branch bit `side` to embed the challenge key `pkU` randomly into `pkS`
or `pkV`, replays two spliced runs via `dvsForkPass` on simulated transcripts, and extracts via
`dvsForkOutput`. -/
noncomputable def dvsForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let d := input.1
  let pkU := input.2
  let w := width n
  let budget := savedCoinBudget c e keyC keyD n
  let sideBit ← BitString.sampleList 1
  let side := sideBit.headD false
  let otherSk ← F.sampleExp n d
  let otherPk := F.schnorrCommitBits (d, (otherSk % F.order d).bits)
  let pkS := if side then otherPk else pkU
  let pkV := if side then pkU else otherPk
  let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
  let coins ← BitString.sampleList budget
  let trs ← OracleComp.replicate budget (dvsSimulatedTranscript F n d pkS pkV w)
  let ans₁ ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let ans₂ ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let banks₁ : DVSForkBanks := ⟨pkS, pkV, trs, ans₁⟩
  let res₁ ← F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins, banks₁⟩
  let split := res₁.1 - 1
  let ansSpliced := List.take split ans₁ ++ List.drop split ans₂
  let banks₂ : DVSForkBanks := ⟨pkS, pkV, trs, ansSpliced⟩
  let res₂ ← F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins, banks₂⟩
  return F.dvsForkOutput d side res₁ res₂

@[local fun_prop]
private theorem isPPTOn_dvsSimBank (F : PrimeOrderGroupFamily) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encBits)))
      (Encoding.encList encDVSWordTranscript)
      (fun x => OracleComp.replicate (savedCoinBudget c e keyC keyD x.1)
        (dvsSimulatedTranscript F x.1 x.2.1 x.2.2.1 x.2.2.2 (width x.1))) := by
  let encIn := encProd encUnary (encProd F.encDesc (encProd encBits encBits))
  have hCount : ComputableInPolyTime
      (fun x : ℕ × F.Desc × List Bool × List Bool => savedCoinBudget c e keyC keyD x.1)
      encIn encUnary := (computableInPolyTime_savedCoinBudget c e keyC keyD).comp (by polytime)
  have hArg : ComputableInPolyTime
      (fun x : ℕ × F.Desc × List Bool × List Bool =>
        (x.1, x.2.1, x.2.2.1, x.2.2.2, width x.1))
      encIn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encUnary)))) :=
    (by polytime : ComputableInPolyTime (fun x => x.1) encIn encUnary).prod
      ((by polytime : ComputableInPolyTime (fun x => x.2.1) encIn F.encDesc).prod
        ((by polytime : ComputableInPolyTime (fun x => x.2.2.1) encIn encBits).prod
          ((by polytime : ComputableInPolyTime (fun x => x.2.2.2) encIn encBits).prod
            (hw.comp (by polytime)))))
  exact IsPPTOn.replicate ((isPPTOn_dvsSimulatedTranscript F).preprocess hArg) hCount

@[local fun_prop]
private theorem isPPTOn_dvsAnsBank (c e keyC keyD : ℕ) {width : ℕ → ℕ}
    (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn encUnary (Encoding.encList encBits)
      (fun n => OracleComp.replicate (savedCoinBudget c e keyC keyD n + 1)
        (BitString.sampleList (width n))) := by
  have hCount : ComputableInPolyTime (fun n => savedCoinBudget c e keyC keyD n + 1)
      encUnary encUnary := by
    refine ComputableInPolyTime.unary_add.comp
      ((computableInPolyTime_savedCoinBudget c e keyC keyD).prod ?_)
    exact ComputableInPolyTime.const 1
  have hSamp : IsPPTOn encUnary encBits (fun n => BitString.sampleList (width n)) := by ppt
  exact IsPPTOn.replicate hSamp hCount

@[local fun_prop]
private theorem computableInPolyTime_encDVSPublicKey {α : Type} {enc : α ↪ List Bool}
    {f : α → DVSPublicKey} (hf : ComputableInPolyTime f enc encDVSPublicKey) :
    ComputableInPolyTime (fun a => encDVSPublicKey (f a)) enc encBits :=
  hf.encoding_comp

private theorem computableInPolyTime_dvsAdvOtherPk_base (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × ℕ => F.schnorrCommitBits (p.1, (p.2 % F.order p.1).bits))
      (encProd F.encDesc encNat) encBits := by
  polytime

@[local fun_prop]
private theorem computableInPolyTime_dvsAdvOtherPk (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {s : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime
      (fun a => F.schnorrCommitBits (d a, (s a % F.order (d a)).bits)) enc encBits :=
  (computableInPolyTime_dvsAdvOtherPk_base F).comp (hd.prod hs)

private theorem isPPTOn_dvsForkStage (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn
      (encProd (encProd F.encDesc encBool) (encProd encDVSForkPassInput (Encoding.encList encBits)))
      encBits fun s => do
        let res₁ ← F.dvsForkPass machine c e keyC keyD s.1.1 s.2.1
        let res₂ ← F.dvsForkPass machine c e keyC keyD s.1.1
          ⟨s.2.1.secParam, s.2.1.publicKey, s.2.1.tape,
            ⟨s.2.1.banks.pkSWord, s.2.1.banks.pkVWord, s.2.1.banks.transcripts,
              List.take (res₁.1 - 1) s.2.1.banks.answers ++ List.drop (res₁.1 - 1) s.2.2⟩⟩
        return F.dvsForkOutput s.1.1 s.1.2 res₁ res₂ := by
  let encStage := encProd (encProd F.encDesc encBool)
    (encProd encDVSForkPassInput (Encoding.encList encBits))
  let encRes := encProd encUnary (encProd encBits encBits)
  let encP := encProd encStage encRes
  have hPass : IsPPTOn (encProd F.encDesc encDVSForkPassInput) encRes
      (fun x : F.Desc × DVSForkPassInput => F.dvsForkPass machine c e keyC keyD x.1 x.2) :=
    (F.isPPTOn_dvsForkPass machine c e keyC keyD).congr fun _ => rfl
  have hprep1 : ComputableInPolyTime
      (fun s : (F.Desc × Bool) × (DVSForkPassInput × List (List Bool)) => (s.1.1, s.2.1))
      encStage (encProd F.encDesc encDVSForkPassInput) := by fun_prop
  have h1 : IsPPTOn encStage encRes fun s => F.dvsForkPass machine c e keyC keyD s.1.1 s.2.1 :=
    (hPass.preprocess hprep1).congr fun _ => rfl
  refine h1.bind_with ?_
  have hP1 : ComputableInPolyTime (fun p : ((F.Desc × Bool) ×
      (DVSForkPassInput × List (List Bool))) × (ℕ × List Bool × List Bool) => p.1.2.1)
      encP encDVSForkPassInput := by fun_prop
  have hIdx : ComputableInPolyTime (fun p : ((F.Desc × Bool) ×
      (DVSForkPassInput × List (List Bool))) × (ℕ × List Bool × List Bool) => p.2.1 - 1)
      encP encUnary := by fun_prop
  have hAns2 : ComputableInPolyTime (fun p : ((F.Desc × Bool) ×
      (DVSForkPassInput × List (List Bool))) × (ℕ × List Bool × List Bool) => p.1.2.2)
      encP (Encoding.encList encBits) := by fun_prop
  have hB1 := encDVSForkPassInput_banks_polyTime hP1
  have hSplice := (ComputableInPolyTime.listAppend encBits).comp
    ((ComputableInPolyTime.listTakeWithInput (encDVSForkBanks_answers_polyTime hB1) hIdx).prod
      (ComputableInPolyTime.listDropWithInput hAns2 hIdx))
  have hBanks2 := encDVSForkBanks_mk_polyTime (encDVSForkBanks_pkSWord_polyTime hB1)
    (encDVSForkBanks_pkVWord_polyTime hB1) (encDVSForkBanks_transcripts_polyTime hB1) hSplice
  have hIn2 := (by fun_prop : ComputableInPolyTime (fun p : ((F.Desc × Bool) ×
      (DVSForkPassInput × List (List Bool))) × (ℕ × List Bool × List Bool) => p.1.1.1)
      encP F.encDesc).prod
    (encDVSForkPassInput_mk_polyTime (encDVSForkPassInput_secParam_polyTime hP1)
      (encDVSForkPassInput_publicKey_polyTime hP1) (encDVSForkPassInput_tape_polyTime hP1) hBanks2)
  have h2 : IsPPTOn encP encRes fun p =>
      F.dvsForkPass machine c e keyC keyD p.1.1.1
        ⟨p.1.2.1.secParam, p.1.2.1.publicKey, p.1.2.1.tape,
          ⟨p.1.2.1.banks.pkSWord, p.1.2.1.banks.pkVWord, p.1.2.1.banks.transcripts,
            List.take (p.2.1 - 1) p.1.2.1.banks.answers ++ List.drop (p.2.1 - 1) p.1.2.2⟩⟩ :=
    (hPass.preprocess hIn2).congr fun _ => rfl
  refine h2.bind_with ?_
  have hOutArgs : ComputableInPolyTime (fun q : (((F.Desc × Bool) ×
      (DVSForkPassInput × List (List Bool))) × (ℕ × List Bool × List Bool)) ×
      (ℕ × List Bool × List Bool) => (q.1.1.1.1, q.1.1.1.2, q.1.2, q.2))
      (encProd encP encRes) (encProd F.encDesc (encProd encBool (encProd encRes encRes))) := by
    fun_prop
  exact ((computableInPolyTime_dvsForkOutput F).comp hOutArgs).isPPTOn

private theorem isPPTOn_dvsForkingAdversary_tail (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary) :
    let E0 := encProd encUnary (encProd F.encDesc encBits)
    let E1 := encProd E0 encBits
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encBits
    IsPPTOn E3 encBits fun q₃ =>
      let n := q₃.1.1.1.1
      let d := q₃.1.1.1.2.1
      let pkU := q₃.1.1.1.2.2
      let w := width n
      let side := q₃.1.1.2.headD false
      let otherPk := F.schnorrCommitBits (d, (q₃.1.2 % F.order d).bits)
      let pkS := if side then otherPk else pkU
      let pkV := if side then pkU else otherPk
      let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
      do
        let trs ← OracleComp.replicate (savedCoinBudget c e keyC keyD n)
          (dvsSimulatedTranscript F n d pkS pkV w)
        let ans₁ ← OracleComp.replicate (savedCoinBudget c e keyC keyD n + 1)
          (BitString.sampleList w)
        let ans₂ ← OracleComp.replicate (savedCoinBudget c e keyC keyD n + 1)
          (BitString.sampleList w)
        let res₁ ← F.dvsForkPass machine c e keyC keyD d
          ⟨n, pkWord, q₃.2, ⟨pkS, pkV, trs, ans₁⟩⟩
        let res₂ ← F.dvsForkPass machine c e keyC keyD d
          ⟨n, pkWord, q₃.2, ⟨pkS, pkV, trs,
            List.take (res₁.1 - 1) ans₁ ++ List.drop (res₁.1 - 1) ans₂⟩⟩
        return F.dvsForkOutput d side res₁ res₂ := by
  intro E0 E1 E2 E3
  let E4 := encProd E3 (Encoding.encList encDVSWordTranscript)
  let E5 := encProd E4 (Encoding.encList encBits)
  let E6 := encProd E5 (Encoding.encList encBits)
  have hSim := isPPTOn_dvsSimBank F c e keyC keyD hw
  have hAns := isPPTOn_dvsAnsBank c e keyC keyD hw
  have hStage := isPPTOn_dvsForkStage F machine c e keyC keyD
  have hn3 : ComputableInPolyTime (fun q : (((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool => q.1.1.1.1) E3 encUnary := by fun_prop
  have hd3 : ComputableInPolyTime (fun q : (((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool => q.1.1.1.2.1) E3 F.encDesc := by fun_prop
  have hpkU3 : ComputableInPolyTime (fun q : (((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool => q.1.1.1.2.2) E3 encBits := by fun_prop
  have hside3 : ComputableInPolyTime (fun q : (((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool => q.1.1.2.headD false) E3 encBool :=
    ComputableInPolyTime.bitsHeadDWithInput (by fun_prop) (ComputableInPolyTime.const false)
  have hoth3 := computableInPolyTime_dvsAdvOtherPk F hd3 (by
    fun_prop : ComputableInPolyTime (fun q : (((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool => q.1.2) E3 encNat)
  have hpks3 := ComputableInPolyTime.ite hside3 hoth3 hpkU3
  have hpkv3 := ComputableInPolyTime.ite hside3 hpkU3 hoth3
  refine (hSim.preprocess (hn3.prod (hd3.prod (hpks3.prod hpkv3)))).bind_with ?_
  refine (hAns.preprocess (hn3.comp (by fun_prop : ComputableInPolyTime
      (fun q => q.1) E4 E3))).bind_with ?_
  refine (hAns.preprocess (hn3.comp (by fun_prop : ComputableInPolyTime
      (fun q => q.1.1) E5 E3))).bind_with ?_
  have hProj3 : ComputableInPolyTime (fun q : (((((((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool) × List DVSWordTranscript) × List (List Bool)) × List (List Bool)) => q.1.1.1)
      E6 E3 := by fun_prop
  have htrs6 : ComputableInPolyTime (fun q : (((((((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool) × List DVSWordTranscript) × List (List Bool)) × List (List Bool)) => q.1.1.2)
      E6 (Encoding.encList encDVSWordTranscript) := by fun_prop
  have hans16 : ComputableInPolyTime (fun q : (((((((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool) × List DVSWordTranscript) × List (List Bool)) × List (List Bool)) => q.1.2)
      E6 (Encoding.encList encBits) := by fun_prop
  have hcoins6 : ComputableInPolyTime (fun q : (((((((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool) × List DVSWordTranscript) × List (List Bool)) × List (List Bool)) => q.1.1.1.2)
      E6 encBits := by fun_prop
  have hans26 : ComputableInPolyTime (fun q : (((((((ℕ × F.Desc × List Bool) × List Bool) × ℕ) ×
      List Bool) × List DVSWordTranscript) × List (List Bool)) × List (List Bool)) => q.2)
      E6 (Encoding.encList encBits) := by fun_prop
  have hpks6 := hpks3.comp hProj3
  have hpkv6 := hpkv3.comp hProj3
  have hBanks6 := encDVSForkBanks_mk_polyTime hpks6 hpkv6 htrs6 hans16
  have hPassIn6 := encDVSForkPassInput_mk_polyTime (hn3.comp hProj3)
    (encDVSPublicKey_mk_polyTime hpks6 hpkv6).encoding_comp hcoins6 hBanks6
  exact (hStage.preprocess (((hd3.comp hProj3).prod (hside3.comp hProj3)).prod
    (hPassIn6.prod hans26))).congr fun _ => rfl

theorem isPPTOn_dvsForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dvsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  let E0 := encProd encUnary (encProd F.encDesc encBits)
  let E1 := encProd E0 encBits
  let E2 := encProd E1 encNat
  unfold dvsForkingAdversary
  refine (by ppt : IsPPTOn E0 encBits _).bind_with ?_
  refine (by ppt : IsPPTOn E1 encNat _).bind_with ?_
  have hBud : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool) × List Bool) × ℕ => savedCoinBudget c e keyC keyD q.1.1.1)
      E2 encUnary := (computableInPolyTime_savedCoinBudget c e keyC keyD).comp (by fun_prop)
  refine (by ppt : IsPPTOn E2 encBits _).bind_with ?_
  exact F.isPPTOn_dvsForkingAdversary_tail machine c e keyC keyD hw

private theorem eval_sampleList_one_headD :
    (PMF.map (fun l : List Bool => l.headD false) (BitString.sampleList 1).eval) =
      PMF.uniformOfFintype Bool := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0
      invFun := fun b _ => b
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hfn : ((fun l : List Bool => l.headD false) ∘ List.ofFn) = (e : (Fin 1 → Bool) → Bool) := by
    funext f; simp [e]
  rw [hfn, PMF.uniformOfFintype_map_equiv]

private theorem eval_replicate_sampleList (w q : ℕ) :
    ProbComp.eval (OracleComp.replicate q (BitString.sampleList w)) =
      (PMF.uniformOfFintype (Fin q → BitString w)).map
        (fun h => List.map List.ofFn (List.ofFn h)) := by
  have h0 : CloseTo ((PMF.iid (BitString.uniformList w) q).map List.ofFn)
      (ProbComp.eval (OracleComp.replicate q (BitString.sampleList w))) 0 := by
    have h1 : CloseTo (BitString.uniformList w) (BitString.sampleList w).eval 0 :=
      (BitString.eval_sampleList w).symm ▸ CloseTo.refl _
    simpa only [Nat.cast_zero, mul_zero] using CloseTo.iid_replicate h1 q
  have heq : ProbComp.eval (OracleComp.replicate q (BitString.sampleList w)) =
      (PMF.iid (BitString.uniformList w) q).map List.ofFn := by
    ext x
    have ha := h0.symm {x}
    have hb := h0 {x}
    simp only [PMF.toOuterMeasure_apply_singleton, add_zero] at ha hb
    exact le_antisymm ha hb
  rw [heq, BitString.uniformList, PMF.iid_map, PMF.map_comp, PMF.iid_uniformOfFintype]
  congr 1; funext h
  simp [Function.comp_def]

private theorem dvs_extract_either_branch (F : PrimeOrderGroupFamily) (d : F.Desc) (w B : ℕ)
    (skS skV : ZMod (F.order d)) {j : Fin (B + 1)}
    {r₁ r₂ : (Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
      (BitString w) (List Bool)) × List (List Bool)}
    (hcomm : r₁.1.2.commitment = r₂.1.2.commitment)
    (hacc₁ : (F.dvsCheck d w (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
      F.encode d (skV • F.generator d)⟩)).accepts r₁.1.2.message r₁.1.2.commitment
        r₁.1.2.challenge r₁.1.2.response = true)
    (hacc₂ : (F.dvsCheck d w (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
      F.encode d (skV • F.generator d)⟩)).accepts r₂.1.2.message r₂.1.2.commitment
        r₂.1.2.challenge r₂.1.2.response = true)
    (hne : (ofBits (List.ofFn r₁.1.2.challenge) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn r₂.1.2.challenge) : ZMod (F.order d))) :
    (ofBits (F.dvsForkOutput d false (dvsForkRunWords (some j, r₁))
      (dvsForkRunWords (some j, r₂))) : ZMod (F.order d)) = skS ∨
    (ofBits (F.dvsForkOutput d true (dvsForkRunWords (some j, r₁))
      (dvsForkRunWords (some j, r₂))) : ZMod (F.order d)) = skV := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  let g := F.generator d
  let pkWord := encDVSPublicKey ⟨F.encode d (skS • g), F.encode d (skV • g)⟩
  let s₁ := dvsSigWordDecoder.decode r₁.1.2.response
  let s₂ := dvsSigWordDecoder.decode r₂.1.2.response
  let sig₁ := dvsSigOfWords (F.order d) s₁
  let sig₂ := dvsSigOfWords (F.order d) s₂
  simp only [PrimeOrderGroupFamily.dvsCheck, dvsPKDecoder.decode_enc, Bool.and_eq_true,
    beq_iff_eq] at hacc₁ hacc₂
  have hcw : F.dvsCommitWords d (F.encode d (skS • g)) (F.encode d (skV • g)) s₁ =
      F.dvsCommitWords d (F.encode d (skS • g)) (F.encode d (skV • g)) s₂ :=
    hacc₁.1.trans (hcomm.trans hacc₂.1.symm)
  rw [F.dvsCommitWords_encode, F.dvsCommitWords_encode] at hcw
  have hcom : commitOfSig g (skS • g) (skV • g) sig₁ =
      commitOfSig g (skS • g) (skV • g) sig₂ := by
    ext
    · exact F.encode_injective d (by simpa [g, sig₁, sig₂] using congrArg Prod.fst hcw)
    · exact F.encode_injective d (by simpa [g, sig₁, sig₂] using congrArg Prod.snd hcw)
  have hv₁ := hacc₁.2
  have hv₂ := hacc₂.2
  rw [F.dvsVerifyBits_eq_verify (pkS := skS • g) (pkV := skV • g) (msg := r₁.1.2.message)] at hv₁
  rw [F.dvsVerifyBits_eq_verify (pkS := skS • g) (pkV := skV • g) (msg := r₂.1.2.message)] at hv₂
  replace hv₁ := of_decide_eq_true hv₁
  replace hv₂ := of_decide_eq_true hv₂
  dsimp only [DesignatedVerifierSig.verify] at hv₁ hv₂
  have hcsum : sig₁.c₁ + sig₁.c₂ ≠ sig₂.c₁ + sig₂.c₂ := by
    rwa [hv₁, hv₂]
  rcases extract_eq_sk_of_fork (F.generator_ne_zero d) hcom hcsum with ⟨hc, hext⟩ | ⟨hc, hext⟩
  · left
    simp only [dvsForkOutput, dvsForkRunWords, Bool.false_eq_true, ↓reduceIte]
    rw [ofBits_bits, extractNat_cast (q := F.order d)
      (by simpa [sig₁, sig₂, dvsSigOfWords] using hc)]
    simpa [sig₁, sig₂, dvsSigOfWords, mul_comm] using hext
  · right
    simp only [dvsForkOutput, dvsForkRunWords, ↓reduceIte]
    rw [ofBits_bits, extractNat_cast (q := F.order d)
      (by simpa [sig₁, sig₂, dvsSigOfWords] using hc)]
    simpa [sig₁, sig₂, dvsSigOfWords, mul_comm] using hext

private noncomputable def dvsIdealBranchGame (F : PrimeOrderGroupFamily) (d : F.Desc) (w budget : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun side =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
        (BitString.uniformList budget).bind fun coins =>
          let pkSWord := F.encode d (skS • F.generator d)
          let pkVWord := F.encode d (skV • F.generator d)
          let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
          (PMF.iid (F.dvsIdealTranscript d w pkSWord pkVWord) budget).bind fun trs =>
            (PMF.uniformOfFintype (Fin (budget + 1) → BitString w)).bind fun h₁ =>
              (PMF.uniformOfFintype (Fin (budget + 1) → BitString w)).bind fun h₂ =>
                let ans₁ := List.map List.ofFn (List.ofFn h₁)
                let ans₂ := List.map List.ofFn (List.ofFn h₂)
                let pass := fun ans =>
                  dvsForkRunWords (OracleComp.forkingAlgorithm (fun _ => false) (budget + 1)
                    (ForkingReduction.program (dvsSigner w) (F.dvsCheck d w pkWord)
                      (F.dvsDecodedForger d (savedCoinForger machine (encBitString w) c e keyC
                        keyD n) pkWord coins)) (List.ofFn trs) ans)
                let res₁ := pass h₁
                let split := res₁.1 - 1
                let banks₂ : DVSForkBanks :=
                  ⟨pkSWord, pkVWord, List.map DVSForkTranscript.toWord (List.ofFn trs),
                    List.take split ans₁ ++ List.drop split ans₂⟩
                (F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins, banks₂⟩).eval.bind
                  fun res₂ => PMF.pure (decide ((ofBits (F.dvsForkOutput d side res₁ res₂) :
                    ZMod (F.order d)) = if side then skV else skS))

private noncomputable def dvsSampledBranchGame (F : PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (n : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun side =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
        let pkS := F.encode d (skS • F.generator d)
        let pkV := F.encode d (skV • F.generator d)
        let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
        let w := width n
        let budget := savedCoinBudget c e keyC keyD n
        (BitString.uniformList budget).bind fun coins =>
          (ProbComp.eval (OracleComp.replicate budget
            (dvsSimulatedTranscript F n d pkS pkV w))).bind fun trs =>
              (ProbComp.eval (OracleComp.replicate (budget + 1)
                (BitString.sampleList w))).bind fun ans₁ =>
                  (ProbComp.eval (OracleComp.replicate (budget + 1)
                    (BitString.sampleList w))).bind fun ans₂ =>
                      ((F.dvsForkPass machine c e keyC keyD d
                          ⟨n, pkWord, coins, ⟨pkS, pkV, trs, ans₁⟩⟩).eval).bind fun res₁ =>
                        let split := res₁.1 - 1
                        ((F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
                          ⟨pkS, pkV, trs, List.take split ans₁ ++ List.drop split ans₂⟩⟩).eval).bind
                            fun res₂ =>
                              PMF.pure (decide ((ofBits (F.dvsForkOutput d side res₁ res₂) :
                                ZMod (F.order d)) = if side then skV else skS))

private theorem closeTo_dvsSampledBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (n : ℕ) :
    CloseTo (F.discreteLogGame (fun _ => PMF.pure d)
        (F.dvsForkingAdversary machine c e keyC keyD width) n)
      (F.dvsSampledBranchGame d machine c e keyC keyD width n)
      ↑(1 / 2 ^ n : ℝ≥0) := by
  unfold discreteLogGame dvsForkingAdversary dvsSampledBranchGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind, Pure.pure]
  simp only [PMF.pure_bind, PMF.bind_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (BitString.sampleList 1).eval]
  conv => arg 2; rw [← eval_sampleList_one_headD, PMF.bind_map]
  refine CloseTo.bind_right _ fun sideBit _ => ?_
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpk : ∀ k : ℕ, F.schnorrCommitBits (d, (k % F.order d).bits) =
      F.encode d ((k : ZMod (F.order d)) • F.generator d) := by
    intro k
    rw [← F.schnorrCommitBits_encScalar]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ZMod.val_natCast]
  have hExp := (F.closeTo_uniform_sampleExp n d).symm
  by_cases hside : sideBit.headD false
  · simp only [Function.comp_def, hside, ↓reduceIte]
    conv => arg 2; rw [PMF.bind_comm]
    refine CloseTo.bind_right _ fun α _ => ?_
    rw [← zero_add (↑(1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)]
    refine CloseTo.trans ?_ (hExp.bind_left _)
    rw [PMF.bind_map]
    refine CloseTo.bind_right _ fun otherSk _ => ?_
    simp only [Function.comp_def, hpk, BitString.eval_sampleList]
    exact CloseTo.refl _
  · simp only [Function.comp_def, hside, Bool.false_eq_true, ↓reduceIte]
    refine CloseTo.bind_right _ fun α _ => ?_
    rw [← zero_add (↑(1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)]
    refine CloseTo.trans ?_ (hExp.bind_left _)
    rw [PMF.bind_map]
    refine CloseTo.bind_right _ fun otherSk _ => ?_
    simp only [Function.comp_def, hpk, BitString.eval_sampleList]
    exact CloseTo.refl _

private theorem dvsPK_of_mem_iid (F : PrimeOrderGroupFamily) (d : F.Desc) (w budget : ℕ)
    (pkSWord pkVWord : List Bool) (trs : Fin budget → DVSForkTranscript w)
    (htrs : trs ∈ (PMF.iid (F.dvsIdealTranscript d w pkSWord pkVWord) budget).support) :
    ∀ tr ∈ List.ofFn trs, tr.pkSWord = pkSWord ∧ tr.pkVWord = pkVWord := by
  rw [PMF.mem_support_iid_iff] at htrs
  intro tr htr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 htr
  have hi := htrs i
  simp only [dvsIdealTranscript, uniformDVSTranscript, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hi
  rcases hi with ⟨c, -, c1, -, s1, -, s2, -, heq⟩
  rw [← heq]
  exact ⟨rfl, rfl⟩

private theorem closeTo_dvsForkingAdversary_ideal (F : PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (n : ℕ) :
    let budget := savedCoinBudget c e keyC keyD n
    CloseTo (F.discreteLogGame (fun _ => PMF.pure d)
        (F.dvsForkingAdversary machine c e keyC keyD width) n)
      (F.dvsIdealBranchGame d (width n) budget machine c e keyC keyD n)
      ↑((1 + 3 * budget) / 2 ^ n : ℝ≥0) := by
  intro budget
  have h1 := closeTo_dvsSampledBranch F d machine c e keyC keyD width n
  have h2 : CloseTo (F.dvsSampledBranchGame d machine c e keyC keyD width n)
      (F.dvsIdealBranchGame d (width n) budget machine c e keyC keyD n)
      ↑(3 * budget / 2 ^ n : ℝ≥0) := by
    unfold dvsSampledBranchGame dvsIdealBranchGame
    refine CloseTo.bind_right _ fun side _ => CloseTo.bind_right _ fun skS _ =>
      CloseTo.bind_right _ fun skV _ => CloseTo.bind_right _ fun coins _ => ?_
    let pkSWord := F.encode d (skS • F.generator d)
    let pkVWord := F.encode d (skV • F.generator d)
    let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
    have hSim := (closeTo_dvsSimulatedTranscript_replicate F n d pkSWord pkVWord (width n)
      budget).symm
    let fSampled : List DVSWordTranscript → PMF Bool := fun trs =>
      (ProbComp.eval (OracleComp.replicate (budget + 1) (BitString.sampleList (width n)))).bind
        fun ans₁ => (ProbComp.eval (OracleComp.replicate (budget + 1)
          (BitString.sampleList (width n)))).bind fun ans₂ =>
        ((F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
          ⟨pkSWord, pkVWord, trs, ans₁⟩⟩).eval).bind fun res₁ =>
        ((F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
          ⟨pkSWord, pkVWord, trs, List.take (res₁.1 - 1) ans₁ ++
            List.drop (res₁.1 - 1) ans₂⟩⟩).eval).bind fun res₂ =>
        PMF.pure (decide ((ofBits (F.dvsForkOutput d side res₁ res₂) :
          ZMod (F.order d)) = if side then skV else skS))
    have hB := hSim.bind_left fSampled
    rw [PMF.bind_map] at hB
    rw [← add_zero (↑(3 * budget / 2 ^ n : ℝ≥0) : ℝ≥0∞)]
    refine hB.trans (CloseTo.bind_right _ fun trs htrs => ?_)
    have htrsPk : ∀ tr ∈ List.ofFn trs,
        tr.pkSWord = (dvsPKDecoder.decode pkWord).pkSWord ∧
        tr.pkVWord = (dvsPKDecoder.decode pkWord).pkVWord := by
      rw [show dvsPKDecoder.decode pkWord = ⟨pkSWord, pkVWord⟩ from dvsPKDecoder.decode_enc _]
      exact F.dvsPK_of_mem_iid d (width n) budget pkSWord pkVWord trs htrs
    have htrsLen : budget ≤ (List.ofFn trs).length := by simp
    dsimp only [fSampled, Function.comp_def]
    simp only [eval_replicate_sampleList, PMF.bind_map, Function.comp_def]
    refine CloseTo.bind_right _ fun h₁ _ => CloseTo.bind_right _ fun h₂ _ => ?_
    have heval := F.eval_dvsForkPass machine c e keyC keyD n d pkWord coins (List.ofFn trs)
      htrsPk htrsLen h₁ (fun _ => false)
    have hdec : dvsPKDecoder.decode pkWord = ⟨pkSWord, pkVWord⟩ := dvsPKDecoder.decode_enc _
    rw [hdec] at heval
    rw [heval, PMF.pure_bind]
    exact CloseTo.refl _
  have hsum : (↑(1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ↑(3 * budget / 2 ^ n : ℝ≥0) =
      ↑((1 + 3 * budget) / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_add, ← add_div]
  exact hsum ▸ h1.trans h2

private theorem fork_bad_dvsChallenge_le (F : PrimeOrderGroupFamily) (d : F.Desc) (w budget : ℕ)
    {Coins : Type} (coins : PMF Coins)
    (forger : List Bool → Coins → OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool)
      (BitString w)) (List Bool × List Bool)) :
    let default : BitString w := fun _ => false
    (PMF.map (fun r => Option.any (fun (_, a, b) =>
        decide ((ofBits (List.ofFn a.1.2.challenge) : ZMod (F.order d)) =
          (ofBits (List.ofFn b.1.2.challenge) : ZMod (F.order d)))) r)
      (Forking.fork (dvsIdealForkFirst F d w budget coins)
        (OracleComp.forkingAlgorithm default (budget + 1) fun s =>
          ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
            (F.dvsDecodedForger d { Coins := Coins, coins := coins, forge := forger } s.1 s.2.1)
            (List.ofFn s.2.2)))) true ≤
      (1 / F.order d + 1 / 2 ^ w : ℝ≥0∞) := by
  intro default
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine (Forking.bad_reply_le (dvsIdealForkFirst F d w budget coins)
    (OracleComp.forkingAlgorithm default (budget + 1) fun s =>
      ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
        (F.dvsDecodedForger d { Coins := Coins, coins := coins, forge := forger } s.1 s.2.1)
        (List.ofFn s.2.2))
    (fun r => r.1.2.challenge) ?_
    (fun c c' => decide ((ofBits (List.ofFn c) : ZMod (F.order d)) =
      (ofBits (List.ofFn c') : ZMod (F.order d))))).trans ?_
  · intro s h j hj
    dsimp only [OracleComp.forkingAlgorithm] at hj
    cases hrun : OracleComp.runWithAnswers default (ForkingReduction.program (dvsSigner w)
        (F.dvsCheck d w s.1)
        (F.dvsDecodedForger d { Coins := Coins, coins := coins, forge := forger } s.1 s.2.1)
        (List.ofFn s.2.2)) (List.ofFn h) with
    | mk fst snd =>
      rcases fst with ⟨pos, out⟩
      rw [hrun] at hj
      obtain ⟨hp, _⟩ := OracleComp.validIndex_eq_some hj
      have hpj : pos = some j.val := hp
      have hrwa := ForkingReduction.runWithAnswers_program default (dvsSigner w)
        (F.dvsCheck d w s.1) (F.dvsRejectsProgrammed d w s.1)
        (F.dvsDecodedForger d { Coins := Coins, coins := coins, forge := forger } s.1 s.2.1)
        (List.ofFn s.2.2) (List.ofFn h) hrun
      have hc := (hrwa.2 j.val hpj).2.1
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact j.isLt),
        List.getElem_ofFn] at hc
      dsimp only [OracleComp.forkingAlgorithm]
      rw [hrun]
      exact hc.symm
  · exact Finset.sup_le fun c _ => bad_dvsChallenge_le (F.order d) w c

private theorem pmf_bind_add_le {α : Type} (μ : PMF α) (f g h : α → PMF Bool)
    (hle : ∀ a ∈ μ.support, f a true ≤ g a true + h a true) :
    (μ.bind f) true ≤ (μ.bind g) true + (μ.bind h) true := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [← mul_add]; gcongr; exact hle a ha
  · have ha0 : μ a = 0 := not_not.1 ((PMF.mem_support_iff _ _).not.1 ha)
    simp [ha0]

private theorem fork_pointwise_extract (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (skS skV : ZMod (F.order d)) (coins : List Bool)
    (trs : Fin (savedCoinBudget c e keyC keyD n) → DVSForkTranscript w)
    (h₁ h₂ : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString w)
    {j : Fin (savedCoinBudget c e keyC keyD n + 1)}
    {r₁ r₂ : (Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
      (BitString w) (List Bool)) × List (List Bool)}
    (hA₁ : OracleComp.forkingAlgorithm (fun _ => false) (savedCoinBudget c e keyC keyD n + 1)
      (fun s => ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
        (F.dvsDecodedForger d (savedCoinForger machine (encBitString w) c e keyC keyD n)
          s.1 s.2.1) (List.ofFn s.2.2))
      (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩,
        coins, trs) h₁ = (some j, r₁))
    (hA₂ : OracleComp.forkingAlgorithm (fun _ => false) (savedCoinBudget c e keyC keyD n + 1)
      (fun s => ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
        (F.dvsDecodedForger d (savedCoinForger machine (encBitString w) c e keyC keyD n)
          s.1 s.2.1) (List.ofFn s.2.2))
      (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩,
        coins, trs) (Forking.splice j h₁ h₂) = (some j, r₂))
    (hne : (ofBits (List.ofFn r₁.1.2.challenge) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn r₂.1.2.challenge) : ZMod (F.order d))) :
    (ofBits (F.dvsForkOutput d false (dvsForkRunWords (some j, r₁))
      (dvsForkRunWords (some j, r₂))) : ZMod (F.order d)) = skS ∨
    (ofBits (F.dvsForkOutput d true (dvsForkRunWords (some j, r₁))
      (dvsForkRunWords (some j, r₂))) : ZMod (F.order d)) = skV := by
  let default : BitString w := fun _ => false
  let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
  let pkWord := encDVSPublicKey
    ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩
  let prog := ForkingReduction.program (dvsSigner w) (F.dvsCheck d w pkWord)
    (F.dvsDecodedForger d forger pkWord coins) (List.ofFn trs)
  dsimp only [OracleComp.forkingAlgorithm] at hA₁ hA₂
  rw [Prod.mk.injEq] at hA₁ hA₂
  obtain ⟨hidx₁, hrun₁⟩ := hA₁
  obtain ⟨hidx₂, hrun₂⟩ := hA₂
  obtain ⟨hpos₁, -⟩ := OracleComp.validIndex_eq_some hidx₁
  obtain ⟨hpos₂, -⟩ := OracleComp.validIndex_eq_some hidx₂
  have hp₁ : r₁.1.1 = some j.val := by
    rw [hrun₁] at hpos₁; exact hpos₁
  have hp₂ : r₂.1.1 = some j.val := by
    rw [hrun₂] at hpos₂; exact hpos₂
  have htakeAns : (List.ofFn h₁).take j.val =
      (List.ofFn (Forking.splice j h₁ h₂)).take j.val := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_take, List.length_ofFn, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    simp only [Forking.splice]
    split_ifs with hlt
    · rfl
    · exact absurd hi.1 (Fin.lt_def.not.1 hlt)
  have htakeQ := OracleComp.take_runWithAnswers default prog htakeAns
  dsimp only [default, forger, pkWord, prog] at htakeQ
  rw [hrun₁, hrun₂] at htakeQ
  have hqeq : r₁.2[j.val]? = r₂.2[j.val]? := by
    simpa [List.getElem?_take, Nat.lt_succ_self] using congrArg (·[j.val]?) htakeQ
  rcases r₁ with ⟨⟨pos₁, out₁⟩, qs₁⟩; rcases r₂ with ⟨⟨pos₂, out₂⟩, qs₂⟩
  dsimp only at hp₁ hp₂ hrun₁ hrun₂ hqeq hne
  subst hp₁ hp₂
  have hrwa₁ := ForkingReduction.runWithAnswers_program default (dvsSigner w)
    (F.dvsCheck d w pkWord) (F.dvsRejectsProgrammed d w pkWord)
    (F.dvsDecodedForger d forger pkWord coins) (List.ofFn trs) (List.ofFn h₁) hrun₁
  have hrwa₂ := ForkingReduction.runWithAnswers_program default (dvsSigner w)
    (F.dvsCheck d w pkWord) (F.dvsRejectsProgrammed d w pkWord)
    (F.dvsDecodedForger d forger pkWord coins) (List.ofFn trs)
    (List.ofFn (Forking.splice j h₁ h₂)) hrun₂
  obtain ⟨hq₁, -, hacc₁⟩ := hrwa₁.2 j.val rfl
  obtain ⟨hq₂, -, hacc₂⟩ := hrwa₂.2 j.val rfl
  have hpt : (F.dvsCheck d w pkWord).point out₁.message out₁.commitment =
      (F.dvsCheck d w pkWord).point out₂.message out₂.commitment :=
    Option.some.inj (hq₁.symm.trans (hqeq.trans hq₂))
  have hcomm : out₁.commitment = out₂.commitment := by
    simp only [PrimeOrderGroupFamily.dvsCheck] at hpt
    have hinj := encDVSHashQuery.injective hpt
    have hc1 := congrArg DVSHashQuery.r1Word hinj
    have hc2 := congrArg DVSHashQuery.r2Word hinj
    exact Prod.ext hc1 hc2
  exact F.dvs_extract_either_branch d w (savedCoinBudget c e keyC keyD n) skS skV hcomm
    hacc₁ hacc₂ hne

private theorem fork_good_pointwise_le_dlog_ideal (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (skS skV : ZMod (F.order d)) (coins : List Bool)
    (trs : Fin (savedCoinBudget c e keyC keyD n) → DVSForkTranscript w)
    (htrs : trs ∈ (PMF.iid (F.dvsIdealTranscript d w (F.encode d (skS • F.generator d))
      (F.encode d (skV • F.generator d))) (savedCoinBudget c e keyC keyD n)).support)
    (h₁ h₂ : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString w) :
    let default : BitString w := fun _ => false
    let budget := savedCoinBudget c e keyC keyD n
    let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
    let pkSWord := F.encode d (skS • F.generator d)
    let pkVWord := F.encode d (skV • F.generator d)
    let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
    let bad : Option (Fin (budget + 1) ×
        ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
          (BitString w) (List Bool)) × List (List Bool)) ×
        ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
          (BitString w) (List Bool)) × List (List Bool))) → Bool :=
      fun r => r.any fun (_, a, b) =>
        decide ((ofBits (List.ofFn a.1.2.challenge) : ZMod (F.order d)) =
          (ofBits (List.ofFn b.1.2.challenge) : ZMod (F.order d)))
    let A : List Bool × List Bool × (Fin budget → DVSForkTranscript w) →
        (Fin (budget + 1) → BitString w) →
        Option (Fin (budget + 1)) ×
          ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
            (BitString w) (List Bool)) × List (List Bool)) :=
      OracleComp.forkingAlgorithm default (budget + 1) fun s =>
        ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
          (F.dvsDecodedForger d forger s.1 s.2.1) (List.ofFn s.2.2)
    (PMF.pure (let r := Forking.onTapes A (pkWord, coins, trs) h₁ h₂; r.isSome && !bad r))
        true ≤
      let res₁ := dvsForkRunWords (A (pkWord, coins, trs) h₁)
      ((F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
          ⟨pkSWord, pkVWord, List.map DVSForkTranscript.toWord (List.ofFn trs),
            List.take (res₁.1 - 1) (List.map List.ofFn (List.ofFn h₁)) ++
              List.drop (res₁.1 - 1) (List.map List.ofFn (List.ofFn h₂))⟩⟩).eval.bind
          fun res₂ => PMF.pure (decide ((ofBits (F.dvsForkOutput d false res₁ res₂) :
            ZMod (F.order d)) = skS))) true +
      ((F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
          ⟨pkSWord, pkVWord, List.map DVSForkTranscript.toWord (List.ofFn trs),
            List.take (res₁.1 - 1) (List.map List.ofFn (List.ofFn h₁)) ++
              List.drop (res₁.1 - 1) (List.map List.ofFn (List.ofFn h₂))⟩⟩).eval.bind
          fun res₂ => PMF.pure (decide ((ofBits (F.dvsForkOutput d true res₁ res₂) :
            ZMod (F.order d)) = skV))) true := by
  intro default budget forger pkSWord pkVWord pkWord bad A
  cases hon : Forking.onTapes A (pkWord, coins, trs) h₁ h₂ with
  | none => simp [PMF.pure_apply]
  | some val =>
    rcases val with ⟨j, r₁, r₂⟩
    by_cases hbad : bad (some (j, r₁, r₂))
    · simp [PMF.pure_apply, hbad]
    · have hbadf : bad (some (j, r₁, r₂)) = false := Bool.eq_false_iff.2 hbad
      simp only [hbadf, Bool.not_false, Option.isSome_some, Bool.and_self, PMF.pure_apply,
        ↓reduceIte]
      have hon' := hon
      simp only [Forking.onTapes] at hon'
      rcases hA₁ : A (pkWord, coins, trs) h₁ with ⟨idx₁, r₁'⟩
      rw [hA₁] at hon'
      rcases idx₁ with _ | j₀
      · simp at hon'
      · dsimp only at hon'
        rcases hA₂ : A (pkWord, coins, trs) (Forking.splice j₀ h₁ h₂) with ⟨idx₂, r₂'⟩
        rw [hA₂] at hon'
        split_ifs at hon' with hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hon'
        obtain ⟨hj, hr₁, hr₂⟩ := hon'
        have hne' : (ofBits (List.ofFn r₁'.1.2.challenge) : ZMod (F.order d)) ≠
            (ofBits (List.ofFn r₂'.1.2.challenge) : ZMod (F.order d)) := by
          simpa [bad, hr₁, hr₂] using hbad
        have hA₁' : A (pkWord, coins, trs) h₁ = (some j₀, r₁') := hA₁
        have hA₂' : A (pkWord, coins, trs) (Forking.splice j₀ h₁ h₂) = (some j₀, r₂') := by
          rw [← show idx₂ = some j₀ from hcond.1]; exact hA₂
        have hdec : dvsPKDecoder.decode pkWord = ⟨pkSWord, pkVWord⟩ := dvsPKDecoder.decode_enc _
        have htrsPk : ∀ tr ∈ List.ofFn trs,
            tr.pkSWord = (dvsPKDecoder.decode pkWord).pkSWord ∧
            tr.pkVWord = (dvsPKDecoder.decode pkWord).pkVWord := by
          rw [hdec]; exact F.dvsPK_of_mem_iid d w budget pkSWord pkVWord trs htrs
        have heval := F.eval_dvsForkPass machine c e keyC keyD n d pkWord coins (List.ofFn trs)
          htrsPk (by simp) (Forking.splice j₀ h₁ h₂) default
        have hsplice : List.take ((dvsForkRunWords (some j₀, r₁')).1 - 1)
            (List.map List.ofFn (List.ofFn h₁)) ++
            List.drop ((dvsForkRunWords (some j₀, r₁')).1 - 1)
              (List.map List.ofFn (List.ofFn h₂)) =
            (List.ofFn (Forking.splice j₀ h₁ h₂)).map List.ofFn := by
          simp only [dvsForkRunWords, Option.elim_some, Nat.add_sub_cancel, Forking.ofFn_splice,
            List.map_append, List.map_take, List.map_drop]
        rw [hdec] at heval
        dsimp only [A] at hA₁' hA₂'
        have heval' : (F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins,
            ⟨pkSWord, pkVWord, List.map DVSForkTranscript.toWord (List.ofFn trs),
              List.take ((dvsForkRunWords (some j₀, r₁')).1 - 1)
                (List.map List.ofFn (List.ofFn h₁)) ++
              List.drop ((dvsForkRunWords (some j₀, r₁')).1 - 1)
                (List.map List.ofFn (List.ofFn h₂))⟩⟩).eval =
            PMF.pure (dvsForkRunWords (some j₀, r₂')) := by
          rw [hsplice]
          exact heval.trans (congrArg (fun x => PMF.pure (dvsForkRunWords x)) hA₂')
        have hdisj := F.fork_pointwise_extract d w machine c e keyC keyD n skS skV coins trs
          h₁ h₂ hA₁' hA₂' hne'
        rw [heval', PMF.pure_bind, PMF.pure_bind]
        rcases hdisj with h | h <;> simp [h]

private theorem fork_good_le_dlog_ideal (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let default : BitString w := fun _ => false
    let budget := savedCoinBudget c e keyC keyD n
    let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
    let bad : Option (Fin (budget + 1) ×
        ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
          (BitString w) (List Bool)) × List (List Bool)) ×
        ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
          (BitString w) (List Bool)) × List (List Bool))) → Bool :=
      fun r => r.any fun (_, a, b) =>
        decide ((ofBits (List.ofFn a.1.2.challenge) : ZMod (F.order d)) =
          (ofBits (List.ofFn b.1.2.challenge) : ZMod (F.order d)))
    (PMF.map (fun r => r.isSome && !bad r) (Forking.fork (dvsIdealForkFirst F d w budget
      forger.coins) (OracleComp.forkingAlgorithm default (budget + 1) fun s =>
        ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
          (F.dvsDecodedForger d forger s.1 s.2.1) (List.ofFn s.2.2)))) true ≤
      2 * (F.dvsIdealBranchGame d w budget machine c e keyC keyD n true) := by
  intro default budget forger bad
  have htwo : ∀ (P : Bool → PMF Bool),
      2 * ((PMF.uniformOfFintype Bool).bind P) true = P false true + P true true := by
    intro P
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    simp [mul_add, ← mul_assoc, h2, add_comm]
  unfold dvsIdealBranchGame Forking.fork dvsIdealForkFirst
  rw [htwo]
  dsimp only [Bind.bind, Pure.pure]
  simp only [forger, ROMSignature.savedCoinForger, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine pmf_bind_add_le _ _ _ _ fun skS _ =>
    pmf_bind_add_le _ _ _ _ fun skV _ =>
    pmf_bind_add_le _ _ _ _ fun coins _ =>
    pmf_bind_add_le _ _ _ _ fun trs htrs =>
    pmf_bind_add_le _ _ _ _ fun h₁ _ =>
    pmf_bind_add_le _ _ _ _ fun h₂ _ =>
      F.fork_good_pointwise_le_dlog_ideal d w machine c e keyC keyD n skS skV coins trs htrs h₁ h₂

private theorem fork_isSome_le_dlog_ideal (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let default : BitString w := fun _ => false
    let budget := savedCoinBudget c e keyC keyD n
    let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
    (PMF.map Option.isSome (Forking.fork (dvsIdealForkFirst F d w budget forger.coins)
        (OracleComp.forkingAlgorithm default (budget + 1) fun s =>
          ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
            (F.dvsDecodedForger d forger s.1 s.2.1) (List.ofFn s.2.2)))) true ≤
      2 * (F.dvsIdealBranchGame d w budget machine c e keyC keyD n true) +
        (1 / F.order d + 1 / 2 ^ w : ℝ≥0∞) := by
  intro default budget forger
  let A : List Bool × List Bool × (Fin budget → DVSForkTranscript w) →
      (Fin (budget + 1) → BitString w) →
      Option (Fin (budget + 1)) ×
        ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
          (BitString w) (List Bool)) × List (List Bool)) :=
    OracleComp.forkingAlgorithm default (budget + 1) fun s =>
      ForkingReduction.program (dvsSigner w) (F.dvsCheck d w s.1)
        (F.dvsDecodedForger d forger s.1 s.2.1) (List.ofFn s.2.2)
  let bad : Option (Fin (budget + 1) ×
      ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
        (BitString w) (List Bool)) × List (List Bool)) ×
      ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
        (BitString w) (List Bool)) × List (List Bool))) → Bool :=
    fun r => r.any fun (_, a, b) =>
      decide ((ofBits (List.ofFn a.1.2.challenge) : ZMod (F.order d)) =
        (ofBits (List.ofFn b.1.2.challenge) : ZMod (F.order d)))
  let fk := Forking.fork (dvsIdealForkFirst F d w budget forger.coins) A
  have hsplit : (fk.map Option.isSome) true ≤
      (fk.map (fun r => r.isSome && !bad r)) true + (fk.map bad) true := by
    simp only [PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun r => ?_
    cases hb : r.isSome <;> cases hbd : bad r <;> simp
  have hGood := F.fork_good_le_dlog_ideal d w machine c e keyC keyD n
  have hBad := F.fork_bad_dvsChallenge_le d w budget forger.coins forger.forge
  exact hsplit.trans (add_le_add hGood hBad)

private theorem closeTo_run_interpret_dvsNative_ideal (F : PrimeOrderGroupFamily)
    (d : F.Desc) (n w Qs : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString w))
    (hc : ∀ pk coins, OracleComp.IsCostBounded signingCost (A.forge pk coins) Qs)
    (keys : List Bool × List Bool) (coins : A.Coins) :
    CloseTo
      ((OracleComp.interpret
          (handler (F.dvsEncodedROMScheme d w (F.dvsNativeKeyGen n d).eval
            (F.dvsSampledRand n d)) keys.2)
          (A.forge keys.1 coins)).run ([], []))
      ((OracleComp.interpret
          (handler (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
            (PMF.uniformOfFintype _)) keys.2)
          (A.forge keys.1 coins)).run ([], []))
      (↑Qs * ↑(3 / 2 ^ n : ℝ≥0)) := by
  have hSimp : ∀ {α β : Type} (p : PMF (α × β)),
      (p.bind fun x => PMF.map (fun x_1 => (x.1, x_1)) (PMF.pure x.2)) = p := by
    intro α β p; simp [PMF.map, PMF.pure_bind, PMF.bind_pure]
  have hsim := OracleComp.closeTo_run_interpret_simulation signingCost
    (handler (F.dvsEncodedROMScheme d w (F.dvsNativeKeyGen n d).eval
      (F.dvsSampledRand n d)) keys.2)
    (handler (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
      (PMF.uniformOfFintype _)) keys.2)
    PMF.pure ↑(3 / 2 ^ n : ℝ≥0) ?_ (A.forge keys.1 coins) (hc keys.1 coins) ([], [])
  · simpa only [hSimp, PMF.pure_bind] using hsim
  · intro q st
    cases q with
    | inl msg =>
      dsimp only [signingCost, handler, dvsEncodedROMScheme, Bind.bind, Pure.pure]
      rw [hSimp, PMF.pure_bind]
      simp only [Nat.cast_one, one_mul]
      refine (F.closeTo_dvsSampledRand n d).symm.bind_left _
    | inr pt =>
      dsimp only [signingCost, handler, Bind.bind, Pure.pure]
      rw [hSimp, PMF.pure_bind]
      simp only [Nat.cast_zero, zero_mul]
      exact CloseTo.refl _

private theorem closeTo_eufCmaGame_dvsNative_ideal (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n w Qs : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString w))
    (hc : ∀ pk coins, OracleComp.IsCostBounded signingCost (A.forge pk coins) Qs) :
    CloseTo
      (eufCmaGame (F.dvsNativeROMScheme n d w) A)
      (eufCmaGame (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A)
      ↑((3 * Qs + 2) / 2 ^ n : ℝ≥0) := by
  unfold eufCmaGame dvsNativeROMScheme
  dsimp only [Bind.bind]
  have hkg := (F.closeTo_dvsNativeKeyGen n d).symm
  have hMain : CloseTo
      ((F.dvsNativeKeyGen n d).eval.bind fun keys => A.coins.bind fun coins =>
        ((OracleComp.interpret
            (handler (F.dvsEncodedROMScheme d w (F.dvsNativeKeyGen n d).eval
              (F.dvsSampledRand n d)) keys.2)
            (A.forge keys.1 coins)).run ([], [])).bind fun forged =>
          ((OracleComp.interpret (oracle (BitString w))
            ((F.dvsEncodedROMScheme d w (F.dvsNativeKeyGen n d).eval
              (F.dvsSampledRand n d)).verify keys.1 forged.1.1 forged.1.2)).run forged.2.1).bind
            fun verified => PMF.pure (verified.1 &&
              !@List.contains (List Bool) instBEqOfDecidableEq forged.2.2 forged.1.1))
      ((F.dvsIdealKeyGen d).bind fun keys => A.coins.bind fun coins =>
        ((OracleComp.interpret
            (handler (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
              (PMF.uniformOfFintype _)) keys.2)
          (A.forge keys.1 coins)).run ([], [])).bind fun forged =>
          ((OracleComp.interpret (oracle (BitString w))
            ((F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
              (PMF.uniformOfFintype _)).verify keys.1 forged.1.1 forged.1.2)).run forged.2.1).bind
            fun verified => PMF.pure (verified.1 &&
              !@List.contains (List Bool) instBEqOfDecidableEq forged.2.2 forged.1.1))
      (↑(2 / 2 ^ n : ℝ≥0) + ↑Qs * ↑(3 / 2 ^ n : ℝ≥0)) :=
    hkg.bind fun keys _ => CloseTo.bind_right _ fun coins _ =>
      (F.closeTo_run_interpret_dvsNative_ideal d n w Qs A hc keys coins).bind_left _
  have hEq : (↑(2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ↑Qs * ↑(3 / 2 ^ n : ℝ≥0) =
      ↑((3 * Qs + 2) / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1; ring
  have hkg1 : (F.dvsEncodedROMScheme d w (F.dvsNativeKeyGen n d).eval
      (F.dvsSampledRand n d)).keyGen = (F.dvsNativeKeyGen n d).eval := rfl
  have hkg2 : (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d)
      (PMF.uniformOfFintype _)).keyGen = F.dvsIdealKeyGen d := rfl
  dsimp only [Bind.bind, Pure.pure]
  rw [hkg1, hkg2, ← hEq]
  exact hMain

private theorem negligible_inv_order_of_discreteLog (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (hDL : F.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => (1 / F.order (description n) : ℝ≥0) := by
  have hPpt : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun _ => (pure [] : ProbComp (List Bool))) := by ppt
  have hNeg := hDL (fun _ _ => pure []) hPpt
  have hEq : (fun n => (F.discreteLogGame (fun n => PMF.pure (description n))
      (fun _ _ => pure []) n).succProbability) =
      (fun n => (1 / F.order (description n) : ℝ≥0)) := by
    funext n
    unfold discreteLogGame
    have hcard : (Fintype.card (ZMod (F.order (description n))) : ℝ≥0∞) =
        F.order (description n) := by
      have : NeZero (F.order (description n)) := ⟨(F.prime_order _).ne_zero⟩
      simp [ZMod.card]
    simp only [Game.succProbability, ProbComp.eval_pure]
    dsimp only [Bind.bind, Pure.pure]
    simp only [PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply, hcard]
    have h0 : (∑' α : ZMod (F.order (description n)),
        (F.order (description n) : ℝ≥0∞)⁻¹ *
          PMF.pure (decide (↑(ofBits ([] : List Bool)) = α)) true) =
        (F.order (description n) : ℝ≥0∞)⁻¹ := by
      rw [tsum_eq_single (0 : ZMod (F.order (description n)))]
      · simp [ofBits]
      · intro α hα
        simp [ofBits, Ne.symm hα]
    rw [h0, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
  rwa [hEq] at hNeg

private theorem exists_dvsNativeKeyGen_length_bound (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc)
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length) :
    ∃ keyC keyD, ∀ n, ∀ keys ∈ (F.dvsNativeKeyGen n (description n)).eval.support,
      keys.1.length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨c₀, d₀, hlen⟩ := F.isPPTOn_dvsNativeKeyGen.length_le
  have hUn : PolynomiallyBounded fun n => (encUnary n).length := by
    change PolynomiallyBounded fun n => (List.replicate n true).length
    simp only [List.length_replicate]
    exact PolynomiallyBounded.id
  have hInput : PolynomiallyBounded fun n =>
      ((encProd encUnary F.encDesc) (n, description n)).length := by
    simp_rw [length_encProd]
    exact (((PolynomiallyBounded.const 2).mul hUn).add (PolynomiallyBounded.const 1)).add hDesc
  have hpoly : PolynomiallyBounded fun n =>
      c₀ * (((encProd encUnary F.encDesc) (n, description n)).length + 1) ^ d₀ :=
    (PolynomiallyBounded.const c₀).mul ((hInput.add (PolynomiallyBounded.const 1)).pow d₀)
  obtain ⟨d, hd⟩ := hpoly
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hd
  let keyC := ((Finset.range N).sup fun m =>
    c₀ * (((encProd encUnary F.encDesc) (m, description m)).length + 1) ^ d₀) + 1
  refine ⟨keyC, d, fun n keys hmem => ?_⟩
  have hk := hlen (n, description n) keys hmem
  have hfst : keys.1.length ≤ ((encProd encBits encBits) keys).length := by
    rw [length_encProd, encBits_apply]; omega
  refine hfst.trans (hk.trans ?_)
  by_cases hn : n < N
  · have hsup := Finset.le_sup (f := fun m =>
      c₀ * (((encProd encUnary F.encDesc) (m, description m)).length + 1) ^ d₀)
      (Finset.mem_range.2 hn)
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    calc
      c₀ * (((encProd encUnary F.encDesc) (n, description n)).length + 1) ^ d₀
        ≤ keyC := Nat.le_succ_of_le hsup
      _ = keyC * 1 := (mul_one _).symm
      _ ≤ keyC * (n + 1) ^ d := Nat.mul_le_mul_left _ hpow
  · have hnN := hN n (le_of_not_gt hn)
    have hpow : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
    have h1 : 1 ≤ keyC := Nat.le_add_left 1 _
    calc
      c₀ * (((encProd encUnary F.encDesc) (n, description n)).length + 1) ^ d₀
        ≤ n ^ d := hnN
      _ ≤ (n + 1) ^ d := hpow
      _ = 1 * (n + 1) ^ d := (one_mul _).symm
      _ ≤ keyC * (n + 1) ^ d := Nat.mul_le_mul_right _ h1

private theorem dvs_fork_isSome_toReal_le (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (n : ℕ) :
    let B := savedCoinBudget c e keyC keyD n
    let forger := ROMSignature.savedCoinForger machine (encBitString (width n)) c e keyC keyD n
    (PMF.map Option.isSome (Forking.fork
        (F.dvsIdealForkFirst (description n) (width n) B forger.coins)
        (OracleComp.forkingAlgorithm (fun _ => false) (B + 1) fun s =>
          ForkingReduction.program (dvsSigner (width n))
            (F.dvsCheck (description n) (width n) s.1)
            (F.dvsDecodedForger (description n) forger s.1 s.2.1) (List.ofFn s.2.2))) true).toReal ≤
      2 * ((Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
        (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
        (1 + 3 * B : ℝ) / 2 ^ n) +
      (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n) := by
  intro B forger
  have hord0 : (F.order (description n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (F.prime_order _).ne_zero
  have htop : (2 * F.dvsIdealBranchGame (description n) (width n) B machine c e keyC keyD n
      true : ℝ≥0∞) + (1 / F.order (description n) + 1 / 2 ^ width n) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _),
      ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by simp) hord0, by simp⟩⟩
  have hisSome := ENNReal.toReal_mono htop
    (F.fork_isSome_le_dlog_ideal (description n) (width n) machine c e keyC keyD n)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by simp) hord0, by simp⟩),
    ENNReal.toReal_mul] at hisSome
  have hdlog := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_dvsForkingAdversary_ideal (description n) machine c e keyC keyD width n).symm))
  have hdlog' : (F.dvsIdealBranchGame (description n) (width n) B machine c e keyC keyD n
      true).toReal ≤
      (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
        (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
      (1 + 3 * B : ℝ) / 2 ^ n := by
    have hsucc : (Game.succProbability
        (F.dvsIdealBranchGame (description n) (width n) B machine c e keyC keyD n) : ℝ) =
        (F.dvsIdealBranchGame (description n) (width n) B machine c e keyC keyD n
          true).toReal := by
      simp [Game.succProbability]
    have hcoe : (((1 + 3 * (B : ℝ≥0)) / 2 ^ n : ℝ≥0) : ℝ) = (1 + 3 * B : ℝ) / 2 ^ n := by
      push_cast; ring
    rw [← hsucc, ← hcoe]
    exact hdlog
  have hrem : (1 / (F.order (description n) : ℝ≥0∞) + 1 / 2 ^ width n).toReal =
      1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n := by
    rw [ENNReal.toReal_add (ENNReal.div_ne_top (by simp) hord0) (by simp),
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow]
    simp
  simp only [ENNReal.toReal_ofNat] at hisSome
  rw [hrem] at hisSome
  linarith [hisSome, hdlog']

private theorem eufCma_dvsNative_pointwise_le (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (n : ℕ) :
    let B := savedCoinBudget c e keyC keyD n
    let forger := ROMSignature.savedCoinForger machine (encBitString (width n)) c e keyC keyD n
    (Game.succProbability (Protocols.ROMSignature.eufCmaGame
        (F.dvsNativeROMScheme n (description n) (width n)) forger) : ℝ) ≤
      ((3 * B + 2 : ℕ) : ℝ) / 2 ^ n + (B + 1 : ℝ) / 2 ^ width n +
        √((B + 1 : ℝ) *
          (2 * ((Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
              (1 + 3 * B : ℝ) / 2 ^ n) +
            (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n))) +
        (B * B : ℝ) / F.order (description n) := by
  intro B forger
  have hcall := ROMSignature.callBounded_savedCoinForger machine (encBitString (width n))
    c e keyC keyD n
  have hclose := F.closeTo_eufCmaGame_dvsNative_ideal (description n) n (width n) B forger
    (fun pk coins => (hcall pk coins).1)
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hq : ∀ pk coins, (forger.forge pk coins).IsQueryBounded B := fun pk coins =>
    ROMSignature.isQueryBounded_savedWordReplay machine _
      (fun op word => ROMSignature.isQueryBounded_wordQuery _ op word) c e keyC keyD n pk coins
  have hfork := F.eufCma_idealKey_le_fork (description n) (width n) B B forger hcall hq
    (fun _ => false)
  have hfork2 := F.dvs_fork_isSome_toReal_le description machine c e keyC keyD width n
  have hsqrt :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfork2 (by positivity : (0 : ℝ) ≤ B + 1))
  have h1 : (↑((3 * B + 2) / 2 ^ n : ℝ≥0) : ℝ) = ((3 * B + 2 : ℕ) : ℝ) / 2 ^ n := by
    push_cast; ring
  have h2 : (B : ℝ) * B / F.order (description n) = (B * B : ℝ) / F.order (description n) := rfl
  rw [h1] at hworld
  calc
    (Game.succProbability (Protocols.ROMSignature.eufCmaGame
        (F.dvsNativeROMScheme n (description n) (width n)) forger) : ℝ) ≤
        (Game.succProbability (Protocols.ROMSignature.eufCmaGame
          (F.dvsEncodedROMScheme (description n) (width n) (F.dvsIdealKeyGen (description n))
            (PMF.uniformOfFintype _)) forger) : ℝ) + ((3 * B + 2 : ℕ) : ℝ) / 2 ^ n := hworld
    _ ≤ ((B + 1 : ℝ) / 2 ^ width n + √((B + 1 : ℝ) *
          (2 * ((Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
              (1 + 3 * B : ℝ) / 2 ^ n) +
            (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n))) +
          (B * B : ℝ) / F.order (description n)) + ((3 * B + 2 : ℕ) : ℝ) / 2 ^ n := by
        refine add_le_add ?_ le_rfl
        rw [← h2]
        exact hfork.trans (add_le_add (add_le_add le_rfl hsqrt) le_rfl)
    _ = _ := by ring

/-- **EUF-CMA security of `dvsNativeROMScheme` under `DiscreteLog`.**
Every strict-PPT adversary against `dvsNativeROMScheme` succeeds with only negligible probability
when `F.DiscreteLog` holds on `description`, the group description length is polynomially bounded,
`width` is polynomial-time computable in unary, and `1 / 2 ^ width n` is negligible. -/
theorem DiscreteLog.eufCma_dvsNativeROMScheme (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hWidthNeg : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨keyC, keyD, hkeyLen⟩ := F.exists_dvsNativeKeyGen_length_bound description hDesc
  obtain ⟨k, Control, hfinite, machine, c, e, -, hgame⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyLen hprogram
  have hadv := F.isPPTOn_dvsForkingAdversary machine c e keyC keyD hWidth
  have hbreak := hDL _ hadv
  have hinv := F.negligible_inv_order_of_discreteLog description hDL
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (width n))
      (F.dvsNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      ((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ) / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1 : ℝ) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1 : ℝ) *
          (2 * ((Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
              (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
              (1 + 3 * savedCoinBudget c e keyC keyD n : ℝ) / 2 ^ n) +
            (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n))) +
        (savedCoinBudget c e keyC keyD n * savedCoinBudget c e keyC keyD n : ℝ) /
          F.order (description n) := by
    intro n
    obtain ⟨-, hword⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (F.dvsNativeROMScheme n (description n) (width n)) rfl
    rw [hword]
    exact F.eufCma_dvsNative_pointwise_le description machine c e keyC keyD width n
  negligible using hbound

/-! ### 4. Adaptive interactive non-transferability -/

/-- Oracle specification for adaptive ROM designated-verifier distinguishers: `Sum.inl msg`
requests a DVS signature on `msg` and `Sum.inr pt` queries the random oracle on `pt`. -/
abbrev DVSOrROSpec (w : ℕ) : List Bool ⊕ List Bool → Type
  | Sum.inl _ => List Bool
  | Sum.inr _ => BitString w

/-- Combined adaptive signing-and-RO oracle backed by a shared stateful RO handler `reply`. -/
noncomputable def dvsSignOrROOracle {Store : Type} (w : ℕ)
    (reply : List Bool → StateT Store PMF (BitString w))
    (signComp : List Bool → WordOracleComp Unit (List Bool)) :
    (q : List Bool ⊕ List Bool) → StateT Store PMF (DVSOrROSpec w q)
  | Sum.inl msg => ProbOracleComp.runWith
      (fun q st => (reply q.2 st).map (Prod.map List.ofFn id)) (signComp msg)
  | Sum.inr pt => reply pt

/-- **Adaptive interactive non-transferability.** Any distinguisher making at most `Q` adaptive
signing queries (and arbitrarily many adaptive queries to an arbitrary stateful random oracle
`reply`) distinguishes `dvsROMSign` from the designated-verifier simulator `dvsROMSimSign` with
probability advantage at most `6 * Q / 2 ^ n`. -/
theorem advantage_dvsROMSign_simSign_le (n : ℕ) (d : F.Desc) (w Q : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (DVSOrROSpec w) Bool)
    (hQ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) D Q) :
    let pkSWord := F.encode d (skS • F.generator d)
    let pkVWord := F.encode d (skV • F.generator d)
    let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
    let skWord := encDVSSecretKey ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    let realOracle := dvsSignOrROOracle w reply (F.dvsROMSign n d w skWord)
    let simOracle := dvsSignOrROOracle w reply (F.dvsROMSimSign n d w (F.encScalar d skV) pkWord)
    |((ProbOracleComp.runWith realOracle D st₀).map Prod.fst true).toReal -
      ((ProbOracleComp.runWith simOracle D st₀).map Prod.fst true).toReal| ≤
      6 * (Q : ℝ) / 2 ^ n := by
  intro pkSWord pkVWord pkWord skWord realOracle simOracle
  let cost : ℕ ⊕ (List Bool ⊕ List Bool) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))
  have hSimp : ∀ {α β : Type} (p : PMF (α × β)),
      (p.bind fun x => PMF.map (fun x_1 => (x.1, x_1)) (PMF.pure x.2)) = p := by
    intro α β p; simp [PMF.map, PMF.pure_bind, PMF.bind_pure]
  have hsim := OracleComp.closeTo_run_interpret_simulation cost
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) realOracle)
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) simOracle)
    PMF.pure ↑(6 / 2 ^ n : ℝ≥0) ?_ D hQ st₀
  · have hrun : CloseTo (ProbOracleComp.runWith realOracle D st₀)
        (ProbOracleComp.runWith simOracle D st₀) (↑Q * ↑(6 / 2 ^ n : ℝ≥0)) := by
      simpa only [ProbOracleComp.runWith_eq_run_interpret, hSimp, PMF.pure_bind] using hsim
    have hfst := hrun.map Prod.fst
    have hbound : (↑Q : ℝ≥0∞) * ↑(6 / 2 ^ n : ℝ≥0) = ENNReal.ofReal (6 * (Q : ℝ) / 2 ^ n) := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      congr 1; push_cast; ring
    rw [hbound] at hfst
    have h1 := hfst {true}
    have h2 := hfst.symm {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at h1 h2
    have htop : ∀ p : PMF Bool, p true + ENNReal.ofReal (6 * (Q : ℝ) / 2 ^ n) ≠ ⊤ := fun p =>
      ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have hle₁ := ENNReal.toReal_mono (htop _) h1
    have hle₂ := ENNReal.toReal_mono (htop _) h2
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hle₁ hle₂
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rintro (m | (msg | pt)) st
    · dsimp only [cost, Sum.elim_inl, OracleComp.sumHandler]
      rw [hSimp, PMF.pure_bind]
      simp only [Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    · dsimp only [cost, Sum.elim_inr, Sum.elim_inl, OracleComp.sumHandler]
      rw [hSimp, PMF.pure_bind]
      dsimp only [realOracle, simOracle, dvsSignOrROOracle]
      simp only [Nat.cast_one, one_mul]
      exact F.closeTo_runWith_dvsROMSign_dvsROMSimSign n d w skS skV msg reply st
    · dsimp only [cost, Sum.elim_inr, Sum.elim_inr, OracleComp.sumHandler]
      rw [hSimp, PMF.pure_bind]
      dsimp only [realOracle, simOracle, dvsSignOrROOracle]
      simp only [Nat.cast_zero, zero_mul]
      exact CloseTo.refl _

end PrimeOrderGroupFamily

end Crypto

end Cslib
