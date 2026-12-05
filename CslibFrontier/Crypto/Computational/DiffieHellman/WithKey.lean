/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime

/-!
# Group parameters with an attached public key

A scheme over a prime-order group may also publish a key for another component. Cramer and Shoup
draw the key of their hash function at key generation and put it in the public key
([CramerShoup2003], Section 6.1, Figure 1). `F.withKey` is the group family `F` with a word `k`
attached to every group description: its parameters are pairs `(d, k)`, and the group, order,
generator and operations at `(d, k)` are those of `F` at `d`. A component keyed by `k`, such as a
hash function, can then take the pair `(d, k)` as its public system parameter, and its security
notion is stated for the setup `withKeySetup setup keyLen`, which draws `d ← setup n` and an
independent uniform `keyLen n`-bit key.

DDH ignores the key. `DDH.withKey` derives DDH for `F.withKey` under `withKeySetup setup keyLen`
from DDH for `F` under `setup`. The reduction `ddhSampleKey` draws the key itself, and
`isPPT_ddhSampleKey` certifies it.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.withKey`: the family with a public word attached to each
  group description.
* `Cslib.Crypto.PrimeOrderGroupFamily.withKeySetup`: a setup law followed by a uniform key.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKey`: the DDH reduction that samples the key.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhSampleKey`: the reduction is PPT.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhRealGame_ddhSampleKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhRandomGame_ddhSampleKey`: it plays the DDH games of
  `F.withKey` exactly.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.withKey`: DDH for `F` gives DDH for `F.withKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHProfile`: concrete step-profile predicate on DDH
  distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhWithKey_of_ddhWithin`: finite conditional concrete DDH
  transfer from `F` to `F.withKey`.

## References

* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 6.1, Figure 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- The family `F` with a public word `k` attached to every group description. Its parameters
are pairs `(d, k)`; the group, its order, generator, encoding and operations at `(d, k)` are those
of `F` at `d`, and the parameters are encoded as `encProd F.encDesc encBits`. -/
abbrev withKey : PrimeOrderGroupFamily where
  Desc := F.Desc × List Bool
  encDesc := encProd F.encDesc encBits
  order p := F.order p.1
  prime_order p := F.prime_order p.1
  Carrier p := F.Carrier p.1
  addCommGroup p := F.addCommGroup p.1
  module p := F.module p.1
  generator p := F.generator p.1
  card_carrier p := F.card_carrier p.1
  generator_ne_zero p := F.generator_ne_zero p.1
  encode p := F.encode p.1
  encode_injective p := F.encode_injective p.1
  add := fun ((d, _), xy) => F.add (d, xy)
  add_encode p := F.add_encode p.1
  smul := fun ((d, _), ax) => F.smul (d, ax)
  smul_encode p := F.smul_encode p.1
  computableInPolyTime_order :=
    F.computableInPolyTime_order.comp (ComputableInPolyTime.fst F.encDesc encBits)
  computableInPolyTime_generator :=
    F.computableInPolyTime_generator.comp (ComputableInPolyTime.fst F.encDesc encBits)
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd (encProd F.encDesc encBits) (encProd encBits encBits))
    exact F.computableInPolyTime_add.comp (hp.fst'.fst'.prod hp.snd')
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd (encProd F.encDesc encBits) (encProd encNat encBits))
    exact F.computableInPolyTime_smul.comp (hp.fst'.fst'.prod hp.snd')

/-- Draw group parameters `d ← setup n`, then an independent uniform `keyLen n`-bit key `k`, and
return `(d, k)`. -/
@[expose] noncomputable def withKeySetup (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ) (n : ℕ) :
    PMF F.withKey.Desc :=
  (setup n).bind fun d => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun k => (d, k)

/-- A key in the support of `withKeySetup setup keyLen n` has length `keyLen n`, and its group
parameters are in the support of `setup n`. -/
theorem mem_support_withKeySetup {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ} {n : ℕ}
    {d : F.Desc} {k : List Bool} (h : (d, k) ∈ (F.withKeySetup setup keyLen n).support) :
    d ∈ (setup n).support ∧ k.length = keyLen n := by
  simp only [withKeySetup, BitString.eval_sampleList, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨_, hd, _, hk, rfl, rfl⟩ := h
  exact ⟨hd, BitString.length_of_mem_support_uniformList hk⟩

/-- **DDH reduction that samples the key**: given a DDH distinguisher for `F.withKey`, draw a
uniform `keyLen n`-bit key `k` and run it on the group parameters `(d, k)`. -/
noncomputable def ddhSampleKey (keyLen : ℕ → ℕ) (distinguisher : F.withKey.DDHDistinguisher) :
    F.DDHDistinguisher :=
  fun n d u v w => do
    let k ← BitString.sampleList (keyLen n)
    distinguisher n (d, k) u v w

variable {F} in
/-- `ddhSampleKey` is uniform strict PPT when the distinguisher is and `keyLen` is computable in
polynomial time on unary numbers. -/
theorem isPPT_ddhSampleKey {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {distinguisher : F.withKey.DDHDistinguisher} (hD : distinguisher.IsPPT) :
    (F.ddhSampleKey keyLen distinguisher).IsPPT := by
  refine (hkeyLen.comp (by fun_prop)).sampleList.bind_with ?_
  apply hD.comp (F := F.withKey) <;> fun_prop

/-- In the real DDH game, `ddhSampleKey` plays the real DDH game of `F.withKey` under
`withKeySetup`. -/
theorem ddhRealGame_ddhSampleKey (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (distinguisher : F.withKey.DDHDistinguisher) (n : ℕ) :
    F.ddhRealGame setup (F.ddhSampleKey keyLen distinguisher) n =
      F.withKey.ddhRealGame (F.withKeySetup setup keyLen) distinguisher n := by
  simp only [ddhRealGame, withKeySetup, Game.withSetup, PMF.bind_bind, ddhRealExperiment,
    ddhSampleKey, ProbComp.eval_bind, PMF.bind_map]
  pmf_swap

/-- In the random DDH game, `ddhSampleKey` plays the random DDH game of `F.withKey` under
`withKeySetup`. -/
theorem ddhRandomGame_ddhSampleKey (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (distinguisher : F.withKey.DDHDistinguisher) (n : ℕ) :
    F.ddhRandomGame setup (F.ddhSampleKey keyLen distinguisher) n =
      F.withKey.ddhRandomGame (F.withKeySetup setup keyLen) distinguisher n := by
  simp only [ddhRandomGame, withKeySetup, Game.withSetup, PMF.bind_bind, ddhRandomExperiment,
    ddhSampleKey, ProbComp.eval_bind, PMF.bind_map]
  pmf_swap

/-- **DDH ignores an attached key**: DDH for `F` under `setup` gives DDH for `F.withKey` under
`withKeySetup setup keyLen`, through the explicit reduction `ddhSampleKey` and its certificate
`isPPT_ddhSampleKey`. -/
theorem DDH.withKey {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    F.withKey.DDH (F.withKeySetup setup keyLen) := by
  intro distinguisher hD
  have h := hDDH _ (isPPT_ddhSampleKey hkeyLen hD)
  simpa only [ddhRealGame_ddhSampleKey, ddhRandomGame_ddhSampleKey] using h

/-- A DDH distinguisher runs within the step profile `T` of its encoded input `F.encDDHInput`.
Because `WithinStepProfile` bounds halting transitions without bounding finite-control size
(`#5285`, `#11120`), this predicate is used only for finite conditional transfers rather than
asymptotic recovery. -/
abbrev WithinDDHProfile (F : PrimeOrderGroupFamily) (n : ℕ) (T : ℕ → ℕ)
    (distinguisher : F.DDHDistinguisher) : Prop :=
  WithinStepProfile F.encDDHInput encBool n T fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- **Finite conditional base-to-keyed concrete DDH transfer.** If every DDH distinguisher for `F`
under `setup` running within step profile `T'` has advantage at most `εD n T'`, and `keyLen` is
computable in polynomial time, then there exist glue constants `(c, d)` (depending only on `F` and
`keyLen`) such that every keyed DDH distinguisher for `F.withKey` under `withKeySetup setup keyLen`
running within step profile `T` has advantage at most
`εD n (seqTime (gluePoly c d) (stepEnvelope T))`. -/
theorem ddhWithKey_of_ddhWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {εD : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHProfile εD) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup setup keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup setup keyLen))
      F.withKey.WithinDDHProfile
      fun n T => εD n (seqTime (gluePoly c d) (stepEnvelope T)) := by
  let prep : F.DDHInput → ProbComp F.withKey.DDHInput := fun x =>
    (fun k => (⟨⟨x.secParam, (x.groupParameters, k),
      x.leftPublic, x.rightPublic⟩, x.candidateShared⟩ : F.withKey.DDHInput)) <$>
      BitString.sampleList (keyLen x.secParam)
  have hprepPPT : IsPPTOn F.encDDHInput F.withKey.encDDHInput prep := by
    refine (hkeyLen.comp (by fun_prop)).sampleList.map_with ?_
    exact F.withKey.encDDHInput_mk_polyTime (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨T₀, hT₀, hcomp₀⟩ := exists_withinStepProfile_of_isPPTOn hprepPPT
  obtain ⟨c, d, -, -, hle⟩ := exists_le_gluePoly hT₀
  refine ⟨c, d, fun n T distinguisher hD => ?_⟩
  rw [← F.ddhRealGame_ddhSampleKey setup keyLen distinguisher n,
    ← F.ddhRandomGame_ddhSampleKey setup keyLen distinguisher n]
  refine hDDH n _ _ ?_
  have htime : ComputesInTimeOn F.encDDHInput encBool
      (fun x => seqTime (gluePoly c d) (stepEnvelope T) (F.encDDHInput x).length)
      (fun x => prep x >>= fun y =>
        distinguisher y.secParam y.groupParameters y.leftPublic y.rightPublic y.candidateShared) :=
    ComputesInTimeOn.bind_seqTime (stepEnvelope_mono T)
      ((hcomp₀ n).mono fun x => hle _)
      (hD.mono fun y => le_stepEnvelope T le_rfl)
  exact htime.congr fun x => by
    simp only [prep, ddhSampleKey, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
    rfl

end Cslib.Crypto.PrimeOrderGroupFamily
