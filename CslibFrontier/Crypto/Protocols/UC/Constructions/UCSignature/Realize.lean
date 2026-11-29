/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison

/-!
# The signature protocol realizes the signature functionality

Let `S` be a signature scheme over bit strings that is existentially unforgeable under
chosen-message attack (`Cslib.Crypto.WordSignatureScheme.EUFCMA`). Then the signature protocol
`sigProtocol S` emulates the signature functionality `fsig`, in the computational sense of
`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`, with the simulator `sigSim S` composed with
the adversary. Unforgeability is the only assumption on `S`.

This is the direction from unforgeability to realization of the equivalence between the
signature functionality and unforgeability under chosen-message attack (Canetti 2004, August 15
revision, Sections 2.2 and 2.3, Theorem 2), stated for the execution model of this library:
two parties, static corruption, strict polynomial time on words. It is a construction of this
library and is not presented as the cited theorem in its original model.

## Main results

* `Cslib.Crypto.Protocols.UC.sig_witness`: for every eligible adversary `A`, the adversary
  `compSim (sigSim S) A` is a witness of the emulation.
* `Cslib.Crypto.Protocols.UC.sig_emulatesOn`: `sigProtocol S` emulates `fsig.toProtocol` from
  the profile `sigSource S ctl` to the profile `sigTarget Q R`.
* `Cslib.Crypto.Protocols.UC.sig_dummy_witness`: for the dummy adversary, the simulator `sigSim S`
  itself is a witness.

## The proof

When the signer is corrupted, the two executions have the same output distribution
(`eval_exec_sigProtocol_of_mem`). Otherwise the distinguishing advantage of an environment is at
most the success probability of the forger `ucForger` (`advantage_sigProtocol_le_eufCma`). That
forger wins exactly as often as `sigCutForger` (`eval_eufCmaGame_sigCutForger`), which is strict
polynomial time (`isOraclePPT_sigCutForger`), so the advantage is negligible by unforgeability.

## Where `SigReplyFit` enters

A test accepted by `sigSource` carries `SigReplyFit`: a polynomial-time computable cap on the
encoded replies that the corruption-routed signature protocol gives to the environment that runs
the adversary internally. The cap is used twice. It is the cut and the cap of `sigCutForger`,
which makes that forger strict polynomial time whatever the length of the signatures of `S`. And
it is the hypothesis under which the two forgers win equally often. The condition is on `S` and
the environment together and is part of the profile; the theorems assume nothing about `S`
beyond unforgeability.

## Scope

The converse, from the emulation statement to unforgeability, is not proved here. It is a
separate pull request; see #6043, #5293 and #8377.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), August 15 revision, Sections 2.2 and 2.3,
  Theorem 2: a signature scheme realizes the signature functionality if and only if it is
  existentially unforgeable under chosen-message attack.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- The executions of the signature protocol with an adversary `A` and of `fsig` with the
simulator composed with `A` are close, for an environment whose form with `A` run internally is
strict polynomial time and has capped protocol replies. With a corrupted signer the two
executions have the same output distribution. Otherwise the advantage is at most the success
probability of `ucForger`, which is that of the strict polynomial-time forger `sigCutForger`
at the cap. -/
private theorem sig_close (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT sigPartyPort sigRealNetPort)
    (hfit : SigReplyFit S C (absorbAdversary C A Z)) :
    Computational.Close (exec (sigProtocol S) A C Z)
      (exec fsig.toProtocol (compSim (sigSim S) A) C Z) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact Computational.Close.of_eval_eq (eval_exec_sigProtocol_of_mem S A h0 Z)
  · obtain ⟨cap, hcap, fit⟩ := hfit
    intro draw hdraw
    refine negligible_of_le
      (hS.negligible _ (isOraclePPT_sigCutForger S C hZ hdraw hcap hcap)) fun κ => ?_
    exact (advantage_sigProtocol_le_eufCma S A h0 Z draw κ).trans
      (le_of_eq (congrArg Game.succProbability
        (eval_eufCmaGame_sigCutForger S C _ draw cap fit κ)))

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack and an
adversary `A` that is eligible for the profile `sigSource S ctl`, the simulator `sigSim S`
composed with `A` is a witness that `sigProtocol S` emulates `fsig.toProtocol`. It is eligible
for `sigTarget Q R`, every accepted test of `A` is an accepted test of it, and on every accepted
test the two executions are computationally close. Unforgeability is the only assumption on `S`.

This is the direction from unforgeability to realization of Theorem 2 of Canetti (2004), August
15 revision, in the execution model of this library. The cap on protocol replies that an accepted
test carries (`SigReplyFit`) is the cut and the cap of the strict polynomial-time forger. -/
theorem sig_witness (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (hA : (sigSource S ctl).Eligible ctl A) :
    Computational.Witness sigPartyPort ctl (sigSource S ctl) (sigTarget Q R)
      (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) where
  eligible := ⟨compSim_sigSim_isPPT S hA.1, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := by
    obtain ⟨hZ, ⟨L, hL, fitA⟩, hfit⟩ := h
    exact sig_close S hS A C Z
      (hZ.link_of_reachable (hA.1.liftAdversary (party := sigPartyPort)) C L hL fitA) hfit

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack, the signature
protocol `sigProtocol S` emulates the signature functionality `fsig.toProtocol`, from the profile
`sigSource S ctl` to the profile `sigTarget Q R`, at every control port `ctl`. Every eligible
adversary has a simulator, namely `sigSim S` composed with it (`sig_witness`). Unforgeability is
the only assumption on `S`. The converse is not proved here (#6043, #5293, #8377). -/
theorem sig_emulatesOn (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl (sigSource S ctl) (sigTarget Q R)
      (sigProtocol S) fsig.toProtocol :=
  fun A hA => ⟨_, sig_witness S hS ctl A hA⟩

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack, the simulator
`sigSim S` itself is a witness that `sigProtocol S` emulates `fsig.toProtocol` against the dummy
adversary, at the control port `sigRealNetPort`. The environment of an accepted test is strict
polynomial time and its protocol replies are capped (`SigReplyFit`). Unforgeability is the only
assumption on `S`. -/
theorem sig_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Computational.Witness sigPartyPort sigRealNetPort (sigSource S sigRealNetPort)
      (sigTarget _ _) (sigProtocol S) fsig.toProtocol (dummyAdversary 2 _ _) (sigSim S) where
  eligible := ⟨⟨sigSimCertificate S⟩, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := by
    obtain ⟨hZ, -, hfit⟩ := h
    have hexec : exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) C Z =
        exec fsig.toProtocol (sigSim S) C Z := by
      funext κ z
      rw [exec_compSim, absorbAdversary_dummy]
    have hclose := sig_close S hS (dummyAdversary 2 _ _) C Z
      (by simpa only [absorbAdversary_dummy] using hZ)
      (by simpa only [absorbAdversary_dummy] using hfit)
    rwa [hexec] at hclose


end Cslib.Crypto.Protocols.UC
