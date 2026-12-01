/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PPT

/-!
# Joint-state signatures emulate multi-session signatures computationally

The joint-state signature protocol `jucSigProtocol m` of [CanettiRabin2003] has the same output
law as the multi-session signature functionality `fsig.multiSession (Fin m)` run with the
simulator `jucSigSim m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean`). This module adds the
strict polynomial-time side and states the result as `Computational.EmulatesOn`, the computational
notion of emulation of this library. There is no hardness assumption: the two experiments are
identically distributed.

For the dummy adversary the simulator is `jucSigSim m` itself, with the certificate
`jucSigSimCertificate`. For another adversary `A` the simulator is `compSim (jucSigSim m) A`, and
it has to be strict polynomial time as well. This does not follow from the certificates of `A`
and of `jucSigSim m` alone. A certificate bounds the growth of the state word in one activation
by an additive term, which may depend on the reply bound: the replies that a machine reads from
its network are cut at that bound. Inside `compSim (jucSigSim m) A` the replies of `jucSigSim m`
reach `A` uncut, and `jucSigSim m` stores what `A` sends and repeats stored words in its replies.

For example (an informal remark; nothing about this adversary is proved here), let the signer be
corrupted and a key be registered. In one activation `A` can deliver a signature for the pending
signing request, send its whole state `s` to the shared copy as the next signing request, read
`s` back with the backdoor poll for that request, and append the reply to its state. Read through
the cut, the reply adds a number of bits that the reply bound limits. Inside the composed
simulator the reply is `s` in full, and the state doubles in every activation.

`JucSigAdversaryAdmissible` is a condition on `A` alone that excludes this: the growth bound of
some certificate of `A` does not depend on the reply bound, and what `A` sends in one activation
is polynomial in the security parameter and in the request that it received. The dummy adversary
satisfies it. Removing the restriction to admissible adversaries is tracked in #5293. As the
example indicates, the growth bound of a certificate, which is additive per activation, is not
kept when an adversary is composed with a simulator that returns stored words uncut, so some
condition of this kind is needed as long as certificates have this form.

The model is that of the library: a fixed number `m ≥ 1` of sessions, static corruption and
pulled messages (#8377), and polynomial time on word interfaces (#5293), not on the interactive
Turing machines of [Canetti2020], Section 3.2.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JucSigAdversaryAdmissible`: the condition on adversaries.
* `Cslib.Crypto.Protocols.UC.jucSigSource`, `Cslib.Crypto.Protocols.UC.jucSigTarget`: the classes
  of adversaries and of simulators on the two sides.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSigAdversaryAdmissible_dummy`: the dummy adversary is admissible.
* `Cslib.Crypto.Protocols.UC.jucSig_dummy_witness`: the dummy adversary is simulated by
  `jucSigSim m` itself.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_jucSigSim`: the composed simulator of an admissible
  adversary is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSig_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.jucSig_emulatesOn_admissible`: the protocol emulates the
  multi-session functionality on admissible adversaries.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Admissible adversaries -/

/-- Library definition (no cited definition): the adversaries against the joint-state signature
protocol for which this module certifies the composed simulator `compSim (jucSigSim m) A`. The
condition speaks about `A` alone. It is needed because `jucSigSim m` stores what `A` sends and
repeats stored words in its replies: an adversary that sends its whole state and stores the reply
doubles the joint state in every activation. -/
structure JucSigAdversaryAdmissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R) :
    Prop where
  /-- Some strict polynomial-time certificate of `A` has a growth bound that does not increase
  when the reply bound of the parameter changes: the state of `A` does not grow with the length
  of the replies that it reads. -/
  steady : ∃ a : PPTCertificate A (WordInterface.net (jucRealNetPort m))
      (WordInterface.net control), ∀ (p : PPTParam 2) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w
  /-- In one activation, from every state, the network requests that `A` sends have total length
  (counting one more per request) at most a polynomial of the security parameter and of the
  length of the request that `A` received. -/
  sends : ∃ c k : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 2)) (q : Q) (s : (A κ C).State),
      OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort m)).requestCost
        (((A κ C).handle q).run s) (c * (κ + (control.query q).length + 1) ^ k)

/-- Library infrastructure (no cited result): the dummy adversary is admissible. It keeps no
state, and in an activation it sends exactly the request that it received. -/
theorem jucSigAdversaryAdmissible_dummy (m : ℕ) [NeZero m] :
    JucSigAdversaryAdmissible m (jucRealNetPort m)
      (dummyAdversary 2 (JucRoutedQ m) JucRoutedR) where
  steady := by
    obtain ⟨a⟩ := Adversary.isPPT_dummyAdversary 2 (jucRealNetPort m)
    exact a.exists_steady_of_subsingleton fun _ _ => (inferInstance : Subsingleton PUnit)
  sends := ⟨1, 1, fun κ C q s => by
    have h : OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort m)).requestCost
        (((dummyAdversary 2 (JucRoutedQ m) JucRoutedR κ C).handle q).run s)
        (((jucRealNetPort m).query q).length + 1 + 0) :=
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q))
        fun a => OracleComp.IsCostBounded.pure (a, s) 0
    refine h.mono ?_
    rw [Nat.pow_one]
    omega⟩

/-- Library infrastructure (no cited result): for an admissible adversary `A`, the composed
simulator `compSim (jucSigSim m) A` is strict polynomial time in the word model of this library.
The proof combines the certificate of `A` whose growth bound ignores the reply bound, the bound
on what `A` sends, and `jucSigSim_activation_le`: the joint state then grows by a polynomial of
the parameter and of the request in every activation. -/
theorem isPPT_compSim_jucSigSim (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : JucSigAdversaryAdmissible m control A) :
    (compSim (jucSigSim m) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, c, k, hsends⟩ := hA
  obtain ⟨K, hK, hstep⟩ := jucSigSim_activation_le m
  have hsec : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (control.query (control.queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary :=
    (ComputableInPolyTime.length_bits).comp
      (control.queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))
  have clock : ComputableInPolyTime (fun l : ℕ => c * (l + 1) ^ k) encUnary encUnary := by
    fun_prop
  exact a.isPPT_comp_of_steady (jucSigSimCertificate m) hsteady
    (fun p w => c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k)
    (clock.comp (hsec.unary_add' hlen))
    (fun p req s => hsends p.secParam p.corrupted (control.queryDecoder.decode req.2) s)
    K hK hstep

/-! ### The emulation statements -/

/-- Library definition (no cited definition): the class of adversaries on the side of the
joint-state signature protocol. An adversary is strict polynomial time over the network port
`jucRealNetPort m` and admissible (`JucSigAdversaryAdmissible`); an environment is any strict
polynomial-time environment. -/
@[expose] def jucSigSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R where
  network := jucRealNetPort m
  adversary A := JucSigAdversaryAdmissible m control A
  tester _ _ _ := True

/-- Library definition (no cited definition): the class of simulators on the side of the
multi-session signature functionality. A simulator is strict polynomial time over the network
port `jucIdealNetPort m`; nothing else is asked of it or of the environment. -/
@[expose] def jucSigTarget (m : ℕ) [NeZero m] (Q R : Type) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R where
  network := jucIdealNetPort m
  adversary _ := True
  tester _ _ _ := True

/-- Library construction (not the cited theorem, which is stated in another model): the simulator
`jucSigSim m` itself is a witness that the joint-state signature protocol `jucSigProtocol m`
emulates the multi-session signature functionality against the dummy adversary, at the control
port `jucRealNetPort m`, for every strict polynomial-time environment. There is no assumption:
the simulator is strict polynomial time (`isPPT_jucSigSim`) and the two executions have the same
output law (`eval_exec_jucSig_eq`). After the joint-state theorem for signatures of
[CanettiRabin2003], in the model of this library (#8377, #5293). -/
theorem jucSig_dummy_witness (m : ℕ) [NeZero m] :
    Computational.Witness (jucPartyPort m) (jucRealNetPort m)
      (jucSigSource m (jucRealNetPort m)) (jucSigTarget m _ _)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigSim m) where
  eligible := ⟨isPPT_jucSigSim m, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := Computational.Close.of_eval_eq fun κ z => eval_exec_jucSig_eq m C Z κ z

/-- Library construction (not the cited theorem, which is stated in another model): for an
adversary `A` that is strict polynomial time and admissible, the composed simulator
`compSim (jucSigSim m) A` is a witness that `jucSigProtocol m` emulates the multi-session
signature functionality against `A`, for every strict polynomial-time environment. There is no
hardness assumption: the composed simulator is strict polynomial time
(`isPPT_compSim_jucSigSim`) and the two executions have the same output law (`jucSig_close`). -/
theorem jucSig_admissible_witness (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : (jucSigSource m control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control (jucSigSource m control) (jucSigTarget m Q R)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol A
      (compSim (jucSigSim m) A) where
  eligible := ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := jucSig_close m A C Z

/-- Library construction (not the cited theorem, which is stated in another model): the
joint-state signature protocol `jucSigProtocol m` emulates the multi-session signature
functionality `fsig.multiSession (Fin m)` computationally, from the class `jucSigSource m control`
of strict polynomial-time admissible adversaries to the class `jucSigTarget m Q R` of strict
polynomial-time simulators, for every number `m ≥ 1` of sessions and every control port. No
hardness assumption is used. This is the joint-state theorem for signatures of [CanettiRabin2003]
in the model of this library: a fixed number of sessions, static corruption, pulled messages and
polynomial time on word interfaces (#8377, #5293). The restriction to admissible adversaries is
a limitation of this statement, not of the cited theorem. Removing it is tracked in #5293: the
growth bound of a certificate is additive per activation, and the module docstring describes,
informally, an adversary whose composed simulator does not keep such a bound. -/
theorem jucSig_emulatesOn_admissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control (jucSigSource m control)
      (jucSigTarget m Q R) (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨_, jucSig_admissible_witness m control A hA⟩

end Cslib.Crypto.Protocols.UC
