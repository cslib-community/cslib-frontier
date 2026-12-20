-- upstream: local-only (tests)

module

import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime

/-! Cross-area stress test: Crypto primitives → UC concrete security/composition → PPT/PolyTime. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.CryptoUCToPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

theorem ae_concreteWitness_with_ppt_sim {Q R : Type} (E : SymmetricCipher)
    (control : WordPort Q R) {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin (fun adv n => ProbComp.eval (E.aeRealGame adv n))
      (fun adv n => ProbComp.eval (E.aeIdealGame adv n)) (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (hA : A.IsPPT aeRealNetPort control) :
    let p : ConcreteProfile 2 AEInput AEOutput AENetQ AENetR Q R ℕ :=
      ⟨fun B => B.IsPPT aeRealNetPort control,
        fun κ q B C Z draw => AEUCQueryWithin B C κ q (Z, draw)⟩
    let t : ConcreteProfile 2 AEInput AEOutput AEBackQ AEBackR Q R ℕ :=
      ⟨fun S => S.IsPPT aeIdealNetPort control, fun _ _ _ _ _ _ => True⟩
    (aeProtocol E).IsPPT aePartyPort aeNetPort ∧
      ConcreteWitness p t (aeProtocol E) faeFixedLen.toProtocol A (compSim (aeSim E) A)
        (fun _ q => q) (fun κ q => εQ κ q + 0) := by
  intro p t
  have hsim : t.adversary (compSim (aeSim E) A) := compSim_aeSim_isPPT E control A hA
  have hw : ConcreteWitness p t (aeProtocol E) faeFixedLen.toProtocol A (compSim (aeSim E) A)
      (fun _ q => q) εQ := by
    refine ⟨hsim, fun _ _ _ _ _ _ => trivial, fun κ q C Z draw h => ?_⟩
    have hInd := uc_ae_indistinguishableWithin_of_queryWithin hAE A C κ q (Z, draw) h
    by_cases hC : C = ∅
    · simpa only [hC, ↓reduceIte] using hInd
    · refine hInd.trans ?_
      simp only [hC, ↓reduceIte]
      exact zero_le
  exact ⟨aeProtocol_isPPT E, hw.trans (ConcreteWitness.refl hsim)⟩

theorem prf_etm_uc_emulates_and_isPPT {Q R : Type} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) (control : WordPort Q R) :
    let E := prfEncryptThenMAC family hprf.polyTime hprf.length_eq
    EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
        (aeProtocol E) faeFixedLen.toProtocol ∧
      (aeProtocol E).IsPPT aePartyPort aeNetPort ∧
      (dummyAdversary 2 _ _).IsPPT aeRealNetPort aeRealNetPort :=
  ⟨emulatesOn_prfEncryptThenMAC hprf control, aeProtocol_isPPT _,
    Adversary.isPPT_dummyAdversary 2 aeRealNetPort⟩

example :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => PadScheme.xor.mask x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits ∧
      Game.advantage
        (ucGame (compose (orRepeatHybrid 2) (bernStepProto 10)) (dummyAdversary 1 _ _)
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (compose (orRepeatHybrid 2) falseStepProto)
          (compSim (hybridSim (dummyAdversary 1 _ _)) (dummyAdversary 1 _ _))
          ⟨∅, askOnceEnv, []⟩ 0) < 1 := by
  have hdum : ∀ (NetQ NetR : Type) κ C, (dummyAdversary 1 NetQ NetR κ C).IsBounded 1 :=
    fun _ _ _ _ => ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1),
      fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩
  have hcomp := (compose_indistinguishableWithin (orRepeatHybrid_isBounded 2) (hdum _ _)
    (bernStepProto_dummy_indistinguishableWithin 10) (dummyAdversary 1 _ _) (hdum _ _)).2
    0 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls 0)
  exact ⟨xorPad_efficient.mask_poly, hcomp.trans_lt (by norm_num [ucAbsorbBound])⟩

end CslibFrontierTests.Integration.CryptoUCToPPT
