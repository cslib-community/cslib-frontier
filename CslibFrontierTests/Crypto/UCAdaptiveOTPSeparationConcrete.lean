/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.AmplifiedConcrete

/-!
# Concrete tests for adaptive UC OTP channel separation and `ReceiverAnd`

Instantiated-vs.-assumed breakdown (`policy/review.md`):
- **Instantiated completely concretely (zero computational assumptions):** the prime-order
  Schnorr group `d23` (`p = 23, q = 11, g = 2`) in `schnorrDecodableGroups`, the concrete `11`-call
  full-order write-once separation (`10 / 11` advantage, strictly tightening `1 / 2`), the `4`-call
  `f_auth` vs. `f_smt` separation (`10 / 11` advantage), honest `bhOTPChannel` execution, the
  `0`-error concrete `ReceiverAnd` realizations/strict-PPT `Game.IndistinguishableWithin` bounds
  (`dummyAdversary` on `WordPort.unit`/`WordPort.bool` or `ofDecoder`), and the `4`-query
  advantage-`1` `inOTNoRecvMask` counterexample.
- **Abstractly parameterized:** universal quantification over every unrestricted simulator `S`
  and over arbitrary concrete protocols `π` realizing `fot Bool` in
  `realizesWithin_of_realizesWithin_fot`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private abbrev g23 : schnorrDecodableGroups.Carrier d23 :=
  schnorrDecodableGroups.generator d23

private theorem order_d23 : schnorrDecodableGroups.order d23 = 11 := by
  decide

/-! ### Amplified `11`-call non-erasing adaptive separation on `d23` (`10 / 11 > 1 / 2`) -/

example : (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11).PolyBounded (Polynomial.C 11) :=
  bhWriteOnceSepEnvGen_polyBounded schnorrDecodableGroups constD23 11

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
    (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView)) (κ : ℕ) :
    (10 / 11 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11) κ [] := by
  have h := advantage_bhOTP_withWriteOnce_ge_order schnorrDecodableGroups constD23 S κ []
  dsimp only [constD23] at h
  rw [order_d23, Nat.cast_ofNat] at h
  have heq : (1 : ℝ≥0) - (11 : ℝ≥0)⁻¹ = 10 / 11 :=
    (tsub_eq_iff_eq_add_of_le
      (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)).mpr
      (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  exact heq ▸ h

example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 9 / 10) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_order schnorrDecodableGroups constD23 g
    (fun _ _ _ => 9 / 10) 0 (by
      dsimp only [constD23]; rw [order_d23, Nat.cast_ofNat]
      exact lt_tsub_iff_right.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num))

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
    (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView)) :
    ¬ Game.IndistinguishableWithin
        (bhWriteOnceRealGame schnorrDecodableGroups constD23 [])
        (bhWriteOnceIdealGame schnorrDecodableGroups constD23 S [])
        Game.WithinQueries (fun _ _ => 9 / 10) :=
  not_indistinguishableWithin_bhOTP_withWriteOnce_withinQueries schnorrDecodableGroups constD23 S
    (fun _ _ => 9 / 10) (M := 11) (q := 11) 0 (by decide) (by decide) (by simp [order_d23])
    (lt_tsub_iff_right.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num))

-- Vanishing boundary at `M = 1` vs. reflexive self-emulation of `fsmtGroupAdaptive.withWriteOnce`.
example :
    (1 - (1 : ℝ≥0)⁻¹ = 0) ∧
    AdaptiveEmulatesWithin .adaptive
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      Polynomial.X (fun _ _ _ => 0) :=
  ⟨by rw [← NNReal.coe_inj]; push_cast; norm_num, AdaptiveEmulatesWithin.refl .adaptive _⟩

/-! ### Concrete `4`-call `f_auth` vs. `f_smt` separation and `12`-call honest completeness -/

example : (fauthVsFsmtSepEnv schnorrDecodableGroups constD23 11).PolyBounded (Polynomial.C 4) :=
  fauthVsFsmtSepEnv_polyBounded schnorrDecodableGroups constD23 11

example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        (fauthGroupAdaptive schnorrDecodableGroups constD23)
        (fsmtGroupAdaptive schnorrDecodableGroups constD23)
        g (fun _ _ _ => 9 / 10) :=
  not_adaptiveEmulatesWithin_fauth_fsmt schnorrDecodableGroups constD23 g
    (fun _ _ _ => 9 / 10) (M := 11) 0 (by decide) (by simp [order_d23])
    (lt_tsub_iff_right.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num))

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
    (AdaptiveNetQ 2 SmtInput AuthBackdoor)
    (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool)))) :
    ¬ Game.IndistinguishableWithin
        (fauthGroupRealGame schnorrDecodableGroups constD23 [])
        (fsmtGroupIdealGame schnorrDecodableGroups constD23 S [])
        Game.WithinQueries (fun _ _ => 9 / 10) :=
  not_indistinguishableWithin_fauth_fsmt_withinQueries schnorrDecodableGroups constD23 S
    (fun _ _ => 9 / 10) (M := 11) (q := 4) 0 (by decide) (by decide) (by simp [order_d23])
    (lt_tsub_iff_right.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num))

example (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhHonestEnv schnorrDecodableGroups constD23 (fun _ => g23)) κ z).eval = PMF.pure true :=
  eval_adaptiveExec_bhOTP_honest_complete schnorrDecodableGroups constD23 (fun _ => g23) κ z

/-! ### Concrete `ReceiverAnd` bounds and unmasked-receiver counterexample -/

example :
    EmulatesDummyWithin (compose ReceiverAnd.inOT (fot Bool).toProtocol)
      ReceiverAnd.functionality.toProtocol 1 (fun _ _ => 0) ∧
    EmulatesBlackBoxWithin (compose ReceiverAnd.inOT (fot Bool).toProtocol)
      ReceiverAnd.functionality.toProtocol 1 (fun _ _ _ => 0) :=
  ⟨ReceiverAnd.emulatesDummyWithin_receiverAnd, ReceiverAnd.emulatesBlackBoxWithin_receiverAnd⟩

example {NQ NR : Type} {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (fot Bool) g ε) :
    RealizesWithin (compose ReceiverAnd.inOT π) ReceiverAnd.functionality
      ((compSimPoly 1).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ) :=
  ReceiverAnd.realizesWithin_of_realizesWithin_fot hπ

example (A : Adversary 2 Bool Bool ReceiverAnd.NetQ ReceiverAnd.NetR) (C : Finset (Fin 2))
    (draw : Computational.Sampler) :
    Game.IndistinguishableWithin (ReceiverAnd.receiverAndRealGame A C draw)
      (ReceiverAnd.receiverAndIdealGame (compSim ReceiverAnd.simulator A) C draw)
      Game.WithinQueries (fun _ _ => 0) :=
  ReceiverAnd.receiverAnd_indistinguishableWithin Game.WithinQueries A C draw

example (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
    (RoutedNetR (SFEOutput Bool) OTBackdoorReply))
    (real : WordPort ReceiverAnd.NetQ ReceiverAnd.NetR) (draw : Computational.Sampler)
    (C : Finset (Fin 2)) :
    (compSim ReceiverAnd.simulator (dummyAdversary 2 ReceiverAnd.NetQ ReceiverAnd.NetR)).IsPPT
      ideal real ∧
    Game.IndistinguishableWithin
      (ReceiverAnd.receiverAndRealGame (dummyAdversary 2 ReceiverAnd.NetQ ReceiverAnd.NetR) C draw)
      (ReceiverAnd.receiverAndIdealGame
        (compSim ReceiverAnd.simulator (dummyAdversary 2 ReceiverAnd.NetQ ReceiverAnd.NetR))
        C draw) Game.WithinQueries (fun _ _ => 0) :=
  ReceiverAnd.receiverAnd_ppt_indistinguishableWithin ideal real real Game.WithinQueries
    (Adversary.isPPT_dummyAdversary 2 real) C draw

-- Concrete `4`-query advantage-`1` counterexample when the receiver's local mask is omitted.
example :
    ReceiverAnd.noRecvMaskSepEnv.PolyBounded (Polynomial.C 4) ∧
    (∀ (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
        OTBackdoor OTBackdoorReply ReceiverAnd.NetQ ReceiverAnd.NetR) (κ : ℕ) (z : List Bool),
      advantage (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
        ReceiverAnd.functionality.toProtocol (dummyAdversary 2 _ _) S {0}
        ReceiverAnd.noRecvMaskSepEnv κ z = 1) ∧
    (∀ g : Polynomial ℕ,
      ¬ RealizesWithin (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
        ReceiverAnd.functionality g (fun _ _ _ => 1 / 2)) :=
  ⟨ReceiverAnd.noRecvMaskSepEnv_polyBounded,
   ReceiverAnd.advantage_noRecvMask_eq_one,
   fun g => ReceiverAnd.not_realizesWithin_inOTNoRecvMask g (fun _ _ _ => 1 / 2) 0
     (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)⟩

example (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
    OTBackdoor OTBackdoorReply ReceiverAnd.NetQ ReceiverAnd.NetR) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (exec (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 _ _) {0} Z k []).eval)
        (fun Z k => (exec ReceiverAnd.functionality.toProtocol S {0} Z k []).eval)
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  ReceiverAnd.not_indistinguishableWithin_inOTNoRecvMask S (fun _ _ => 1 / 2) (q := 4) 0
    (by decide) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)

end CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete
