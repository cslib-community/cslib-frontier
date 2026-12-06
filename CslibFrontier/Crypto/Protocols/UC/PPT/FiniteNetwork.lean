/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-! # Strict-PPT certificates for finite-state network handlers

The initial state and transition table are independent of the security parameter. The
transition program may use the adversarial network. A word-level certificate for each
lowered transition therefore suffices by finite dispatch on the coalition, request and
decoded state. This construction is used by the coin-tossing and receiver-output AND simulators.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Lift certificates for individual finite-state transitions to the actual encoded network
machine, including decoding arbitrary words, the imported-reply prefix bound and state growth. -/
@[expose] def PPTCertificate.ofFiniteNetwork {n : ℕ} {State AQ AR NQ NR : Type}
    [Finite State] [Finite AQ]
    (initial : State) (step : Finset (Fin n) → AQ → State →
      ProbOracleComp (netSpec NQ NR) (AR × State))
    (ideal : WordPort NQ NR) (real : WordPort AQ AR)
    (enc : State ↪ List Bool) (decoder : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply enc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (step C q s))) :
    PPTCertificate (n := n) (fun _ C => { State := State, init := pure initial, handle := step C })
      (WordInterface.net ideal) (WordInterface.net real) where
  codec _ _ := ⟨enc, decoder.decode, decoder.decode_enc⟩
  init := (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (enc initial)).isPPTOn
  normalize := by
    exact decoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam n) encBits)
  handle := by
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    let tag : Call → Finset (Fin n) × AQ × State :=
      fun x => (x.1.corrupted, real.queryDecoder.decode x.2.1.2, decoder.decode x.2.2)
    have hc : ComputableInPolyTime (fun x : Call => x.1.corrupted) encCall
        (encFinite (Finset (Fin n))) := by unfold Call encCall encHandlerCall; fun_prop
    have hq : ComputableInPolyTime (fun x : Call => real.queryDecoder.decode x.2.1.2)
        encCall real.query := real.queryDecoder.computableInPolyTime.comp
          (by unfold Call encCall encHandlerCall; fun_prop)
    have hs : ComputableInPolyTime (fun x : Call => decoder.decode x.2.2) encCall enc :=
      decoder.computableInPolyTime.comp (by unfold Call encCall encHandlerCall; fun_prop)
    have hl : ComputableInPolyTime (fun x : Call => x.1.replyBound) encCall encUnary := by
      unfold Call encCall encHandlerCall; fun_prop
    have post := (ComputableInPolyTime.fst real.reply enc).encoding_comp.prod
      (ComputableInPolyTime.snd real.reply enc).encoding_comp
    let branch : Finset (Fin n) × AQ × State → Call → WordOracleComp Unit (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x => (fun r : AR × State => (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) x.1.replyBound (step C q s)
    have hcases := IsOraclePPTOn.finite_cases
      (tagEncoding := encProd (encFinite (Finset (Fin n))) (encProd real.query enc))
      (tag := tag) (branch := branch) (hc.prod (hq.prod hs))
      (fun ⟨C, q, s⟩ => ((lower C q s).map post).preprocess hl)
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

end Cslib.Crypto.Protocols.UC
