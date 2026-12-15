/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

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
    have _ := decoder.computableInPolyTime
    polytime
  handle := by
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    have _ := real.queryDecoder.computableInPolyTime
    have _ := decoder.computableInPolyTime
    let tag : Call → Finset (Fin n) × AQ × State :=
      fun x => (x.1.corrupted, real.queryDecoder.decode x.2.1.2, decoder.decode x.2.2)
    let branch : Finset (Fin n) × AQ × State → Call → FunctionOracleComp Unit
        (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x => (fun r : AR × State => (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) x.1.replyBound (step C q s)
    have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases
        (tagEncoding := encProd (encFinite (Finset (Fin n))) (encProd real.query enc))
        (tag := tag) (branch := branch) (by polytime [encCall, encHandlerCall, tag])
        (fun ⟨C, q, s⟩ =>
          ((lower C q s).map (f := fun r : AR × State => (real.reply r.1, enc r.2))
            (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
              fun _ => rfl)).preprocess
            (input := encCall) (prepare := fun x => x.1.replyBound)
            (by polytime [encCall, encHandlerCall]))
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

end Cslib.Crypto.Protocols.UC
