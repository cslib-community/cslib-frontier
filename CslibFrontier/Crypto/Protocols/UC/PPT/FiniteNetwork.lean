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
import CslibFrontier.Tactic.RealizePPT

/-! # Strict-PPT certificates for finite-state network handlers

The initial state and transition table are independent of the security parameter. The
transition program may use the adversarial network. A word-level certificate for each
lowered transition therefore suffices by finite dispatch on the coalition, request and
decoded state. This construction is used by the coin-tossing and receiver-output AND simulators.

Also provides the generic finite-state word codec `finiteWordCodec` for any `[Finite S]
[Nonempty S]` type over `encFinite S`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.finiteWordCodec`: canonical `WordCodec S` over `encFinite S`.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofFiniteNetwork`: finite-state network certificate.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_finiteWordCodec_decode`: polynomial-time decoding into
  `encFinite S`.
* `Cslib.Crypto.Protocols.UC.computable_finiteWordCodec_normalize`: polynomial-time state-word
  normalization under `finiteWordCodec S`.
* `Cslib.Crypto.Protocols.UC.finiteWordCodec_enc`: `(finiteWordCodec S).enc = encFinite S`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Canonical `WordCodec` for any finite nonempty state type `S` using `encFinite S`. -/
noncomputable def finiteWordCodec (S : Type) [Finite S] [Nonempty S] : WordCodec S where
  enc := encFinite S
  decode w :=
    let _ := Fintype.ofFinite S
    if h : w.length < Fintype.card S then (Fintype.equivFin S).symm ⟨w.length, h⟩
    else Classical.arbitrary S
  decode_enc s := by
    let _ := Fintype.ofFinite S
    simp [encFinite]

private theorem encFinite_finiteWordCodec_decode (S : Type) [Finite S] [Nonempty S]
    (w : List Bool) :
    let _ := Fintype.ofFinite S
    encFinite S ((finiteWordCodec S).decode w) =
      if w.length < Fintype.card S then encUnary w.length
      else encFinite S (Classical.arbitrary S) := by
  let _ := Fintype.ofFinite S
  dsimp only [finiteWordCodec]
  split_ifs <;> simp [encFinite]

/-- Decoding into a finite nonempty state type via `finiteWordCodec` is computable in polynomial
time from `encBits` to `encFinite S`. -/
theorem computable_finiteWordCodec_decode (S : Type) [Finite S] [Nonempty S] :
    ComputableInPolyTime (finiteWordCodec S).decode encBits (encFinite S) := by
  let _ := Fintype.ofFinite S
  have hcomp : ComputableInPolyTime
      (fun w : List Bool =>
        if w.length < Fintype.card S then encUnary w.length
        else encFinite S (Classical.arbitrary S))
      encBits encBits := by
    have hlen : ComputableInPolyTime List.length encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hlt : ComputableInPolyTime (fun w : List Bool => decide (w.length < Fintype.card S))
        encBits encBool := by realize_ppt
    exact ComputableInPolyTime.ite_decide hlt hlen.encoding_comp (ComputableInPolyTime.const _)
  exact hcomp.of_enc_eq fun w => encFinite_finiteWordCodec_decode S w

/-- Re-encoding a decoded state word (`enc ∘ decode`) via `finiteWordCodec` is uniformly
computable in polynomial time on `PPTParam n × List Bool`. -/
theorem computable_finiteWordCodec_normalize {n : ℕ} (S : Type) [Finite S] [Nonempty S] :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (finiteWordCodec S).enc ((finiteWordCodec S).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (computable_finiteWordCodec_decode S).encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam n) encBits)

/-- Encoding under `finiteWordCodec S` equals `encFinite S`. -/
theorem finiteWordCodec_enc (S : Type) [Finite S] [Nonempty S] :
    (finiteWordCodec S).enc = encFinite S := by
  exact rfl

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
