/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Computational.WordSignature

/-!
# Strong one-time unforgeability for word-level signature schemes

Extends `Cslib.Crypto.WordSignatureScheme` with one-time strong (fresh-pair) chosen-message
unforgeability on unrestricted bit-string messages ([BonehShoup2023], Section 13.1.1, Attack
Game 13.2, p. 530, and Chapter 14, Definition 14.2, p. 584, at `q = 1`).

The one-time signing oracle `oneTimeSigningPairOracle` answers at most the first signing query
and logs the returned `(msg, sig)` pair; every subsequent query returns `[]` without signing or
recording. A strict oracle-PPT forger wins `sufOneTimeGame` by outputting a valid `(msg, sig)`
pair distinct from the logged pair (if any), and `sufOneTimeGame_eq_oneTimeSufCmaExperiment`
bridges this word-level game to `Signature.Scheme.oneTimeSufCmaExperiment` on `S.toScheme n`.

## Main definitions

* `Cslib.Crypto.WordSignatureScheme.oneTimeSigningPairOracle`: one-time pair-logging signing
  oracle on unrestricted bit strings.
* `Cslib.Crypto.WordSignatureScheme.sufOneTimeGame`: strong one-time chosen-message forgery
  experiment for a `WordSignatureScheme`.
* `Cslib.Crypto.WordSignatureScheme.OneTimeSUFCMA`: strong (fresh-pair) one-time existential
  unforgeability against uniform strict oracle-PPT forgers.

## Main results

* `Cslib.Crypto.WordSignatureScheme.OneTimeSUFCMA.negligible`: strong one-time unforgeability
  gives negligible forgery probability for every uniform strict oracle-PPT forger.
* `Cslib.Crypto.WordSignatureScheme.OneTimeSUFCMA.of_negligible`: establish strong one-time
  unforgeability by bounding every uniform strict oracle-PPT forger's success probability.
* `Cslib.Crypto.WordSignatureScheme.sufOneTimeGame_eq_oneTimeSufCmaExperiment`: exact `PMF`
  equality equating `S.sufOneTimeGame adversary n` with
  `(S.toScheme n).oneTimeSufCmaExperiment (adversary.toTyped n)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1.1 (Attack Game 13.2 and Definition 13.3, p. 530) and Chapter 14 (Definition 14.2,
  p. 584).
-/

public section

namespace Cslib.Crypto.WordSignatureScheme

open Probability Turing.MultiTapeTM

/-- One-time pair-logging signing oracle on arbitrary bit strings: answers at most the first
signing query using `S.sign sk` and records the returned `(msg, sig)` pair, returning `[]` without
signing or recording on every later query. -/
@[expose] def oneTimeSigningPairOracle (S : WordSignatureScheme) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queried =>
    if queried.isEmpty then do
      let sig ← S.sign sk request.2
      return (sig, [(request.2, sig)])
    else
      return ([], queried)

/-- The strong (fresh-pair) one-time signature forgery experiment on arbitrary bit-string messages
([BonehShoup2023], Section 13.1.1, Attack Game 13.2, p. 530, and Chapter 14, Definition 14.2,
p. 584, at `q = 1`): sample `(pk, sk) ← S.keyGen n`, run the adaptive forger on `(n, pk)` with
oracle access to `S.oneTimeSigningPairOracle sk`, and accept when the forger outputs a valid
`(msg, sig)` pair distinct from the queried `(msg, sig)` pair (if any). -/
@[expose] def sufOneTimeGame (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (S.oneTimeSigningPairOracle keys.2)) (adversary n keys.1)).run []
  let (msg, sig) := out.1
  return !out.2.contains out.1 && S.verify keys.1 msg sig

/-- Strong (fresh-pair) existential unforgeability under one-time adaptive chosen-message attack
(`OneTimeSUFCMA`) on arbitrary bit-string messages against uniform strict oracle-PPT forgers
([BonehShoup2023], Section 13.1.1, Attack Game 13.2, p. 530, and Chapter 14, Definition 14.2,
p. 584, at `q = 1`). As for `WordSignatureScheme.EUFCMA`, messages are arbitrary bit strings
(`List Bool`) and adversaries are uniform strict oracle-PPT forgers. -/
@[expose] def OneTimeSUFCMA (S : WordSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (S.sufOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Strong one-time unforgeability gives negligible forgery probability for every oracle-PPT
forger. -/
theorem OneTimeSUFCMA.negligible {S : WordSignatureScheme} (h : S.OneTimeSUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufOneTimeGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish strong one-time unforgeability by bounding every oracle-PPT forger's success
probability. -/
theorem OneTimeSUFCMA.of_negligible {S : WordSignatureScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufOneTimeGame adversary n)))) :
    S.OneTimeSUFCMA := by
  intro adversary hadversary
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- The word-level strong one-time signature game has the exact `PMF` law of
`Signature.Scheme.oneTimeSufCmaExperiment` on `S.toScheme n` played by `adversary.toTyped n`. -/
theorem sufOneTimeGame_eq_oneTimeSufCmaExperiment (S : WordSignatureScheme)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.sufOneTimeGame adversary n) =
      ProbComp.eval ((S.toScheme n).oneTimeSufCmaExperiment (adversary.toTyped n)) := by
  symm
  simp only [Signature.Scheme.oneTimeSufCmaExperiment, forgeExperiment, sufOneTimeGame,
    toScheme_keyGen, toScheme_sign, toScheme_verify, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with ⟨pk, sk⟩ : 1
  dsimp only
  have hrun := Forger.eval_runLogWith_rename_state (adversary n pk) (fun w => w)
    ((Signer.ofSign S.sign).oneTime sk) (S.oneTimeSigningPairOracle sk) List.reverse
    fun request log => by
      have hd : (default : List Bool) = [] := rfl
      cases log with
      | nil =>
        simp [ProbOracleComp.logOracle, Signer.oneTime_nil, Signer.ofSign_apply,
          oneTimeSigningPairOracle, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
      | cons head tail =>
        simp [ProbOracleComp.logOracle, Signer.oneTime_cons, oneTimeSigningPairOracle,
          ProbComp.eval_pure, hd]
  simp only [List.reverse_nil] at hrun
  change ((ProbComp.eval (ProbOracleComp.runLogWith ((adversary.toTyped n) pk)
    ((Signer.ofSign S.sign).oneTime sk))).bind _) = _
  rw [← hrun, PMF.bind_map]
  congr 1 with ⟨⟨msg, sig⟩, log⟩ : 1
  simp only [Function.comp_apply, freshPair, List.contains_reverse]
  cases S.verify pk msg sig <;> simp [List.contains_eq_mem]

end Cslib.Crypto.WordSignatureScheme
