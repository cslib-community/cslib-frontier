/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ForgerBridge
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Computational.WordSignature

/-!
# Word-level signature games as typed forgery experiments

At each security parameter `n`, the word-level EUF-CMA signature games are typed forgery
experiments of one fixed scheme, played by the word forger with its requests decoded.

* `SignatureScheme.eufCmaGame` is `eufCmaExperiment` of `S.toScheme n`: the scheme with the same
  algorithms at parameter `n` on the message space of `n`-bit words, which signs a word of another
  length as `[]`. The function oracle refuses such a query instead; the laws agree because the
  forgery is an `n`-bit message.
* `WordSignatureScheme.eufCmaGame` is `eufCmaExperiment` of `S.toScheme n`, with no restriction.

The word games keep the list of queried messages, newest first; the typed experiment keeps the log
of answered pairs, oldest first, and the two agree up to that representation.

## Main definitions

* `Cslib.Crypto.SignatureScheme.toScheme`, `Cslib.Crypto.WordSignatureScheme.toScheme`: the typed
  scheme of a word-level scheme at parameter `n`.

## Main results

* `Cslib.Crypto.Forger.eval_eufCmaExperiment_toTyped`,
  `Cslib.Crypto.Forger.eval_eufCmaExperiment_restrict_toTyped`: the EUF-CMA experiment of any typed
  scheme on words, unrestricted or on a message space, played by a word forger, is the word-level
  game against the signing oracle on that space that records the queried messages.
* `Cslib.Crypto.SignatureScheme.eufCmaGame_eq_eufCmaExperiment`,
  `Cslib.Crypto.WordSignatureScheme.eufCmaGame_eq_eufCmaExperiment`: the word games have the
  distributions of the typed experiments.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open OracleComp (sumHandler)

/-- Running a word forger with renamed requests against a logging signer, and keeping only the
queries of the log, newest first, is running it against the function oracle whose state is the list
of queries, whenever each oracle call agrees under that representation. -/
private theorem eval_runLogWith_rename {Q α : Type} (program : FunctionOracleComp Unit α)
    (decode : List Bool → Q) (signer : List (Q × List Bool) → Q → Option (ProbComp (List Bool)))
    (oracle : Unit × List Bool → StateT (List Q) ProbComp (List Bool))
    (step : ∀ (request : Unit × List Bool) (log : List (Q × List Bool)),
      (ProbComp.eval (ProbOracleComp.logOracle signer (decode request.2) log)).map
          (fun (a, log') => (a, (log'.map Prod.fst).reverse)) =
        ProbComp.eval (oracle request ((log.map Prod.fst).reverse))) :
    (ProbComp.eval (ProbOracleComp.runLogWith (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec fun _ : Q => List Bool)
          (.inl k)) (fun request => ProbOracleComp.query (decode request.2)))
        program) signer)).map
        (fun (a, log) => (a, (log.map Prod.fst).reverse)) =
      ProbComp.eval ((OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle) program).run []) :=
  Forger.eval_runLogWith_rename_state program decode signer oracle
    (fun log => (log.map Prod.fst).reverse) step

/-- The EUF-CMA experiment of a typed scheme on words, played by `adversary.toTyped n`, is the
word-level game: run the word forger against the signing oracle that records the queried messages,
newest first, and accept a valid signature on a message that was never queried. -/
theorem Forger.eval_eufCmaExperiment_toTyped
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adversary : Forger)
    (n : ℕ) :
    ProbComp.eval (S.eufCmaExperiment (adversary.toTyped n)) = ProbComp.eval (do
      let (pk, sk) ← S.keyGen
      let ((msg, sig), queried) ← (OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOf S.sign sk)) (adversary n pk)).run []
      return !queried.contains msg && S.verify pk msg sig) := by
  simp only [forgeExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with ⟨pk, sk⟩ : 1
  dsimp only
  rw [← eval_runLogWith_rename (adversary n pk) (fun w => w) (Signer.ofSign S.sign sk)
    (SignatureScheme.signingOracleOf S.sign sk) fun request log => by
      simp [ProbOracleComp.logOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ProbComp.eval_map, PMF.map_comp, Function.comp_def]]
  rw [PMF.bind_map]
  congr 1 with ⟨⟨msg, sig⟩, log⟩ : 1
  simp only [Function.comp_apply, freshMessage, List.contains_reverse]
  cases S.verify pk msg sig <;> simp

/-- Running a word forger against the logging signer of `S.restrict adm`, and keeping only the
admissible messages of the log, newest first, is running it against the word signing oracle on
`adm`. The typed signer answers a query outside `adm` with `[]` and logs it, while the function
oracle answers `[]` and does not record it. -/
private theorem eval_runLogWith_restrict
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adm : List Bool → Bool)
    {α : Type} (program : FunctionOracleComp Unit α) (sk : List Bool) :
    (ProbComp.eval (ProbOracleComp.runLogWith (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query
          (spec := probOracleSpec fun _ : List Bool => List Bool) (.inl k))
          (fun request => ProbOracleComp.query request.2))
        program) (Signer.ofSign (S.restrict adm).sign sk))).map
        (fun (a, log) => (a, ((log.filter (fun p => adm p.1)).map Prod.fst).reverse)) =
      ProbComp.eval ((OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOn adm S.sign sk)) program).run []) :=
  Forger.eval_runLogWith_rename_state program (fun w => w) (Signer.ofSign (S.restrict adm).sign sk)
    (SignatureScheme.signingOracleOn adm S.sign sk)
    (fun log => ((log.filter (fun p => adm p.1)).map Prod.fst).reverse) fun request log => by
      have hd : (default : List Bool) = [] := rfl
      cases hadm : adm request.2 <;>
        simp [ProbOracleComp.logOracle, SignatureScheme.signingOracleOn, hadm, List.filter_append,
          ProbComp.eval_map, PMF.map_comp, Function.comp_def, hd]

/-- The EUF-CMA experiment of a scheme on words restricted to the message space `adm`, played by
`adversary.toTyped n`, is the word-level game against the signing oracle on `adm`, which also
requires the forged message to be admissible. The typed signer answers a query outside `adm` with
`[]` and logs it; the function oracle answers `[]` without recording it. The laws agree because such
a log entry never names an admissible forgery. -/
theorem Forger.eval_eufCmaExperiment_restrict_toTyped
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adm : List Bool → Bool)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((S.restrict adm).eufCmaExperiment (adversary.toTyped n)) = ProbComp.eval (do
      let (pk, sk) ← S.keyGen
      let ((msg, sig), queried) ← (OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOn adm S.sign sk)) (adversary n pk)).run []
      return adm msg && !queried.contains msg && S.verify pk msg sig) := by
  simp only [forgeExperiment, Signature.Scheme.restrict_keyGen, ProbComp.eval_bind,
    ProbComp.eval_pure]
  congr 1 with ⟨pk, sk⟩ : 1
  dsimp only
  rw [← eval_runLogWith_restrict S adm (adversary n pk) sk, PMF.bind_map]
  congr 1 with ⟨⟨msg, sig⟩, log⟩ : 1
  -- On an admissible message, the filtered log names it exactly when the full log does.
  simp only [Function.comp_apply, Signature.Scheme.restrict_verify, freshMessage,
    List.contains_reverse]
  congr 1
  cases hadm : adm msg <;> cases S.verify pk msg sig <;> simp [List.contains_eq_mem, hadm]

namespace SignatureScheme

/-- The typed scheme of `S` at parameter `n`: the same algorithms at `n`, on the message space of
`n`-bit words, as in the word-level games. Signing a word of another length returns `[]`. -/
def toScheme (S : SignatureScheme) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) :=
  Signature.Scheme.restrict ⟨S.keyGen n, S.sign, S.verify⟩ (·.length == n)

@[simp] theorem toScheme_keyGen (S : SignatureScheme) (n : ℕ) :
    (S.toScheme n).keyGen = S.keyGen n := rfl

@[simp] theorem toScheme_sign (S : SignatureScheme) (n : ℕ) (sk msg : List Bool) :
    (S.toScheme n).sign sk msg = if msg.length == n then S.sign sk msg else pure [] := rfl

@[simp] theorem toScheme_verify (S : SignatureScheme) (n : ℕ) (pk msg sig : List Bool) :
    (S.toScheme n).verify pk msg sig = (msg.length == n && S.verify pk msg sig) := rfl

/-- At each parameter `n`, the word-level EUF-CMA game is the typed EUF-CMA experiment of
`S.toScheme n` played by `adversary.toTyped n`. -/
theorem eufCmaGame_eq_eufCmaExperiment (S : SignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame adversary n) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment (adversary.toTyped n)) :=
  (Forger.eval_eufCmaExperiment_restrict_toTyped ⟨S.keyGen n, S.sign, S.verify⟩ (·.length == n)
    adversary n).symm

end SignatureScheme

namespace WordSignatureScheme

/-- The typed scheme of `S` at parameter `n`: the same algorithms at `n`, on all messages. -/
def toScheme (S : WordSignatureScheme) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨S.keyGen n, S.sign, S.verify⟩

@[simp] theorem toScheme_keyGen (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).keyGen = S.keyGen n := rfl

@[simp] theorem toScheme_sign (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).sign = S.sign := rfl

@[simp] theorem toScheme_verify (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).verify = S.verify := rfl

/-- At each parameter `n`, the unrestricted word-level EUF-CMA game is the typed EUF-CMA
experiment of `S.toScheme n` played by `adversary.toTyped n`. -/
theorem eufCmaGame_eq_eufCmaExperiment (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame adversary n) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment (adversary.toTyped n)) :=
  (Forger.eval_eufCmaExperiment_toTyped (S.toScheme n) adversary n).symm

end WordSignatureScheme

end Cslib.Crypto
