/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize

/-!
# Concrete IND-CCA2-to-UC Security Bounds and Transfer Steps for Public-Key Encryption

Packages concrete `Game.IndistinguishableWithin` statements for `pkeProtocol E` against
`(fpke E.validMsg E.dummy).toProtocol` (and `fpkeWord.toProtocol`) across all four static
corruption sets `C ⊆ Fin 2`, in `cslib-frontier`'s single-session, pull-port UC model (#5293,
#8377):

* **Corrupted decryptor (`(0 : Fin 2) ∈ C`, unconditional):**
  `pkeProtocol_corruptDecryptor_indistinguishableWithin` proves exact `0` distinguishing
  advantage unconditionally without `E.LeakagePPT`, `E.Correct`, or 1CCA assumptions. Under
  `pkeProtocol E`'s **sealed-key corruption model**
  (`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`), `pkeProtocol E` ignores
  `C`, seals `(pk, sk)` inside `RealPKEState`, discards key-generation coins without exposing them
  on any port, and restricts a corrupted decryptor `0 ∈ C` to party `0`'s port interface via
  `corruptRouter C` (strictly weaker than Canetti–Herzog Byzantine decryptor corruption with key
  exposure).
* **Honest decryptor (`(0 : Fin 2) ∉ C`):** `pkeProtocol_eq_cca2_concrete` packages the exact
  multiplicative concrete identity `Adv_UC = dyadicSize (hops κ) * Adv_1CCA(pkeCCA2Adversary ...)`
  via `advantage_pkeProtocol_eq_cca2`. Because concrete runtime/query overhead of
  `pkeCCA2Adversary` is not tracked separately from `(A, Z)` (#5293, #8377), `PKESavedCoinWithin`
  embeds `WithinCCA κ (mapRes κ r)` on the proof-constructed `pkeCCA2Adversary` and also depends
  on the designated simulator `pkeSim E` via `RepliesFitOn`. Consequently,
  `pkeProtocol_indistinguishableWithin_of_reduction_within` and
  `pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within` are **conditional
  algebraic transfer steps (not standalone concrete security theorems)**.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKESavedCoinWithin`: conditional saved-coin environment predicate
  linking a concrete `(L, clk, decBound, hops)` execution to `RepliesFitOn` (with respect to
  `pkeSim E`) and `WithinCCA κ (mapRes κ r)` of the constructed `pkeCCA2Adversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeProtocol_eq_cca2_concrete`: exact concrete equality between UC
  distinguishing advantage and `dyadicSize (hops κ) * Adv_1CCA(pkeCCA2Adversary ...)` for
  `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.pkeProtocol_corruptDecryptor_indistinguishableWithin`: exact `0`-error
  concrete UC bound whenever `(0 : Fin 2) ∈ C` (sealed-key corruption model).
* `Cslib.Crypto.Protocols.UC.pkeProtocol_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within`:
  conditional algebraic transfer steps (assuming `PKESavedCoinWithin`) across all four static
  corruption sets for `fpke` and `fpkeWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.1 and 12.5 (pp. 467–469, 489–493).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Original library algebraic identity helper (not a security theorem; #5293, #8377): for
`0 ∉ C`, given reply-fitting bounds `hfitR` and `hfitI` (with respect to `pkeSim E`, `RepliesFitOn`)
and an explicit saved-coin realization `machine` within clock `clk`, reply cap `L`, decryption
length cap `decBound`, and query budget `hops`, equates the UC distinguishing advantage of
`(A, C, Z, draw)` to `dyadicSize (hops κ)` times the 1CCA advantage of `pkeCCA2Adversary`.
(Under `0 ∈ C`, `pkeProtocol E` uses a sealed-key corruption model without `WithinCCA`/`pkeSim`.) -/
theorem pkeProtocol_eq_cca2_concrete {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEInput PKEOutput Q R) (L : ℕ → List Bool → ℕ)
    (hfitR : ∀ (κ : ℕ) (aux : List Bool) s0,
      s0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support →
      RepliesFitOn (corruptRouter C (pkeProtocol E κ C)) WordInterface.empty pkeExecWire
        0 (L κ aux) (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (hfitI : ∀ (κ : ℕ) (aux : List Bool) s0,
      s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol
        (pkeSim E) κ C).init.eval.support →
      RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
        WordInterface.empty pkeExecWire 0 (L κ aux)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (draw : Computational.Sampler) (clk decBound : ℕ → List Bool → ℕ) (hops : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hsaved : ∀ (p : ℕ × List Bool) (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (L p.1 p.2)) s =
        (BitString.uniformList (clk p.1 p.2)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              coins (encProd encUnary encBits p)) s)
    (κ : ℕ)
    (hqb : ∀ aux, aux ∈ (draw κ).eval.support →
      ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L κ aux)).IsQueryBounded (hops κ))
    (hdecSat : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    let adv := pkeCCA2Adversary E C draw clk decBound machine hops
    Game.advantage (Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ) =
      dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          adv true κ).eval := by
  simpa only [Nat.max_self] using
    advantage_pkeProtocol_eq_cca2 hLeak hCorr A h0 Z L L hfitR hfitI draw clk decBound hops
      machine (by simpa only [Nat.max_self] using hsaved) κ
      (by simpa only [Nat.max_self] using hqb) hdecSat

/-- Conditional saved-coin environment resource predicate at `(κ, r)` (#5293, #8377): when
`0 ∈ C`, `pkeProtocol E` uses a sealed-key corruption model and imposes no requirement beyond
arbitrary admissibility; when `0 ∉ C`, `(A, C, Z, draw)` admits a reply-fitted saved-coin machine
whose `RepliesFitOn` bound depends on the designated simulator `pkeSim E`, and assumes `WithinCCA`
on the proof-constructed reduction `pkeCCA2Adversary E C draw clk decBound machine (fun _ =>
hops κ r)`. -/
@[expose] def PKESavedCoinWithin (E : WordPKEScheme) (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (draw : Computational.Sampler) {Res UCRes : Type*}
    (WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ)
    (κ : ℕ) (r : UCRes) (Z : Environment 2 PKEInput PKEOutput Q R) : Prop :=
  (0 : Fin 2) ∉ C →
    ∃ (L clk decBound : ℕ → List Bool → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel),
      (∀ κ' aux s0, s0 ∈ (corruptRouter C (pkeProtocol E κ' C)).init.eval.support →
        RepliesFitOn (corruptRouter C (pkeProtocol E κ' C)) WordInterface.empty pkeExecWire
          0 (L κ' aux) (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
          (absorbAdversary C A Z κ' aux) s0 ()) ∧
      (∀ κ' aux s0, s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol
          (pkeSim E) κ' C).init.eval.support →
        RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ' C)
          WordInterface.empty pkeExecWire 0 (L κ' aux)
          (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
          (absorbAdversary C A Z κ' aux) s0 ()) ∧
      (∀ (p : ℕ × List Bool) (Store : Type)
        (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle
          (encBool <$> (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (L p.1 p.2)) s =
          (BitString.uniformList (clk p.1 p.2)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
                coins (encProd encUnary encBits p)) s) ∧
      (∀ aux, aux ∈ (draw κ).eval.support →
        ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L κ aux)).IsQueryBounded
          (hops κ r)) ∧
      (∀ κ' keys, keys ∈ (E.keyGen κ').eval.support → ∀ c,
        (encSilentOption encBits (E.decrypt κ' keys.2 c)).length ≤ decBound κ' c) ∧
      WithinCCA κ (mapRes κ r)
        (pkeCCA2Adversary E C draw clk decBound machine (fun _ => hops κ r))

/-- Original library theorem in `cslib-frontier`'s pull-based UC model for corrupted decryptor
(`0 ∈ C`, i.e., `C = {0}` or `{0, 1}`): exact `0`-error `Game.IndistinguishableWithin` bound
holding unconditionally without `E.LeakagePPT`, `E.Correct`, or 1CCA security, under
`pkeProtocol E`'s sealed-key corruption model (ignores `C`, seals `(pk, sk)` in `RealPKEState`,
discards key-generation coins, and allows only black-box port queries via `corruptRouter C`,
strictly weaker than Canetti–Herzog Byzantine decryptor corruption with key exposure). -/
theorem pkeProtocol_corruptDecryptor_indistinguishableWithin (E : WordPKEScheme) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (draw : Computational.Sampler)
    {UCRes : Type*} (Within : ℕ → UCRes → Environment 2 PKEInput PKEOutput Q R → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have heq : Computational.sampled (exec (pkeProtocol E) A C Z) draw κ =
      Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ :=
    congrArg (fun f => (draw κ).eval.bind f)
      (funext fun aux => eval_exec_pkeProtocol_of_mem E A h0 Z κ aux)
  dsimp only
  rw [heq, Game.advantage_self]

/-- Conditional algebraic transfer step (not a concrete security theorem; #5293, #8377): combines
`pkeProtocol_corruptDecryptor_indistinguishableWithin` (`0 ∈ C`, sealed-key corruption model) and
`pkeProtocol_eq_cca2_concrete` (`0 ∉ C`) across all static corruption sets `C ⊆ Fin 2` with error
`0` if `0 ∈ C` and `dyadicSize (hops κ r) * εCCA κ (mapRes κ r)` if `0 ∉ C`. For `0 ∉ C`,
`PKESavedCoinWithin` depends on `pkeSim E` via `RepliesFitOn` and assumes `WithinCCA` on the
proof-constructed `pkeCCA2Adversary`. -/
theorem pkeProtocol_indistinguishableWithin_of_reduction_within {E : WordPKEScheme}
    (hLeak : E.LeakagePPT) (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval)
      (fun adv κ =>
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ)
      (PKESavedCoinWithin E C A draw WithinCCA mapRes hops)
      (fun κ r => if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) := by
  intro κ r Z hW
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa [h0] using pkeProtocol_corruptDecryptor_indistinguishableWithin E A h0 draw
      (PKESavedCoinWithin E C A draw WithinCCA mapRes hops) κ r Z hW
  · simp only [h0, ↓reduceIte]
    dsimp only [PKESavedCoinWithin] at hW
    obtain ⟨L, clk, decBound, k, Control, _, machine, hfitR, hfitI, hsaved, hqb, hdecSat, hAdvW⟩ :=
      hW h0
    rw [pkeProtocol_eq_cca2_concrete hLeak hCorr A h0 Z L hfitR hfitI draw clk decBound
      (fun _ => hops κ r) machine hsaved κ hqb hdecSat]
    exact mul_le_mul_of_nonneg_left (hCCA κ (mapRes κ r) _ hAdvW) zero_le

/-- Conditional algebraic transfer step (not a concrete security theorem; #5293, #8377):
specializes `pkeProtocol_indistinguishableWithin_of_reduction_within` to `fpkeWord` (bit-string PKE
with length-only leakage), inheriting the sealed-key `0 ∈ C` model and `PKESavedCoinWithin`'s
`pkeSim`-dependent `RepliesFitOn` and `WithinCCA` reduction-membership assumptions. -/
theorem pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler)
    {Res UCRes : Type*} {WithinCCA : ℕ → Res → Encryption.WordCCA2Adversary → Prop}
    {εCCA : ℕ → Res → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits keyGen encrypt decrypt adv true κ).eval)
      WithinCCA εCCA)
    (mapRes : ℕ → UCRes → Res) (hops : ℕ → UCRes → ℕ) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (fun Z κ =>
        Computational.sampled (exec fpkeWord.toProtocol (compSim (pkeSim E) A) C Z) draw κ)
      (PKESavedCoinWithin E C A draw WithinCCA mapRes hops)
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) := by
  let E : WordPKEScheme := { keyGen, encrypt, decrypt }
  exact pkeProtocol_indistinguishableWithin_of_reduction_within
    (wordPKEScheme_leakagePPT (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt))
    hCorr A C draw
    ((wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt)) ▸ hCCA)
    mapRes hops

end Cslib.Crypto.Protocols.UC
