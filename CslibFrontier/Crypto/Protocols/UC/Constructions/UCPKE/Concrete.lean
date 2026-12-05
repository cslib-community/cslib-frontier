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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete IND-CCA2-to-UC Security Bounds for Public-Key Encryption

Provides concrete `Game.IndistinguishableWithin` security bounds for `pkeProtocol E` against
`(fpke E.validMsg E.dummy).toProtocol` (and `fpkeWord.toProtocol`) across all four static
corruption sets `C ⊆ Fin 2`, together with a concrete two-stage `(t₁, q₁, t₂, q₂)` resource
predicate `WordCCA2WithinTimeAndQueries` for `Encryption.WordCCA2Adversary` and its bridge back
to asymptotic `Encryption.INDCCA2On`:

* When `(0 : Fin 2) ∈ C` (`C = {0}` or `C = {0, 1}`), `eval_exec_pkeProtocol_of_mem` gives exact `0`
  distinguishing advantage unconditionally for every adversary, environment, and sampler.
* When `(0 : Fin 2) ∉ C` (`C = ∅` or `C = {1}`), `pkeProtocol_eq_cca2_concrete` packages the exact
  multiplicative concrete identity `Adv_UC = dyadicSize (hops κ) * Adv_1CCA(pkeCCA2Adversary ...)`
  without asymptotic `PolynomiallyBounded` assumptions, and `pkeProtocol_indistinguishableWithin`
  lifts concrete `Game.IndistinguishableWithin` 1CCA security `(WithinCCA, εCCA)` to concrete UC
  security with loss `dyadicSize (hops κ r)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordCCA2WithinTimeAndQueries`: concrete two-stage `(t₁, q₁, t₂, q₂)`
  time-and-query resource predicate for `Encryption.WordCCA2Adversary`.
* `Cslib.Crypto.Protocols.UC.PKESavedCoinWithin`: concrete UC saved-coin environment resource
  predicate linking a concrete `(LR, LI, hops)` UC execution to a concrete 1CCA budget
  `WithinCCA κ (mapRes κ r)` of `pkeCCA2Adversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeProtocol_eq_cca2_concrete`: exact concrete equality between UC
  distinguishing advantage and `dyadicSize (hops κ) * Adv_1CCA(pkeCCA2Adversary ...)` for
  `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.pkeProtocol_corruptDecryptor_indistinguishableWithin`: exact `0`-error
  concrete UC bound whenever `(0 : Fin 2) ∈ C`.
* `Cslib.Crypto.Protocols.UC.pkeProtocol_honestDecryptor_indistinguishableWithin`: concrete
  `dyadicSize (hops κ r) * εCCA κ (mapRes κ r)` UC bound whenever `(0 : Fin 2) ∉ C`.
* `Cslib.Crypto.Protocols.UC.pkeProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.pkeProtocol_wordINDCCA2_indistinguishableWithin`: unified
  four-corruption concrete `Game.IndistinguishableWithin` bounds for `fpke` and `fpkeWord`.
* `Cslib.Crypto.Protocols.UC.indcca2On_of_wordCCA2WithinTimeAndQueries`: concrete-to-asymptotic
  bridge from `WordCCA2WithinTimeAndQueries` to `Encryption.INDCCA2On`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.1 and 12.5 (pp. 467–469, 489–493).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete two-stage resource predicate for `WordCCA2Adversary` -/

/-- Concrete two-stage `(t₁, q₁, t₂, q₂)` resource budget for a `WordCCA2Adversary` at security
parameter `κ`: Phase 1 (`choose`) halts in `≤ t₁` steps with `≤ q₁` decryption queries on every
public key of length `≤ pkLen κ`, and Phase 2 (`guess`) halts in `≤ t₂` steps with `≤ q₂`
decryption queries on every `(state, ct)` pair of encoded length `≤ scLen κ t₁`. -/
@[expose] def WordCCA2WithinTimeAndQueries (pkLen : ℕ → ℕ) (scLen : ℕ → ℕ → ℕ) (κ : ℕ)
    (r : (ℕ × ℕ) × (ℕ × ℕ)) (adv : Encryption.WordCCA2Adversary) : Prop :=
  let (phase1, phase2) := r
  let (t₁, q₁) := phase1
  let (t₂, q₂) := phase2
  (Game.WithinOracleTimeUpTo (Encryption.encChoiceOut encBits) pkLen κ t₁ adv.choose ∧
    ∀ pk, pk.length ≤ pkLen κ → (adv.choose κ pk).IsQueryBounded q₁) ∧
  ((∃ T₂ : ℕ → ℕ → ℕ, (∀ m ≤ scLen κ t₁, T₂ κ m ≤ t₂) ∧
      ComputesOracleInTimeOn Encryption.encGuessInput encBool
        (fun x => T₂ x.1 (encProd encBits encBits x.2).length)
        (fun x =>
          let (n, sc) := x
          let (state, ct) := sc
          adv.guess n state ct)) ∧
    ∀ state ct, (encProd encBits encBits (state, ct)).length ≤ scLen κ t₁ →
      (adv.guess κ state ct).IsQueryBounded q₂)

/-- Concrete `(WordCCA2WithinTimeAndQueries pkLen scLen, ε)` security with negligible loss along
every polynomial schedule (for polynomially bounded `pkLen` and `scLen`) implies asymptotic
`Encryption.INDCCA2On`. -/
theorem indcca2On_of_wordCCA2WithinTimeAndQueries
    {Out : Type} (valid : ℕ → List Bool → List Bool → List Bool → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (pkLen : ℕ → ℕ) (hpkLen : PolynomiallyBounded pkLen)
    (scLen : ℕ → ℕ → ℕ)
    (hscLen : ∀ t₁ : ℕ → ℕ, PolynomiallyBounded t₁ →
      PolynomiallyBounded (fun κ => scLen κ (t₁ κ)))
    (ε : ℕ → (ℕ × ℕ) × (ℕ × ℕ) → ℝ≥0)
    (hConc : Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn valid encOut keyGen encrypt decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn valid encOut keyGen encrypt decrypt adv true κ).eval)
      (WordCCA2WithinTimeAndQueries pkLen scLen) ε)
    (hNeg : ∀ t₁ q₁ t₂ q₂ : ℕ → ℕ,
      PolynomiallyBounded t₁ → PolynomiallyBounded q₁ →
      PolynomiallyBounded t₂ → PolynomiallyBounded q₂ →
      Negligible (fun κ => ε κ ((t₁ κ, q₁ κ), (t₂ κ, q₂ κ)))) :
    Encryption.INDCCA2On valid encBits encOut keyGen encrypt decrypt := by
  intro adv hAdv
  obtain ⟨T₁, hT₁P, hT₁⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    hAdv.choose
  obtain ⟨T₂, hT₂P, hT₂⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    hAdv.guess
  obtain ⟨ct₁, dt₁, hle₁⟩ := hT₁P.exists_le
  obtain ⟨ct₂, dt₂, hle₂⟩ := hT₂P.exists_le
  obtain ⟨cq₁, dq₁, hq₁⟩ := hAdv.choose.query_bounds
  obtain ⟨cq₂, dq₂, hq₂⟩ := hAdv.guess.query_bounds
  let t₁ : ℕ → ℕ := fun κ => ct₁ * (2 * κ + pkLen κ + 4) ^ dt₁
  let q₁ : ℕ → ℕ := fun κ => cq₁ * (κ + pkLen κ + 2) ^ dq₁
  let sLen : ℕ → ℕ := fun κ => scLen κ (t₁ κ)
  let t₂ : ℕ → ℕ := fun κ => ct₂ * (2 * κ + sLen κ + 4) ^ dt₂
  let q₂ : ℕ → ℕ := fun κ => cq₂ * (2 * κ + sLen κ + 4) ^ dq₂
  have ht₁P : PolynomiallyBounded t₁ := (PolynomiallyBounded.const ct₁).mul
    (((((PolynomiallyBounded.const 2).mul .id).add hpkLen).add (.const 4)).pow dt₁)
  have hq₁P : PolynomiallyBounded q₁ := (PolynomiallyBounded.const cq₁).mul
    (((PolynomiallyBounded.id.add hpkLen).add (.const 2)).pow dq₁)
  have hsLenP : PolynomiallyBounded sLen := hscLen t₁ ht₁P
  have ht₂P : PolynomiallyBounded t₂ := (PolynomiallyBounded.const ct₂).mul
    (((((PolynomiallyBounded.const 2).mul .id).add hsLenP).add (.const 4)).pow dt₂)
  have hq₂P : PolynomiallyBounded q₂ := (PolynomiallyBounded.const cq₂).mul
    (((((PolynomiallyBounded.const 2).mul .id).add hsLenP).add (.const 4)).pow dq₂)
  refine negligible_of_le (hNeg t₁ q₁ t₂ q₂ ht₁P hq₁P ht₂P hq₂P) fun κ => ?_
  refine hConc κ ((t₁ κ, q₁ κ), (t₂ κ, q₂ κ)) adv ⟨⟨⟨fun n m => ct₁ * (2 * n + m + 4) ^ dt₁,
    fun m hm => Nat.mul_le_mul_left ct₁ (Nat.pow_le_pow_left (by omega) dt₁),
    hT₁.mono fun x =>
      (hle₁ x).trans (Nat.mul_le_mul_left ct₁ (Nat.pow_le_pow_left (by enc_len) dt₁))⟩,
    fun pk hpk => (hq₁ κ pk).1.mono
      (Nat.mul_le_mul_left cq₁ (Nat.pow_le_pow_left (by omega) dq₁))⟩,
    ⟨⟨fun n m => ct₂ * (2 * n + m + 4) ^ dt₂,
      fun m hm =>
        Nat.mul_le_mul_left ct₂ (Nat.pow_le_pow_left (by dsimp only [sLen]; omega) dt₂),
      hT₂.mono fun x =>
        (hle₂ x).trans (Nat.mul_le_mul_left ct₂ (Nat.pow_le_pow_left (by enc_len) dt₂))⟩,
      fun state ct hsc => (hq₂ (κ, state, ct)).1.mono
        (Nat.mul_le_mul_left cq₂
          (Nat.pow_le_pow_left (by dsimp only [sLen]; enc_len at hsc ⊢) dq₂))⟩⟩

/-! ### Exact concrete saved-coin identity and four-corruption `IndistinguishableWithin` bounds -/

private theorem eval_sampled_pkeProtocol_eq_hybridWordGame {E : WordPKEScheme}
    (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R) (L : ℕ → List Bool → ℕ)
    (hfitR : ∀ (κ : ℕ) (aux : List Bool) s0,
      s0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support →
      RepliesFitOn (corruptRouter C (pkeProtocol E κ C)) WordInterface.empty pkeExecWire
        0 (L κ aux) (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (draw : Computational.Sampler) (clk : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hsaved : ∀ (p : ℕ × List Bool) (Store : Type)
      (oracle : pkeExecWire.Channel × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (L p.1 p.2)) s =
        (BitString.uniformList (clk p.1 p.2)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              coins (encProd encUnary encBits p)) s)
    (κ : ℕ) :
    Computational.sampled (exec (pkeProtocol E) A C Z) draw κ =
      hybridWordGame E C draw clk machine 0 κ := by
  have hpt : ∀ aux, (exec (pkeProtocol E) A C Z κ aux).eval =
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E 0 κ C))
        ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L κ aux)) {}).map Prod.fst :=
    fun aux => by
      rw [exec_eq_exec_dummy (pkeProtocol E) A, exec_dummyAdversary]
      exact eval_run_pkeProtocol_eq_runWith_hybrid_zero hCorr κ C 0 (L κ aux)
        (absorbAdversary C A Z κ aux) fun s0 hs0 => hfitR κ aux s0 hs0
  rw [Computational.sampled]
  simp_rw [hpt]
  exact eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine
    (fun p => (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (L p.1 p.2))
    (fun κ' aux' Store oracle s => hsaved (κ', aux') Store oracle s) 0 κ

private theorem eval_sampled_pkeIdeal_eq_hybridWordGame {E : WordPKEScheme}
    {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEInput PKEOutput Q R) (L : ℕ → List Bool → ℕ)
    (hfitI : ∀ (κ : ℕ) (aux : List Bool) s0,
      s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol
        (pkeSim E) κ C).init.eval.support →
      RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
        WordInterface.empty pkeExecWire 0 (L κ aux)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (absorbAdversary C A Z κ aux) s0 ())
    (draw : Computational.Sampler) (clk : ℕ → List Bool → ℕ) (hops : ℕ → ℕ)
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
      ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L κ aux)).IsQueryBounded (hops κ)) :
    Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ =
      hybridWordGame E C draw clk machine (hops κ) κ := by
  rw [Computational.sampled]
  have hbind : ((draw κ).eval.bind fun aux =>
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z κ aux).eval) =
      (draw κ).eval.bind fun aux =>
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E (hops κ) κ C))
          ((absorbAdversary C A Z κ aux).lowerWith pkeExecWire (L κ aux)) {}).map Prod.fst :=
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun aux haux => by
      rw [exec_compSim]
      exact eval_run_ideal_eq_runWith_hybrid_of_queryBounded E (hops κ) κ h0 0 (L κ aux)
        (absorbAdversary C A Z κ aux) (fun s0 hs0 => hfitI κ aux s0 hs0) (hqb aux haux)
  rw [hbind]
  exact eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine
    (fun p => (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (L p.1 p.2))
    (fun κ' aux' Store oracle s => hsaved (κ', aux') Store oracle s) (hops κ) κ

/-- **Concrete PKE-to-1CCA advantage identity (`0 ∉ C`):** given an explicit saved-coin realization
`machine` within clock `clk`, reply cap `L`, decryption length cap `decBound`, and query budget
`hops`, the UC distinguishing advantage of `(A, C, Z, draw)` equals `dyadicSize (hops κ)` times the
1CCA advantage of `pkeCCA2Adversary E C draw clk decBound machine hops`. -/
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
  rw [eval_sampled_pkeProtocol_eq_hybridWordGame hCorr A C Z L hfitR draw clk machine hsaved κ,
    eval_sampled_pkeIdeal_eq_hybridWordGame A h0 Z L hfitI draw clk hops machine hsaved κ hqb]
  have htel :
      (Game.succProbability (hybridWordGame E C draw clk machine 0 κ) : ℝ) -
        Game.succProbability (hybridWordGame E C draw clk machine (hops κ) κ) =
      (dyadicSize (hops κ) : ℝ) *
        ((Game.succProbability (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt
            E.decrypt (pkeCCA2Adversary E C draw clk decBound machine hops) false κ).eval : ℝ) -
         Game.succProbability (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt
            E.decrypt (pkeCCA2Adversary E C draw clk decBound machine hops) true κ).eval) := by
    rw [eval_cca2GameOn_pkeCCA2Adversary E C draw clk decBound machine hops false κ,
      eval_cca2GameOn_pkeCCA2Adversary E C draw clk decBound machine hops true κ]
    simpa only [one_mul, mul_one] using Game.succProbability_hybrid_reduction
      (fun sp => hybridWordGame E C draw clk machine sp κ)
      (fun sp => (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
        (pkeCCA2AdversaryAt E C draw clk decBound machine sp) false κ).eval)
      (fun sp => (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
        (pkeCCA2AdversaryAt E C draw clk decBound machine sp) true κ).eval)
      (hops κ) (dyadicSize (hops κ)) (lt_dyadicSize (hops κ)).le 1
      (fun sp _ => by
        simpa only [one_mul] using
          succProbability_hybridWordGame_sub_eq hLeak C draw clk decBound machine hdecSat sp κ)
  exact NNReal.eq (by
    rw [NNReal.coe_mul, Game.coe_advantage, Game.coe_advantage, NNReal.coe_natCast, htel,
      abs_mul, Nat.abs_cast])

/-- Concrete UC saved-coin environment resource predicate at `(κ, r)`: when `0 ∈ C` there is no
requirement beyond arbitrary admissibility; when `0 ∉ C`, `(A, C, Z, draw)` admits a reply-fitted
saved-coin machine within `hops κ r` queries whose resulting `pkeCCA2Adversary` satisfies
`WithinCCA κ (mapRes κ r)`. -/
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

/-- **Corrupted-decryptor concrete UC bound (`0 ∈ C`, i.e., `C = {0}` or `C = {0, 1}`):** exact
`0`-error `Game.IndistinguishableWithin` bound holding unconditionally without `E.LeakagePPT`,
`E.Correct`, or 1CCA security. -/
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

/-- **Honest-decryptor concrete UC bound (`0 ∉ C`, i.e., `C = ∅` or `C = {1}`):** reduces concrete
UC distinguishability over `PKESavedCoinWithin` to concrete `(WithinCCA, εCCA)` 1CCA security with
explicit multiplicative loss `dyadicSize (hops κ r)`. -/
theorem pkeProtocol_honestDecryptor_indistinguishableWithin {E : WordPKEScheme}
    (hLeak : E.LeakagePPT) (hCorr : E.Correct) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (draw : Computational.Sampler)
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
      (fun κ r => dyadicSize (hops κ r) * εCCA κ (mapRes κ r)) := by
  intro κ r Z hW
  dsimp only [PKESavedCoinWithin] at hW
  obtain ⟨L, clk, decBound, k, Control, _, machine, hfitR, hfitI, hsaved, hqb, hdecSat, hAdvW⟩ :=
    hW h0
  rw [pkeProtocol_eq_cca2_concrete hLeak hCorr A h0 Z L hfitR hfitI draw clk decBound
    (fun _ => hops κ r) machine hsaved κ hqb hdecSat]
  exact mul_le_mul_of_nonneg_left (hCCA κ (mapRes κ r) _ hAdvW) zero_le

/-- **Unified four-corruption concrete UC bound:** combines
`pkeProtocol_corruptDecryptor_indistinguishableWithin` and
`pkeProtocol_honestDecryptor_indistinguishableWithin` into a single `Game.IndistinguishableWithin`
statement over all static corruption sets `C ⊆ Fin 2` with error `0` if `0 ∈ C` and
`dyadicSize (hops κ r) * εCCA κ (mapRes κ r)` if `0 ∉ C`. -/
theorem pkeProtocol_indistinguishableWithin {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    (hCorr : E.Correct) {Q R : Type}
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
  · simpa [h0] using pkeProtocol_honestDecryptor_indistinguishableWithin hLeak hCorr A h0 draw hCCA
      mapRes hops κ r Z hW

/-- **Unified four-corruption concrete UC bound for `fpkeWord`:** specializes
`pkeProtocol_indistinguishableWithin` to bit-string PKE with length-only leakage
(`E.dummy _ m = List.replicate m.length false`, `E.validMsg _ _ = true`). -/
theorem pkeProtocol_wordINDCCA2_indistinguishableWithin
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
  have hLeak : E.LeakagePPT :=
    ⟨.const true,
     (ComputableInPolyTime.bitsReplicate false).comp
       (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits)),
     fun _ _ _ => rfl, fun _ m _ => by simp [E]⟩
  have hval : E.validPair = fun _ _ m₀ m₁ => m₀.length == m₁.length := by
    funext _ _ m₀ m₁
    simp only [WordPKEScheme.validPair, E, Bool.true_and]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by simpa using congrArg List.length h, fun h => by rw [h]⟩
  exact pkeProtocol_indistinguishableWithin hLeak hCorr A C draw (hval ▸ hCCA) mapRes hops

end Cslib.Crypto.Protocols.UC
