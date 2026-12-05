/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security, transfers, and AD-ignoring attacks for 1CCA-AD

This module develops concrete `Game.IndistinguishableWithin` bounds, query-budget monotonicity,
zero-loss concrete transfers, and certified `1`-query associated-data malleability attacks over
`CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData` (after `[BonehShoup2023]`,
Section 12.7, Definition 12.7, pp. 501–502):

1. **Query-budget & PPT resource predicates (`ADCCA2WithinQueries`, `ADCCA2WithinPPTQueries`,
   `CCA2QueryBudget`)**: concrete `(q₁, q₂)` Phase 1/Phase 2 decryption-query predicates with
   monotonicity (`ADCCA2AdversaryOf.IsQueryBounded.mono`, `ADCCA2WithinQueries.mono`,
   `ADCCA2WithinPPTQueries.mono`), admissibility restriction (`ADCCA2AdversaryOf.restrict`,
   `cca2ADGameOn_indistinguishableWithin_of_unrestricted`), and uniform PPT concrete-to-asymptotic
   bridge (`indcca2ADOn_of_indistinguishableWithin_isPPT`, covering `INDCCA2ADOf`, `INDCCA2AD`, and
   `WordINDCCA2AD`).
2. **Zero-loss `CCA2 → AD-CCA2` transfers (`toADUnit` and `toADFramed`)**:
   `CCA2AdversaryOf.toADUnit` preserves `cca2GameOn` at `0` decryption queries
   (`eval_cca2ADGameOn_toADUnit_zeroQuery`), while `cca2ADPhase1Oracle`/`cca2ADPhase2Oracle` decode
   framed `(ct, ad)` queries via `(undelimit, dropDelimited)`. `CCA2AdversaryOf.toADFramed` wraps
   each decryption query with `encProd encBits encBits (req, encAD ad₀)` and truncates replies to
   `replyBound n req.length`, yielding exact query-budget and strict-PPT preservation and exact
   game equality for arbitrary `(q₁, q₂)` queries (`cca2_indistinguishableWithin_queries_of_adCCA2`,
   `cca2_indistinguishableWithin_pptQueries_of_adCCA2`, `indcca2On_of_indcca2ADOn`).
3. **Zero-loss `AD-CCA2 → AD-CPA` (`0`-decryption-query) transfer (`ADCPAAdversaryOf`,
   `cpaADGameOn`, `INDCPAADOn`, `ADCCA2AdversaryOf.ofADCPA`)**: lifts associated-data CPA
   adversaries to `0`-query 1CCA-AD adversaries, preserving strict PPT and exact game distributions
   (`cpaAD_indistinguishableWithin_queries_of_cca2AD`,
   `cpaAD_indistinguishableWithin_pptQueries_of_cca2AD`, `indcpaADOn_of_cca2AD`), plus general
   `0`-query decryption-oracle invariance (`eval_cca2ADGameOn_zeroQueries`).
4. **Certified `1`-query PPT AD-malleability attack (`adIgnoreAdversary`)**:
   queries `(ct, ad₁)` in Phase 2 (`ad₁ ≠ ad₀`), bypasses `cca2ADPhase2Oracle`'s challenge guard
   `(ct, ad₀)`, and breaks any scheme whose decryption ignores associated data (including any
   correct scheme lifted by ignoring `ad`) with exact advantage `1`, refuting
   `Game.IndistinguishableWithin` over any `{Within}` admitting it and `INDCCA2ADOn`.

## Main definitions

* `Cslib.Crypto.Encryption.ADCCA2WithinQueries`,
  `Cslib.Crypto.Encryption.ADCCA2WithinPPTQueries`,
  `Cslib.Crypto.Encryption.CCA2QueryBudget`: per-stage query-budget concrete predicates.
* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.restrict`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.toADFramed`: admissibility restriction and framed
  `CCA2 → AD-CCA2` adversary embedding.
* `Cslib.Crypto.Encryption.ADCPAAdversaryOf`, `Cslib.Crypto.Encryption.cpaADGameOn`,
  `Cslib.Crypto.Encryption.INDCPAADOn`, `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.ofADCPA`:
  associated-data chosen-plaintext experiment and `0`-query lift.
* `Cslib.Crypto.Encryption.adIgnoreAdversary`: certified `1`-query PPT AD-ignoring distinguisher.

## Main results

* `Cslib.Crypto.Encryption.indcca2ADOn_of_indistinguishableWithin_isPPT`: uniform PPT concrete
  bound implies `INDCCA2ADOn`.
* `Cslib.Crypto.Encryption.cca2_indistinguishableWithin_queries_of_adCCA2`,
  `Cslib.Crypto.Encryption.cca2_indistinguishableWithin_pptQueries_of_adCCA2`,
  `Cslib.Crypto.Encryption.indcca2On_of_indcca2ADOn`: zero-loss `AD-CCA2 → CCA2` concrete and
  asymptotic transfers via `toADFramed`, plus `eval_cca2ADGameOn_toADUnit_zeroQuery`.
* `Cslib.Crypto.Encryption.cpaAD_indistinguishableWithin_queries_of_cca2AD`,
  `Cslib.Crypto.Encryption.cpaAD_indistinguishableWithin_pptQueries_of_cca2AD`,
  `Cslib.Crypto.Encryption.indcpaADOn_of_cca2AD`: zero-loss `AD-CCA2 → AD-CPA` transfers.
* `Cslib.Crypto.Encryption.advantage_cca2ADGameOn_adIgnoreAdversary`,
  `Cslib.Crypto.Encryption.advantage_cca2ADGameOn_ignoreAD_eq_one`,
  `Cslib.Crypto.Encryption.not_cca2AD_indistinguishableWithin_ignoreAD`,
  `Cslib.Crypto.Encryption.not_indcca2ADOn_ignoreAD`: exact `1` advantage and concrete/asymptotic
  1CCA-AD refutations for schemes ignoring associated data.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.7 (Definition 12.7, printed pp. 501–502).
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Query-budget predicates and monotonicity for 1CCA-AD -/

/-- At parameter `n`, `(q.1, q.2)` bounds the Phase 1 and Phase 2 decryption queries of an
`ADCCA2AdversaryOf Msg AD` uniformly over all inputs `(pk, state, ct)`. -/
@[expose] def ADCCA2WithinQueries (Msg AD : Type) (n : ℕ) (q : ℕ × ℕ)
    (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  (∀ pk, (adversary.choose n pk).IsQueryBounded q.1) ∧
  (∀ state ct, (adversary.guess n state ct).IsQueryBounded q.2)

/-- Combined uniform strict oracle PPT admissibility and `(q.1, q.2)` query budget at `n`. -/
@[expose] def ADCCA2WithinPPTQueries {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) (n : ℕ) (q : ℕ × ℕ)
    (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  adversary.IsPPT encMsg encAD ∧ ADCCA2WithinQueries Msg AD n q adversary

/-- At parameter `n`, `(q.1, q.2)` bounds the Phase 1 and Phase 2 decryption queries of an
associated-data-free `CCA2AdversaryOf Msg` uniformly over all `(pk, state, ct)`. -/
@[expose] def CCA2QueryBudget (Msg : Type) (n : ℕ) (q : ℕ × ℕ)
    (adversary : CCA2AdversaryOf Msg) : Prop :=
  (∀ pk, (adversary.choose n pk).IsQueryBounded q.1) ∧
  (∀ state ct, (adversary.guess n state ct).IsQueryBounded q.2)

/-- Enlarging the per-stage decryption query schedules preserves `ADCCA2AdversaryOf.IsQueryBounded`.
-/
theorem ADCCA2AdversaryOf.IsQueryBounded.mono {Msg AD : Type}
    {adversary : ADCCA2AdversaryOf Msg AD} {Q₁ Q₂ Q₁' Q₂' : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q₁ Q₂)
    (h₁ : ∀ n, Q₁ n ≤ Q₁' n) (h₂ : ∀ n, Q₂ n ≤ Q₂' n) :
    adversary.IsQueryBounded Q₁' Q₂' :=
  ⟨fun n pk => (hQ.1 n pk).mono (h₁ n), fun n state ct => (hQ.2 n state ct).mono (h₂ n)⟩

/-- Enlarging `(q.1, q.2)` preserves `ADCCA2WithinQueries`. -/
theorem ADCCA2WithinQueries.mono {Msg AD : Type} {n : ℕ} {q q' : ℕ × ℕ}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (h : ADCCA2WithinQueries Msg AD n q adversary) (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    ADCCA2WithinQueries Msg AD n q' adversary :=
  ⟨fun pk => (h.1 pk).mono h₁, fun state ct => (h.2 state ct).mono h₂⟩

/-- Enlarging `(q.1, q.2)` preserves `ADCCA2WithinPPTQueries`. -/
theorem ADCCA2WithinPPTQueries.mono {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {n : ℕ} {q q' : ℕ × ℕ} {adversary : ADCCA2AdversaryOf Msg AD}
    (h : ADCCA2WithinPPTQueries encMsg encAD n q adversary) (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    ADCCA2WithinPPTQueries encMsg encAD n q' adversary :=
  ⟨h.1, h.2.mono h₁ h₂⟩

/-- Enlarging `(q.1, q.2)` preserves `CCA2QueryBudget`. -/
theorem CCA2QueryBudget.mono {Msg : Type} {n : ℕ} {q q' : ℕ × ℕ}
    {adversary : CCA2AdversaryOf Msg}
    (h : CCA2QueryBudget Msg n q adversary) (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    CCA2QueryBudget Msg n q' adversary :=
  ⟨fun pk => (h.1 pk).mono h₁, fun state ct => (h.2 state ct).mono h₂⟩

/-! ### Challenge-pair restriction and uniform-PPT concrete bridge -/

/-- Restrict an `ADCCA2AdversaryOf Msg AD` to respect `valid` inside the unrestricted `cca2ADGame`
by recording `valid n pk m₀ m₁` in front of the saved state. -/
@[expose] def ADCCA2AdversaryOf.restrict {Msg AD : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) : ADCCA2AdversaryOf Msg AD where
  choose n pk := do
    let choice ← adversary.choose n pk
    return ⟨choice.msg₀, choice.msg₁, choice.ad,
      valid n pk choice.msg₀ choice.msg₁ :: choice.state⟩
  guess n state ct :=
    if state.headD false then adversary.guess n state.tail ct else pure false

/-- `ADCCA2AdversaryOf.restrict` preserves per-stage decryption query bounds. -/
theorem ADCCA2AdversaryOf.isQueryBounded_restrict {Msg AD : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    {adversary : ADCCA2AdversaryOf Msg AD} {Q₁ Q₂ : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    (adversary.restrict valid).IsQueryBounded Q₁ Q₂ :=
  ⟨fun n pk => (hQ.1 n pk).bind fun _ => .pure _ 0, fun n state ct => by
    dsimp only [ADCCA2AdversaryOf.restrict]
    split_ifs
    · exact hQ.2 n state.tail ct
    · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)⟩

/-- `ADCCA2AdversaryOf.restrict` preserves `ADCCA2WithinQueries`. -/
theorem ADCCA2WithinQueries.restrict {Msg AD : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) {n : ℕ} {q : ℕ × ℕ}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (h : ADCCA2WithinQueries Msg AD n q adversary) :
    ADCCA2WithinQueries Msg AD n q (adversary.restrict valid) :=
  ⟨fun pk => (h.1 pk).bind fun _ => .pure _ 0, fun state ct => by
    dsimp only [ADCCA2AdversaryOf.restrict]
    split_ifs
    · exact h.2 state.tail ct
    · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)⟩

/-- Restricting a uniform strict oracle PPT 1CCA-AD adversary by a polynomial-time predicate
`valid` preserves strict oracle PPT admissibility. -/
theorem ADCCA2AdversaryOf.IsPPT.restrict {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {adversary : ADCCA2AdversaryOf Msg AD} (hA : adversary.IsPPT encMsg encAD) :
    (adversary.restrict valid).IsPPT encMsg encAD where
  choose := by
    have := hA.choose.on
    apply IsOraclePPTOn.isOraclePPT
    dsimp only [ADCCA2AdversaryOf.restrict]
    fun_prop
  guess := by
    have := hA.guess
    dsimp only [ADCCA2AdversaryOf.restrict]
    fun_prop

/-- Running the unrestricted `cca2ADGame` on `adversary.restrict valid` has the exact same law as
running `cca2ADGameOn valid` on `adversary`. -/
theorem eval_cca2ADGame_restrict {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (cca2ADGame encAD encOut keyGen encrypt decrypt (adversary.restrict valid) bit n) =
      ProbComp.eval
        (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2ADGame, cca2ADGameOn, ADCCA2AdversaryOf.restrict, ↓reduceIte,
    OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    apply_ite ProbComp.eval, pmf_norm]
  congr 1 with keys : 1
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.msg₀ choiceOut.1.msg₁ <;>
    simp [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]

/-- Unrestricted concrete `(ADCCA2WithinPPTQueries, ε)` security (`INDCCA2ADOf` / `INDCCA2AD`)
transfers cleanly to any polynomial-time admissibility predicate `valid` (such as `WordINDCCA2AD`)
with zero loss. -/
theorem cca2ADGameOn_indistinguishableWithin_of_unrestricted {Msg AD Out : Type}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2ADGame encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGame encAD encOut keyGen encrypt decrypt A true n))
      (ADCCA2WithinPPTQueries encMsg encAD) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A true n))
      (ADCCA2WithinPPTQueries encMsg encAD) ε := by
  intro n q adversary ⟨hppt, hq⟩
  have heq := fun bit => eval_cca2ADGame_restrict valid encAD encOut keyGen encrypt decrypt
    adversary bit n
  dsimp only
  rw [← heq false, ← heq true]
  exact h n q (adversary.restrict valid) ⟨hppt.restrict hvalid, hq.restrict valid⟩

/-- Concrete uniform-PPT `Game.IndistinguishableWithin` security implies asymptotic `INDCCA2ADOn`
(and hence `INDCCA2ADOf`, `INDCCA2AD`, and `WordINDCCA2AD`) whenever `ε` is negligible. -/
theorem indcca2ADOn_of_indistinguishableWithin_isPPT {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A true n))
      (fun _ (_ : Unit) A => A.IsPPT encMsg encAD) (fun n _ => ε n))
    (hneg : Negligible ε) :
    INDCCA2ADOn valid encMsg encAD encOut keyGen encrypt decrypt :=
  Game.IndistinguishableWithin.indistinguishable (fun _ : ℕ → Unit => True) h
    (fun _ hA => ⟨fun _ => (), trivial, fun _ => hA⟩) fun _ _ => hneg

/-! ### Zero-query invariance and `CCA2 → AD-CCA2` transfers (`toADUnit` & `toADFramed`) -/

private theorem runWith_eq_of_isQueryBounded_zero {Query α State : Type} {spec : Query → Type}
    (oracle₁ oracle₂ : (q : Query) → StateT State PMF (spec q))
    {program : ProbOracleComp spec α} (h0 : program.IsQueryBounded 0) (s : State) :
    ProbOracleComp.runWith oracle₁ program s = ProbOracleComp.runWith oracle₂ program s := by
  induction program generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
      simp only [Sum.elim_inl, Nat.sub_zero] at hcont
      change ProbOracleComp.runWith oracle₁
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) s =
        ProbOracleComp.runWith oracle₂
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) s
      simp only [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query]
      congr 1 with x : 1
      exact ih x.1 (hcont x.1) x.2
    | inr req =>
      obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
      simp only [Sum.elim_inr] at hle
      omega

/-- A `0`-decryption-query `ADCCA2AdversaryOf Msg AD` has identical `cca2ADGameOn` output
distributions regardless of `encAD`, `encOut`, and `decrypt`. -/
theorem eval_cca2ADGameOn_zeroQueries {Msg AD Out Out' : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD encAD' : AD ↪ List Bool) (encOut : Out ↪ List Bool) (encOut' : Out' ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (decrypt' : ℕ → List Bool → List Bool → List Bool → Option Out')
    {adversary : ADCCA2AdversaryOf Msg AD} {bit : Bool} {n : ℕ}
    (h0 : ADCCA2WithinQueries Msg AD n (0, 0) adversary) :
    ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt adversary bit n) =
      ProbComp.eval
        (cca2ADGameOn valid encAD' encOut' keyGen encrypt decrypt' adversary bit n) := by
  simp only [cca2ADGameOn, ProbOracleComp.eval_run_interpret_eq_runWith, apply_ite ProbComp.eval,
    pmf_norm]
  congr 1 with keys : 1
  rw [runWith_eq_of_isQueryBounded_zero
    (fun q s => ProbComp.eval (cca2ADPhase1Oracle encOut decrypt n keys.2 q s))
    (fun q s => ProbComp.eval (cca2ADPhase1Oracle encOut' decrypt' n keys.2 q s))
    (h0.1 keys.1) ()]
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.msg₀ choiceOut.1.msg₁
  · simp
  · simp only [↓reduceIte]
    congr 1 with ct : 1
    rw [runWith_eq_of_isQueryBounded_zero
      (fun q s => ProbComp.eval
        (cca2ADPhase2Oracle encOut decrypt n keys.2 ct (encAD choiceOut.1.ad) q s))
      (fun q s => ProbComp.eval
        (cca2ADPhase2Oracle encOut' decrypt' n keys.2 ct (encAD' choiceOut.1.ad) q s))
      (h0.2 choiceOut.1.state ct) ()]

/-- At `0` decryption queries in both stages, `CCA2AdversaryOf.toADUnit` matches `cca2GameOn` in
`cca2ADGameOn` unconditionally for every `decrypt` and `decryptAD` whenever `encryptAD` agrees
with `encrypt` at `ad = ()`. (For nonzero queries, `cca2ADPhase1Oracle`/`cca2ADPhase2Oracle` decode
framed `(ct, ad)` queries via `(undelimit, dropDelimited)`, so see `toADFramed` below.) -/
theorem eval_cca2ADGameOn_toADUnit_zeroQuery {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (encryptAD : ℕ → List Bool → Msg → Unit → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out)
    {adversary : CCA2AdversaryOf Msg} {bit : Bool} {n : ℕ}
    (h0 : CCA2QueryBudget Msg n (0, 0) adversary)
    (henc : ∀ pk m, encryptAD n pk m () = encrypt n pk m) :
    ProbComp.eval
        (cca2ADGameOn valid (encFinEnum Unit) encOut keyGen encryptAD decryptAD
          adversary.toADUnit bit n) =
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2ADGameOn, cca2GameOn, CCA2AdversaryOf.toADUnit,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_map,
    apply_ite ProbComp.eval, pmf_norm]
  congr 1 with keys : 1
  rw [runWith_eq_of_isQueryBounded_zero
    (fun q s => ProbComp.eval
      (cca2ADPhase1Oracle encOut decryptAD n keys.2 q s))
    (fun q s => ProbComp.eval (cca2Phase1Oracle encOut decrypt n keys.2 q s))
    (h0.1 keys.1) ()]
  simp only [Prod.map, id_eq, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state, ChoiceOut.msgs]
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.1.1 choiceOut.1.1.2
  · simp
  · simp only [↓reduceIte, henc keys.1]
    congr 1 with ct : 1
    rw [runWith_eq_of_isQueryBounded_zero
      (fun q s => ProbComp.eval
        (cca2ADPhase2Oracle encOut decryptAD n keys.2 ct (encFinEnum Unit ()) q s))
      (fun q s => ProbComp.eval (cca2Phase2Oracle encOut decrypt n keys.2 ct q s))
      (h0.2 choiceOut.1.2 ct) ()]

/-- Zero-loss `0`-query concrete transfer from `AD-CCA2` (`AD = Unit` via `toADUnit`) to `0`-query
`CCA2`. -/
theorem cca2_zeroQuery_indistinguishableWithin_of_adUnit {Msg Out : Type}
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {encryptAD : ℕ → List Bool → Msg → Unit → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (henc : ∀ n pk m, encryptAD n pk m () = encrypt n pk m)
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (cca2ADGameOn valid (encFinEnum Unit) encOut keyGen encryptAD decryptAD A false n))
      (fun A n => ProbComp.eval
        (cca2ADGameOn valid (encFinEnum Unit) encOut keyGen encryptAD decryptAD A true n))
      (ADCCA2WithinPPTQueries encMsg (encFinEnum Unit)) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A true n))
      (fun n (_ : Unit) A => A.IsPPT encMsg ∧ CCA2QueryBudget Msg n (0, 0) A)
      (fun n _ => ε n (0, 0)) := by
  intro n _ adversary ⟨hppt, h0⟩
  have heq := fun bit => eval_cca2ADGameOn_toADUnit_zeroQuery valid encOut keyGen encrypt encryptAD
    decrypt decryptAD h0 (henc n) (bit := bit)
  dsimp only
  rw [← heq false, ← heq true]
  exact h n (0, 0) adversary.toADUnit
    ⟨hppt.toADUnit, ⟨fun pk => (OracleComp.isCostBounded_map_iff _ _ _).mpr (h0.1 pk), h0.2⟩⟩

/-- Wrap every word-oracle query `req.2` of `program` as
`encProd encBits encBits (req.2, encAD ad₀)` and truncate replies to `replyBound req.2.length`
bits. -/
@[expose] noncomputable def frameADProgram {α : Type} {AD : Type} (encAD : AD ↪ List Bool)
    (ad₀ : AD) (replyBound : ℕ → ℕ) (program : WordOracleComp Unit α) :
    WordOracleComp Unit α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      (fun req => List.take (replyBound req.2.length) <$>
        ProbOracleComp.query ((), encProd encBits encBits (req.2, encAD ad₀))))
    program

/-- Lift an associated-data-free `CCA2AdversaryOf Msg` into `ADCCA2AdversaryOf Msg AD` at fixed
associated data `ad₀ : AD` by framing every decryption request `req.2` as
`encProd encBits encBits (req.2, encAD ad₀)` and reading `List.take (replyBound n req.2.length)`
reply bits. -/
@[expose] noncomputable def CCA2AdversaryOf.toADFramed {Msg AD : Type}
    (encAD : AD ↪ List Bool) (ad₀ : AD) (replyBound : ℕ → ℕ → ℕ)
    (adversary : CCA2AdversaryOf Msg) : ADCCA2AdversaryOf Msg AD where
  choose n pk :=
    frameADProgram encAD ad₀ (replyBound n)
      ((fun p => ⟨ChoiceOut.msg₀ p, ChoiceOut.msg₁ p, ad₀, ChoiceOut.state p⟩) <$>
        adversary.choose n pk)
  guess n state ct :=
    frameADProgram encAD ad₀ (replyBound n) (adversary.guess n state ct)

private theorem isQueryBounded_frameADProgram {α AD : Type} (encAD : AD ↪ List Bool)
    (ad₀ : AD) (replyBound : ℕ → ℕ) {program : WordOracleComp Unit α} {q : ℕ}
    (h : program.IsQueryBounded q) :
    (frameADProgram encAD ad₀ replyBound program).IsQueryBounded q := by
  refine h.interpret fun r => ?_
  rcases r with m | req
  · exact ProbOracleComp.IsQueryBounded.sample _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- `CCA2AdversaryOf.toADFramed` preserves per-stage decryption query bounds identically. -/
theorem CCA2AdversaryOf.isQueryBounded_toADFramed {Msg AD : Type}
    (encAD : AD ↪ List Bool) (ad₀ : AD) (replyBound : ℕ → ℕ → ℕ)
    {adversary : CCA2AdversaryOf Msg} {Q₁ Q₂ : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    (adversary.toADFramed encAD ad₀ replyBound).IsQueryBounded Q₁ Q₂ :=
  ⟨fun n pk => isQueryBounded_frameADProgram encAD ad₀ (replyBound n)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hQ.1 n pk)),
    fun n state ct => isQueryBounded_frameADProgram encAD ad₀ (replyBound n) (hQ.2 n state ct)⟩

/-- `CCA2AdversaryOf.toADFramed` preserves `CCA2QueryBudget` identically. -/
theorem CCA2AdversaryOf.toADFramed_withinQueries {Msg AD : Type}
    (encAD : AD ↪ List Bool) (ad₀ : AD) (replyBound : ℕ → ℕ → ℕ)
    {adversary : CCA2AdversaryOf Msg} {n : ℕ} {q : ℕ × ℕ}
    (hq : CCA2QueryBudget Msg n q adversary) :
    ADCCA2WithinQueries Msg AD n q (adversary.toADFramed encAD ad₀ replyBound) :=
  ⟨fun pk => isQueryBounded_frameADProgram encAD ad₀ (replyBound n)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hq.1 pk)),
    fun state ct => isQueryBounded_frameADProgram encAD ad₀ (replyBound n) (hq.2 state ct)⟩

private theorem isOraclePPTOn_frameADProgram {γ α AD : Type} {input : γ ↪ List Bool}
    {output : α ↪ List Bool} (encAD : AD ↪ List Bool) (ad₀ : AD)
    {replyBound : ℕ → ℕ → ℕ} {nOf : γ → ℕ}
    {program : γ → WordOracleComp Unit α}
    (hprog : IsOraclePPTOn input output program)
    (hn : ComputableInPolyTime nOf input encUnary)
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn input output
      (fun a => frameADProgram encAD ad₀ (replyBound (nOf a)) (program a)) := by
  let hhandler : IsOraclePPTOn (encProd input (encProd (encFinEnum Unit) encBits)) encBits
      (fun p : γ × (Unit × List Bool) => List.take (replyBound (nOf p.1) p.2.2.length) <$>
        ProbOracleComp.query ((), encProd encBits encBits (p.2.2, encAD ad₀))) := by
    have hreq : ComputableInPolyTime (fun p : γ × (Unit × List Bool) =>
        encProd encBits encBits (p.2.2, encAD ad₀))
        (encProd input (encProd (encFinEnum Unit) encBits)) encBits := by
      have hp := (ComputableInPolyTime.snd input (encProd (encFinEnum Unit) encBits)).snd'
      exact (hp.prod (.const (encAD ad₀))).of_enc_eq fun _ => rfl
    have hcap : ComputableInPolyTime (fun p : γ × (Unit × List Bool) =>
        replyBound (nOf p.1) p.2.2.length)
        (encProd input (encProd (encFinEnum Unit) encBits)) encUnary := by
      have hn' := hn.comp (ComputableInPolyTime.fst input (encProd (encFinEnum Unit) encBits))
      have hl' := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.snd input (encProd (encFinEnum Unit) encBits)).snd')
      exact hbound.comp (hn'.prod hl')
    exact IsOraclePPTOn.query_take () hreq hcap
  have hres : ComputableInPolyTime (fun pair : γ × List Bool =>
      replyBound (nOf pair.1) pair.2.length) (encProd input encBits) encUnary :=
    hbound.comp ((hn.comp (.fst _ _)).prod (ComputableInPolyTime.length_bits.comp (.snd _ _)))
  exact hprog.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (prepare := id) (resources := fun a req => replyBound (nOf a) req.length)
    (ComputableInPolyTime.id') hhandler hres fun _ _ _ hr => by
      obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact List.length_take_le _ _

/-- `CCA2AdversaryOf.toADFramed` preserves uniform strict oracle PPT admissibility whenever
`replyBound` is computable in plain polynomial time. -/
theorem CCA2AdversaryOf.isPPT_toADFramed {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    (encAD : AD ↪ List Bool) (ad₀ : AD) {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : CCA2AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    (adversary.toADFramed encAD ad₀ replyBound).IsPPT encMsg encAD where
  choose := by
    have hmap : IsOraclePPTOn (encProd encUnary encBits) (encADChoiceOut encMsg encAD)
        (fun p : ℕ × List Bool =>
          (fun c : ChoiceOut Msg =>
            (⟨ChoiceOut.msg₀ c, ChoiceOut.msg₁ c, ad₀, ChoiceOut.state c⟩ : ADChoiceOut Msg AD)) <$>
            adversary.choose p.1 p.2) := by
      have := hA.choose.on
      fun_prop
    exact (isOraclePPTOn_frameADProgram encAD ad₀ hmap (.fst _ _) hbound).isOraclePPT
  guess := isOraclePPTOn_frameADProgram encAD ad₀ hA.guess (.fst _ _) hbound

private theorem runWith_frameADProgram {α State : Type} {AD : Type}
    (encAD : AD ↪ List Bool) (ad₀ : AD) (replyBound : ℕ → ℕ)
    (oracle₁ oracle₂ : Unit × List Bool → StateT State PMF (List Bool))
    (hstep : ∀ req s,
      (oracle₁ ((), encProd encBits encBits (req.2, encAD ad₀)) s).map
        (fun p => (List.take (replyBound req.2.length) p.1, p.2)) =
      oracle₂ req s)
    (program : WordOracleComp Unit α) (s : State) :
    ProbOracleComp.runWith oracle₁ (frameADProgram encAD ad₀ replyBound program) s =
      ProbOracleComp.runWith oracle₂ program s := by
  dsimp only [frameADProgram]
  rw [ProbOracleComp.runWith_interpret_sumHandler_eta]
  have horacle : (fun req state =>
      ProbOracleComp.runWith oracle₁
        (List.take (replyBound req.2.length) <$>
          ProbOracleComp.query ((), encProd encBits encBits (req.2, encAD ad₀)))
        state) = oracle₂ := by
    funext req state
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    exact hstep req state
  rw [horacle]

/-- Under a valid reply-length bound `replyBound n req.length`, `CCA2AdversaryOf.toADFramed`
plays `cca2ADGameOn` with the exact same output distribution as `adversary` in `cca2GameOn`, for
all `(q₁, q₂)` decryption queries. -/
theorem eval_cca2ADGameOn_toADFramed {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (ad₀ : AD) (encOut : Out ↪ List Bool)
    (replyBound : ℕ → ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (henc : ∀ pk m, encryptAD n pk m ad₀ = encrypt n pk m)
    (hdec : ∀ sk req, decryptAD n sk req (encAD ad₀) = decrypt n sk req)
    (hfit : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req : List Bool,
      (encSilentOption encOut (decrypt n keys.2 req)).length ≤ replyBound n req.length) :
    ProbComp.eval
        (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD
          (adversary.toADFramed encAD ad₀ replyBound) bit n) =
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2ADGameOn, cca2GameOn, CCA2AdversaryOf.toADFramed,
    ProbOracleComp.eval_run_interpret_eq_runWith, apply_ite ProbComp.eval, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hp1 : ∀ req s,
      (ProbComp.eval (cca2ADPhase1Oracle encOut decryptAD n keys.2
          ((), encProd encBits encBits (req.2, encAD ad₀)) s)).map
        (fun p => (List.take (replyBound n req.2.length) p.1, p.2)) =
      ProbComp.eval (cca2Phase1Oracle encOut decrypt n keys.2 req s) := fun req s => by
    have htake := List.take_of_length_le (hfit keys hkeys req.2)
    simp [cca2ADPhase1Oracle, cca2Phase1Oracle, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, hdec, htake]
  rw [runWith_frameADProgram encAD ad₀ (replyBound n) _ _ hp1, ProbOracleComp.runWith_map]
  simp only [PMF.bind_map, Function.comp_def, Prod.map, id_eq, ChoiceOut.msg₀, ChoiceOut.msg₁,
    ChoiceOut.state, ChoiceOut.msgs]
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.1.1 choiceOut.1.1.2
  · simp
  · simp only [↓reduceIte, henc keys.1]
    congr 1 with ct : 1
    have hp2 : ∀ req s,
        (ProbComp.eval (cca2ADPhase2Oracle encOut decryptAD n keys.2 ct (encAD ad₀)
            ((), encProd encBits encBits (req.2, encAD ad₀)) s)).map
          (fun p => (List.take (replyBound n req.2.length) p.1, p.2)) =
        ProbComp.eval (cca2Phase2Oracle encOut decrypt n keys.2 ct req s) := fun req s => by
      simp only [cca2ADPhase2Oracle, cca2Phase2Oracle, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, beq_self_eq_true, Bool.and_true]
      split_ifs
      · simp
      · simp [hdec, List.take_of_length_le (hfit keys hkeys req.2)]
    rw [runWith_frameADProgram encAD ad₀ (replyBound n) _ _ hp2]

/-- Zero-loss query-bounded `AD-CCA2 → CCA2` concrete transfer via `CCA2AdversaryOf.toADFramed`. -/
theorem cca2_indistinguishableWithin_queries_of_adCCA2 {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (encAD : AD ↪ List Bool) (ad₀ : AD) {encOut : Out ↪ List Bool}
    (replyBound : ℕ → ℕ → ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (henc : ∀ n pk m, encryptAD n pk m ad₀ = encrypt n pk m)
    (hdec : ∀ n sk req, decryptAD n sk req (encAD ad₀) = decrypt n sk req)
    (hfit : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req : List Bool,
      (encSilentOption encOut (decrypt n keys.2 req)).length ≤ replyBound n req.length)
    (h : Game.IndistinguishableWithin
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A false n))
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A true n))
      (ADCCA2WithinQueries Msg AD) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A true n))
      (CCA2QueryBudget Msg) ε := by
  intro n q adversary hq
  have heq := fun bit => eval_cca2ADGameOn_toADFramed valid encAD ad₀ encOut replyBound keyGen
    encrypt encryptAD decrypt decryptAD adversary bit n (henc n) (hdec n) (hfit n)
  dsimp only
  rw [← heq false, ← heq true]
  exact h n q (adversary.toADFramed encAD ad₀ replyBound)
    (CCA2AdversaryOf.toADFramed_withinQueries encAD ad₀ replyBound hq)

/-- Zero-loss PPT + query-bounded `AD-CCA2 → CCA2` concrete transfer via `toADFramed`. -/
theorem cca2_indistinguishableWithin_pptQueries_of_adCCA2 {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} (encAD : AD ↪ List Bool) (ad₀ : AD) {encOut : Out ↪ List Bool}
    {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (henc : ∀ n pk m, encryptAD n pk m ad₀ = encrypt n pk m)
    (hdec : ∀ n sk req, decryptAD n sk req (encAD ad₀) = decrypt n sk req)
    (hfit : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req : List Bool,
      (encSilentOption encOut (decrypt n keys.2 req)).length ≤ replyBound n req.length)
    (h : Game.IndistinguishableWithin
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A false n))
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A true n))
      (ADCCA2WithinPPTQueries encMsg encAD) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt A true n))
      (fun n q A => A.IsPPT encMsg ∧ CCA2QueryBudget Msg n q A) ε := by
  intro n q adversary ⟨hppt, hq⟩
  have heq := fun bit => eval_cca2ADGameOn_toADFramed valid encAD ad₀ encOut replyBound keyGen
    encrypt encryptAD decrypt decryptAD adversary bit n (henc n) (hdec n) (hfit n)
  dsimp only
  rw [← heq false, ← heq true]
  exact h n q (adversary.toADFramed encAD ad₀ replyBound)
    ⟨CCA2AdversaryOf.isPPT_toADFramed encAD ad₀ hbound hppt,
      CCA2AdversaryOf.toADFramed_withinQueries encAD ad₀ replyBound hq⟩

/-- Asymptotic zero-loss `AD-CCA2 → CCA2` transfer: `INDCCA2ADOn` (at fixed `ad₀ : AD`) implies
`INDCCA2On` whenever `decrypt` is plain polynomial time and secret keys from `keyGen n` have
polynomially bounded length. -/
theorem indcca2On_of_indcca2ADOn {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} (encAD : AD ↪ List Bool) (ad₀ : AD) {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out}
    (hdecryptPoly : ComputableInPolyTime (fun ⟨n, sk, req⟩ => decrypt n sk req)
      (encKeyedInput encBits) (encSilentOption encOut))
    {skBound : ℕ → ℕ} (hskPoly : PolynomiallyBounded skBound)
    (hskLen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, keys.2.length ≤ skBound n)
    (henc : ∀ n pk m, encryptAD n pk m ad₀ = encrypt n pk m)
    (hdec : ∀ n sk req, decryptAD n sk req (encAD ad₀) = decrypt n sk req)
    (h : Game.Indistinguishable
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A false n))
      (fun A n =>
        ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD A true n))
      (ADCCA2AdversaryOf.IsPPT encMsg encAD)) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := by
  obtain ⟨c₁, d₁, hdecLen⟩ := hdecryptPoly.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hskLe⟩ := polynomiallyBounded_iff_le.mp hskPoly
  let replyBound : ℕ → ℕ → ℕ := fun n qlen =>
    c₁ * (2 * n + 1 + (2 * (c₂ * (n + 1) ^ d₂) + 1 + qlen) + 1) ^ d₁
  have hreplyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    unfold replyBound
    fun_prop
  intro adversary hA
  have hred := h (adversary.toADFramed encAD ad₀ replyBound)
    (CCA2AdversaryOf.isPPT_toADFramed encAD ad₀ hreplyPoly hA)
  have hfit : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req : List Bool,
      (encSilentOption encOut (decrypt n keys.2 req)).length ≤ replyBound n req.length := by
    intro n keys hkeys req
    have h1 := hdecLen (n, keys.2, req)
    have h2 : keys.2.length ≤ c₂ * (n + 1) ^ d₂ := (hskLen n keys hkeys).trans (hskLe n)
    have hlen : (encKeyedInput encBits (n, keys.2, req)).length ≤
        2 * n + 1 + (2 * (c₂ * (n + 1) ^ d₂) + 1 + req.length) := by
      simp only [encKeyedInput, length_encProd, encUnary_apply, encBits_apply,
        List.length_replicate]
      omega
    exact h1.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁))
  have heq := fun n bit => eval_cca2ADGameOn_toADFramed valid encAD ad₀ encOut replyBound keyGen
    encrypt encryptAD decrypt decryptAD adversary bit n (henc n) (hdec n) (hfit n)
  simpa only [heq] using hred

/-! ### Associated-data CPA (`ADCPAAdversaryOf`) and `AD-CCA2 → AD-CPA` (`0`-decryption-query) -/

/-- A chosen-plaintext adversary with associated data `AD` over message space `Msg`, choosing
`(msg₀, msg₁, ad, state)` before encryption and guessing from `(state, ct)` without decryption
queries. -/
structure ADCPAAdversaryOf (Msg AD : Type) where
  /-- Select two challenge messages, associated data `ad`, and saved state word. -/
  choose : ℕ → List Bool → ProbComp (ADChoiceOut Msg AD)
  /-- Given `n`, saved state word, and challenge ciphertext, output a guess bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility of both stages of an `ADCPAAdversaryOf Msg AD`. -/
structure ADCPAAdversaryOf.IsPPT {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) (adversary : ADCPAAdversaryOf Msg AD) : Prop where
  /-- Stage 1 selection is uniform strict PPT on `(n, pk)`. -/
  choose : Probability.IsPPT (encADChoiceOut encMsg encAD) adversary.choose
  /-- Stage 2 guessing is uniform strict PPT on `(n, state, ct)`. -/
  guess : IsPPTOn encGuessInput encBool (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Single-challenge chosen-plaintext experiment with associated data (`AD-CPA`). -/
@[expose] def cpaADGameOn {Msg AD : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (adversary : ADCPAAdversaryOf Msg AD) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let choice ← adversary.choose n keys.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let ct ← encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀) choice.ad
    adversary.guess n choice.state ct
  else
    return false

/-- Unconditional single-challenge AD-CPA experiment (`valid := fun _ _ _ _ => true`). -/
abbrev cpaADGame {Msg AD : Type}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (adversary : ADCPAAdversaryOf Msg AD) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  cpaADGameOn (fun _ _ _ _ => true) keyGen encrypt adversary bit n

/-- Single-challenge IND-CPA security with associated data against `ADCPAAdversaryOf.IsPPT`. -/
abbrev INDCPAADOn {Msg AD : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (encAD : AD ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (cpaADGameOn valid keyGen encrypt adversary false n))
    (fun adversary n => ProbComp.eval (cpaADGameOn valid keyGen encrypt adversary true n))
    (ADCPAAdversaryOf.IsPPT encMsg encAD)

/-- Lift an `ADCPAAdversaryOf Msg AD` to a `0`-decryption-query `ADCCA2AdversaryOf Msg AD`. -/
@[expose] def ADCCA2AdversaryOf.ofADCPA {Msg AD : Type} (adversary : ADCPAAdversaryOf Msg AD) :
    ADCCA2AdversaryOf Msg AD where
  choose n pk := ProbOracleComp.sample (adversary.choose n pk)
  guess n state ct := ProbOracleComp.sample (adversary.guess n state ct)

/-- `ADCCA2AdversaryOf.ofADCPA` makes `0` decryption queries in both stages. -/
theorem ADCCA2AdversaryOf.isQueryBounded_ofADCPA {Msg AD : Type}
    (adversary : ADCPAAdversaryOf Msg AD) :
    (ADCCA2AdversaryOf.ofADCPA adversary).IsQueryBounded (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => ProbOracleComp.IsQueryBounded.sample _,
    fun _ _ _ => ProbOracleComp.IsQueryBounded.sample _⟩

/-- `ADCCA2AdversaryOf.ofADCPA` preserves uniform strict PPT admissibility. -/
theorem ADCCA2AdversaryOf.isPPT_ofADCPA {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {adversary : ADCPAAdversaryOf Msg AD}
    (hA : adversary.IsPPT encMsg encAD) :
    (ADCCA2AdversaryOf.ofADCPA adversary).IsPPT encMsg encAD where
  choose := hA.choose.on.isOraclePPTOn.isOraclePPT
  guess := hA.guess.isOraclePPTOn

/-- Running `ADCCA2AdversaryOf.ofADCPA adversary` in `cca2ADGameOn` has the exact same law as
running `adversary` in `cpaADGameOn`. -/
theorem eval_cca2ADGameOn_ofADCPA {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : ADCPAAdversaryOf Msg AD) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt
          (ADCCA2AdversaryOf.ofADCPA adversary) bit n) =
      ProbComp.eval (cpaADGameOn valid keyGen encrypt adversary bit n) := by
  simp only [cca2ADGameOn, cpaADGameOn, ADCCA2AdversaryOf.ofADCPA,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample,
    apply_ite ProbComp.eval, pmf_norm]

/-- Zero-loss query-bounded `AD-CCA2 → AD-CPA` (`0`-decryption-query) concrete transfer. -/
theorem cpaAD_indistinguishableWithin_queries_of_cca2AD {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A true n))
      (ADCCA2WithinQueries Msg AD) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cpaADGameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (cpaADGameOn valid keyGen encrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => ε n (0, 0)) := by
  intro n _ adversary _
  have heq := fun bit => eval_cca2ADGameOn_ofADCPA valid encAD encOut keyGen encrypt decrypt
    adversary bit n
  dsimp only
  rw [← heq false, ← heq true]
  have hq := ADCCA2AdversaryOf.isQueryBounded_ofADCPA adversary
  exact h n (0, 0) (ADCCA2AdversaryOf.ofADCPA adversary)
    ⟨fun pk => hq.1 n pk, fun st ct => hq.2 n st ct⟩

/-- Zero-loss PPT + query-bounded `AD-CCA2 → AD-CPA` concrete transfer. -/
theorem cpaAD_indistinguishableWithin_pptQueries_of_cca2AD {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A true n))
      (ADCCA2WithinPPTQueries encMsg encAD) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cpaADGameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (cpaADGameOn valid keyGen encrypt A true n))
      (fun _ (_ : Unit) A => A.IsPPT encMsg encAD) (fun n _ => ε n (0, 0)) := by
  intro n _ adversary hA
  have heq := fun bit => eval_cca2ADGameOn_ofADCPA valid encAD encOut keyGen encrypt decrypt
    adversary bit n
  dsimp only
  rw [← heq false, ← heq true]
  have hq := ADCCA2AdversaryOf.isQueryBounded_ofADCPA adversary
  exact h n (0, 0) (ADCCA2AdversaryOf.ofADCPA adversary)
    ⟨ADCCA2AdversaryOf.isPPT_ofADCPA hA, ⟨fun pk => hq.1 n pk, fun st ct => hq.2 n st ct⟩⟩

/-- Asymptotic `AD-CCA2 → AD-CPA`: `INDCCA2ADOn` implies `INDCPAADOn`. -/
theorem indcpaADOn_of_cca2AD {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    (h : Game.Indistinguishable
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A false n))
      (fun A n => ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt A true n))
      (ADCCA2AdversaryOf.IsPPT encMsg encAD)) :
    INDCPAADOn valid encMsg encAD keyGen encrypt := by
  intro adversary hA
  simpa only [eval_cca2ADGameOn_ofADCPA] using
    h (ADCCA2AdversaryOf.ofADCPA adversary) (ADCCA2AdversaryOf.isPPT_ofADCPA hA)

/-! ### Certified `1`-query PPT AD-malleability / AD-ignoring attack -/

/-- Certified `1`-query associated-data malleability adversary: selects `(msg₀ n pk, msg₁ n pk)`
under challenge associated data `ad₀ n pk` with `0` Phase 1 queries, then queries Phase 2 once on
`(ct, encAD (ad₁ n pk))` and checks whether the reply prefix equals `target n pk`. -/
@[expose] def adIgnoreAdversary {Msg AD : Type}
    (encAD : AD ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg)
    (ad₀ ad₁ : ℕ → List Bool → AD)
    (target : ℕ → List Bool → List Bool) : ADCCA2AdversaryOf Msg AD where
  choose n pk := pure ⟨msg₀ n pk, msg₁ n pk, ad₀ n pk, pk⟩
  guess n pk ct := do
    let reply ← List.take ((target n pk).length + 1) <$>
      ProbOracleComp.query ((), encProd encBits encBits (ct, encAD (ad₁ n pk)))
    return reply == target n pk

/-- `adIgnoreAdversary` makes `0` Phase 1 queries and `1` Phase 2 query. -/
theorem isQueryBounded_adIgnoreAdversary {Msg AD : Type} (encAD : AD ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (ad₀ ad₁ : ℕ → List Bool → AD)
    (target : ℕ → List Bool → List Bool) :
    (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => .pure _ 0, fun _ _ _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
      fun _ => .pure _ 0⟩

/-- At every parameter `n`, `adIgnoreAdversary` belongs to `ADCCA2WithinQueries Msg AD n (0, 1)`. -/
theorem withinQueries_adIgnoreAdversary {Msg AD : Type} (encAD : AD ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (ad₀ ad₁ : ℕ → List Bool → AD)
    (target : ℕ → List Bool → List Bool) (n : ℕ) :
    ADCCA2WithinQueries Msg AD n (0, 1) (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target) :=
  ⟨fun pk => (isQueryBounded_adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).1 n pk,
   fun state ct => (isQueryBounded_adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).2 n state ct⟩

/-- `adIgnoreAdversary` is uniformly strict oracle PPT whenever its message, associated-data, and
target selectors are computable in plain polynomial time. -/
theorem isPPT_adIgnoreAdversary {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    (encAD : AD ↪ List Bool)
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {target : ℕ → List Bool → List Bool}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (had₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₀ n pk) (encProd encUnary encBits) encAD)
    (had₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₁ n pk) (encProd encUnary encBits) encAD)
    (htarget : ComputableInPolyTime (fun ⟨n, pk⟩ => target n pk)
      (encProd encUnary encBits) encBits) :
    (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).IsPPT encMsg encAD where
  choose := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encUnary encBits)
    have hpk := ComputableInPolyTime.snd encUnary encBits
    exact (encADChoiceOut_mk_polyTime hmsg₀ hmsg₁ had₀ hpk).isOraclePPTOn.isOraclePPT
  guess := by
    have hp : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1))
        encGuessInput (encProd encUnary encBits) := by fun_prop
    have hadBits : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        encAD (ad₁ p.1 p.2.1)) encGuessInput encBits :=
      (had₁.comp hp).of_enc_eq fun _ => rfl
    have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        encGuessInput encBits := by fun_prop
    have hreq : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        encProd encBits encBits (p.2.2, encAD (ad₁ p.1 p.2.1))) encGuessInput encBits :=
      (hct.prod hadBits).of_enc_eq fun _ => rfl
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        (target p.1 p.2.1).length + 1) encGuessInput encUnary := by
      have ht := htarget.comp hp
      fun_prop
    have hout : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => p.2 == target p.1.1 p.1.2.1)
        (encProd encGuessInput encBits) encBool :=
      (ComputableInPolyTime.snd encGuessInput encBits).beq
        ((htarget.comp hp).comp (ComputableInPolyTime.fst encGuessInput encBits))
    exact (IsOraclePPTOn.query_take () hreq hlen).bind_with hout.isOraclePPTOn

/-- Exact world distribution of `cca2ADGameOn` against `adIgnoreAdversary`: when `valid` accepts
`(msg₀, msg₁)`, `ad₁ n pk ≠ ad₀ n pk`, and decrypting the challenge under `(ct, encAD (ad₁ n pk))`
decodes to `target n pk` iff `bit = true`, world `bit` outputs `bit` with probability `1`. -/
theorem eval_cca2ADGameOn_adIgnoreAdversary {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {target : ℕ → List Bool → List Bool} {n : ℕ} {bit : Bool}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1)
    (hshift : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1) (ad₀ n keys.1))).support,
        encSilentOption encOut (decrypt n keys.2 ct (encAD (ad₁ n keys.1))) = target n keys.1 ↔
          bit = true) :
    ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt
      (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target) bit n) = PMF.pure bit := by
  simp only [cca2ADGameOn, adIgnoreAdversary, runWith_norm, pmf_norm]
  rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure bit)]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [hvalid keys hkeys, ↓reduceIte, ProbComp.eval_bind]
  rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 _ _)) (PMF.pure bit)]
  refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  have had_enc : (encAD (ad₁ n keys.1) == encAD (ad₀ n keys.1)) = false :=
    beq_eq_false_iff_ne.mpr (fun h => had_ne keys hkeys (encAD.injective h))
  have htake : (List.take ((target n keys.1).length + 1)
      (encSilentOption encOut (decrypt n keys.2 ct (encAD (ad₁ n keys.1)))) ==
      target n keys.1) = bit := by
    rw [Bool.eq_iff_iff, beq_iff_eq]
    constructor <;> intro h
    · refine (hshift keys hkeys ct hct).mp ?_
      have hlen := congrArg List.length h
      rw [List.length_take] at hlen
      rwa [List.take_of_length_le (by omega)] at h
    · rw [(hshift keys hkeys ct hct).mpr h, List.take_of_length_le (Nat.le_succ _)]
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith, runWith_norm, pmf_norm,
    cca2ADPhase2Oracle, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, had_enc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, htake]

/-- Under the hypotheses of `eval_cca2ADGameOn_adIgnoreAdversary` for both challenge bits,
`adIgnoreAdversary` achieves exact 1CCA-AD advantage `1`. -/
theorem advantage_cca2ADGameOn_adIgnoreAdversary {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {target : ℕ → List Bool → List Bool} {n : ℕ}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1)
    (hshift : ∀ bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1) (ad₀ n keys.1))).support,
        encSilentOption encOut (decrypt n keys.2 ct (encAD (ad₁ n keys.1))) = target n keys.1 ↔
          bit = true) :
    Game.advantage
      (ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target) false n))
      (ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target) true n)) = 1 := by
  rw [eval_cca2ADGameOn_adIgnoreAdversary hvalid had_ne (hshift false),
    eval_cca2ADGameOn_adIgnoreAdversary hvalid had_ne (hshift true),
    Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Any ordinary correct encryption scheme `(keyGen n, encrypt n, decrypt n)` lifted by ignoring
associated data (`fun n pk m _ => encrypt n pk m`, `fun n sk ct _ => decrypt n sk ct`) suffers
exact 1CCA-AD advantage `1` under `adIgnoreAdversary` whenever `msg₀ ≠ msg₁` and `ad₁ ≠ ad₀` are
admissible. -/
theorem advantage_cca2ADGameOn_ignoreAD_eq_one {Msg AD : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD} {n : ℕ}
    (hcorrect : (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hm_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1) :
    Game.advantage
      (ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct)
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁
          (fun m pk => encSilentOption encMsg (some (msg₁ m pk)))) false n))
      (ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct)
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁
          (fun m pk => encSilentOption encMsg (some (msg₁ m pk)))) true n)) = 1 := by
  refine advantage_cca2ADGameOn_adIgnoreAdversary hvalid had_ne ?_
  intro bit keys hkeys ct hct
  have hdec := hcorrect keys hkeys (if bit then msg₁ n keys.1 else msg₀ n keys.1) ct hct
  simp only at hdec
  rw [hdec, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq]
  cases bit
  · simpa using hm_ne keys hkeys
  · simp

/-- Any arbitrary resource predicate `{Within}` admitting `adIgnoreAdversary` (`hA`) at budget `r`
with error `ε n r < 1` rejects concrete `Game.IndistinguishableWithin` security for any correct
AD-ignoring scheme. -/
theorem not_cca2AD_indistinguishableWithin_ignoreAD {Msg AD : Type} {Resource : Type*}
    {Within : ℕ → Resource → ADCCA2AdversaryOf Msg AD → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {n : ℕ} {r : Resource}
    (hcorrect : (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hm_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1)
    (hA : Within n r (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁
      (fun m pk => encSilentOption encMsg (some (msg₁ m pk)))))
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun k pk msg _ => encrypt k pk msg) (fun k sk ct _ => decrypt k sk ct) A false m))
      (fun A m => ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun k pk msg _ => encrypt k pk msg) (fun k sk ct _ => decrypt k sk ct) A true m))
      Within ε := by
  intro hsec
  have hle := hsec n r _ hA
  rw [advantage_cca2ADGameOn_ignoreAD_eq_one hcorrect hvalid hm_ne had_ne] at hle
  exact not_le.mpr (hle.trans_lt hε) le_rfl

/-- Asymptotic 1CCA-AD refutation for any correct encryption scheme lifted by ignoring associated
data when polynomial-time `msg₀ ≠ msg₁` and `ad₁ ≠ ad₀` exist at every parameter `n`. -/
theorem not_indcca2ADOn_ignoreAD {Msg AD : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (had₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₀ n pk) (encProd encUnary encBits) encAD)
    (had₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₁ n pk) (encProd encUnary encBits) encAD)
    (hcorrect : ∀ n, (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hm_ne : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (had_ne : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1) :
    ¬ INDCCA2ADOn valid encMsg encAD encMsg keyGen
      (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct) := by
  intro hsec
  have hp : ComputableInPolyTime
      (fun ⟨n, pk⟩ => encSilentOption encMsg (some (msg₁ n pk)))
      (encProd encUnary encBits) encBits := by
    have h1 := hmsg₁
    fun_prop
  have hneg := hsec _ (isPPT_adIgnoreAdversary encAD hmsg₀ hmsg₁ had₀ had₁
    (target := fun m pk => encSilentOption encMsg (some (msg₁ m pk))) hp)
  simp only [advantage_cca2ADGameOn_ignoreAD_eq_one (hcorrect _) (hvalid _) (hm_ne _)
    (had_ne _)] at hneg
  exact not_negligible_const one_ne_zero hneg

end Cslib.Crypto.Encryption
