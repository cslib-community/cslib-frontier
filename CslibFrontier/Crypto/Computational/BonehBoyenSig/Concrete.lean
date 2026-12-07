/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Bounds, Salt Uniformity, and Collision Attacks for Boneh–Boyen Signatures

This module packages algebraic and `PMF`-level properties of full (salted) Boneh–Boyen signatures
(`CslibFrontier/Crypto/Computational/BonehBoyenSig.lean`) into concrete `Game` and `PMF`
statements.

## Scope

* **Valid-salt hitting bounds:** `toOuterMeasure_fullSignProb_salt_mem_le` and
  `succProbability_fullSignProb_salt_mem_le` bound the event that `fullSignProb` draws a salt from
  `B : Finset (ZMod q)` directly in terms of `(g₁ : G₁)` and `(x y : ZMod q) (hy : y ≠ 0)`.
* **Static-batch Type-I / Type-II splitting:** `bbStaticCMAGame` models a non-adaptive
  (two-stage static batch) chosen-message game where the adversary commits to a query list `ms`
  in Stage 1 before observing any signatures. `joint_succProbability_bbStaticCMAGame_le` applies
  `sdh_or_keyRecovery_of_forgery` pointwise to split `bbStaticCMAGame` into key recovery
  (`bbKeyRecoveryGame` on `bbCollisionExtractor A`) plus fresh-exponent SDH equation forging
  (`bbFreshSDHGame` on `A`). This is an intermediate static-batch splitting step, not Boneh–Boyen's
  adaptive SUF-CMA-from-`q`-SDH theorem: both branch games retain static signing access and do not
  reduce to non-oracle `q`-SDH, and word-level running-time specialization stays out of scope.
* **Game-supplied colliding-pair attacks:** `bbCollidingPairKeyRecoveryGame` and
  `bbLeakedPairForgeryGame` draw a valid colliding signature pair `cp ← pairGen n sk` inside the
  experiment alongside `pk` (without assuming a `0`-query forgery oracle on `pk`). Both
  `bbCollisionRecoverAttacker` (extracting `sk.y` via `recoverY`) and `bbLeakedPairForger`
  (retarging `cp.sig₁` via `retargetSig` onto a fresh message `∉ {cp.msg₁, cp.msg₂}` for odd prime
  `2 < q n`) succeed with exact `Game.succProbability = 1`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.Setup`, `Cslib.Crypto.BonehBoyenSig.SecretKey`,
  `Cslib.Crypto.BonehBoyenSig.Setup.pk`: pairing setup and full Boneh–Boyen key types.
* `Cslib.Crypto.BonehBoyenSig.ChosenMsgAdversary`, `Cslib.Crypto.BonehBoyenSig.ChosenMsgForger`,
  `Cslib.Crypto.BonehBoyenSig.ChosenMsgKeyRecovery`, `Cslib.Crypto.BonehBoyenSig.WithinQueries`:
  two-stage static-batch chosen-message adversaries and Stage-1 query budget predicate.
* `Cslib.Crypto.BonehBoyenSig.bbStaticCMAGame`, `Cslib.Crypto.BonehBoyenSig.bbKeyRecoveryGame`,
  `Cslib.Crypto.BonehBoyenSig.bbFreshSDHGame`,
  `Cslib.Crypto.BonehBoyenSig.bbCollisionExtractor`: static-batch CMA, key-recovery, and
  transcript-checked fresh-SDH games together with the collision extractor.
* `Cslib.Crypto.BonehBoyenSig.SignedPair`, `Cslib.Crypto.BonehBoyenSig.ValidCollidingPair`,
  `Cslib.Crypto.BonehBoyenSig.canonicalCollidingPair`,
  `Cslib.Crypto.BonehBoyenSig.bbCollidingPairKeyRecoveryGame`,
  `Cslib.Crypto.BonehBoyenSig.bbCollisionRecoverAttacker`,
  `Cslib.Crypto.BonehBoyenSig.retargetSig`,
  `Cslib.Crypto.BonehBoyenSig.bbLeakedPairForgeryGame`,
  `Cslib.Crypto.BonehBoyenSig.bbLeakedPairForger`: game-supplied colliding-pair key recovery and
  fresh third retargeted forgery games and attackers.

## Main results

* `Cslib.Crypto.BonehBoyenSig.toOuterMeasure_fullSignProb_salt_mem_le`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullSignProb_salt_mem_le`: `|B| / (q - 1)` salt
  collision probability bounds for `fullSignProb`.
* `Cslib.Crypto.BonehBoyenSig.joint_succProbability_bbStaticCMAGame_le`: pointwise splitting of
  `bbStaticCMAGame` into `bbKeyRecoveryGame` and `bbFreshSDHGame`.
* `Cslib.Crypto.BonehBoyenSig.bbCollidingPairKeyRecoveryGame_attacker_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_bbCollidingKeyRecovery_eq_one`,
  `Cslib.Crypto.BonehBoyenSig.fullVerify_retargetSig`,
  `Cslib.Crypto.BonehBoyenSig.bbLeakedPairForgeryGame_forger_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_bbLeakedPairForgery_eq_one`: exact `1`-probability
  key recovery and fresh retargeted forgery from a game-supplied valid colliding pair.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004 /
  Journal of Cryptology 21(2), pp. 149–177, 2008.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Bilinear pairing setups and secret keys -/

/-- Prime-order asymmetric bilinear pairing setup `(G₁, G₂, GT)` with non-degenerate generator
pair `(g₁, g₂)`. -/
structure Setup (q : ℕ) [Fact q.Prime] where
  /-- First source group. -/
  G₁ : Type
  /-- Second source group. -/
  G₂ : Type
  /-- Target group. -/
  GT : Type
  [instAdd₁ : AddCommGroup G₁]
  [instAdd₂ : AddCommGroup G₂]
  [instAddT : AddCommGroup GT]
  [instMod₁ : Module (ZMod q) G₁]
  [instMod₂ : Module (ZMod q) G₂]
  [instModT : Module (ZMod q) GT]
  [instDec₁ : DecidableEq G₁]
  [instDec₂ : DecidableEq G₂]
  [instDecT : DecidableEq GT]
  /-- `ZMod q`-bilinear pairing map. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT
  /-- Generator of `G₁`. -/
  g₁ : G₁
  /-- Generator of `G₂`. -/
  g₂ : G₂
  /-- Target non-triviality `pair g₁ g₂ ≠ 0`. -/
  hz : pair g₁ g₂ ≠ 0
  /-- Left non-degeneracy with respect to `g₂`. -/
  hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0

attribute [instance] Setup.instAdd₁ Setup.instAdd₂ Setup.instAddT Setup.instMod₁
  Setup.instMod₂ Setup.instModT Setup.instDec₁ Setup.instDec₂ Setup.instDecT

/-- Valid full Boneh–Boyen secret key `(x, y)` with `y ≠ 0`. -/
structure SecretKey (q : ℕ) where
  /-- Primary exponent `x : ZMod q`. -/
  x : ZMod q
  /-- Salt multiplier exponent `y : ZMod q`. -/
  y : ZMod q
  /-- Non-zero guarantee `y ≠ 0`, ensuring `ValidSalt` is nonempty. -/
  hy : y ≠ 0

/-- Public verification key `(x • g₂, y • g₂)` for a `SecretKey`. -/
@[expose] def Setup.pk {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) : S.G₂ × S.G₂ :=
  (sk.x • S.g₂, sk.y • S.g₂)

private theorem Setup.g₂_ne_zero {q : ℕ} [Fact q.Prime] (S : Setup q) : S.g₂ ≠ 0 := by
  intro hg0
  apply S.hz
  rw [hg0, map_zero]

/-! ### Valid-salt uniformity and subset collision bounds -/

private theorem map_salt_fullSignProb {q : ℕ} [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0) (m : ZMod q) :
    (ProbComp.eval (fullSignProb g₁ x y m hy)).map FullSig.salt =
      (@PMF.uniformOfFintype (ValidSalt x y m) _ (nonempty_validSalt hy)).map Subtype.val := by
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, fullSignVal]
  exact PMF.bind_pure_comp Subtype.val _

/-- Probability bound `(B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹` that `fullSignProb` draws a
salt lying in `B : Finset (ZMod q)`. -/
theorem toOuterMeasure_fullSignProb_salt_mem_le {q : ℕ} [Fact q.Prime] {G₁ : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0)
    (m : ZMod q) (B : Finset (ZMod q)) :
    (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} ≤
      (B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  have hpre :
      (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} =
        (@PMF.uniformOfFintype (ValidSalt x y m) _ _).toOuterMeasure
          {r : ValidSalt x y m | r.val ∈ B} := by
    have hlhs :
        (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} =
          ((ProbComp.eval (fullSignProb g₁ x y m hy)).map FullSig.salt).toOuterMeasure
            {r : ZMod q | r ∈ B} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hlhs, map_salt_fullSignProb, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, card_validSalt hy]
  gcongr
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h => Subtype.ext h)

/-- Nonnegative-real `Game.succProbability` bound `(B.card : ℝ≥0) / (q - 1 : ℕ)` for hitting a
salt subset `B` under `fullSignProb`. -/
theorem succProbability_fullSignProb_salt_mem_le {q : ℕ} [Fact q.Prime] {G₁ : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0)
    (m : ZMod q) (B : Finset (ZMod q)) :
    Game.succProbability
      ((ProbComp.eval (fullSignProb g₁ x y m hy)).map
        fun s => decide (s.salt ∈ B)) ≤
      (B.card : ℝ≥0) / (q - 1 : ℕ) := by
  have hmeas :
      ((ProbComp.eval (fullSignProb g₁ x y m hy)).map
        fun s => decide (s.salt ∈ B)) true =
        (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} := by
    rw [PMF.map, Function.comp_def, PMF.bind_pure_decide_apply_true]
  have hle := toOuterMeasure_fullSignProb_salt_mem_le g₁ x y hy m B
  rw [← hmeas] at hle
  have hpos : (q - 1 : ℕ) ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt).ne'
  have hne_top : ((B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos))
  have hreal : Game.succProbability
      ((ProbComp.eval (fullSignProb g₁ x y m hy)).map
        fun s => decide (s.salt ∈ B)) ≤
      ((B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono hne_top hle
  simpa only [div_eq_mul_inv, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    using hreal

/-! ### Static-batch chosen-message splitting (`bbStaticCMAGame`) -/

/-- State-carrying two-stage static-batch chosen-message Boneh–Boyen adversary family: Stage 1
commits to all signing queries `ms` and saves state given `pk`, before seeing any signatures;
Stage 2 receives the signed replies and outputs `Out n`. -/
structure ChosenMsgAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (Out : ℕ → Type) where
  /-- Intermediate state retained between signing queries and output. -/
  State : ℕ → Type
  /-- Stage 1: commit to the static batch of signing queries and retain state given `pk`. -/
  queries : ∀ n, (S n).G₂ × (S n).G₂ → ProbComp (List (ZMod (q n)) × State n)
  /-- Stage 2: produce output `Out n` given saved state and signed query replies. -/
  finish : ∀ n, State n → List (FullSig (S n).G₁ (q n)) → ProbComp (Out n)

/-- Two-stage static-batch chosen-message forger family outputting `(mStar, sStar)`. -/
abbrev ChosenMsgForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) : Type _ :=
  ChosenMsgAdversary S (fun n => ZMod (q n) × FullSig (S n).G₁ (q n))

/-- Two-stage static-batch chosen-message key-recovery adversary family returning `ZMod (q n)`.
-/
abbrev ChosenMsgKeyRecovery {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type _ :=
  ChosenMsgAdversary S (fun n => ZMod (q n))

/-- Two-stage static-batch chosen-message fresh-SDH solver family outputting `(mStar, sStar)`;
the freshness exclusion set `Q` is computed by `bbFreshSDHGame` directly from the transcript
`(ms, sigs)`. -/
abbrev ChosenMsgSDH {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) : Type _ :=
  ChosenMsgForger S

/-- Query-budget predicate: every Stage-1 message batch chosen at parameter `n` has length at most
`qS`. -/
@[expose] def WithinQueries {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {S : ∀ n, Setup (q n)}
    {Out : ℕ → Type} (n qS : ℕ) (A : ChosenMsgAdversary S Out) : Prop :=
  ∀ pk ms st, (ms, st) ∈ (ProbComp.eval (A.queries n pk)).support → ms.length ≤ qS

/-- Sign a list of messages sequentially using independent fresh uniform valid salts. -/
@[expose] noncomputable def signMessageList {q : ℕ} [Fact q.Prime] (S : Setup q)
    (sk : SecretKey q) : List (ZMod q) → ProbComp (List (FullSig S.G₁ q))
  | [] => pure []
  | m :: ms => do
    let s ← fullSignProb S.g₁ sk.x sk.y m sk.hy
    let rest ← signMessageList S sk ms
    return s :: rest

@[simp] theorem signMessageList_nil {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) :
    signMessageList S sk [] = pure [] :=
  rfl

@[simp] theorem signMessageList_cons {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q)
    (m : ZMod q) (ms : List (ZMod q)) :
    signMessageList S sk (m :: ms) = do
      let s ← fullSignProb S.g₁ sk.x sk.y m sk.hy
      let rest ← signMessageList S sk ms
      return s :: rest :=
  rfl

/-- Message-salt query pair `Finset` recorded from messages `ms` and signature list `sigs`. -/
@[expose] def queryPairSet {q : ℕ} {G₁ : Type} (ms : List (ZMod q)) (sigs : List (FullSig G₁ q)) :
    Finset (ZMod q × ZMod q) :=
  (ms.zipWith (fun m s => (m, s.salt)) sigs).toFinset

private theorem mem_queryPairSet_iff_exists_zip {q : ℕ} {G₁ : Type}
    {ms : List (ZMod q)} {sigs : List (FullSig G₁ q)} {m r : ZMod q} :
    (m, r) ∈ queryPairSet ms sigs ↔ ∃ s, (m, s) ∈ ms.zip sigs ∧ s.salt = r := by
  induction ms generalizing sigs with
  | nil => simp [queryPairSet]
  | cons m₀ ms ih =>
    cases sigs with
    | nil => simp [queryPairSet]
    | cons s₀ sigs =>
      simp only [queryPairSet, List.zipWith_cons_cons, List.toFinset_cons, Finset.mem_insert,
        List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at ih ⊢
      constructor
      · rintro (⟨rfl, rfl⟩ | hmem)
        · exact ⟨s₀, Or.inl ⟨rfl, rfl⟩, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := ih.mp hmem
          exact ⟨s, Or.inr hs, rfl⟩
      · rintro ⟨s, ⟨rfl, rfl⟩ | hs, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (ih.mpr ⟨s, hs, rfl⟩)

/-- Run a `ChosenMsgAdversary` against `keyDist` and `signMessageList`, scoring output with
`pred`. -/
@[expose] noncomputable def runChosenMsgGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) {Out : ℕ → Type}
    (A : ChosenMsgAdversary S Out)
    (pred : ∀ n, SecretKey (q n) → List (ZMod (q n)) → List (FullSig (S n).G₁ (q n)) →
      Out n → Bool)
    (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    let pk := (S n).pk sk
    (ProbComp.eval (A.queries n pk)).bind fun qs =>
      (ProbComp.eval (signMessageList (S n) sk qs.1)).bind fun sigs =>
        (ProbComp.eval (A.finish n qs.2 sigs)).bind fun out =>
          PMF.pure (pred n sk qs.1 sigs out)

/-- Static-batch chosen-message strong unforgeability game for full Boneh–Boyen signatures: the
adversary commits to all signing queries `ms` before seeing any replies and must output a valid
`(mStar, sStar)` with `(mStar, sStar.salt) ∉ queryPairSet ms sigs`. -/
@[expose] noncomputable def bbStaticCMAGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (A : ChosenMsgForger S)
    (n : ℕ) : Game :=
  runChosenMsgGame S keyDist A
    (fun n sk ms sigs res =>
      decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂) (sk.y • (S n).g₂)
        res.1 res.2 ∧ (res.1, res.2.salt) ∉ queryPairSet ms sigs))
    n

/-- Static-batch chosen-message secret-`y` recovery game (retains signing access via `A.queries`).
-/
@[expose] noncomputable def bbKeyRecoveryGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (K : ChosenMsgKeyRecovery S)
    (n : ℕ) : Game :=
  runChosenMsgGame S keyDist K (fun _ sk _ _ y' => decide (y' = sk.y)) n

/-- Static-batch chosen-message fresh-SDH exponent relation game matching the right disjunct of
`sdh_or_keyRecovery_of_forgery`: computes `Q := queryPairSet ms sigs` directly from the game's
transcript `(ms, sigs)` (retaining static signing access, not a non-oracle `q`-SDH game). -/
@[expose] noncomputable def bbFreshSDHGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (F : ChosenMsgSDH S)
    (n : ℕ) : Game :=
  runChosenMsgGame S keyDist F
    (fun n sk ms sigs res =>
      let Q := queryPairSet ms sigs
      let cStar := res.1 + sk.y * res.2.salt
      decide (sk.x + cStar ≠ 0 ∧ cStar ∉ Q.image (fun p => p.1 + sk.y * p.2) ∧
        (sk.x + cStar) • res.2.sig = (S n).g₁))
    n

/-- Public-key-only collision extractor turning a `ChosenMsgForger` into a `ChosenMsgKeyRecovery`
adversary with the same static signing queries by searching `(ms.zip sigs)` for any salt collision
whose `recoverY` matches `pk.2 = y • g₂`. -/
@[expose] noncomputable def bbCollisionExtractor {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {S : ∀ n, Setup (q n)} (A : ChosenMsgForger S) : ChosenMsgKeyRecovery S where
  State n := ((S n).G₂ × (S n).G₂) × List (ZMod (q n)) × A.State n
  queries n pk := do
    let qs ← A.queries n pk
    return (qs.1, (pk, qs.1, qs.2))
  finish n st sigs := do
    let ⟨pk, ms, ast⟩ := st
    let ⟨mStar, sStar⟩ ← A.finish n ast sigs
    return (((ms.zip sigs).find? fun ⟨m, s⟩ =>
      decide (sStar.salt ≠ s.salt ∧
        recoverY mStar sStar.salt m s.salt • (S n).g₂ = pk.2)).elim 0
      fun ⟨m, s⟩ => recoverY mStar sStar.salt m s.salt)

/-- `bbCollisionExtractor` preserves the Stage-1 signing query budget `qS`. -/
theorem withinQueries_bbCollisionExtractor {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {S : ∀ n, Setup (q n)} {n qS : ℕ} {A : ChosenMsgForger S}
    (hA : WithinQueries n qS A) :
    WithinQueries n qS (bbCollisionExtractor A) := by
  dsimp only [WithinQueries, bbCollisionExtractor]
  intro pk ms st hmem
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨qs, hqs, hEq⟩ := hmem
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hEq
  injection hEq with hms _
  rw [hms]
  exact hA pk qs.1 qs.2 hqs

private theorem bbCollisionExtractor_hits {q : ℕ} [Fact q.Prime] (S : Setup q)
    (sk : SecretKey q) {ms : List (ZMod q)} {sigs : List (FullSig S.G₁ q)}
    {mStar : ZMod q} {sStar : FullSig S.G₁ q}
    (pred : ZMod q × FullSig S.G₁ q → Bool)
    (hpred_iff : ∀ m s, pred (m, s) = true ↔
      sStar.salt ≠ s.salt ∧ recoverY mStar sStar.salt m s.salt • S.g₂ = sk.y • S.g₂)
    (hex : ∃ p ∈ queryPairSet ms sigs,
      sStar.salt ≠ p.2 ∧ recoverY mStar sStar.salt p.1 p.2 = sk.y) :
    (((ms.zip sigs).find? pred).elim 0 fun ⟨m, s⟩ => recoverY mStar sStar.salt m s.salt) =
      sk.y := by
  have smul_g₂_eq : ∀ y' : ZMod q, y' • S.g₂ = sk.y • S.g₂ → y' = sk.y := by
    intro y' hy'
    have hsub : (y' - sk.y) • S.g₂ = 0 := by rw [sub_smul, hy', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right S.g₂_ne_zero)
  obtain ⟨⟨m₀, r₀⟩, hpQ, hne, hrec⟩ := hex
  obtain ⟨s₀, hmem₀, rfl⟩ := mem_queryPairSet_iff_exists_zip.mp hpQ
  have hpred : (ms.zip sigs).find? pred ≠ none := by
    intro hnone
    have hf := List.find?_eq_none.mp hnone (m₀, s₀) hmem₀
    exact hf ((hpred_iff m₀ s₀).mpr ⟨hne, by rw [hrec]⟩)
  obtain ⟨⟨m, s⟩, hp⟩ := Option.ne_none_iff_exists'.mp hpred
  rw [hp, Option.elim_some]
  exact smul_g₂_eq _ ((hpred_iff m s).mp (List.find?_some hp)).2

private structure BatchOutcome {q : ℕ} [Fact q.Prime] (S : Setup q) : Type where
  sk : SecretKey q
  ms : List (ZMod q)
  sigs : List (FullSig S.G₁ q)
  mStar : ZMod q
  sStar : FullSig S.G₁ q

/-- Pointwise static-batch Type-I / Type-II splitting bound: for every `ChosenMsgForger A`, its
success probability in `bbStaticCMAGame` is bounded by `bbKeyRecoveryGame` on
`bbCollisionExtractor A` plus `bbFreshSDHGame` on `A`. Note that both right-hand branch games still
grant static signing access (`A.queries`) and do not establish adaptive SUF-CMA from non-oracle
`q`-SDH. -/
theorem joint_succProbability_bbStaticCMAGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (A : ChosenMsgForger S)
    (n : ℕ) :
    Game.succProbability (bbStaticCMAGame S keyDist A n) ≤
      Game.succProbability (bbKeyRecoveryGame S keyDist (bbCollisionExtractor A) n) +
        Game.succProbability (bbFreshSDHGame S keyDist A n) := by
  let joint : PMF (BatchOutcome (S n)) :=
    (keyDist n).bind fun sk =>
      (ProbComp.eval (A.queries n ((S n).pk sk))).bind fun qs =>
        (ProbComp.eval (signMessageList (S n) sk qs.1)).bind fun sigs =>
          (ProbComp.eval (A.finish n qs.2 sigs)).bind fun res =>
            PMF.pure ⟨sk, qs.1, sigs, res.1, res.2⟩
  let fCMA : BatchOutcome (S n) → Bool := fun o =>
    decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (o.sk.x • (S n).g₂) (o.sk.y • (S n).g₂)
      o.mStar o.sStar ∧ (o.mStar, o.sStar.salt) ∉ queryPairSet o.ms o.sigs)
  let fKR : BatchOutcome (S n) → Bool := fun o =>
    decide ((((o.ms.zip o.sigs).find? fun ⟨m, s⟩ =>
      decide (o.sStar.salt ≠ s.salt ∧
        recoverY o.mStar o.sStar.salt m s.salt • (S n).g₂ = o.sk.y • (S n).g₂)).elim 0
      fun ⟨m, s⟩ => recoverY o.mStar o.sStar.salt m s.salt) = o.sk.y)
  let fSDH : BatchOutcome (S n) → Bool := fun o =>
    let Q := queryPairSet o.ms o.sigs
    let cStar := o.mStar + o.sk.y * o.sStar.salt
    decide (o.sk.x + cStar ≠ 0 ∧ cStar ∉ Q.image (fun p => p.1 + o.sk.y * p.2) ∧
      (o.sk.x + cStar) • o.sStar.sig = (S n).g₁)
  have h1 : bbStaticCMAGame S keyDist A n = joint.bind fun o => PMF.pure (fCMA o) := by
    simp only [bbStaticCMAGame, runChosenMsgGame, joint, fCMA, PMF.bind_bind, PMF.pure_bind]
  have h2 : bbKeyRecoveryGame S keyDist (bbCollisionExtractor A) n =
      joint.bind fun o => PMF.pure (fKR o) := by
    simp only [bbKeyRecoveryGame, runChosenMsgGame, bbCollisionExtractor, Setup.pk, joint, fKR,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  have h3 : bbFreshSDHGame S keyDist A n = joint.bind fun o => PMF.pure (fSDH o) := by
    simp only [bbFreshSDHGame, runChosenMsgGame, joint, fSDH, PMF.bind_bind, PMF.pure_bind]
  rw [h1, h2, h3]
  refine Game.succProbability_bind_pure_le_add joint ?_
  rintro ⟨sk, ms, sigs, mStar, sStar⟩ _ hwin
  simp only [fCMA, fKR, fSDH, decide_eq_true_eq] at hwin ⊢
  rcases sdh_or_keyRecovery_of_forgery (S n).pair (S n).g₁ (S n).g₂ (S n).hz (S n).hnondeg
      hwin.1 hwin.2 with hex | ⟨hne, hfresh, hsdh, _⟩
  · left
    exact bbCollisionExtractor_hits (S n) sk _ (fun _ _ => decide_eq_true_iff) hex
  · right
    exact ⟨hne, hfresh, hsdh⟩

/-! ### Exact `1`-probability Type-I key recovery and signature retargeting attacks -/

/-- Pair of signed full Boneh–Boyen messages `(msg₁, sig₁)` and `(msg₂, sig₂)`. -/
structure SignedPair (G₁ : Type) (q : ℕ) where
  /-- First message. -/
  msg₁ : ZMod q
  /-- First full signature. -/
  sig₁ : FullSig G₁ q
  /-- Second message. -/
  msg₂ : ZMod q
  /-- Second full signature. -/
  sig₂ : FullSig G₁ q

/-- Predicate holding when `cp` consists of two verifying Boneh–Boyen signatures sharing
`cp.sig₁.sig = cp.sig₂.sig` with distinct salts `cp.sig₁.salt ≠ cp.sig₂.salt`. -/
@[expose] def ValidCollidingPair {q : ℕ} {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (x y : ZMod q)
    (cp : SignedPair G₁ q) : Prop :=
  fullVerify pair g₁ g₂ (x • g₂) (y • g₂) cp.msg₁ cp.sig₁ ∧
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) cp.msg₂ cp.sig₂ ∧
    cp.sig₁.sig = cp.sig₂.sig ∧ cp.sig₁.salt ≠ cp.sig₂.salt

/-- Canonical colliding signature pair `(1 - x, r₁ = 0)` and `(1 - x - y, r₂ = 1)` produced by
`fullSignVal` for any prime `q` and exponents `(x, y)`. -/
@[expose] def canonicalCollidingPair {q : ℕ} [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) : SignedPair G₁ q :=
  ⟨1 - x, fullSignVal g₁ x y (1 - x) 0,
    1 - x - y, fullSignVal g₁ x y (1 - x - y) 1⟩

/-- `canonicalCollidingPair g₁ x y` is always a `ValidCollidingPair`. -/
theorem validCollidingPair_canonical {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (x y : ZMod q) :
    ValidCollidingPair pair g₁ g₂ x y (canonicalCollidingPair g₁ x y) := by
  have h1 : x + (1 - x) + y * 0 ≠ 0 := by
    have : x + (1 - x) + y * 0 = 1 := by ring
    rw [this]
    exact one_ne_zero
  have h2 : x + (1 - x - y) + y * 1 ≠ 0 := by
    have : x + (1 - x - y) + y * 1 = 1 := by ring
    rw [this]
    exact one_ne_zero
  refine ⟨fullVerify_fullSignVal pair g₁ g₂ h1, fullVerify_fullSignVal pair g₁ g₂ h2,
    ?_, zero_ne_one⟩
  have hlin₁ : x + (1 - x) + y * 0 = 1 := by ring
  have hlin₂ : x + (1 - x - y) + y * 1 = 1 := by ring
  simp only [canonicalCollidingPair, fullSignVal]
  rw [hlin₁, hlin₂]

/-- Adversary type for key recovery given public key `pk` and a game-supplied pair `cp`. -/
abbrev CollidingPairKeyAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G₂ × (S n).G₂ → SignedPair (S n).G₁ (q n) → ProbComp (ZMod (q n))

/-- Colliding-signature key-recovery game parameterized by a colliding-pair sampler `pairGen`. -/
@[expose] noncomputable def bbCollidingPairKeyRecoveryGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (K : CollidingPairKeyAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let cp ← pairGen n sk
      let y' ← K n ((S n).pk sk) cp
      return decide (y' = sk.y)

/-- Explicit Type-I key-recovery attacker computing
`recoverY cp.msg₁ cp.sig₁.salt cp.msg₂ cp.sig₂.salt`. -/
@[expose] def bbCollisionRecoverAttacker {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) : CollidingPairKeyAdversary S :=
  fun _ _ cp => pure (recoverY cp.msg₁ cp.sig₁.salt cp.msg₂ cp.sig₂.salt)

/-- `bbCollisionRecoverAttacker` reduces `bbCollidingPairKeyRecoveryGame` identically to
`PMF.pure true` on every sampler supported on `ValidCollidingPair`. -/
theorem bbCollidingPairKeyRecoveryGame_attacker_eq_pure_true {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (hvalid : ∀ n sk cp, cp ∈ (ProbComp.eval (pairGen n sk)).support →
      ValidCollidingPair (S n).pair (S n).g₁ (S n).g₂ sk.x sk.y cp)
    (n : ℕ) :
    bbCollidingPairKeyRecoveryGame S keyDist pairGen (bbCollisionRecoverAttacker S) n =
      PMF.pure true := by
  rw [bbCollidingPairKeyRecoveryGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sk _ => ?_
  simp only [bbCollisionRecoverAttacker, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun cp hmem => ?_
  obtain ⟨hv₁, hv₂, hsig, hsalt⟩ := hvalid n sk cp hmem
  have hrec := recoverY_of_sig_eq (S n).pair (S n).g₁ (S n).g₂ (S n).hz hv₁ hv₂ hsig hsalt
  simp [hrec]

/-- `bbCollisionRecoverAttacker` recovers `sk.y` with exact probability `1` on every sampler
supported on `ValidCollidingPair`. -/
theorem succProbability_bbCollidingKeyRecovery_eq_one {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (hvalid : ∀ n sk cp, cp ∈ (ProbComp.eval (pairGen n sk)).support →
      ValidCollidingPair (S n).pair (S n).g₁ (S n).g₂ sk.x sk.y cp)
    (n : ℕ) :
    Game.succProbability
      (bbCollidingPairKeyRecoveryGame S keyDist pairGen (bbCollisionRecoverAttacker S) n) = 1 := by
  rw [bbCollidingPairKeyRecoveryGame_attacker_eq_pure_true S keyDist pairGen hvalid n]
  simp [Game.succProbability]

/-- Retarget an existing full signature `(m₁, s₁)` onto any message `mStar` once `y` is known:
`⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩`. -/
@[expose] def retargetSig {q : ℕ} {G₁ : Type} (y m₁ : ZMod q) (s₁ : FullSig G₁ q)
    (mStar : ZMod q) : FullSig G₁ q :=
  ⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩

/-- Verification preservation for `retargetSig`: whenever `s₁` verifies on `m₁` and `y ≠ 0`,
`retargetSig y m₁ s₁ mStar` verifies on `mStar`. -/
theorem fullVerify_retargetSig {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {x y m₁ mStar : ZMod q} (hy : y ≠ 0) {s₁ : FullSig G₁ q}
    (hv : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₁ s₁) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) mStar (retargetSig y m₁ s₁ mStar) := by
  have hlin : x • g₂ + mStar • g₂ + (s₁.salt + y⁻¹ * (m₁ - mStar)) • (y • g₂) =
      x • g₂ + m₁ • g₂ + s₁.salt • (y • g₂) := by
    simp only [smul_smul, ← add_smul]
    congr 1
    calc
      x + mStar + (s₁.salt + y⁻¹ * (m₁ - mStar)) * y
        = x + mStar + s₁.salt * y + (m₁ - mStar) * (y⁻¹ * y) := by ring
      _ = x + mStar + s₁.salt * y + (m₁ - mStar) * 1 := by
          rw [inv_mul_cancel₀ hy]
      _ = x + m₁ + s₁.salt * y := by ring
  rw [fullVerify, retargetSig, hlin]
  exact hv

/-- Two-stage static-batch forger given both `pk` and a game-supplied colliding pair `cp`. -/
structure LeakedPairForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) where
  /-- Intermediate state retained between Stage-1 queries and output. -/
  State : ℕ → Type
  /-- Stage 1: choose signing-query messages and retain state given `pk` and `cp`. -/
  queries : ∀ n, (S n).G₂ × (S n).G₂ → SignedPair (S n).G₁ (q n) →
    ProbComp (List (ZMod (q n)) × State n)
  /-- Stage 2: output a forged `(mStar, sStar)` given saved state and signed query replies. -/
  finish : ∀ n, State n → List (FullSig (S n).G₁ (q n)) →
    ProbComp (ZMod (q n) × FullSig (S n).G₁ (q n))

/-- Leaked-colliding-pair forgery game: draws `sk ← keyDist n`, samples a game-supplied
colliding pair `cp ← pairGen n sk`, gives `(pk, cp)` and static signing oracle access to `A`,
and requires a valid forgery `(mStar, sStar)` strictly outside
`{(cp.msg₁, cp.sig₁.salt), (cp.msg₂, cp.sig₂.salt)} ∪ queryPairSet ms sigs`. -/
@[expose] noncomputable def bbLeakedPairForgeryGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (A : LeakedPairForger S) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    let pk := (S n).pk sk
    (ProbComp.eval (pairGen n sk)).bind fun cp =>
      (ProbComp.eval (A.queries n pk cp)).bind fun (ms, st) =>
        (ProbComp.eval (signMessageList (S n) sk ms)).bind fun sigs =>
          (ProbComp.eval (A.finish n st sigs)).map fun (mStar, sStar) =>
            decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂)
                (sk.y • (S n).g₂) mStar sStar ∧
              (mStar, sStar.salt) ≠ (cp.msg₁, cp.sig₁.salt) ∧
              (mStar, sStar.salt) ≠ (cp.msg₂, cp.sig₂.salt) ∧
              (mStar, sStar.salt) ∉ queryPairSet ms sigs)

/-- Deterministic selection of a third residue in `{0, 1, 2}` distinct from `m₁` and `m₂`. -/
@[expose] def freshThirdMsg {q : ℕ} (m₁ m₂ : ZMod q) : ZMod q :=
  if m₁ ≠ 0 ∧ m₂ ≠ 0 then 0 else if m₁ ≠ 1 ∧ m₂ ≠ 1 then 1 else 2

private theorem freshThirdMsg_ne {q : ℕ} [Fact q.Prime] (hq : 2 < q) (m₁ m₂ : ZMod q) :
    freshThirdMsg m₁ m₂ ≠ m₁ ∧ freshThirdMsg m₁ m₂ ≠ m₂ := by
  have h01 : (0 : ZMod q) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod q) ≠ 2 := by
    have : NeZero (2 : ZMod q) := ⟨by
      intro h2
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le_of_gt hq)⟩
    exact Ne.symm (NeZero.ne 2)
  have h12 : (1 : ZMod q) ≠ 2 := by
    intro h
    have h1 : (1 : ZMod q) = 0 := by
      calc
        (1 : ZMod q) = 2 - 1 := by ring
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self 1
    exact h01 h1.symm
  dsimp only [freshThirdMsg]
  split_ifs with h0 h1
  · exact ⟨h0.1.symm, h0.2.symm⟩
  · exact ⟨h1.1.symm, h1.2.symm⟩
  · have hmem₁ : m₁ = 0 ∨ m₁ = 1 := by
      rcases not_and_or.mp h0 with hm₁ | hm₂
      · exact Or.inl (not_ne_iff.mp hm₁)
      · rcases not_and_or.mp h1 with hm₁' | hm₂'
        · exact Or.inr (not_ne_iff.mp hm₁')
        · exact absurd ((not_ne_iff.mp hm₂).symm.trans (not_ne_iff.mp hm₂')) h01
    have hmem₂ : m₂ = 0 ∨ m₂ = 1 := by
      rcases not_and_or.mp h0 with hm₁ | hm₂
      · rcases not_and_or.mp h1 with hm₁' | hm₂'
        · exact absurd ((not_ne_iff.mp hm₁).symm.trans (not_ne_iff.mp hm₁')) h01
        · exact Or.inr (not_ne_iff.mp hm₂')
      · exact Or.inl (not_ne_iff.mp hm₂)
    exact ⟨fun h => hmem₁.elim (fun h' => h02 (h.trans h').symm) (fun h' => h12 (h.trans h').symm),
      fun h => hmem₂.elim (fun h' => h02 (h.trans h').symm) (fun h' => h12 (h.trans h').symm)⟩

/-- Explicit `0`-query forger winning `bbLeakedPairForgeryGame` on odd prime order `2 < q n` by
recovering `y` from the game-supplied pair `cp` via `recoverY` and retargeting `cp.sig₁` via
`retargetSig` onto a message `freshThirdMsg cp.msg₁ cp.msg₂ ∉ {cp.msg₁, cp.msg₂}`. -/
@[expose] def bbLeakedPairForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    LeakedPairForger S where
  State n := SignedPair (S n).G₁ (q n)
  queries _ _ cp := pure ([], cp)
  finish _ cp _ :=
    let y' := recoverY cp.msg₁ cp.sig₁.salt cp.msg₂ cp.sig₂.salt
    let mStar := freshThirdMsg cp.msg₁ cp.msg₂
    pure (mStar, retargetSig y' cp.msg₁ cp.sig₁ mStar)

/-- Whenever `2 < q n` and `pairGen` is supported on `ValidCollidingPair`, `bbLeakedPairForger`
reduces `bbLeakedPairForgeryGame` identically to `PMF.pure true`. -/
theorem bbLeakedPairForgeryGame_forger_eq_pure_true {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (hvalid : ∀ n sk cp, cp ∈ (ProbComp.eval (pairGen n sk)).support →
      ValidCollidingPair (S n).pair (S n).g₁ (S n).g₂ sk.x sk.y cp)
    {n : ℕ} (hq : 2 < q n) :
    bbLeakedPairForgeryGame S keyDist pairGen (bbLeakedPairForger S) n = PMF.pure true := by
  rw [bbLeakedPairForgeryGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sk _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun cp hmem => ?_
  obtain ⟨hv₁, hv₂, hsig, hsalt⟩ := hvalid n sk cp hmem
  have hrec := recoverY_of_sig_eq (S n).pair (S n).g₁ (S n).g₂ (S n).hz hv₁ hv₂ hsig hsalt
  have hver := fullVerify_retargetSig (S n).pair (S n).g₁ (S n).g₂ sk.hy
    (mStar := freshThirdMsg cp.msg₁ cp.msg₂) hv₁
  obtain ⟨hne₁, hne₂⟩ := freshThirdMsg_ne hq cp.msg₁ cp.msg₂
  simp [bbLeakedPairForger, hrec, hver, hne₁, hne₂, queryPairSet]

/-- Whenever `2 < q n` and `pairGen` is supported on `ValidCollidingPair`, `bbLeakedPairForger`
wins `bbLeakedPairForgeryGame` with exact `Game.succProbability = 1`. -/
theorem succProbability_bbLeakedPairForgery_eq_one {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) → ProbComp (SignedPair (S n).G₁ (q n)))
    (hvalid : ∀ n sk cp, cp ∈ (ProbComp.eval (pairGen n sk)).support →
      ValidCollidingPair (S n).pair (S n).g₁ (S n).g₂ sk.x sk.y cp)
    {n : ℕ} (hq : 2 < q n) :
    Game.succProbability
      (bbLeakedPairForgeryGame S keyDist pairGen (bbLeakedPairForger S) n) = 1 := by
  rw [bbLeakedPairForgeryGame_forger_eq_pure_true S keyDist pairGen hvalid hq]
  simp [Game.succProbability]

end Cslib.Crypto.BonehBoyenSig
