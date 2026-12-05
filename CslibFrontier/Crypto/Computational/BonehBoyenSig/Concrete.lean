/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security Bounds, Salt Uniformity, and Collision Key Recovery for Boneh–Boyen Signatures

Packages the Boneh–Boyen short signature scheme
(`CslibFrontier/Crypto/Computational/BonehBoyenSig.lean`) into `Game.SuccWithin` concrete bounds:

1. **Exact `(q - 1)⁻¹` valid-salt uniformity & subset hitting bounds** over `fullSignProb`
   (`succProbability_fullSignProb_apply_mem`, `toOuterMeasure_fullSignProb_salt_mem_le`,
   `succProbability_fullSignProb_salt_mem_le`).
2. **Concrete chosen-message SUF-CMA / key-recovery / fresh-SDH decomposition** via
   `sdh_or_keyRecovery_of_forgery`: every chosen-message adversary (`ChosenMsgForger`, with
   `qS`-query predicate `WithinQueries`) splits pointwise between `bbCollisionExtractor`
   (`bbKeyRecoveryGame`) and `bbToFreshSDH` (`bbFreshSDHGame`), yielding conditional reduction
   step helpers `succWithin_bbSufCma_of_reduction_le` (`#5285`, `#11120` — leaving word-level
   running-time machine cost specialization separate).
3. **Exact `1`-probability Type-I key-recovery and signature-retargeting attacks** via
   `recoverY_of_sig_eq` (`bbCollisionRecoverAttacker`, `bbLeakPairForger`,
   `fullVerify_retargetSig`), refuting sub-`1` `Game.SuccWithin` over arbitrary resource
   predicates `Within` admitting the explicit attackers (`hA`).

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004 /
  Journal of Cryptology 21(2), pp. 149–177, 2008.
-/

@[expose] public section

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
def Setup.pk {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) : S.G₂ × S.G₂ :=
  (sk.x • S.g₂, sk.y • S.g₂)

private theorem Setup.g₂_ne_zero {q : ℕ} [Fact q.Prime] (S : Setup q) : S.g₂ ≠ 0 := by
  intro hg0
  apply S.hz
  rw [hg0, map_zero]

/-! ### Valid-salt uniformity and subset collision bounds -/

/-- Exact `(q - 1)⁻¹` single-signature mass under `fullSignProb`. -/
theorem succProbability_fullSignProb_apply_mem {q : ℕ} [Fact q.Prime] (S : Setup q)
    (sk : SecretKey q) {m r : ZMod q} (hsalt : sk.x + m + sk.y * r ≠ 0) :
    Game.succProbability
      ((ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map
        fun s => decide (s = fullSignVal S.g₁ sk.x sk.y m r)) =
      ((q - 1 : ℕ) : ℝ≥0)⁻¹ := by
  rw [Game.succProbability, PMF.map_apply, tsum_eq_single (fullSignVal S.g₁ sk.x sk.y m r)]
  · rw [eval_fullSignProb_apply_mem S.g₁ sk.hy hsalt]
    simp
  · intro s hs
    simp [hs]

private theorem map_salt_fullSignProb {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q)
    (m : ZMod q) :
    (ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map FullSig.salt =
      (@PMF.uniformOfFintype (ValidSalt sk.x sk.y m) _ (nonempty_validSalt sk.hy)).map
        Subtype.val := by
  have : Nonempty (ValidSalt sk.x sk.y m) := nonempty_validSalt sk.hy
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, fullSignVal]
  exact PMF.bind_pure_comp Subtype.val _

/-- Probability bound `(B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹` that `fullSignProb` draws a
salt lying in `B : Finset (ZMod q)`. -/
theorem toOuterMeasure_fullSignProb_salt_mem_le {q : ℕ} [Fact q.Prime] (S : Setup q)
    (sk : SecretKey q) (m : ZMod q) (B : Finset (ZMod q)) :
    (ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).toOuterMeasure {s | s.salt ∈ B} ≤
      (B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty (ValidSalt sk.x sk.y m) := nonempty_validSalt sk.hy
  have hpre :
      (ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).toOuterMeasure {s | s.salt ∈ B} =
        (@PMF.uniformOfFintype (ValidSalt sk.x sk.y m) _ _).toOuterMeasure
          {r : ValidSalt sk.x sk.y m | r.val ∈ B} := by
    have hlhs :
        (ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).toOuterMeasure {s | s.salt ∈ B} =
          ((ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map FullSig.salt).toOuterMeasure
            {r : ZMod q | r ∈ B} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hlhs, map_salt_fullSignProb, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, card_validSalt sk.hy]
  gcongr
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r₁ _ r₂ _ h => Subtype.ext h)

/-- Nonnegative-real `Game.succProbability` bound `(B.card : ℝ≥0) / (q - 1 : ℕ)` for hitting a
salt subset `B` under `fullSignProb`. -/
theorem succProbability_fullSignProb_salt_mem_le {q : ℕ} [Fact q.Prime] (S : Setup q)
    (sk : SecretKey q) (m : ZMod q) (B : Finset (ZMod q)) :
    Game.succProbability
      ((ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map
        fun s => decide (s.salt ∈ B)) ≤
      (B.card : ℝ≥0) / (q - 1 : ℕ) := by
  have hmeas :
      ((ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map
        fun s => decide (s.salt ∈ B)) true =
        (ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).toOuterMeasure {s | s.salt ∈ B} := by
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : s.salt ∈ B <;> simp [hs]
  have hle := toOuterMeasure_fullSignProb_salt_mem_le S sk m B
  rw [← hmeas] at hle
  have hpos : (q - 1 : ℕ) ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt).ne'
  have hne_top : ((B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos))
  have hreal : Game.succProbability
      ((ProbComp.eval (fullSignProb S.g₁ sk.x sk.y m sk.hy)).map
        fun s => decide (s.salt ∈ B)) ≤
      ((B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono hne_top hle
  simpa only [div_eq_mul_inv, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    using hreal

/-! ### Chosen-message forgery, key-recovery, and fresh-SDH concrete transfers -/

/-- State-carrying two-stage chosen-message Boneh–Boyen adversary family: Stage 1 chooses messages
`ms` and private state given `pk`; Stage 2 receives the signed replies and outputs `Out n`. -/
structure ChosenMsgAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (Out : ℕ → Type) where
  /-- Intermediate state retained between signing queries and output. -/
  State : ℕ → Type
  /-- Stage 1: choose signing-query messages and retain state given the public key. -/
  queries : ∀ n, (S n).G₂ × (S n).G₂ → ProbComp (List (ZMod (q n)) × State n)
  /-- Stage 2: produce output `Out n` given saved state and signed query replies. -/
  finish : ∀ n, State n → List (FullSig (S n).G₁ (q n)) → ProbComp (Out n)

/-- Two-stage chosen-message SUF-CMA forger family outputting `(mStar, sStar)`. -/
abbrev ChosenMsgForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) : Type _ :=
  ChosenMsgAdversary S (fun n => ZMod (q n) × FullSig (S n).G₁ (q n))

/-- Two-stage chosen-message key-recovery adversary family outputting `y' : ZMod (q n)`. -/
abbrev ChosenMsgKeyRecovery {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type _ :=
  ChosenMsgAdversary S (fun n => ZMod (q n))

/-- Two-stage chosen-message fresh-SDH solver outputting `(Q, mStar, sStar)`. -/
abbrev ChosenMsgSDH {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) : Type _ :=
  ChosenMsgAdversary S
    (fun n => Finset (ZMod (q n) × ZMod (q n)) × ZMod (q n) × FullSig (S n).G₁ (q n))

/-- Query-budget predicate: every Stage-1 message batch chosen at parameter `n` has length at most
`qS`. -/
def WithinQueries {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {S : ∀ n, Setup (q n)}
    {Out : ℕ → Type} (n qS : ℕ) (A : ChosenMsgAdversary S Out) : Prop :=
  ∀ pk ms st, (ms, st) ∈ (ProbComp.eval (A.queries n pk)).support → ms.length ≤ qS

/-- Sign a list of messages sequentially using independent fresh uniform valid salts. -/
noncomputable def signMessageList {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) :
    List (ZMod q) → ProbComp (List (FullSig S.G₁ q))
  | [] => pure []
  | m :: ms => do
    let s ← fullSignProb S.g₁ sk.x sk.y m sk.hy
    let rest ← signMessageList S sk ms
    return s :: rest

/-- Message-salt query pair `Finset` recorded from messages `ms` and signature list `sigs`. -/
def queryPairSet {q : ℕ} {G₁ : Type} (ms : List (ZMod q)) (sigs : List (FullSig G₁ q)) :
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
noncomputable def runChosenMsgGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (keyDist : ∀ n, PMF (SecretKey (q n))) {Out : ℕ → Type} (A : ChosenMsgAdversary S Out)
    (pred : ∀ n, SecretKey (q n) → List (ZMod (q n)) → List (FullSig (S n).G₁ (q n)) →
      Out n → Bool)
    (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    let pk := (S n).pk sk
    (ProbComp.eval (A.queries n pk)).bind fun qs =>
      (ProbComp.eval (signMessageList (S n) sk qs.1)).bind fun sigs =>
        (ProbComp.eval (A.finish n qs.2 sigs)).map fun out => pred n sk qs.1 sigs out

/-- Chosen-message SUF-CMA game for full Boneh–Boyen signatures. -/
noncomputable def bbSufCmaGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (keyDist : ∀ n, PMF (SecretKey (q n))) (A : ChosenMsgForger S) (n : ℕ) : Game :=
  runChosenMsgGame S keyDist A
    (fun n sk ms sigs res =>
      decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂) (sk.y • (S n).g₂)
        res.1 res.2 ∧ (res.1, res.2.salt) ∉ queryPairSet ms sigs))
    n

/-- Chosen-message secret-`y` recovery game. -/
noncomputable def bbKeyRecoveryGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (keyDist : ∀ n, PMF (SecretKey (q n))) (K : ChosenMsgKeyRecovery S) (n : ℕ) : Game :=
  runChosenMsgGame S keyDist K (fun _ sk _ _ y' => decide (y' = sk.y)) n

/-- Chosen-message fresh-SDH exponent relation game matching the right disjunct of
`sdh_or_keyRecovery_of_forgery`. -/
noncomputable def bbFreshSDHGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (keyDist : ∀ n, PMF (SecretKey (q n))) (F : ChosenMsgSDH S) (n : ℕ) : Game :=
  runChosenMsgGame S keyDist F
    (fun n sk _ _ (Q, mStar, sStar) =>
      let cStar := mStar + sk.y * sStar.salt
      decide (sk.x + cStar ≠ 0 ∧ cStar ∉ Q.image (fun p => p.1 + sk.y * p.2) ∧
        (sk.x + cStar) • sStar.sig = (S n).g₁))
    n

/-- Public-key-only collision extractor turning a `ChosenMsgForger` into a `ChosenMsgKeyRecovery`
adversary with the same signing queries by searching `(ms.zip sigs)` for any salt collision whose
`recoverY` matches `pk.2 = y • g₂`. -/
noncomputable def bbCollisionExtractor {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {S : ∀ n, Setup (q n)} (A : ChosenMsgForger S) : ChosenMsgKeyRecovery S where
  State n := ((S n).G₂ × (S n).G₂) × List (ZMod (q n)) × A.State n
  queries n pk := do
    let qs ← A.queries n pk
    return (qs.1, (pk, qs.1, qs.2))
  finish n st sigs := do
    let (pk, ms, ast) := st
    let (mStar, sStar) ← A.finish n ast sigs
    return (((ms.zip sigs).find? fun p =>
      decide (sStar.salt ≠ p.2.salt ∧
        recoverY mStar sStar.salt p.1 p.2.salt • (S n).g₂ = pk.2)).elim 0
      fun p => recoverY mStar sStar.salt p.1 p.2.salt)

/-- Chosen-message query forwarding turning a `ChosenMsgForger` into a `ChosenMsgSDH` solver with
the same signing queries. -/
noncomputable def bbToFreshSDH {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {S : ∀ n, Setup (q n)}
    (A : ChosenMsgForger S) : ChosenMsgSDH S where
  State n := List (ZMod (q n)) × A.State n
  queries n pk := do
    let qs ← A.queries n pk
    return (qs.1, (qs.1, qs.2))
  finish n st sigs := do
    let res ← A.finish n st.2 sigs
    return (queryPairSet st.1 sigs, res.1, res.2)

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

/-- `bbToFreshSDH` preserves the Stage-1 signing query budget `qS`. -/
theorem withinQueries_bbToFreshSDH {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {S : ∀ n, Setup (q n)} {n qS : ℕ} {A : ChosenMsgForger S}
    (hA : WithinQueries n qS A) :
    WithinQueries n qS (bbToFreshSDH A) := by
  dsimp only [WithinQueries, bbToFreshSDH]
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
    (hpred_iff : ∀ p, pred p = true ↔
      sStar.salt ≠ p.2.salt ∧ recoverY mStar sStar.salt p.1 p.2.salt • S.g₂ = sk.y • S.g₂)
    (hex : ∃ p ∈ queryPairSet ms sigs,
      sStar.salt ≠ p.2 ∧ recoverY mStar sStar.salt p.1 p.2 = sk.y) :
    (((ms.zip sigs).find? pred).elim 0 fun p => recoverY mStar sStar.salt p.1 p.2.salt) =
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
    exact hf ((hpred_iff (m₀, s₀)).mpr ⟨hne, by rw [hrec]⟩)
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hpred
  rw [hp, Option.elim_some]
  exact smul_g₂_eq _ ((hpred_iff p).mp (List.find?_some hp)).2

private theorem succProbability_map_le_add_of_imp {α : Type*} (d : PMF α) (p q r : α → Bool)
    (himp : ∀ a ∈ d.support, p a = true → q a = true ∨ r a = true) :
    Game.succProbability (d.map p) ≤
      Game.succProbability (d.map q) + Game.succProbability (d.map r) := by
  have hle_enn : (d.map p) true ≤ (d.map q) true + (d.map r) true := by
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ d.support
    · by_cases hpa : p a = true
      · rcases himp a ha hpa with hqa | hra
        · simp [hpa, hqa]
        · simp [hpa, hra]
      · have hpa' : true ≠ p a := fun h => hpa h.symm
        simp [hpa']
    · simp [(PMF.apply_eq_zero_iff d a).mpr ha]
  calc
    Game.succProbability (d.map p) ≤ ((d.map q) true + (d.map r) true).toNNReal :=
      ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
        hle_enn
    _ = Game.succProbability (d.map q) + Game.succProbability (d.map r) :=
      ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem joint_succProbability_bbSufCma_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (A : ChosenMsgForger S)
    (n : ℕ) :
    Game.succProbability (bbSufCmaGame S keyDist A n) ≤
      Game.succProbability (bbKeyRecoveryGame S keyDist (bbCollisionExtractor A) n) +
        Game.succProbability (bbFreshSDHGame S keyDist (bbToFreshSDH A) n) := by
  let joint : PMF (SecretKey (q n) × (List (ZMod (q n)) × A.State n) ×
      List (FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n))) :=
    (keyDist n).bind fun sk =>
      (ProbComp.eval (A.queries n ((S n).pk sk))).bind fun qs =>
        (ProbComp.eval (signMessageList (S n) sk qs.1)).bind fun sigs =>
          (ProbComp.eval (A.finish n qs.2 sigs)).map fun res => (sk, qs, sigs, res)
  have h1 : bbSufCmaGame S keyDist A n =
      joint.map (fun t =>
        decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (t.1.x • (S n).g₂) (t.1.y • (S n).g₂)
          t.2.2.2.1 t.2.2.2.2 ∧ (t.2.2.2.1, t.2.2.2.2.salt) ∉ queryPairSet t.2.1.1 t.2.2.1)) := by
    simp [bbSufCmaGame, runChosenMsgGame, joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h2 : bbKeyRecoveryGame S keyDist (bbCollisionExtractor A) n =
      joint.map (fun t =>
        decide ((((t.2.1.1.zip t.2.2.1).find? (fun p =>
          decide (t.2.2.2.2.salt ≠ p.2.salt ∧
            recoverY t.2.2.2.1 t.2.2.2.2.salt p.1 p.2.salt • (S n).g₂ =
              t.1.y • (S n).g₂))).elim 0
          (fun p => recoverY t.2.2.2.1 t.2.2.2.2.salt p.1 p.2.salt)) = t.1.y)) := by
    simp [bbKeyRecoveryGame, runChosenMsgGame, bbCollisionExtractor, Setup.pk, joint,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h3 : bbFreshSDHGame S keyDist (bbToFreshSDH A) n =
      joint.map (fun t =>
        let Q := queryPairSet t.2.1.1 t.2.2.1
        let cStar := t.2.2.2.1 + t.1.y * t.2.2.2.2.salt
        decide (t.1.x + cStar ≠ 0 ∧ cStar ∉ Q.image (fun p => p.1 + t.1.y * p.2) ∧
          (t.1.x + cStar) • t.2.2.2.2.sig = (S n).g₁)) := by
    simp [bbFreshSDHGame, runChosenMsgGame, bbToFreshSDH, joint,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [h1, h2, h3]
  refine succProbability_map_le_add_of_imp joint _ _ _ ?_
  rintro ⟨sk, qs, sigs, ⟨mStar, sStar⟩⟩ _ hwin
  simp only [decide_eq_true_eq] at hwin ⊢
  rcases sdh_or_keyRecovery_of_forgery (S n).pair (S n).g₁ (S n).g₂ (S n).hz (S n).hnondeg
      hwin.1 hwin.2 with hex | ⟨hne, hfresh, hsdh, _⟩
  · left
    exact bbCollisionExtractor_hits (S n) sk _ (fun _ => decide_eq_true_iff) hex
  · right
    exact ⟨hne, hfresh, hsdh⟩

/-- Pointwise chosen-message SUF-CMA probability bound decomposing `bbSufCmaGame` into
`bbKeyRecoveryGame` on `bbCollisionExtractor A` plus `bbFreshSDHGame` on `bbToFreshSDH A`. -/
private theorem succProbability_bbSufCmaGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n))) (A : ChosenMsgForger S)
    (n : ℕ) :
    Game.succProbability (bbSufCmaGame S keyDist A n) ≤
      Game.succProbability (bbKeyRecoveryGame S keyDist (bbCollisionExtractor A) n) +
        Game.succProbability (bbFreshSDHGame S keyDist (bbToFreshSDH A) n) :=
  joint_succProbability_bbSufCma_le S keyDist A n

/-- Conditional step helper (`#5285`, `#11120`): derives `Game.SuccWithin` SUF-CMA security for full
Boneh–Boyen signatures from concrete `bbKeyRecoveryGame` and `bbFreshSDHGame` bounds together
with resource-preservation maps for `bbCollisionExtractor` and `bbToFreshSDH` (leaving word-level
machine-cost specialization open). -/
theorem succWithin_bbSufCma_of_reduction_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    {Res ResKR ResSDH : Type*}
    {Within : ℕ → Res → ChosenMsgForger S → Prop}
    {WithinKR : ℕ → ResKR → ChosenMsgKeyRecovery S → Prop}
    {WithinSDH : ℕ → ResSDH → ChosenMsgSDH S → Prop}
    {εKR : ℕ → ResKR → ℝ≥0} {εSDH : ℕ → ResSDH → ℝ≥0}
    (hkr : Game.SuccWithin (bbKeyRecoveryGame S keyDist) WithinKR εKR)
    (hsdh : Game.SuccWithin (bbFreshSDHGame S keyDist) WithinSDH εSDH)
    (mapKR : ℕ → Res → ResKR) (mapSDH : ℕ → Res → ResSDH)
    (hwithinKR : ∀ n r A, Within n r A → WithinKR n (mapKR n r) (bbCollisionExtractor A))
    (hwithinSDH : ∀ n r A, Within n r A → WithinSDH n (mapSDH n r) (bbToFreshSDH A)) :
    Game.SuccWithin (bbSufCmaGame S keyDist) Within
      (fun n r => εKR n (mapKR n r) + εSDH n (mapSDH n r)) := by
  intro n r A hA
  exact (succProbability_bbSufCmaGame_le S keyDist A n).trans
    (add_le_add (hkr n (mapKR n r) _ (hwithinKR n r A hA))
      (hsdh n (mapSDH n r) _ (hwithinSDH n r A hA)))

/-! ### Exact `1`-probability Type-I key recovery and signature retargeting attacks -/

/-- Valid colliding signature pair `((m₁, s₁), (m₂, s₂))` under secret key `sk` sharing
`s₁.sig = s₂.sig` with distinct salts `s₁.salt ≠ s₂.salt`. -/
def ValidCollidingPair {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q)
    (pair : (ZMod q × FullSig S.G₁ q) × (ZMod q × FullSig S.G₁ q)) : Prop :=
  let ((m₁, s₁), (m₂, s₂)) := pair
  fullVerify S.pair S.g₁ S.g₂ (sk.x • S.g₂) (sk.y • S.g₂) m₁ s₁ ∧
    fullVerify S.pair S.g₁ S.g₂ (sk.x • S.g₂) (sk.y • S.g₂) m₂ s₂ ∧
    s₁.sig = s₂.sig ∧ s₁.salt ≠ s₂.salt

/-- Canonical colliding signature pair `(m₁ = 1 - x, r₁ = 0)` and `(m₂ = 1 - x - y, r₂ = 1)`
produced by `fullSignVal` for any prime `q` and secret key `sk`. -/
def canonicalCollidingPair {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) :
    (ZMod q × FullSig S.G₁ q) × (ZMod q × FullSig S.G₁ q) :=
  ((1 - sk.x, fullSignVal S.g₁ sk.x sk.y (1 - sk.x) 0),
    (1 - sk.x - sk.y, fullSignVal S.g₁ sk.x sk.y (1 - sk.x - sk.y) 1))

/-- `canonicalCollidingPair S sk` is always a `ValidCollidingPair`. -/
theorem validCollidingPair_canonical {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q) :
    ValidCollidingPair S sk (canonicalCollidingPair S sk) := by
  have h1 : sk.x + (1 - sk.x) + sk.y * 0 ≠ 0 := by
    have : sk.x + (1 - sk.x) + sk.y * 0 = 1 := by ring
    rw [this]
    exact one_ne_zero
  have h2 : sk.x + (1 - sk.x - sk.y) + sk.y * 1 ≠ 0 := by
    have : sk.x + (1 - sk.x - sk.y) + sk.y * 1 = 1 := by ring
    rw [this]
    exact one_ne_zero
  refine ⟨fullVerify_fullSignVal S.pair S.g₁ S.g₂ h1, fullVerify_fullSignVal S.pair S.g₁ S.g₂ h2,
    ?_, zero_ne_one⟩
  have hlin₁ : sk.x + (1 - sk.x) + sk.y * 0 = 1 := by ring
  have hlin₂ : sk.x + (1 - sk.x - sk.y) + sk.y * 1 = 1 := by ring
  simp only [fullSignVal]
  rw [hlin₁, hlin₂]

/-- Adversary type for key recovery given public key `pk` and a pair of signed messages. -/
abbrev CollidingPairKeyAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G₂ × (S n).G₂ →
    (ZMod (q n) × FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n)) →
    ProbComp (ZMod (q n))

/-- Colliding-signature key-recovery game parameterized by a colliding-pair sampler `pairGen`. -/
noncomputable def bbCollidingPairKeyRecoveryGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) →
      ProbComp ((ZMod (q n) × FullSig (S n).G₁ (q n)) ×
        (ZMod (q n) × FullSig (S n).G₁ (q n))))
    (K : CollidingPairKeyAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let pairs ← pairGen n sk
      let y' ← K n ((S n).pk sk) pairs
      return decide (y' = sk.y)

/-- Explicit Type-I key-recovery attacker computing `recoverY m₁ s₁.salt m₂ s₂.salt`. -/
def bbCollisionRecoverAttacker {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    CollidingPairKeyAdversary S :=
  fun _ _ pairs =>
    let ((m₁, s₁), (m₂, s₂)) := pairs
    pure (recoverY m₁ s₁.salt m₂ s₂.salt)

/-- `bbCollisionRecoverAttacker` recovers `sk.y` with exact probability `1` on every sampler
supported on `ValidCollidingPair`. -/
theorem succProbability_bbCollidingKeyRecovery_eq_one {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) →
      ProbComp ((ZMod (q n) × FullSig (S n).G₁ (q n)) ×
        (ZMod (q n) × FullSig (S n).G₁ (q n))))
    (hvalid : ∀ n sk pairs,
      pairs ∈ (ProbComp.eval (pairGen n sk)).support → ValidCollidingPair (S n) sk pairs)
    (n : ℕ) :
    Game.succProbability
      (bbCollidingPairKeyRecoveryGame S keyDist pairGen (bbCollisionRecoverAttacker S) n) = 1 := by
  have hpure :
      bbCollidingPairKeyRecoveryGame S keyDist pairGen (bbCollisionRecoverAttacker S) n =
        PMF.pure true := by
    rw [bbCollidingPairKeyRecoveryGame]
    have hsk (sk : SecretKey (q n)) :
        ProbComp.eval (do
          let pairs ← pairGen n sk
          let y' ← bbCollisionRecoverAttacker S n ((S n).pk sk) pairs
          return decide (y' = sk.y)) = PMF.pure true := by
      rw [← PMF.bind_const (ProbComp.eval (pairGen n sk)) (PMF.pure true)]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, bbCollisionRecoverAttacker, pure_bind]
      refine PMF.ext fun b => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun pairs => ?_
      by_cases hmem : pairs ∈ (ProbComp.eval (pairGen n sk)).support
      · obtain ⟨hv₁, hv₂, hsig, hsalt⟩ := hvalid n sk pairs hmem
        have hrec := recoverY_of_sig_eq (S n).pair (S n).g₁ (S n).g₂ (S n).hz
          hv₁ hv₂ hsig hsalt
        simp [hrec]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
    simp only [hsk, PMF.bind_const]
  rw [hpure]
  simp [Game.succProbability]

/-- Any resource predicate `Within` admitting `bbCollisionRecoverAttacker` refutes sub-`1`
`Game.SuccWithin` key-recovery security. -/
theorem not_bbCollidingKeyRecovery_succWithin_of_admits {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (pairGen : ∀ n, SecretKey (q n) →
      ProbComp ((ZMod (q n) × FullSig (S n).G₁ (q n)) ×
        (ZMod (q n) × FullSig (S n).G₁ (q n))))
    (hvalid : ∀ n sk pairs,
      pairs ∈ (ProbComp.eval (pairGen n sk)).support → ValidCollidingPair (S n) sk pairs)
    {Resource : Type*} (Within : ℕ → Resource → CollidingPairKeyAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (bbCollisionRecoverAttacker S)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (bbCollidingPairKeyRecoveryGame S keyDist pairGen) Within ε := by
  intro hsucc
  have heq := succProbability_bbCollidingKeyRecovery_eq_one S keyDist pairGen hvalid n
  have hle := hsucc n r (bbCollisionRecoverAttacker S) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Retarget an existing full signature `(m₁, s₁)` onto any message `mStar` once `y` is known:
`sStar = ⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩`. -/
def retargetSig {q : ℕ} {G₁ : Type} (y m₁ : ZMod q) (s₁ : FullSig G₁ q) (mStar : ZMod q) :
    FullSig G₁ q :=
  ⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩

/-- Correctness and freshness of `retargetSig`: whenever `s₁` verifies on `m₁` and `y ≠ 0`,
`retargetSig y m₁ s₁ mStar` verifies on `mStar` and differs in `(m, salt)` whenever `mStar ≠ m₁`. -/
theorem fullVerify_retargetSig {q : ℕ} [Fact q.Prime] (S : Setup q) (sk : SecretKey q)
    {m₁ mStar : ZMod q} {s₁ : FullSig S.G₁ q}
    (hv : fullVerify S.pair S.g₁ S.g₂ (sk.x • S.g₂) (sk.y • S.g₂) m₁ s₁) :
    fullVerify S.pair S.g₁ S.g₂ (sk.x • S.g₂) (sk.y • S.g₂) mStar
      (retargetSig sk.y m₁ s₁ mStar) := by
  have hlin : sk.x • S.g₂ + mStar • S.g₂ + (s₁.salt + sk.y⁻¹ * (m₁ - mStar)) • (sk.y • S.g₂) =
      sk.x • S.g₂ + m₁ • S.g₂ + s₁.salt • (sk.y • S.g₂) := by
    simp only [smul_smul, ← add_smul]
    congr 1
    calc
      sk.x + mStar + (s₁.salt + sk.y⁻¹ * (m₁ - mStar)) * sk.y
        = sk.x + mStar + s₁.salt * sk.y + (m₁ - mStar) * (sk.y⁻¹ * sk.y) := by ring
      _ = sk.x + mStar + s₁.salt * sk.y + (m₁ - mStar) * 1 := by
          rw [inv_mul_cancel₀ sk.hy]
      _ = sk.x + m₁ + s₁.salt * sk.y := by ring
  rw [fullVerify, retargetSig, hlin]
  exact hv

/-- Active `1`-query `ChosenMsgForger` breaking `bbSufCmaGame` with probability `1` when supplied
any valid colliding pair from `leak y` (recovering `y` from `recoverY`, querying `m₁ := 0`, and
retargeting the returned signature onto `mStar := 1`). -/
def bbLeakPairForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (leak : ∀ n, (S n).G₂ × (S n).G₂ →
      (ZMod (q n) × FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n))) :
    ChosenMsgForger S where
  State n := ZMod (q n)
  queries n pk :=
    let ((m₁, s₁), (m₂, s₂)) := leak n pk
    pure ([0], recoverY m₁ s₁.salt m₂ s₂.salt)
  finish n y' sigs :=
    let s₁ := sigs.headD ⟨(S n).g₁, 0⟩
    pure (1, retargetSig y' 0 s₁ 1)

/-- `bbLeakPairForger` uses at most `1` signing query (`WithinQueries n 1`). -/
theorem withinQueries_bbLeakPairForger {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (leak : ∀ n, (S n).G₂ × (S n).G₂ →
      (ZMod (q n) × FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n)))
    (n : ℕ) :
    WithinQueries n 1 (bbLeakPairForger S leak) := by
  dsimp only [WithinQueries, bbLeakPairForger]
  intro pk ms st hmem
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  obtain ⟨rfl, -⟩ := hmem
  simp

/-- Whenever `leak n ((S n).pk sk)` produces a `ValidCollidingPair`, `bbLeakPairForger` wins
`bbSufCmaGame` with exact probability `1`. -/
theorem succProbability_bbLeakPairForger_eq_one {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (leak : ∀ n, (S n).G₂ × (S n).G₂ →
      (ZMod (q n) × FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n)))
    (hvalid : ∀ n sk, ValidCollidingPair (S n) sk (leak n ((S n).pk sk))) (n : ℕ) :
    Game.succProbability (bbSufCmaGame S keyDist (bbLeakPairForger S leak) n) = 1 := by
  have hpure : bbSufCmaGame S keyDist (bbLeakPairForger S leak) n = PMF.pure true := by
    rw [bbSufCmaGame, runChosenMsgGame]
    have hsk (sk : SecretKey (q n)) :
        ((ProbComp.eval ((bbLeakPairForger S leak).queries n ((S n).pk sk))).bind fun qs =>
          (ProbComp.eval (signMessageList (S n) sk qs.1)).bind fun sigs =>
            (ProbComp.eval ((bbLeakPairForger S leak).finish n qs.2 sigs)).map fun res =>
              decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂) (sk.y • (S n).g₂)
                res.1 res.2 ∧ (res.1, res.2.salt) ∉ queryPairSet qs.1 sigs)) = PMF.pure true := by
      obtain ⟨hv₁, hv₂, hsig, hsalt⟩ := hvalid n sk
      have hrec := recoverY_of_sig_eq (S n).pair (S n).g₁ (S n).g₂ (S n).hz
        hv₁ hv₂ hsig hsalt
      simp only [bbLeakPairForger, ProbComp.eval_pure, PMF.pure_bind, signMessageList,
        ProbComp.eval_bind, hrec]
      rw [PMF.bind_bind]
      simp only [PMF.pure_bind, List.headD_cons, PMF.pure_map]
      have : Nonempty (ValidSalt sk.x sk.y 0) := nonempty_validSalt sk.hy
      have hconst : ∀ s ∈ (ProbComp.eval (fullSignProb (S n).g₁ sk.x sk.y 0 sk.hy)).support,
          decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂) (sk.y • (S n).g₂)
            1 (retargetSig sk.y 0 s 1) ∧
            (1, (retargetSig sk.y 0 s 1).salt) ∉ queryPairSet [0] [s]) = true := by
        intro s hs
        have hvs := fullVerify_of_mem_support_fullSignProb (S n).pair (S n).g₁ (S n).g₂ sk.hy hs
        have hret := fullVerify_retargetSig (S n) sk (m₁ := 0) (mStar := 1) hvs
        have hfresh : (1, (retargetSig sk.y 0 s 1).salt) ∉ queryPairSet [0] [s] := by
          simp [queryPairSet, zero_ne_one.symm]
        exact decide_eq_true ⟨hret, hfresh⟩
      ext b
      rw [PMF.bind_apply]
      calc
        ∑' a, (ProbComp.eval (fullSignProb (S n).g₁ sk.x sk.y 0 sk.hy)) a *
            (PMF.pure (decide (fullVerify (S n).pair (S n).g₁ (S n).g₂ (sk.x • (S n).g₂)
              (sk.y • (S n).g₂) 1 (retargetSig sk.y 0 a 1) ∧
              (1, (retargetSig sk.y 0 a 1).salt) ∉ queryPairSet [0] [a]))) b
          = ∑' a, (ProbComp.eval (fullSignProb (S n).g₁ sk.x sk.y 0 sk.hy)) a *
              (PMF.pure true) b := by
            refine tsum_congr fun a => ?_
            by_cases ha : a ∈ (ProbComp.eval (fullSignProb (S n).g₁ sk.x sk.y 0 sk.hy)).support
            · rw [hconst a ha]
            · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]
        _ = (PMF.pure true) b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp only [hsk, PMF.bind_const]
  rw [hpure]
  simp [Game.succProbability]

/-- Any resource predicate `Within` admitting `bbLeakPairForger` refutes sub-`1` `Game.SuccWithin`
SUF-CMA security for Boneh–Boyen signatures. -/
theorem not_bbSufCma_succWithin_of_admits {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (SecretKey (q n)))
    (leak : ∀ n, (S n).G₂ × (S n).G₂ →
      (ZMod (q n) × FullSig (S n).G₁ (q n)) × (ZMod (q n) × FullSig (S n).G₁ (q n)))
    (hvalid : ∀ n sk, ValidCollidingPair (S n) sk (leak n ((S n).pk sk)))
    {Resource : Type*} (Within : ℕ → Resource → ChosenMsgForger S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (bbLeakPairForger S leak)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (bbSufCmaGame S keyDist) Within ε := by
  intro hsucc
  have heq := succProbability_bbLeakPairForger_eq_one S keyDist leak hvalid n
  have hle := hsucc n r (bbLeakPairForger S leak) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.BonehBoyenSig
