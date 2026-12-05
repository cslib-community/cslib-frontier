/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.Hybrid.Concrete
import CslibFrontier.Crypto.Computational.MAC.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete resource-transfer and IT tests for Hybrid Encryption and PRF-to-MAC (`SUFCMAVq`)

Exercises `CslibFrontier/Crypto/Computational/Encryption/Hybrid/Concrete.lean` and
`CslibFrontier/Crypto/Computational/MAC/Concrete.lean` at explicit security parameters (`n = 128`,
`n = 64`) as an ordinary `module` client:

* **Unconditional information-theoretic concrete instances (zero assumed security premises):**
  * `dem_otpWord_indistinguishableWithin_zero`: proves exact `0`-advantage concrete `demKeyGame`
    security and genuine `n`-bit plaintext invertibility (`otpKeyWordDecrypt_otpKeyWordEncrypt`)
    for `otpKeyWordEncrypt id` at `n = 128` (against unbounded/any-time `WordAdversary` with
    ciphertext cap `id`).
  * `secretKeyTagMAC_sufCma_zero_and_vq_128`: constructs a genuine positive-width `MACScheme`
    (`secretKeyTagMAC`, `n`-bit keys) and proves `SUFCMA` bound `1 / 2 ^ 128` unconditionally for
    all `0`-signing-query forgers, feeding it directly into `sufCmaVq_succWithin_withinQueries_add`
    and `sufCmaVq_succWithin_withinQueries` at `(q_s = 0, q_v = 8)` to obtain concrete
    `SUFCMAVq` bounds `8 * (1 / 2 ^ 128) + 8 / 2 ^ 128` and `8 / 2 ^ 128` without assumptions.
* **Finite conditional IND-CPA resource transfers & non-vacuity (`#5285`, `#11120`):** checks
  `hybrid_otpWord_indistinguishableWithin` (with `kemInLen := hw.kemChallengeLen id`,
  `demCtLen := hw.demCiphertextLen id`, and proven `εDem = 0`, parameterized on a finite-transfer
  KEM premise `hKem` whose transition-only `εKem` is non-negligible without `#5285` description
  budgets), `hybrid_indistinguishableWithin_two_mul`, and
  `hybrid_indistinguishableWithin_restrict_of_reduction_le`, and refutes concrete advantage
  `≤ 1 / 2` on a plaintext-leaking DEM (`leakDEM`).
* **Finite conditional IND-CCA2 transfers:** checks `CCA2WithinQueries` boundaries (`(1, 0)` vs
  `(0, 0)`) and exercises `hybridCCA_indistinguishableWithin_queries` (`12` KEM / `13` DEM queries
  at `q = ⟨4, 8⟩`) and `hybridCCA_indistinguishableWithin_of_reduction_le` (conditional query /
  reduction-time transfers, not standalone computational security bounds).
* **PRF-to-MAC & Verification Queries:** checks `WithinVqQueries` boundaries (`(0, 1)` vs `(0, 0)`),
  refutes concrete unforgeability `≤ 1 / 2` on `alwaysAcceptMAC`, checks finite conditional
  query-transfer formulas comparing `q_v * ε_SUF`, exact divisibility (`8 ∣ 2 ^ 128`), and
  `ε_PRF + q_v / 2 ^ 128` for separate `family₁₂₈` and `family₆₄` instances, plus
  `_of_reduction_le` helper steps (`PrfMacWithinReduction`, `VqPrfMacWithinReduction`).

For uniform asymptotic `INDCPA`, `INDCPAOn`, `INDCCA2On`, `SUFCMA`, `EUFCMA`, and `SUFCMAVq`
headlines, see `Hybrid.lean`, `Hybrid/CompositionCCA.lean`, `MAC.lean`, and
`MAC/VerificationQueries.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteHybridMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open Cslib.Crypto.Encryption
open scoped NNReal ENNReal

/-! ### 1. Positive-width OTP DEM, decryptable hybrid IND-CPA, and non-vacuity -/

/-- Unconditional positive-width (`n = 128`) DEM concrete security and correctness witness:
`otpKeyWordEncrypt id` achieves exact `0` advantage in `demKeyGame` against every `WordAdversary`
with genuine `id n`-bit decryption `otpKeyWordDecrypt id`. -/
theorem dem_otpWord_indistinguishableWithin_zero :
    Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame id (otpKeyWordEncrypt id) adversary false n).eval)
      (fun adversary n => (demKeyGame id (otpKeyWordEncrypt id) adversary true n).eval)
      (AdversaryWithinTimeUpTo encBits (fun _ => 0) (fun n _ => n)) (fun _ _ => 0) ∧
    (∀ (k m : List Bool), m.length = 128 →
      ∀ ct ∈ (otpKeyWordEncrypt id 128 k m).eval.support,
        ct.length = 128 ∧ otpKeyWordDecrypt id 128 k ct = m) := by
  refine ⟨fun n _ adversary _ => ?_, fun k m hm ct hct => ?_⟩
  · dsimp only
    rw [eval_demKeyGame_otpKeyWordEncrypt_false_eq_true id n adversary, Game.advantage_self]
  · simp only [otpKeyWordEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    exact ⟨BitString.length_listXor 128 [k, m], otpKeyWordDecrypt_otpKeyWordEncrypt id 128 k hm⟩

/-- Finite conditional KEM–DEM transfer (`hybrid_otpWord_indistinguishableWithin`) on a correct
PPT KEM `(keyGen, encaps, decaps)` producing `n`-bit shared keys and `otpKeyWordEncrypt id` (proven
unconditionally information-theoretically secure with `εDem = 0` and decrypted via
`otpKeyWordDecrypt id`): transfers any support-covering transition-only KEM bound `hKem` to
`2 * εKem` at `n = 128`. Note (`#5285`, `#11120`): under transition-only `WithinTimeUpTo`, `εKem`
cannot be negligible for a correct KEM without description budgets, so this is a finite conditional
resource transfer rather than a standalone concrete computational security theorem. -/
example
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ kc ∈ (encaps n keys.1).eval.support,
      decaps n keys.2 kc.2 = some kc.1 ∧ kc.1.length = n)
    {εKem : ℕ → ℕ → ℝ≥0} :
    ∃ (hw : HybridWithin encBits keyGen encaps (otpKeyWordEncrypt id)),
      (∀ (n : ℕ) (keys kc : List Bool × List Bool) (m ct : List Bool),
        keys ∈ (keyGen n).eval.support → kc ∈ (encaps n keys.1).eval.support → m.length = n →
        ct ∈ (otpKeyWordEncrypt id n kc.1 m).eval.support →
        otpKeyWordDecrypt id n (Option.getD (decaps n keys.2 kc.2) []) ct = m) ∧
      let kemInLen := hw.kemChallengeLen id
      let demCtLen := hw.demCiphertextLen id
      let advPkLen := hw.hybridPkLen kemInLen
      let advCtLen := hw.hybridCtLen kemInLen demCtLen
      Game.IndistinguishableWithin
          (fun D n => (kemRealGame keyGen encaps D n).eval)
          (fun D n => (kemIdealGame id keyGen encaps D n).eval)
          (Game.WithinTimeUpTo encBool kemInLen) εKem →
        Game.IndistinguishableWithin
          (fun adversary n =>
            (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt id)) adversary false n).eval)
          (fun adversary n =>
            (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt id)) adversary true n).eval)
          (AdversaryWithinTimeUpTo encBits advPkLen advCtLen)
          (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r)) := by
  obtain ⟨hw, _⟩ := nonempty_hybridWithin_of_isPPT (encMsg := encBits) hkeyGen hencaps
    (isPPTOn_otpKeyWordEncrypt ComputableInPolyTime.id')
  refine ⟨hw, fun n keys kc m ct hkeys hkc hm hct => ?_, fun hKem => ?_⟩
  · obtain ⟨hdec, _⟩ := hcorrect n keys hkeys kc hkc
    simp only [otpKeyWordEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rw [hdec]
    exact otpKeyWordDecrypt_otpKeyWordEncrypt id n kc.1 hm
  · exact hybrid_otpWord_indistinguishableWithin id hw
      (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
      (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)
      (fun _ => le_rfl) (fun n t₁ => hw.demCiphertextLen_le_at_demChooseTime id n t₁) hKem

/-- Specialized `n = 128` concrete numerical hybrid IND-CPA bound via
`hybrid_indistinguishableWithin_two_mul` (explicitly parameterized on `hKem`, `hDem`, and
support-covering `hkemSupp` / `hdemSupp`; for uniform asymptotic `INDCPA`, see
`KEMINDCPA.hybrid_indcpa` in `Hybrid.lean`). -/
example {Msg : Type} {encMsg : Msg ↪ List Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen advPkLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁, 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤
      advCtLen n t₁)
    (hctDem : ∀ n t₁, 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤
      advCtLen n t₁)
    (hkemSupp : ∀ n, hw.kemChallengeLen keyLen n ≤ kemInLen n)
    (hdemSupp : ∀ n t₁, hw.demCiphertextLen keyLen n t₁ ≤ demCtLen n (hw.demChooseTime n t₁))
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (Game.WithinTimeUpTo encBool kemInLen) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem)
    {r : ℕ × ℕ} {adversary : AdversaryOf Msg}
    (hW : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen 128 r adversary) :
    Game.advantage
      (game keyGen (hybridEncrypt encaps encryptSym) adversary false 128).eval
      (game keyGen (hybridEncrypt encaps encryptSym) adversary true 128).eval ≤
      2 * εKem 128 (hw.kemHiddenBitTime kemInLen 128 r) + εDem 128 (hw.demTime demCtLen 128 r) :=
  hybrid_indistinguishableWithin_two_mul keyLen hw hpk hkg hctKem hctDem hkemSupp hdemSupp
    hKem hDem 128 r adversary hW

/-- Smoke check for conditional restriction helper
`hybrid_indistinguishableWithin_restrict_of_reduction_le`. -/
example {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Resource : Type*} {Within : ℕ → Resource → AdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hUnrest : Game.IndistinguishableWithin
      (fun adversary n => (game keyGen encrypt adversary false n).eval)
      (fun adversary n => (game keyGen encrypt adversary true n).eval) Within ε)
    {n : ℕ} {r : Resource} {adversary : AdversaryOf Msg}
    (hRed : Within n r (adversary.restrict valid)) :
    Game.advantage (gameOn valid keyGen encrypt adversary false n).eval
      (gameOn valid keyGen encrypt adversary true n).eval ≤ ε n r :=
  hybrid_indistinguishableWithin_restrict_of_reduction_le valid keyGen encrypt hUnrest
    n r adversary hRed

private def leakKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) :=
  pure ([], [])

private noncomputable def randEncaps (n : ℕ) (_ : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  pure (k, [])

private def leakDEM (_ : ℕ) (_ : List Bool) (m : List Bool) : ProbComp (List Bool) :=
  pure m

private def leakHybridAdversary : WordAdversary where
  choose _ _ := pure (([false], [true]), [])
  guess _ _ ct := pure (ct == encProd encBits encBits ([], [true]))

/-- Non-vacuity refutation: `leakHybridAdversary` breaks `hybridEncrypt randEncaps leakDEM` with
exact advantage `1`, refuting any `≤ 1 / 2` concrete bound at `n = 128`. -/
theorem not_hybrid_leakDEM_indistinguishable_half :
    Game.advantage
      (game leakKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary false 128).eval
      (game leakKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary true 128).eval = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n =>
        (game leakKeyGen (hybridEncrypt randEncaps leakDEM) adversary false n).eval)
      (fun adversary n =>
        (game leakKeyGen (hybridEncrypt randEncaps leakDEM) adversary true n).eval)
      (fun (_ : ℕ) (_ : Unit) (_ : WordAdversary) => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hFalse :
      (game leakKeyGen (hybridEncrypt randEncaps leakDEM)
        leakHybridAdversary false 128).eval = PMF.pure false := by
    simp only [game, gameOn, leakKeyGen, hybridEncrypt, randEncaps, leakDEM, leakHybridAdversary,
      ChoiceOut.msg₀, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, encProd_apply,
      encBits_apply, delimit]
    exact congrArg PMF.pure (by decide)
  have hTrue :
      (game leakKeyGen (hybridEncrypt randEncaps leakDEM)
        leakHybridAdversary true 128).eval = PMF.pure true := by
    simp only [game, gameOn, leakKeyGen, hybridEncrypt, randEncaps, leakDEM, leakHybridAdversary,
      ChoiceOut.msg₁, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, encProd_apply,
      encBits_apply, delimit]
  have hAdv :
      Game.advantage
        (game leakKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary false 128).eval
        (game leakKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary true 128).eval =
        1 := by
    rw [hFalse, hTrue, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  refine ⟨hAdv, fun h => ?_⟩
  have hLe := h 128 () leakHybridAdversary trivial
  rw [hAdv] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

/-! ### 2. Concrete Hybrid IND-CCA2 (`n = 128`, `CCA2WithinQueries` and `CCA2WithinReduction`) -/

private def oneQueryCCA2Adv : WordCCA2Adversary where
  choose _ _ := do
    let _ ← ProbOracleComp.query ((), [])
    return (([false], [true]), [])
  guess _ _ _ := pure false

/-- Positive/negative budget boundary for `CCA2WithinQueries`: a 1-query `choose` adversary
satisfies `CCA2WithinQueries 128 ⟨1, 0⟩` and fails `CCA2WithinQueries 128 ⟨0, 0⟩`. -/
theorem cca2WithinQueries_boundary_128 :
    CCA2WithinQueries 128 ⟨1, 0⟩ oneQueryCCA2Adv ∧
      ¬ CCA2WithinQueries 128 ⟨0, 0⟩ oneQueryCCA2Adv := by
  constructor
  · refine ⟨fun _ => ?_, fun _ _ => .pure _ 0⟩
    exact (ProbOracleComp.IsQueryBounded.query ((), [])).bind fun _ => .pure _ 0
  · rintro ⟨hChoose, _⟩
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp (hChoose [])).1 (by decide)

/-- Finite conditional query-transfer and reduction-helper checks at
`(chooseQueries = 4, guessQueries = 8)` (`12` KEM / `13` DEM queries) at `n = 128` (not standalone
concrete computational security without `#5285` description budgets; for uniform asymptotic
`INDCCA2On`, see `hybrid_indcca2On` in `Hybrid/CompositionCCA.lean`). -/
example (E : SymmetricCipher) (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (encOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (encOption encBits (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKemQ εDemQ : ℕ → ℕ → ℝ≥0} {εKemR εDemR : ℕ → ℕ × ℕ → ℝ≥0}
    (hKemQ : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n q D => ∀ inp, (D n inp).IsQueryBounded q) εKemQ)
    (hDemQ : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (fun n q D => (D n []).IsQueryBounded q) εDemQ)
    (hKemR : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n r D => Game.WithinOracleTimeUpTo encBool kemInLen n r.1 D ∧
        ∀ inp, (D n inp).IsQueryBounded r.2) εKemR)
    (hDemR : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (Game.WithinTimeAndQueries encBool) εDemR)
    {adversary : WordCCA2Adversary} (hQ : CCA2WithinQueries 128 ⟨4, 8⟩ adversary)
    (hRed : CCA2WithinReduction E ctSpace F keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => Option.map (F n) (decaps n sk ct)) ctBound decBound kemInLen
      128 ⟨200, 300, 4, 8⟩ adversary) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.advantage
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
          keyGen (hybridEncrypt encaps' E.encrypt)
          (hybridDecrypt ctSpace decaps' E.decrypt) adversary false 128).eval
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
          keyGen (hybridEncrypt encaps' E.encrypt)
          (hybridDecrypt ctSpace decaps' E.decrypt) adversary true 128).eval ≤
        2 * εKemQ 128 12 + εDemQ 128 13 ∧
      Game.advantage
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
          keyGen (hybridEncrypt encaps' E.encrypt)
          (hybridDecrypt ctSpace decaps' E.decrypt) adversary false 128).eval
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
          keyGen (hybridEncrypt encaps' E.encrypt)
          (hybridDecrypt ctSpace decaps' E.decrypt) adversary true 128).eval ≤
        2 * εKemR 128 (200, 12) + εDemR 128 (300, 13) :=
  ⟨hybridCCA_indistinguishableWithin_queries E ctSpace keyLen F keyGen encaps decaps
      ctBound decBound hlaw hcorrect hbound hct hdec hKemQ hDemQ 128 ⟨4, 8⟩ adversary hQ,
    hybridCCA_indistinguishableWithin_of_reduction_le E ctSpace keyLen F keyGen encaps decaps
      ctBound decBound kemInLen hlaw hcorrect hbound hct hdec hKemR hDemR
      128 ⟨200, 300, 4, 8⟩ adversary hRed⟩

/-! ### 3. Instantiated positive-width MAC (`secretKeyTagMAC`), refutation, and PRF-to-MAC -/

/-- Genuine positive-width (`n`-bit secret key = valid tag) `MACScheme` used to obtain an
unconditional zero-assumption concrete `SUFCMA` bound (`1 / 2 ^ n` for `0`-signing-query
forgers) and feed it into concrete `SUFCMAVq` (`q_v = 8`) at `n = 128`. -/
private noncomputable def secretKeyTagMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk _ := pure sk
  verify sk _ tag := tag == sk
  keyGen_ppt := isPPTOn_sampleList
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem eval_interpret_zero_independent {ι σ α : Type}
    (o₁ o₂ : ι × List Bool → StateT σ ProbComp (List Bool)) (c : WordOracleComp ι α)
    {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₁) c).run s).eval =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₂) c).run s).eval := by
  induction hc generalizing s with
  | pure _ _ => rfl
  | liftBind q _ rem _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨b, s'⟩ => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr) s'
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem secretKeyTagMAC_sufCma_zero {n : ℕ} {f : Forger} (hQ : (f n []).IsQueryBounded 0) :
    Game.succProbability (secretKeyTagMAC.sufCmaGame f n).eval ≤ (1 : ℝ≥0) / 2 ^ n := by
  let dummyO : Unit × List Bool → StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
    fun _ => pure []
  have hcomm : (secretKeyTagMAC.sufCmaGame f n).eval =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) dummyO)
        (f n [])).run []).eval.bind fun out =>
          (BitString.uniformList n).bind fun sk =>
            PMF.pure ((out.1.1.length == n) && !out.2.contains out.1 && (out.1.2 == sk)) := by
    simp only [MACScheme.sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
    trans ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) dummyO)
        (f n [])).run []).eval.bind fun out =>
          PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
            secretKeyTagMAC.verify sk out.1.1 out.1.2))
    · refine congrArg (PMF.bind _) (funext fun sk => ?_)
      rw [eval_interpret_zero_independent (secretKeyTagMAC.signingPairOracle n sk) dummyO
        (f n []) rfl hQ []]
    · rw [PMF.bind_comm]
      simp only [secretKeyTagMAC, BitString.eval_sampleList]
  have hle : (secretKeyTagMAC.sufCmaGame f n).eval true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
    rw [hcomm]
    refine PMF.bind_apply_le_on_support _ fun ⟨⟨msg, tag⟩, queried⟩ _ => ?_
    simp only [PMF.bind_apply, PMF.pure_apply]
    calc _ ≤ (∑' sk : List Bool,
            if sk = tag then (BitString.uniformList n) sk else 0) := by
          refine _root_.tsum_le_tsum fun sk => ?_
          split_ifs with h1 h2
          · exact (mul_one _).le
          · exact absurd (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h1.symm).2).symm h2
          · simp
          · simp
      _ = (BitString.uniformList n) tag := tsum_ite_eq tag (BitString.uniformList n)
      _ ≤ (1 : ℝ≥0∞) / 2 ^ n := by
        rw [BitString.uniformList, PMF.map_apply]
        by_cases h : ∃ x : Fin n → Bool, List.ofFn x = tag
        · obtain ⟨x, rfl⟩ := h
          simp only [List.ofFn_injective.eq_iff, tsum_ite_eq', PMF.uniformOfFintype_apply,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
            one_div, le_refl]
        · simp [show ∀ y : Fin n → Bool, tag ≠ List.ofFn y from fun y hy => h ⟨y, hy.symm⟩]
  rw [Game.succProbability]
  refine (ENNReal.toNNReal_mono
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞) ≠ 0)))
    hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

/-- Unconditional concrete `SUFCMA` and `SUFCMAVq` bounds on `secretKeyTagMAC` at `n = 128`
(zero assumed security premises): `1 / 2 ^ 128` for `0`-signing-query forgers, `16 / 2 ^ 128`
via `sufCmaVq_succWithin_withinQueries_add`, and `8 / 2 ^ 128` via exact divisibility. -/
theorem secretKeyTagMAC_sufCma_zero_and_vq_128 :
    Game.SuccWithin (fun f n => (secretKeyTagMAC.sufCmaGame f n).eval)
      (fun n q f => (f n []).IsQueryBounded q)
      (fun n q => if q = 0 then (1 : ℝ≥0) / 2 ^ n else 1) ∧
    (∀ {vq : VqForger}, WithinVqQueries 128 ⟨0, 8⟩ vq →
      Game.succProbability (secretKeyTagMAC.sufCmaVqGame vq 128).eval ≤
        8 * ((1 : ℝ≥0) / 2 ^ 128) + 8 / 2 ^ 128 ∧
      Game.succProbability (secretKeyTagMAC.sufCmaVqGame vq 128).eval ≤ 8 / 2 ^ 128) := by
  have hSUF : Game.SuccWithin (fun f n => (secretKeyTagMAC.sufCmaGame f n).eval)
      (fun n q f => (f n []).IsQueryBounded q)
      (fun n q => if q = 0 then (1 : ℝ≥0) / 2 ^ n else 1) := by
    intro n q f hQ
    by_cases hq0 : q = 0
    · subst hq0
      simpa using secretKeyTagMAC_sufCma_zero hQ
    · simp only [hq0, ↓reduceIte]
      exact Game.succProbability_le_one _
  have htag : ∀ n, ∀ sk ∈ (secretKeyTagMAC.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = secretKeyTagMAC.msgLen n →
      ∀ tag ∈ (secretKeyTagMAC.sign sk msg).eval.support, tag.length ≤ n := by
    intro n sk hsk _ _ tag htag
    simp only [secretKeyTagMAC, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hsk htag
    subst htag
    exact (BitString.length_of_mem_support_uniformList hsk).le
  refine ⟨hSUF, fun {vq} hQ => ?_⟩
  have hdiv : (8 : ℕ) = 0 ∨ 8 ∣ 2 ^ 128 := Or.inr ⟨2 ^ 125, by norm_num⟩
  refine ⟨?_, ?_⟩
  · simpa using sufCmaVq_succWithin_withinQueries_add secretKeyTagMAC id id htag hSUF
      128 ⟨0, 8⟩ vq hQ
  · simpa [div_eq_mul_inv] using sufCmaVq_succWithin_withinQueries secretKeyTagMAC id id htag hSUF
      128 ⟨0, 8⟩ vq ⟨hQ, hdiv⟩

private noncomputable def alwaysAcceptMAC : MACScheme where
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := fun _ _ _ _ _ _ _ => rfl

private def oneVqForger : VqForger :=
  fun n _ => do
    let _ ← ProbOracleComp.query (true, encProd encBits encBits (List.replicate n false, []))
    return ()

/-- Positive/negative budget boundary for `WithinVqQueries`: `oneVqForger` fits `⟨0, 1⟩`, fails
`⟨0, 0⟩`, and wins `alwaysAcceptMAC.sufCmaVqGame` at `n = 128` with probability `1`. -/
theorem withinVqQueries_boundary_and_refutation_128 :
    WithinVqQueries 128 ⟨0, 1⟩ oneVqForger ∧
      ¬ WithinVqQueries 128 ⟨0, 0⟩ oneVqForger ∧
      Game.succProbability (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = 1 ∧
      ¬ Game.SuccWithin (fun f n => (alwaysAcceptMAC.sufCmaVqGame f n).eval)
        WithinVqQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hFit : WithinVqQueries 128 ⟨0, 1⟩ oneVqForger := by
    refine ⟨?_, ?_⟩
    · exact ((IsWordSigningQueryBounded.query_verify _).bind fun _ => .pure () 0)
    · exact ((IsWordVerificationQueryBounded.query_verify _).bind fun _ => .pure () 0)
  have hNotZero : ¬ WithinVqQueries 128 ⟨0, 0⟩ oneVqForger := by
    rintro ⟨_, hQv⟩
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hQv).1 (by decide)
  have hEval : (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = PMF.pure true := by
    simp only [MACScheme.sufCmaVqGame, alwaysAcceptMAC, oneVqForger,
      OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [MACScheme.sufCmaVqOracle, StateT.run]
    simp only [List.length_replicate, beq_self_eq_true, Bool.true_and, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, ↓reduceIte,
      List.contains_nil, Bool.not_false, Bool.false_or, ProbComp.eval_pure, PMF.pure_bind]
  have hProb : Game.succProbability (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = 1 := by
    rw [hEval]
    simp [Game.succProbability]
  refine ⟨hFit, hNotZero, hProb, fun h => ?_⟩
  have hLe := h 128 ⟨0, 1⟩ oneVqForger hFit
  rw [hProb] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

/-- Finite conditional `n = 128` query transfers for separate `family₁₂₈` (`prfMAC`) and
`family₆₄` (`prfMACOver` with 64-bit tags) at `q = 10` signing queries (`#5285`, `#11120`:
query-only `hPRF` premises require non-negligible error under unbounded runtime; for uniform
asymptotic security, see `PseudorandomFunction.sufCma_prfMAC` and
`PseudorandomFunctionOver.sufCma_prfMACOver` in `MAC.lean`). -/
example {family₁₂₈ family₆₄ : List Bool → List Bool → List Bool}
    (hpoly₁₂₈ : ComputableInPolyTime (fun pair => family₁₂₈ pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen₁₂₈ : ∀ key query, query.length = key.length → (family₁₂₈ key query).length = key.length)
    (hpoly₆₄ : ComputableInPolyTime (fun pair => family₆₄ pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen₆₄ : ∀ key query, query.length = key.length → (family₆₄ key query).length = 64)
    {ε₁₂₈ ε₆₄ : ℕ → ℕ → ℝ≥0}
    (hPRF₁₂₈ : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family₁₂₈ D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε₁₂₈)
    (hPRF₆₄ : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family₆₄ D n).eval)
      (fun D n => (prfIdealGame id (fun _ => 64) D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε₆₄)
    {adversary : Forger} (hQ : (adversary 128 []).IsQueryBounded 10) :
    Game.succProbability ((prfMAC family₁₂₈ hpoly₁₂₈).eufCmaGame adversary 128).eval ≤
        ε₁₂₈ 128 11 + 1 / 2 ^ 128 ∧
      Game.succProbability
          ((prfMACOver id ComputableInPolyTime.id' family₆₄ hpoly₆₄).sufCmaGame
            adversary 128).eval ≤
        ε₆₄ 128 11 + 1 / 2 ^ 64 :=
  ⟨eufCma_prfMAC_succWithin_queries hpoly₁₂₈ hlen₁₂₈ hPRF₁₂₈ 128 10 adversary hQ,
    sufCma_prfMACOver_succWithin_queries (inLen := id) (outLen := fun _ => 64)
      ComputableInPolyTime.id' hpoly₆₄ hlen₆₄ hPRF₆₄ 128 10 adversary hQ⟩

/-- Finite query-transfer and reduction-helper comparison (`q_v * ε_SUF` vs `8 ∣ 2 ^ 128` vs
`ε_PRF (q_s + q_v) + q_v / 2 ^ 128`, plus `…_of_reduction_le`) at `(n = 128, q_s = 10, q_v = 8)`
(without `#5285` description budgets, only query-budget transfers are proved here; for uniform
asymptotic `SUFCMAVq`, see `MAC/VerificationQueries.lean`). -/
example (M : MACScheme) (tagBound : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {εSUF εPRF : ℕ → ℕ → ℝ≥0} {εPRFR : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q) εSUF)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) εPRF)
    (hPRFR : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries encBool) εPRFR)
    {adversary : VqForger} (hQ : WithinVqQueries 128 ⟨10, 8⟩ adversary)
    (hRed : VqPrfMacWithinReduction 128 ⟨500, 10, 8⟩ adversary) :
    Game.succProbability (M.sufCmaVqGame adversary 128).eval ≤ 8 * εSUF 128 10 ∧
      Game.succProbability ((prfMAC family hpoly).sufCmaVqGame adversary 128).eval ≤
        εPRF 128 18 + 8 / 2 ^ 128 ∧
      Game.succProbability ((prfMAC family hpoly).sufCmaVqGame adversary 128).eval ≤
        εPRFR 128 (500, 18) + 8 / 2 ^ 128 := by
  have hdiv : (8 : ℕ) = 0 ∨ 8 ∣ 2 ^ 128 := Or.inr ⟨2 ^ 125, by norm_num⟩
  exact ⟨sufCmaVq_succWithin_withinQueries M tagBound id htag hSUF
      128 ⟨10, 8⟩ adversary ⟨hQ, hdiv⟩,
    sufCmaVq_prfMAC_succWithin_queries hpoly hlen hPRF 128 ⟨10, 8⟩ adversary hQ,
    sufCmaVq_prfMAC_succWithin_of_reduction_le hpoly hlen hPRFR 128 ⟨500, 10, 8⟩ adversary hRed⟩

end CslibFrontierTests.Crypto.ConcreteHybridMAC
