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
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete security tests for Hybrid Encryption (IND-CPA / IND-CCA2) and PRF-to-MAC (`SUFCMAVq`)

Exercises `CslibFrontier/Crypto/Computational/Encryption/Hybrid/Concrete.lean` and
`CslibFrontier/Crypto/Computational/MAC/Concrete.lean` at explicit security parameters (`n = 128`)
as an ordinary `module` client:

* **Hybrid IND-CPA:** constructs an unconditional `0`-error KEM–DEM instantiation
  (`constKeyGen`, `randEncaps`, `otpKeyWordEncrypt`) via `nonempty_hybridWithin_of_isPPT` and
  `hybrid_otpWord_indistinguishableWithin`, instantiates `hybrid_indistinguishableWithin_two_mul`,
  exercises `hybrid_indcpaOf_of_concrete` / `hybrid_indcpaOn_of_concrete`, and refutes concrete
  advantage `≤ 1 / 2` on a plaintext-leaking DEM (`leakDEM`).
* **Hybrid IND-CCA2:** provides positive/negative boundary checks for `CCA2WithinQueries` and
  instantiates `hybridCCA_indistinguishableWithin_queries`, `hybridCCA_indistinguishableWithin`,
  and `hybridCCA_indcca2On_of_concrete`.
* **PRF-to-MAC & Verification Queries:** provides `WithinVqQueries` boundary checks and a full
  `1`-probability refutation on `alwaysAcceptMAC`, compares generic `q_v * ε_SUF` vs exact
  divisibility (`8 ∣ 2 ^ 128`) vs tight `ε_PRF + q_v / 2 ^ 128` for `prfMAC`, and exercises
  `prfMACOver` and all asymptotic recovery theorems.
-/

namespace CslibFrontierTests.Crypto.ConcreteHybridMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open Cslib.Crypto.Encryption
open scoped NNReal

/-! ### 1. Concrete Hybrid IND-CPA (`n = 128`) and non-vacuity refutation -/

private noncomputable def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) :=
  pure ([], [])

private noncomputable def randEncaps (n : ℕ) (_ : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  pure (k, [])

private theorem constKeyGen_ppt :
    IsPPTOn encUnary (encProd encBits encBits) constKeyGen := by
  ppt [constKeyGen]

private theorem randEncaps_ppt :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => randEncaps p.1 p.2) := by
  ppt [randEncaps]

private theorem eval_kemReal_eq_eval_kemIdeal_randEncaps (D : Distinguisher) (n : ℕ) :
    (kemRealGame constKeyGen randEncaps D n).eval =
      (kemIdealGame id constKeyGen randEncaps D n).eval := by
  simp only [kemRealGame, kemIdealGame, kemRealGameWith, kemIdealGameWith, constKeyGen,
    randEncaps, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, id_eq,
    PMF.pure_bind, PMF.bind_bind]
  exact (PMF.bind_const (BitString.uniformList n) _).symm

/-- Unconditional `0`-advantage concrete hybrid IND-CPA bound at `n = 128` combining `randEncaps`
with `otpKeyWordEncrypt id`. -/
theorem hybrid_randOTP_indistinguishableWithin_zero :
    ∃ (advPkLen : ℕ → ℕ) (advCtLen : ℕ → ℕ → ℕ),
      Game.IndistinguishableWithin
        (fun adversary n =>
          (game constKeyGen (hybridEncrypt randEncaps (otpKeyWordEncrypt id))
            adversary false n).eval)
        (fun adversary n =>
          (game constKeyGen (hybridEncrypt randEncaps (otpKeyWordEncrypt id))
            adversary true n).eval)
        (AdversaryWithinTimeUpTo encBits advPkLen advCtLen)
        (fun _ _ => 0) := by
  obtain ⟨hw, _, _, _, _, _⟩ := nonempty_hybridWithin_of_isPPT (encMsg := encBits)
    constKeyGen_ppt randEncaps_ppt (isPPTOn_otpKeyWordEncrypt ComputableInPolyTime.id')
  let advPkLen : ℕ → ℕ := fun n => max n (hw.tKg n / 2)
  let advCtLen : ℕ → ℕ → ℕ := fun n t₁ =>
    max (2 * n + natMaxPrefix2 (hw.tEnc n) (n / 2) t₁) (2 * hw.demChooseTime n t₁ + 2)
  have hKem0 : Game.IndistinguishableWithin
      (fun D n => (kemRealGame constKeyGen randEncaps D n).eval)
      (fun D n => (kemIdealGame id constKeyGen randEncaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool id n t) (fun _ _ => 0) := by
    intro n t D _
    dsimp only
    rw [eval_kemReal_eq_eval_kemIdeal_randEncaps, Game.advantage_self]
  have hBound := hybrid_otpWord_indistinguishableWithin hw
    (kemInLen := id) (advPkLen := advPkLen) (demCtLen := fun _ _ => 0) (advCtLen := advCtLen)
    (fun n => le_max_left _ _) (fun n => le_max_right _ _)
    (fun n t₁ => le_max_left _ _) (fun n t₁ => by dsimp only [advCtLen]; exact le_max_right _ _)
    hKem0
  refine ⟨advPkLen, advCtLen, fun n r adversary hW => ?_⟩
  exact (hBound n r adversary hW).trans_eq (mul_zero _)

/-- Specialized `n = 128` concrete numerical hybrid IND-CPA bound via
`hybrid_indistinguishableWithin_two_mul`. -/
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
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) (fun _ _ => 1 / 2 ^ 128))
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) (fun _ _ => 1 / 2 ^ 128))
    {r : ℕ × ℕ} {adversary : AdversaryOf Msg}
    (hW : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen 128 r adversary) :
    Game.advantage
      (game keyGen (hybridEncrypt encaps encryptSym) adversary false 128).eval
      (game keyGen (hybridEncrypt encaps encryptSym) adversary true 128).eval ≤
      2 * ((1 : ℝ≥0) / 2 ^ 128) + 1 / 2 ^ 128 :=
  hybrid_indistinguishableWithin_two_mul hw hpk hkg hctKem hctDem hKem hDem
    128 r adversary hW

/-- Plaintext-leaking DEM returning `m` verbatim, witnessing non-vacuity of DEM/hybrid IND-CPA. -/
private def leakDEM (_ : ℕ) (_ : List Bool) (m : List Bool) : ProbComp (List Bool) :=
  pure m

private def leakHybridAdversary : WordAdversary where
  choose _ _ := pure (([false], [true]), [])
  guess _ _ ct := pure (ct == encProd encBits encBits ([], [true]))

/-- Non-vacuity refutation: `leakHybridAdversary` breaks `hybridEncrypt randEncaps leakDEM` with
exact advantage `1`, refuting any `≤ 1 / 2` bound at `n = 128`. -/
theorem not_hybrid_leakDEM_indistinguishable_half :
    Game.advantage
      (game constKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary false 128).eval
      (game constKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary true 128).eval = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n =>
        (game constKeyGen (hybridEncrypt randEncaps leakDEM) adversary false n).eval)
      (fun adversary n =>
        (game constKeyGen (hybridEncrypt randEncaps leakDEM) adversary true n).eval)
      (fun (_ : ℕ) (_ : Unit) (_ : WordAdversary) => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hFalse :
      (game constKeyGen (hybridEncrypt randEncaps leakDEM)
        leakHybridAdversary false 128).eval = PMF.pure false := by
    simp only [game, gameOn, constKeyGen, hybridEncrypt, randEncaps, leakDEM, leakHybridAdversary,
      ChoiceOut.msg₀, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, encProd_apply,
      encBits_apply, delimit]
    exact congrArg PMF.pure (by decide)
  have hTrue :
      (game constKeyGen (hybridEncrypt randEncaps leakDEM)
        leakHybridAdversary true 128).eval = PMF.pure true := by
    simp only [game, gameOn, constKeyGen, hybridEncrypt, randEncaps, leakDEM, leakHybridAdversary,
      ChoiceOut.msg₁, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, encProd_apply,
      encBits_apply, delimit]
  have hAdv :
      Game.advantage
        (game constKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary false 128).eval
        (game constKeyGen (hybridEncrypt randEncaps leakDEM) leakHybridAdversary true 128).eval =
        1 := by
    rw [hFalse, hTrue, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  refine ⟨hAdv, fun h => ?_⟩
  have hLe := h 128 () leakHybridAdversary trivial
  rw [hAdv] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

/-- Asymptotic recovery check for `hybrid_indcpaOf_of_concrete`. -/
example {Msg : Type} {encMsg : Msg ↪ List Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (hKg : PolynomiallyBounded hw.tKg)
    (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {kemInLen : ℕ → ℕ} (hkemLen : PolynomiallyBounded kemInLen)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem)
    (hneglKem : ∀ {T : ℕ → ℕ}, PolynomiallyBounded T → Negligible (fun n => εKem n (T n)))
    (hneglDem : ∀ {T₁ T₂ : ℕ → ℕ}, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => εDem n (T₁ n, T₂ n))) :
    INDCPAOf encMsg keyGen (hybridEncrypt encaps encryptSym) :=
  hybrid_indcpaOf_of_concrete hw hKg hEaMono hEa hEnMono hEn hkemLen hdemCt
    hKem hDem hneglKem hneglDem

/-! ### 2. Concrete Hybrid IND-CCA2 (`n = 128`, `CCA2WithinQueries`) -/

private def oneQueryCCA2Adv : WordCCA2Adversary where
  choose _ _ := do
    let _ ← ProbOracleComp.query ((), [])
    return (([false], [true]), [])
  guess _ _ _ := pure false

/-- Positive/negative budget boundary for `CCA2WithinQueries`: a 1-query `choose` adversary
satisfies `CCA2WithinQueries 128 (1, 0)` and fails `CCA2WithinQueries 128 (0, 0)`. -/
theorem cca2WithinQueries_boundary_128 :
    CCA2WithinQueries 128 (1, 0) oneQueryCCA2Adv ∧
      ¬ CCA2WithinQueries 128 (0, 0) oneQueryCCA2Adv := by
  constructor
  · refine ⟨fun _ => ?_, fun _ _ => .pure _ 0⟩
    exact (ProbOracleComp.IsQueryBounded.query ((), [])).bind fun _ => .pure _ 0
  · rintro ⟨hChoose, _⟩
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp (hChoose [])).1 (by decide)

/-- Concrete `(q₁ = 4, q₂ = 8)` instantiation of `hybridCCA_indistinguishableWithin_queries` at
`n = 128` showing explicit query budgets `q₁ + q₂ = 12` (KEM) and `q₁ + q₂ + 1 = 13` (DEM). -/
example (E : SymmetricCipher) (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (encOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (encOption encBits (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n q D => ∀ inp, (D n inp).IsQueryBounded q) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (fun n q D => (D n []).IsQueryBounded q) εDem)
    {adversary : WordCCA2Adversary} (hQ : CCA2WithinQueries 128 (4, 8) adversary) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.advantage
      (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
        keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false 128).eval
      (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits
        keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true 128).eval ≤
      2 * εKem 128 12 + εDem 128 13 :=
  hybridCCA_indistinguishableWithin_queries E ctSpace keyLen F keyGen encaps decaps
    ctBound decBound hlaw hcorrect hbound hct hdec hKem hDem 128 (4, 8) adversary hQ

/-! ### 3. Concrete PRF-to-MAC (`n = 128`) and verification-query bounds -/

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

/-- Positive/negative budget boundary for `WithinVqQueries`: `oneVqForger` fits `(0, 1)`, fails
`(0, 0)`, and wins `alwaysAcceptMAC.sufCmaVqGame` at `n = 128` with probability `1`. -/
theorem withinVqQueries_boundary_and_refutation_128 :
    WithinVqQueries 128 (0, 1) oneVqForger ∧
      ¬ WithinVqQueries 128 (0, 0) oneVqForger ∧
      Game.succProbability (alwaysAcceptMAC.sufCmaVqGame oneVqForger 128).eval = 1 ∧
      ¬ Game.SuccWithin (fun f n => (alwaysAcceptMAC.sufCmaVqGame f n).eval)
        WithinVqQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hFit : WithinVqQueries 128 (0, 1) oneVqForger := by
    refine ⟨?_, ?_⟩
    · exact ((IsWordSigningQueryBounded.query_verify _).bind fun _ => .pure () 0)
    · exact ((IsWordVerificationQueryBounded.query_verify _).bind fun _ => .pure () 0)
  have hNotZero : ¬ WithinVqQueries 128 (0, 0) oneVqForger := by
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
  have hLe := h 128 (0, 1) oneVqForger hFit
  rw [hProb] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

/-- Concrete `n = 128` bounds for `prfMAC` and `prfMACOver` (`q = 10` signing queries):
`SUFCMA` and `EUFCMA` achieve `ε 128 11 + 1 / 2 ^ 128` (`prfMAC`) and
`ε 128 11 + 1 / 2 ^ 64` (`prfMACOver` with 64-bit output). -/
example {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hlen64 : ∀ key query, query.length = key.length → (family key query).length = 64)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε)
    (hPRF64 : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id (fun _ => 64) D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε)
    {adversary : Forger} (hQ : (adversary 128 []).IsQueryBounded 10) :
    Game.succProbability ((prfMAC family hpoly).eufCmaGame adversary 128).eval ≤
        ε 128 11 + 1 / 2 ^ 128 ∧
      Game.succProbability
          ((prfMACOver id ComputableInPolyTime.id' family hpoly).sufCmaGame adversary 128).eval ≤
        ε 128 11 + 1 / 2 ^ 64 := by
  refine ⟨eufCma_prfMAC_succWithin_queries hpoly hlen hPRF 128 10 adversary hQ, ?_⟩
  exact sufCma_prfMACOver_succWithin_queries (inLen := id) (outLen := fun _ => 64)
    ComputableInPolyTime.id' hpoly hlen64 hPRF64 128 10 adversary hQ

/-- Comparison of generic `q_v * ε_SUF` vs exact divisibility (`8 ∣ 2 ^ 128`) vs tight
`ε_PRF (q_s + q_v) + q_v / 2 ^ 128` for `prfMAC` at `(n = 128, q_s = 10, q_v = 8)`. -/
example (M : MACScheme) (tagBound : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {εSUF εPRF : ℕ → ℕ → ℝ≥0}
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
    {adversary : VqForger} (hQ : WithinVqQueries 128 (10, 8) adversary) :
    Game.succProbability (M.sufCmaVqGame adversary 128).eval ≤ 8 * εSUF 128 10 ∧
      Game.succProbability ((prfMAC family hpoly).sufCmaVqGame adversary 128).eval ≤
        εPRF 128 18 + 8 / 2 ^ 128 := by
  have hdiv : (8 : ℕ) = 0 ∨ 8 ∣ 2 ^ 128 := Or.inr ⟨2 ^ 125, by norm_num⟩
  exact ⟨sufCmaVq_succWithin_withinQueries M tagBound id htag hSUF
      128 (10, 8) adversary ⟨hQ, hdiv⟩,
    sufCmaVq_prfMAC_succWithin_queries hpoly hlen hPRF 128 (10, 8) adversary hQ⟩

/-- Asymptotic recovery check for `sufCma_prfMAC_of_concrete`, `sufCmaVq_of_concrete`, and
`sufCmaVq_prfMAC_of_concrete`. -/
example {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    (prfMAC family hpoly).SUFCMA ∧ (prfMAC family hpoly).SUFCMAVq :=
  ⟨sufCma_prfMAC_of_concrete hpoly hlen hPRF hnegl,
    sufCmaVq_prfMAC_of_concrete hpoly hlen hPRF hnegl⟩

end CslibFrontierTests.Crypto.ConcreteHybridMAC
