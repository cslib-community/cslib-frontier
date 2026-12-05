/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.MAC.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete resource-transfer and IT tests for PRF-to-MAC and `SUFCMAVq`

Exercises `CslibFrontier/Crypto/Computational/MAC/Concrete.lean` at explicit security parameters
(`n = 128`, `n = 64`) as an ordinary `module` client:

* **Unconditional information-theoretic MAC witness (zero assumed security premises):**
  `secretKeyTagMAC_sufCma_zero_and_vq_128` constructs a genuine positive-width `MACScheme`
  (`secretKeyTagMAC`, `n`-bit keys) and proves `SUFCMA` bound `1 / 2 ^ 128` unconditionally for
  all `0`-signing-query forgers, feeding it directly into `sufCmaVq_succWithin_withinQueries_add`
  and `sufCmaVq_succWithin_withinQueries` at `(q_s = 0, q_v = 8)` to obtain concrete `SUFCMAVq`
  bounds `8 * (1 / 2 ^ 128) + 8 / 2 ^ 128` and `8 / 2 ^ 128` without assumptions.
* **Query-budget boundary & non-vacuity refutation:** checks `WithinVqQueries` boundaries
  (`(0, 1)` vs `(0, 0)`) and refutes concrete unforgeability `≤ 1 / 2` on `alwaysAcceptMAC`.
* **Finite conditional PRF-to-MAC & reduction helpers (`#5285`, `#11120`):** checks concrete
  query-transfer formulas comparing `q_v * ε_SUF`, exact divisibility (`8 ∣ 2 ^ 128`), and
  `ε_PRF + q_v / 2 ^ 128` for separate `family₁₂₈` and `family₆₄` instances, plus
  `…_of_reduction_le` helper steps (`PrfMacOverWithinReduction`, `PrfMacWithinReduction`,
  `VqSufWithinReduction`, `VqPrfMacWithinReduction`) and `EUFCMA`/`SUFCMA` equivalences.

For uniform asymptotic `SUFCMA`, `EUFCMA`, and `SUFCMAVq` headlines, see
`CslibFrontier/Crypto/Computational/MAC.lean` and
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Instantiated positive-width MAC (`secretKeyTagMAC`) and non-vacuity refutation -/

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

/-! ### 2. Finite conditional PRF-to-MAC transfers and reduction helpers -/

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

/-- Conditional reduction-side helper checks (`PrfMacOverWithinReduction`, `PrfMacWithinReduction`,
`VqSufWithinReduction`), `WithinVqQueries.of_isQueryBounded`, and `EUFCMA`/`SUFCMA`
equivalences at `n = 128`. -/
example (M : MACScheme) (tagBound : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    (huniq : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag tag' : List Bool,
      M.verify sk msg tag = true → tag' ∈ (M.sign sk msg).eval.support → tag' = tag)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRFR εSUFR : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRFR : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries encBool) εPRFR)
    (hSUFR : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (Game.WithinTimeAndQueries (encProd encBits encBits)) εSUFR)
    {forger : Forger} (hPrf : PrfMacWithinReduction 128 ⟨400, 10⟩ forger)
    (hPrfOver : PrfMacOverWithinReduction id id 128 ⟨400, 10⟩ forger)
    {vq : VqForger} (hVqAll : (vq 128 []).IsQueryBounded 8)
    (hVqSuf : VqSufWithinReduction M tagBound id (fun _ => 8) 128 ⟨400, 10, 8⟩ vq) :
    WithinVqQueries 128 ⟨8, 8⟩ vq ∧
      Game.succProbability ((prfMAC family hpoly).sufCmaGame forger 128).eval ≤
        εPRFR 128 (400, 11) + 1 / 2 ^ 128 ∧
      Game.succProbability
          ((prfMACOver id ComputableInPolyTime.id' family hpoly).eufCmaGame forger 128).eval ≤
        εPRFR 128 (400, 11) + 1 / 2 ^ 128 ∧
      Game.succProbability (M.sufCmaVqGame vq 128).eval ≤
        8 * εSUFR 128 (400, 10) + 8 / 2 ^ 128 ∧
      (Game.SuccWithin (fun f n => (M.sufCmaGame f n).eval)
        (fun n q f => (f n []).IsQueryBounded q) (fun _ _ => (0 : ℝ≥0)) ↔
        Game.SuccWithin (fun f n => (M.eufCmaGame f n).eval)
          (fun n q f => (f n []).IsQueryBounded q) (fun _ _ => (0 : ℝ≥0))) ∧
      (Game.SuccWithin (fun f n => ((prfMAC family hpoly).sufCmaGame f n).eval)
        (fun n q f => (f n []).IsQueryBounded q) (fun _ _ => (0 : ℝ≥0)) ↔
        Game.SuccWithin (fun f n => ((prfMAC family hpoly).eufCmaGame f n).eval)
          (fun n q f => (f n []).IsQueryBounded q) (fun _ _ => (0 : ℝ≥0))) :=
  ⟨WithinVqQueries.of_isQueryBounded hVqAll,
    sufCma_prfMAC_succWithin_of_reduction_le hpoly hlen hPRFR 128 ⟨400, 10⟩ forger hPrf,
    eufCma_prfMACOver_succWithin_of_reduction_le (inLen := id) (outLen := id)
      ComputableInPolyTime.id' hpoly hlen hPRFR 128 ⟨400, 10⟩ forger hPrfOver,
    sufCmaVq_succWithin_add_of_reduction_le M tagBound id (fun _ => 8) htag hSUFR
      128 ⟨400, 10, 8⟩ vq ⟨hVqSuf, le_rfl⟩,
    sufCma_succWithin_iff_eufCma_of_unique_tag M huniq,
    sufCma_prfMAC_succWithin_iff_eufCma hpoly⟩

end CslibFrontierTests.Crypto.ConcreteMAC
