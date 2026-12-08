/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.MAC.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Concrete information-theoretic MAC and verification-query boundary tests

Exercises `CslibFrontier/Crypto/Computational/MAC/Concrete.lean` as an ordinary `module` client
without `import all` or exported declarations:

* **Unconditional information-theoretic MAC witness (zero assumed security premises):**
  `secretKeyTagMAC_sufCma_zero_and_vq_128` constructs a positive-width `MACScheme`
  (`secretKeyTagMAC`, `n`-bit keys), proves an unconditional `SUFCMA` bound `1 / 2 ^ n` for
  `0`-signing-query forgers, and applies `sufCmaVq_succWithin_withinQueries` directly at
  `(n = 128, q_s = 0, q_v = 8)` to obtain `8 / 2 ^ 128` without tag-length or divisibility guards.
* **Query-budget boundary & non-vacuity refutation:** `withinVqQueries_boundary_and_refutation_128`
  checks `WithinVqQueries` boundaries (`(0, 1)` vs `(0, 0)`) and refutes concrete unforgeability
  `≤ 1 / 2` on `alwaysAcceptMAC`.

For uniform asymptotic `SUFCMA`, `EUFCMA`, and `SUFCMAVq` headlines, see
`CslibFrontier/Crypto/Computational/MAC.lean` and
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Positive-width (`n`-bit secret key = valid tag) `MACScheme` used to obtain an unconditional
zero-assumption concrete `SUFCMA` bound (`1 / 2 ^ n` for `0`-signing-query forgers) and feed it
into concrete `SUFCMAVq` (`q_v = 8`) at `n = 128`. -/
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
      _ ≤ (1 : ℝ≥0∞) / 2 ^ n := BitString.uniformList_apply_le n tag
  rw [Game.succProbability]
  refine (ENNReal.toNNReal_mono
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞) ≠ 0)))
    hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

/-- Unconditional concrete `SUFCMA` and `SUFCMAVq` bounds on `secretKeyTagMAC` at `n = 128`
(zero assumed security premises): `1 / 2 ^ 128` for `0`-signing-query forgers, yielding
`8 / 2 ^ 128` under `WithinVqQueries 128 ⟨0, 8⟩` directly via
`sufCmaVq_succWithin_withinQueries`. -/
theorem secretKeyTagMAC_sufCma_zero_and_vq_128 :
    Game.SuccWithin (fun f n => (secretKeyTagMAC.sufCmaGame f n).eval)
      Game.WithinQueries (fun n q => if q = 0 then (1 : ℝ≥0) / 2 ^ n else 1) ∧
    (∀ {vq : VqForger}, WithinVqQueries 128 ⟨0, 8⟩ vq →
      Game.succProbability (secretKeyTagMAC.sufCmaVqGame vq 128).eval ≤ 8 / 2 ^ 128) := by
  have hSUF : Game.SuccWithin (fun f n => (secretKeyTagMAC.sufCmaGame f n).eval)
      Game.WithinQueries (fun n q => if q = 0 then (1 : ℝ≥0) / 2 ^ n else 1) := by
    intro n q f hQ
    by_cases hq0 : q = 0
    · subst hq0
      simpa using secretKeyTagMAC_sufCma_zero hQ
    · simp only [hq0, ↓reduceIte]
      exact Game.succProbability_le_one _
  refine ⟨hSUF, fun {vq} hQ => ?_⟩
  simpa [div_eq_mul_inv] using sufCmaVq_succWithin_withinQueries secretKeyTagMAC hSUF
    128 ⟨0, 8⟩ vq hQ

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

end CslibFrontierTests.Crypto.ConcreteMAC
