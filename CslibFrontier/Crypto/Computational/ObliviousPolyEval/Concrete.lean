/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security, finite-control reduction bounds, and sharpness for Naor–Pinkas OPE

Establishes explicit concrete security surfaces, `< 1` regime criteria, finite-control reduction
overhead lifts (`WithinOPEExpControl` to `WithinDDHControl`), asymptotic recovery, and certified
concrete sharpness separations across all protocol layers of
`CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security` (Naor–Pinkas, STOC 1999 / SICOMP
2006; [BonehShoup2023]):

1. **Unconditional statistical concrete bounds:**
   `opeOTHybridSenderPrivacy_indistinguishableWithin`,
   `opeLocalReceiverPrivacy_indistinguishableWithin`, and
   `opeExpReceiverKeysPrivacy_indistinguishableWithin` certify explicit `(2 * dR) / 2 ^ n`,
   `(4 * k) / 2 ^ n`, and `(2 * m) / 2 ^ n` concrete `Game.IndistinguishableWithin` bounds against
   unbounded distinguishers.
2. **Plain-model finite-control reduction overhead & `OPEExpSenderPrivacy`:**
   `WithinOPEExpControl` assigns separate finite-control `Encryption.StageControlProfile`
   resources `(choose, guess)` to two-stage `OPEExpSenderAdversary` attackers.
   `exists_withinControlProfile_opeExpToDDHDistinguisher` proves that `opeExpToDDHDistinguisher`
   preserves finite control inside `PrimeOrderGroupFamily.WithinDDHControl` with additive
   tape/state constants and polynomial step schedule `Encryption.twoStageWrapperSteps`
   independent of the adversary and `n`. `opeExpSender_indistinguishableWithin_of_control` and
   `opeExpSender_indistinguishableWithin_of_control_of_order_ge` yield explicit concrete security
   bounds and `opeExpOrderConcreteError_lt_one_of_bounds`, and
   `ddh_opeExpSenderPrivacy_of_controlWithin` recovers asymptotic `OPEExpSenderPrivacy`.
3. **Certified concrete sharpness & necessity separations:**
   * `advantage_opeOTHybridLowDeg_eq_one` and
     `not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero` refute OT-hybrid
     sender privacy with exact advantage `1` at `dR = 0 < dP * k = 1 * 1`.
   * `advantage_opeChaffTable_full_ge` and
     `not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ` upgrade
     `opeChaffTable_full_ne_of_ne` to a quantitative `k + 1`-row Lagrange distinguishing bound
     `1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`.
   * `advantage_opeExpSenderGame_zeroBranch_ge` and
     `not_opeExpSender_indistinguishableWithin_const` certify a concrete fixed-group
     `WithinOPEExpControl` attacker achieving advantage at least `(q - 1) / q ^ 2 - 3 / 2 ^ n`.

## References

* M. Naor, B. Pinkas, *Oblivious Polynomial Evaluation*, STOC 1999 / *SIAM J. Comput.* 2006.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime
  Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderGuessIn_mk_polyTime

public section

/-! ### Section 1: Concrete unconditional statistical security bounds -/

/-- Explicit concrete OT-hybrid sender-privacy statistical error `(2 * dR : ℝ≥0) / 2 ^ n`. -/
@[expose] noncomputable def opeOTHybridConcreteError (dR n : ℕ) : ℝ≥0 :=
  ((2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional OT-hybrid sender privacy:** against arbitrary (unbounded)
distinguishers `D`, `opeOTHybridReceiverView` and `opeSimEvalView` are concretely
indistinguishable within error `opeOTHybridConcreteError (dR n) n = (2 * dR n : ℝ≥0) / 2 ^ n`. -/
theorem opeOTHybridSenderPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ) (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts chaff : ℕ → F.Desc → List ℕ) (α : ℕ → F.Desc → ℕ)
    (bits : ℕ → F.Desc → List Bool)
    (hP : ∀ n d, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n d, (sTail n d).length ≤ k n)
    (hchaff : ∀ n d, (pts n d).length ≤ (chaff n d).length)
    (hbits : ∀ n d, (pts n d).length ≤ (bits n d).length) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d)
            (sTail n d) (pts n d) (chaff n d) (bits n d))).bind (D n d))
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
            (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeOTHybridConcreteError (dR n) n) := by
  intro n _ D _
  exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
      (closeTo_opeOTHybridReceiverView_sim F n d (hP n d) (hS n d) (hdeg n)
        (hchaff n d) (hbits n d)) (D n d))

/-- Explicit concrete local `≤ k`-row receiver-privacy error `(4 * k : ℝ≥0) / 2 ^ n`. -/
@[expose] noncomputable def opeLocalReceiverConcreteError (k n : ℕ) : ℝ≥0 :=
  ((4 * k : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional local `≤ k`-row receiver privacy:** against arbitrary (unbounded)
distinguishers `D` inspecting at most `k n` distinct nonzero evaluation coordinates, secrets `α₀`
and `α₁` are concretely indistinguishable within `opeLocalReceiverConcreteError (k n) n`. -/
theorem opeLocalReceiverPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (hklt : ∀ n d, k n < (pts n d).length)
    (hpts : ∀ n d, ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n d, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length)) (hI : ∀ n d, (I n d).card ≤ k n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₀ n d) (pts n d))).map
            fun res (i : I n d) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      (fun (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₁ n d) (pts n d))).map
            fun res (i : I n d) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeLocalReceiverConcreteError (k n) n) := by
  intro n _ D _
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hc0 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
    (I n d) (hI n d) (α := α₀ n d)
  have hc1 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
    (I n d) (hI n d) (α := α₁ n d)
  have htri := Game.coe_advantage_bind_le_of_closeTo (hc0.trans hc1.symm) (D n d)
  rw [← ENNReal.coe_add] at htri
  refine (ENNReal.coe_le_coe.mp htri).trans ?_
  rw [← add_div, ← Nat.cast_add]
  unfold opeLocalReceiverConcreteError
  dsimp only
  gcongr
  have hi := hI n d
  exact (Nat.add_le_add (Nat.add_le_add_left hi (k n)) (Nat.add_le_add_left hi (k n))).trans
    (by omega)

/-- Explicit concrete OT choice-bit privacy error `(2 * m : ℝ≥0) / 2 ^ n` for
`opeExpReceiverKeys`. -/
@[expose] noncomputable def opeExpReceiverKeysConcreteError (m n : ℕ) : ℝ≥0 :=
  ((2 * m : ℕ) : ℝ≥0) / 2 ^ n

private theorem closeTo_opeExpReceiverKeys_len (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) (bits : List Bool) {ℓ : ℕ} (hb : bits.length = ℓ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) bits))
      ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).map fun r =>
        List.ofFn fun i : Fin ℓ => F.encode d (r i • F.generator d))
      (((ℓ : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  subst hb
  exact closeTo_opeExpReceiverKeys_uniform F n d u bits

/-- **Concrete unconditional OT choice-bit privacy for plain-model OPE:** against arbitrary
(unbounded) distinguishers `D`, the receiver's Round-2 key vectors `(u, pk₀)` for any two bit
vectors `bits₀, bits₁` of length `m n` are concretely indistinguishable within error
`opeExpReceiverKeysConcreteError (m n) n = (2 * m n : ℝ≥0) / 2 ^ n`. -/
theorem opeExpReceiverKeysPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (bits₀ bits₁ : ℕ → F.Desc → List Bool)
    (hb0 : ∀ n d, (bits₀ n d).length = m n) (hb1 : ∀ n d, (bits₁ n d).length = m n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits₀ n d) coins))
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits₁ n d) coins))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeExpReceiverKeysConcreteError (m n) n) := by
  intro n _ D _
  let mid : Game :=
    (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        (PMF.uniformOfFintype (Fin (m n) → ZMod (F.order d))).bind fun r =>
          D n d (uWord, List.ofFn fun i : Fin (m n) => F.encode d (r i • F.generator d))
  have hhop (bits : F.Desc → List Bool) (hb : ∀ d, (bits d).length = m n) :
      Game.advantage
        ((setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits d) coins))
        mid ≤ ((m n : ℝ≥0) / 2 ^ n) := by
    peel_binds
    let u := (a : ZMod (F.order d)) • F.generator d
    have hc := Game.coe_advantage_bind_le_of_closeTo
      (closeTo_opeExpReceiverKeys_len F n d u (bits d) (hb d))
      (fun pk0s => D n d (F.encode d u, pk0s))
    simpa [PMF.bind_map, Function.comp_def, u] using ENNReal.coe_le_coe.mp hc
  game_trans mid using [hhop (bits₀ n) (hb0 n), hhop (bits₁ n) (hb1 n)]
  refine le_of_eq ?_
  rw [← add_div]
  unfold opeExpReceiverKeysConcreteError
  congr 1
  push_cast
  ring

/-! ### Section 2: Plain-model finite-control reduction bounds and asymptotic recovery -/

/-- Concrete two-stage finite-control admissibility predicate for `OPEExpSenderAdversary`:
separately constrains tape count, control-state cardinality, and halting step profile
on `choose` and `guess` via `Encryption.StageControlProfile`. -/
@[expose] def WithinOPEExpControl {F : PrimeOrderGroupFamily} (n : ℕ)
    (B : Encryption.StageControlProfile) (A : OPEExpSenderAdversary F) : Prop :=
  WithinControlProfile (encProd encUnary F.encDesc) encOPEExpSenderChoice n B.choose
      (fun p => A.choose p.1 p.2) ∧
    WithinControlProfile (encOPEExpSenderGuessIn F) encBool n B.guess
      (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)

/-- Extract polynomially bounded `Encryption.StageControlProfile` realizations for both stages of
any uniform strict-PPT `OPEExpSenderAdversary`. -/
theorem OPEExpSenderAdversary.IsPPT.exists_withinOPEExpControl {F : PrimeOrderGroupFamily}
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinOPEExpControl n B A := by
  rw [OPEExpSenderAdversary.isPPT_iff] at hA
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- Concrete plain-model `OPEExpSenderPrivacy` advantage bound parameterized by DDH error `εDDH`,
expected inverse group order `invOrderExp`, row count `m`, mask degree `dR`, and security
parameter `n`. -/
@[expose] noncomputable def opeExpConcreteError (εDDH invOrderExp : ℝ≥0) (m dR n : ℕ) : ℝ≥0 :=
  εDDH + invOrderExp + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Order-bounded concrete plain-model `OPEExpSenderPrivacy` advantage bound using minimum group
order `qMin` in place of an expected-inverse-order `tsum`. -/
@[expose] noncomputable def opeExpOrderConcreteError (εDDH : ℝ≥0) (qMin m dR n : ℕ) : ℝ≥0 :=
  εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Sufficient parameter-regime condition ensuring `opeExpOrderConcreteError εDDH qMin m dR n < 1`:
`4 ≤ qMin`, `εDDH ≤ 1 / 2`, and `4 * (2 + 7 * m + 2 * dR) < 2 ^ n`. -/
theorem opeExpOrderConcreteError_lt_one_of_bounds {εDDH : ℝ≥0} {qMin m dR n : ℕ}
    (hq : 4 ≤ qMin) (hε : εDDH ≤ 1 / 2) (hpow : 4 * (2 + 7 * m + 2 * dR) < 2 ^ n) :
    opeExpOrderConcreteError εDDH qMin m dR n < 1 := by
  have hinv : (qMin : ℝ≥0)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast hq
  have hsamp : ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n < 1 / 4 := by
    rw [div_lt_div_iff₀ (pow_pos (by norm_num) n) (by norm_num)]
    simpa [mul_one, mul_comm] using (by exact_mod_cast hpow :
      (4 : ℝ≥0) * ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n)
  unfold opeExpOrderConcreteError
  calc
    εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n
      < 1 / 2 + 1 / 4 + 1 / 4 := add_lt_add_of_le_of_lt (add_le_add hε hinv) hsamp
    _ = 1 := by norm_num

/-- Adversary-independent pre-sampled values drawn in the intermediate stage of the finite-control
`opeExpToDDHDistinguisher` decomposition. -/
structure OPEExpPreData where
  /-- Word-encoded DDH rerandomization pairs `(vᵢ, wᵢ)`. -/
  ddhWords : List (List Bool × List Bool)
  /-- Sender masking polynomial tail coefficients `rTail`. -/
  rTail : List ℕ
  /-- Chosen-branch ElGamal encryption exponents `tChosen`. -/
  tChosen : List ℕ

/-- Canonical encoding for `OPEExpPreData`. -/
enc_structure encOPEExpPreData : OPEExpPreData where
  ddhWords : (encList (encProd encBits encBits)),
  rTail : (encList encNat),
  tChosen : (encList encNat)

private noncomputable def opeExpSampPre (F : PrimeOrderGroupFamily) (dR m : ℕ → ℕ)
    (x : F.DDHInput) : ProbComp OPEExpPreData := do
  let ddhPairs ← OracleComp.replicate (m x.secParam)
    (F.ddhFixedURerandomizeComp x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let ddhWords := ddhPairs.map fun p =>
    (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)
  return ⟨ddhWords, rTail, tChosen⟩

private theorem eval_opeExpToDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (x : F.DDHInput) :
    ProbComp.eval (opeExpToDDHDistinguisher F dP k dR m A x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (do
        let ch ← A.choose x.secParam x.groupParameters
        let pre ← opeExpSampPre F dR m x
        let ctPairs := opeExpEmbedDDHPairs F x.groupParameters ch pre.rTail pre.tChosen
          pre.ddhWords
        let bit ← A.guess x.secParam x.groupParameters ch.state
          (F.encode x.groupParameters x.leftPublic) ctPairs
        return OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch && bit) := by
  unfold opeExpToDDHDistinguisher opeExpToSingleSecretMultiDDH
    PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher opeExpSampPre
  simp only [ProbComp.eval_bind]
  pmf_swap with ch
  peel_binds
  by_cases hv : OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch
  · simp only [hv, Bool.true_and, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_pure]
  · simp only [hv, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

/-- **Finite-control reduction overhead for `opeExpToDDHDistinguisher`:** there exist fixed
machine-dimension and polynomial-step constants `(kGlue, sGlue, c, d)` (depending only on `F` and
parameter schedules `dP, k, dR, m`, never on `n` or the adversary `A`) lifting every two-stage
`WithinOPEExpControl` adversary `A` to `PrimeOrderGroupFamily.WithinDDHControl` on
`opeExpToDDHDistinguisher` with profile
`Encryption.twoStageWrapperControlProfile kGlue sGlue c d B`.
-/
theorem exists_withinControlProfile_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : Encryption.StageControlProfile)
      (A : OPEExpSenderAdversary F),
      WithinOPEExpControl n B A →
      PrimeOrderGroupFamily.WithinDDHControl F n
        (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
        (opeExpToDDHDistinguisher F dP k dR m A) := by
  have hpair : IsPPTOn F.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
        F.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    F.isPPTOn_encode_ddhFixedURerandomizeComp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hprog : IsPPTOn F.encDDHInput encOPEExpPreData (fun x => do
      let ddhWords ← OracleComp.replicate (m x.secParam)
        ((fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
          F.ddhFixedURerandomizeComp x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared)
      let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
      let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
      return ⟨ddhWords, rTail, tChosen⟩) := by
    realize_ppt
  have hsamp : IsPPTOn F.encDDHInput encOPEExpPreData (opeExpSampPre F dR m) :=
    hprog.congr fun x => by simp [opeExpSampPre, OracleComp.replicate_map, bind_map_left]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := Encryption.exists_keep_prep_controlTime
    (prepare := fun x : F.DDHInput => (x.secParam, x.groupParameters)) (by realize_ppt)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_ppt_controlTime
    (hsamp.preprocess (input := encProd F.encDDHInput encOPEExpSenderChoice)
      (prepare := Prod.fst) (by fun_prop))
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := Encryption.exists_keep_prep_controlTime
    (prepare := fun w : (F.DDHInput × OPEExpSenderChoice) × OPEExpPreData =>
      ({ secParam := w.1.1.secParam,
         desc := w.1.1.groupParameters,
         state := w.1.2.state,
         senderKey := F.encode w.1.1.groupParameters w.1.1.leftPublic,
         ctPairs := opeExpEmbedDDHPairs F w.1.1.groupParameters w.1.2 w.2.rTail
           w.2.tChosen w.2.ddhWords } : OPEExpSenderGuessIn F))
    (by realize_ppt)
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime
    (f := fun w : ((F.DDHInput × OPEExpSenderChoice) × OPEExpPreData) × Bool =>
      OPEExpValid (dP w.1.1.1.secParam) (k w.1.1.1.secParam) (m w.1.1.1.secParam) w.1.1.2 && w.2)
    (by realize_ppt)
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n B A ⟨hchoose, hguess⟩ => ?_⟩
  have hs1 := (h1 hchoose).mono le_rfl le_rfl fun _ =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs2 := h2.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs12 := hs1.bind_seqTime
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2
  have hs3 := (h3 hguess).mono le_rfl le_rfl fun _ =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs123 := hs12.bind_seqTime (Encryption.twoStageStep1_mono c d B.guess.profile) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  refine ((hs123.bind_seqTime (gluePoly_mono_right c d) hs4).mono
    (by dsimp only [Encryption.twoStageWrapperControlProfile]; omega)
    (by dsimp only [Encryption.twoStageWrapperControlProfile]; omega)
    fun _ => le_rfl).congr fun x => ?_
  rw [eval_opeExpToDDHDistinguisher_eq]
  simp [pmf_norm]

/-- **Concrete plain-model exponent-domain OPE sender privacy (general setup):** under
finite-control DDH security `PrimeOrderGroupFamily.WithinDDHControl`,
there exist adversary-independent constants `(kGlue, sGlue, c, d)` such that every
`WithinOPEExpControl` attacker has advantage at most
`opeExpConcreteError (εDDH n (Encryption.twoStageWrapperControlProfile ... B))` plus expected
inverse order and sampling loss. -/
theorem opeExpSender_indistinguishableWithin_of_control (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (opeExpSenderRealGame F setup dP k dR m)
      (opeExpSenderIdealGame F setup dP k dR m)
      WithinOPEExpControl
      (fun n B => opeExpConcreteError
        (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
        (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_opeExpToDDHDistinguisher F hdP hk hdR hm
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have h1 := advantage_opeExpSenderPrivacy_le F setup dP k dR m A n (hdeg n)
  have h2 := hDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (opeExpToDDHDistinguisher F dP k dR m A) (hmap n B A hA)
  exact h1.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)

/-- **Concrete plain-model exponent-domain OPE sender privacy (order-bounded setup):** replaces the
expected-inverse-order `tsum` by `(qMin n)⁻¹` when all descriptors sampled at security parameter
`n` have order at least `qMin n` (`0 < qMin n`). -/
theorem opeExpSender_indistinguishableWithin_of_control_of_order_ge (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m qMin : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n)
    (hq : ∀ n, 0 < qMin n) (hge : ∀ n, ∀ desc ∈ (setup n).support, qMin n ≤ F.order desc)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (opeExpSenderRealGame F setup dP k dR m)
      (opeExpSenderIdealGame F setup dP k dR m)
      WithinOPEExpControl
      (fun n B => opeExpOrderConcreteError
        (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
        (qMin n) (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hconc⟩ :=
    opeExpSender_indistinguishableWithin_of_control F setup dP k dR m hdP hk hdR hm hdeg hDDH
  refine ⟨kGlue, sGlue, c, d, hc, hd, hconc.mono fun n B => ?_⟩
  unfold opeExpConcreteError opeExpOrderConcreteError
  have hord : (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal ≤ (qMin n : ℝ≥0)⁻¹ := by
    have _ := hq n
    have htsum : ∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹ ≤ (qMin n : ℝ≥0∞)⁻¹ := by
      refine Cslib.Probability.PMF.tsum_mul_le_of_support (setup n) fun desc hmem => ?_
      gcongr
      exact_mod_cast hge n desc hmem
    ennreal_to_nnreal using htsum
  exact add_le_add (add_le_add le_rfl hord) le_rfl

/-- **Concrete-to-asymptotic recovery for plain-model OPE:** finite-control `DDH` security
(`PrimeOrderGroupFamily.WithinDDHControl`) that is negligible for every polynomially bounded profile
implies full asymptotic `OPEExpSenderPrivacy` (`DDH.opeExpSenderPrivacy`). -/
theorem ddh_opeExpSenderPrivacy_of_controlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {dP k dR m : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m :=
  DDH.opeExpSenderPrivacy (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)
    hdP hk hdR hm hdeg

/-! ### Section 3: Certified concrete sharpness and necessity separations -/

/-- Constant-time OT-hybrid distinguisher testing whether the first two evaluation coordinates
agree: `vals.getD 0 0 = vals.getD 1 0`. -/
@[expose] noncomputable def opeOTHybridLowDegDistinguisher : List ℕ → Game :=
  fun vals => PMF.pure (decide (vals.getD 0 0 = vals.getD 1 0))

/-- **Certified concrete sharpness of the OT-hybrid degree requirement `dP * k ≤ dR`:** at
`dP = 1, k = 1, dR = 0` (`pCoeffs = [0, 1]`, `sTail = [1]`, `pts = [1, 2]`), the real and
simulated OT-hybrid receiver views are separated with exact distinguishing advantage `1` for every
`PrimeOrderGroupFamily`, every descriptor `d`, every secret `α`, and every `n`. -/
theorem advantage_opeOTHybridLowDeg_eq_one (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (α : ℕ) :
    Game.advantage
      ((ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [0, 0]
        [false, false])).bind opeOTHybridLowDegDistinguisher)
      ((ProbComp.eval (opeSimEvalView F n d 0 [1, 2]
        (opePolyEvalNat (F.order d) [0, 1] α))).bind opeOTHybridLowDegDistinguisher) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hreal_false : ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [0, 0]
        [false, false]) =
      PMF.pure [opePolyEvalNat q (α :: [1]) 1, opePolyEvalNat q (α :: [1]) 2] := by
    simp [opeOTHybridReceiverView, opeSenderRespond, opeBuildChaffPairs, opeSenderEvalPairs,
      opeSelectOT, opeEvalPointNat, opePolyEvalNat, q]
  have hsim_eq :
      ProbComp.eval (opeSimEvalView F n d 0 [1, 2] (opePolyEvalNat q [0, 1] α)) =
        PMF.pure [opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1,
          opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2] := by
    simp [opeSimEvalView, q]
  have hne : opePolyEvalNat q (α :: [1]) 1 ≠ opePolyEvalNat q (α :: [1]) 2 := by
    intro heq
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) heq
    simp only [opePolyEvalNat_cast_eq, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero,
      add_zero] at hcast
    have h10 : (1 : ZMod q) = 0 := by linear_combination -hcast
    exact one_ne_zero h10
  have heq_sim : opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1 =
      opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2 := by
    simp [opePolyEvalNat]
  rw [hreal_false, hsim_eq]
  simp [opeOTHybridLowDegDistinguisher, Game.advantage, Game.succProbability, hne, heq_sim]

/-- Refutes concrete OT-hybrid `IndistinguishableWithin` at `dR = 0 < dP * k = 1 * 1` for every
error bound `< 1`. -/
theorem not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero
    (F : PrimeOrderGroupFamily) (d : F.Desc) (α : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeOTHybridReceiverView F m d 0 [0, 1] α [1] [1, 2] [0, 0]
          [false, false])).bind D)
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeSimEvalView F m d 0 [1, 2]
          (opePolyEvalNat (F.order d) [0, 1] α))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 () opeOTHybridLowDegDistinguisher trivial
    (by simpa [advantage_opeOTHybridLowDeg_eq_one] using hε)

/-- Full `(k + 1)`-row chaff-table distinguisher: checks whether any of the `2 ^ (k + 1)` branch
selections on the first `k + 1` rows of `pts` interpolates at `0` modulo `q` to `α₀ % q`. -/
@[expose] noncomputable def opeFullChaffLagrangeDistinguisher (q k α₀ : ℕ) (pts : List ℕ) :
    List (ℕ × ℕ) → Game :=
  fun tbl => PMF.pure <| decide <| ∃ mask : Fin (k + 1) → Bool,
    opeInterpolateZeroNat q (pts.take (k + 1))
      (List.ofFn fun i : Fin (k + 1) =>
        let p := tbl.getD i.val (0, 0)
        if mask i then p.2 else p.1) = α₀ % q

private theorem lagrangeWeightNat_zero_ne_zero {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnonzero : ∀ x ∈ nodes, (x : ZMod q) ≠ 0) {j : ℕ} :
    (PrimeOrderGroupFamily.lagrangeWeightNat q nodes j 0 : ZMod q) ≠ 0 := by
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast]
  refine List.prod_ne_zero fun hy => ?_
  obtain ⟨j', hj', h0⟩ := List.mem_map.mp hy
  by_cases heq : (j' : ZMod q) = j
  · simp [heq] at h0
  · simp only [heq, ↓reduceIte, Nat.cast_zero, zero_sub, div_eq_zero_iff, neg_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hnonzero j' hj' h0
    · exact heq (sub_eq_zero.mp h0).symm

private theorem succProbability_uniformOfFintype_sum_mul_eq {q m : ℕ} [Fact q.Prime]
    (f : Fin m → ZMod q) (j : Fin m) (hj : f j ≠ 0) (c : ZMod q) :
    Game.succProbability
      ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun u => decide (∑ i, f i * u i = c)) =
      (q : ℝ≥0)⁻¹ := by
  classical
  let φ : (Fin m → ZMod q) →+ ZMod q :=
    { toFun := fun u => ∑ i, f i * u i
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective φ := fun z => by
    let w : Fin m → ZMod q := Pi.single j ((f j)⁻¹ * z)
    refine ⟨w, ?_⟩
    have hsingle : ∀ i, f i * w i = if i = j then z else 0 := fun i => by
      by_cases hi : i = j <;> simp [w, hi, ← mul_assoc, mul_inv_cancel₀ hj]
    simp [φ, hsingle]
  have hcomp : (fun u => decide (∑ i, f i * u i = c)) = (fun z => decide (z = c)) ∘ φ := rfl
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj,
    Game.succProbability, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem opeInterpolateZeroNat_ofFn_cast {q : ℕ} (pts : List ℕ) {n : ℕ}
    (hlen : pts.length = n) (f : Fin n → ℕ) :
    ((opeInterpolateZeroNat q pts (List.ofFn f) : ℕ) : ZMod q) =
      ∑ i : Fin n,
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts (pts[i.val]'(by omega)) 0 : ZMod q) *
          (f i : ZMod q) := by
  subst hlen
  rw [opeInterpolateZeroNat, foldl_opeInterpolate_cast, Nat.cast_zero, zero_add, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi₁ _ => by simp

private theorem opeBuildChaffPairs_getD {q α : ℕ} {sTail pts chaff : List ℕ} {bits : List Bool}
    (hc : chaff.length = pts.length) (hb : bits.length = pts.length) {i : ℕ}
    (hi : i < pts.length) :
    (opeBuildChaffPairs q α sTail pts chaff bits).getD i (0, 0) =
      if bits[i]'(hb ▸ hi) then
        (chaff[i]'(hc ▸ hi) % q, opePolyEvalNat q (α :: sTail) pts[i])
      else (opePolyEvalNat q (α :: sTail) pts[i], chaff[i]'(hc ▸ hi) % q) := by
  have hlen : (opeBuildChaffPairs q α sTail pts chaff bits).length = pts.length := by
    simp [opeBuildChaffPairs, hc, hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some]
  simp [opeBuildChaffPairs]

private theorem opeFullChaffLagrangeDistinguisher_congr {q k α₀ : ℕ} {pts : List ℕ}
    {tbl₁ tbl₂ : List (ℕ × ℕ)}
    (h : ∀ i : Fin (k + 1),
      (tbl₁.getD i.val (0, 0)).1 % q = (tbl₂.getD i.val (0, 0)).1 % q ∧
      (tbl₁.getD i.val (0, 0)).2 % q = (tbl₂.getD i.val (0, 0)).2 % q) :
    opeFullChaffLagrangeDistinguisher q k α₀ pts tbl₁ =
      opeFullChaffLagrangeDistinguisher q k α₀ pts tbl₂ := by
  have hfold (pairs₁ pairs₂ : List (ℕ × ℕ)) (hlen : pairs₁.length = pairs₂.length)
      (hp : ∀ i (hi₁ : i < pairs₁.length) (hi₂ : i < pairs₂.length),
        pairs₁[i].1 = pairs₂[i].1 ∧ pairs₁[i].2 % q = pairs₂[i].2 % q) (acc : ℕ) :
      pairs₁.foldl (fun a p =>
          (a + PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1)) p.1 0 * p.2) % q)
          acc =
        pairs₂.foldl (fun a p =>
          (a + PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1)) p.1 0 * p.2) % q)
          acc := by
    induction pairs₁ generalizing pairs₂ acc with
    | nil => cases pairs₂ with | nil => rfl | cons => simp at hlen
    | cons a as ih =>
      cases pairs₂ with
      | nil => simp at hlen
      | cons b bs =>
        obtain ⟨h1, h2⟩ := hp 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h1 h2
        simp only [List.foldl_cons, h1]
        have hstep : (acc + PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1)) b.1 0 *
            a.2) % q =
            (acc + PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1)) b.1 0 *
              b.2) % q := by
          rw [Nat.add_mod, Nat.mul_mod _ a.2, h2, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hstep]
        exact ih bs (by simpa using hlen) (fun i hi₁ hi₂ => hp (i + 1) (by simpa using hi₁)
          (by simpa using hi₂)) _
  simp only [opeFullChaffLagrangeDistinguisher]
  refine congrArg PMF.pure (Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    refine exists_congr fun mask => iff_of_eq (congrArg (· = α₀ % q) ?_)
    refine hfold _ _ (by simp) (fun i hi₁ _ => ?_) 0
    have hi : i < k + 1 := by simp only [List.length_zip, List.length_ofFn] at hi₁; omega
    simp only [List.getElem_zip, List.getElem_ofFn, true_and]
    cases mask ⟨i, hi⟩
    · exact (h ⟨i, hi⟩).1
    · exact (h ⟨i, hi⟩).2))

private theorem succProbability_opeFullChaffLagrange_self (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {k α₀ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) :
    Game.succProbability
      (((ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hnodup : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup :=
    hpts.sublist ((List.take_sublist (k + 1) pts).map _)
  have hlen : (pts.take (k + 1)).length = k + 1 := List.length_take_of_le hcard
  have hall : ∀ tbl ∈ ((ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd).support,
      opeFullChaffLagrangeDistinguisher q k α₀ pts tbl = PMF.pure true := by
    intro tbl htbl
    supp_cases htbl [opeReceiverPrepare] with
      ⟨_, ⟨sTail, hsTail, chaff, hchaff, bits, hbits, rfl⟩, rfl⟩
    have hsLen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hsTail).1
    have hcLen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hchaff).1
    have hbLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hbits)
    have hmask : ∃ mask : Fin (k + 1) → Bool,
        opeInterpolateZeroNat q (pts.take (k + 1))
          (List.ofFn fun i : Fin (k + 1) =>
            let p := (opeBuildChaffPairs q α₀ sTail pts chaff bits).getD i.val (0, 0)
            if mask i then p.2 else p.1) = α₀ % q := by
      refine ⟨fun i => bits[i.val]'(by omega), ?_⟩
      have hcast := opeInterpolateZeroNat_cast_eq_eval_zero hnodup (by simp [hlen])
        (f := opePolyOfList q (α₀ :: sTail))
        (hf := Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((natDegree_opePolyOfList_le q (α₀ :: sTail)).trans_lt (by
            rw [List.length_cons, hsLen, Nat.add_sub_cancel, hlen]
            exact Nat.lt_succ_self k))))
        (vals := List.ofFn fun i : Fin (k + 1) =>
          let p := (opeBuildChaffPairs q α₀ sTail pts chaff bits).getD i.val (0, 0)
          if bits[i.val]'(by omega) then p.2 else p.1)
        fun i hi => by
          have hi_pts : i < pts.length := by rw [hlen] at hi; omega
          simp only [List.getElem_ofFn, opeBuildChaffPairs_getD hcLen hbLen hi_pts,
            List.getElem_take]
          cases bits[i] <;> simp [opePolyEvalNat_cast_eq]
      simp only [opePolyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul, add_zero] at hcast
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
      rwa [Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (F.prime_order d).pos _ _)] at hmod
    unfold opeFullChaffLagrangeDistinguisher
    exact congrArg PMF.pure (decide_eq_true hmask)
  rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) hall, PMF.bind_const]
  simp [Game.succProbability]

private def opeLagrangeMaskPred (q k α₀ α₁ : ℕ) (pts : List ℕ) (hcard : k + 1 ≤ pts.length)
    (sTail : List ℕ) (bits : List Bool) (u : Fin (k + 1) → ZMod q)
    (mask : Fin (k + 1) → Bool) : Bool :=
  decide (opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn fun i : Fin (k + 1) =>
    let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
    let yC := (u i).val
    let p := if bits.getD i.val false then (yC, yR) else (yR, yC)
    if mask i then p.2 else p.1) = α₀ % q)

private theorem opeInterpolateZeroNat_mask_eq_decide {q k α₀ α₁ : ℕ} [Fact q.Prime]
    {pts : List ℕ} (hcard : k + 1 ≤ pts.length) (sTail : List ℕ) (bits : List Bool)
    (lam realVal : Fin (k + 1) → ZMod q)
    (hlam : ∀ i : Fin (k + 1),
      lam i = (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
        ((pts.take (k + 1))[i.val]'(by rw [List.length_take_of_le hcard]; exact i.isLt)) 0 :
          ZMod q))
    (hreal : ∀ i : Fin (k + 1),
      realVal i = (opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega)) : ZMod q))
    (mask : Fin (k + 1) → Bool) (u : Fin (k + 1) → ZMod q) :
    let mask₀ : Fin (k + 1) → Bool := fun i => bits.getD i.val false
    opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask =
      decide (∑ i : Fin (k + 1), (if mask i = mask₀ i then 0 else lam i) * u i =
        (α₀ : ZMod q) - ∑ i : Fin (k + 1), if mask i = mask₀ i then lam i * realVal i else 0) := by
  dsimp only [opeLagrangeMaskPred]
  set f : Fin (k + 1) → ℕ := fun i =>
    let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
    let yC := (u i).val
    let p := if bits.getD i.val false then (yC, yR) else (yR, yC)
    if mask i then p.2 else p.1
  have hcast_eq : opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn f) = α₀ % q ↔
      ((opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn f) : ℕ) : ZMod q) =
        (α₀ : ZMod q) := by
    rw [← ZMod.natCast_mod α₀ q, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Fact.out : q.Prime).pos)]
  have hlin : ((opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn f) : ℕ) : ZMod q) =
      (∑ i : Fin (k + 1), if mask i = bits.getD i.val false then lam i * realVal i else 0) +
        ∑ i : Fin (k + 1), (if mask i = bits.getD i.val false then 0 else lam i) * u i := by
    rw [opeInterpolateZeroNat_ofFn_cast (pts.take (k + 1)) (List.length_take_of_le hcard),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hlam i]
    cases hbi : bits.getD i.val false <;> cases hmi : mask i <;>
      · dsimp only [f]; rw [hbi, hmi]; simp [hreal i]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hcast_eq, hlin, add_comm]
  exact eq_sub_iff_add_eq.symm

private theorem succProbability_opeFullChaffLagrange_other_uniform_le {q k α₀ α₁ : ℕ}
    [Fact q.Prime] {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length) (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod q) ≠ 0) (hne : (α₀ : ZMod q) ≠ α₁)
    (sTail : List ℕ) (hsLen : sTail.length = k) (bits : List Bool) :
    Game.succProbability ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).map fun u =>
      decide (∃ mask : Fin (k + 1) → Bool,
        opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true)) ≤
      ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / q := by
  let pts' := pts.take (k + 1)
  have hpts'_len : pts'.length = k + 1 := List.length_take_of_le hcard
  have hpts'_nodup : (pts'.map (Nat.cast : ℕ → ZMod q)).Nodup :=
    hpts.sublist ((List.take_sublist (k + 1) pts).map _)
  let mask₀ : Fin (k + 1) → Bool := fun i => bits.getD i.val false
  let lam : Fin (k + 1) → ZMod q := fun i =>
    (PrimeOrderGroupFamily.lagrangeWeightNat q pts' (pts'[i.val]'(by omega)) 0 : ZMod q)
  have hlam_nz : ∀ i : Fin (k + 1), lam i ≠ 0 := fun i =>
    lagrangeWeightNat_zero_ne_zero fun x hx => hnonzero x (List.mem_of_mem_take hx)
  let realVal : Fin (k + 1) → ZMod q := fun i =>
    (opePolyOfList q (α₁ :: sTail)).eval (pts'[i.val]'(by omega) : ZMod q)
  have hzero_real : ∑ i : Fin (k + 1), lam i * realVal i = (α₁ : ZMod q) := by
    have h0 := PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hpts'_nodup
      (f := opePolyOfList q (α₁ :: sTail)) (Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr ((natDegree_opePolyOfList_le q _).trans_lt (by
          simp [hsLen, hpts'_len])))) 0
    have hsum_eq : (pts'.map fun j => (PrimeOrderGroupFamily.lagrangeWeightNat q pts' j 0 :
        ZMod q) * (opePolyOfList q (α₁ :: sTail)).eval (j : ZMod q)).sum =
        ∑ i : Fin (k + 1), lam i * realVal i := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp [hpts'_len]) fun _ _ _ => by
        simp [lam, realVal, -List.ofFn_succ])
    rw [← hsum_eq, ← h0]
    simp [opePolyOfList]
  have htp (mask : Fin (k + 1) → Bool) (u : Fin (k + 1) → ZMod q) :
      opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask =
        decide (∑ i : Fin (k + 1), (if mask i = mask₀ i then 0 else lam i) * u i =
          (α₀ : ZMod q) - ∑ i : Fin (k + 1), if mask i = mask₀ i then lam i * realVal i else 0) :=
    opeInterpolateZeroNat_mask_eq_decide hcard sTail bits lam realVal (fun _ => rfl)
      (fun i => by simp [realVal, pts', opePolyEvalNat_cast_eq]) mask u
  let μ := PMF.uniformOfFintype (Fin (k + 1) → ZMod q)
  have hsum := Cslib.Probability.PMF.sum_exists_eq_true_bind_le
    (β := ↥(Finset.univ.erase mask₀)) μ
    (fun u mask => opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask.val)
    (fun u => decide (∃ mask, opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true))
    fun u hu => by
      obtain ⟨mask, hm⟩ := decide_eq_true_iff.mp hu
      by_cases heq : mask = mask₀
      · subst heq
        simp only [htp mask₀ u, ↓reduceIte, zero_mul, Finset.sum_const_zero, hzero_real,
          decide_eq_true_eq] at hm
        exact absurd (sub_eq_zero.mp hm.symm) hne
      · exact ⟨⟨mask, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩⟩, hm⟩
  have hterm : ∀ mask : ↥(Finset.univ.erase mask₀),
      (μ.bind fun u => PMF.pure (opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask.val))
        true = (q : ℝ≥0∞)⁻¹ := fun mask => by
    obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), mask.val j ≠ mask₀ j :=
      not_forall.mp fun h => (Finset.mem_erase.mp mask.property).1 (funext h)
    have hs := succProbability_uniformOfFintype_sum_mul_eq
      (fun i => if mask.val i = mask₀ i then 0 else lam i) j (by simp [hj, hlam_nz j])
      ((α₀ : ZMod q) - ∑ i : Fin (k + 1), if mask.val i = mask₀ i then lam i * realVal i else 0)
    simp_rw [← htp mask.val] at hs
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_inv
      (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero), ENNReal.coe_natCast] at hs
    dsimp only [μ]
    simpa [PMF.map, Function.comp_def] using hs
  rw [Finset.sum_congr rfl fun mask _ => hterm mask, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  ennreal_to_nnreal [Game.succProbability, PMF.map, Function.comp_def] using hsum

private theorem closeTo_project_replicate_sampleExp_fin (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m ℓ : ℕ} (hle : m ≤ ℓ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp n d))).map
        fun chaff (i : Fin m) => (chaff.getD i.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let I : Finset (Fin ℓ) := Finset.univ.image (Fin.castLE hle)
  have hI : I.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), Finset.card_fin]
  let eIdx : Fin m ≃ I := Equiv.ofBijective (fun i : Fin m =>
      ⟨Fin.castLE hle i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => Fin.castLE_injective hle (Subtype.ext_iff.mp h), fun ⟨_, hy⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext hi⟩⟩
  let e : (I → ZMod (F.order d)) ≃ (Fin m → ZMod (F.order d)) :=
    Equiv.arrowCongr eIdx.symm (Equiv.refl _)
  have hunif : PMF.uniformOfFintype (Fin m → ZMod (F.order d)) =
      (PMF.uniformOfFintype (I → ZMod (F.order d))).map e := by relabel_uniform e
  have hc := (closeTo_project_replicate_sampleExp F n d I).map e
  rwa [hI, ← hunif, PMF.map_comp] at hc

private theorem succProbability_opeFullChaffLagrange_other_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    Game.succProbability
      (((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) ≤
      ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) +
        ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let realGame : Game := ((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
    (opeFullChaffLagrangeDistinguisher q k α₀ pts)
  let testReal : List ℕ → List Bool → (Fin (k + 1) → ZMod q) → Bool := fun sTail bits u =>
    decide (∃ mask : Fin (k + 1) → Bool,
      opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true)
  have heq_game : realGame =
      (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind fun sTail =>
        (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
          (ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).bind fun chaff =>
            PMF.pure (testReal sTail bits
              fun i : Fin (k + 1) => (chaff.getD i.val 0 : ZMod q)) := by
    simp only [realGame, opeReceiverPrepare, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    refine PMF.bind_congr_on_support _ _ _ fun sTail _ => ?_
    rw [PMF.bind_comm (ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d)))]
    refine PMF.bind_congr_on_support _ _ _ fun bits hbits =>
      PMF.bind_congr_on_support _ _ _ fun chaff hchaff => ?_
    have hcLen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hchaff).1
    have hbLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hbits)
    have hgetD (g : Fin (k + 1) → ℕ × ℕ) (i : ℕ) (hi : i < k + 1) :
        (List.ofFn g).getD i (0, 0) = g ⟨i, hi⟩ := by
      simp [List.getD_eq_getElem?_getD, hi, -List.ofFn_succ]
    have hR :
        PMF.pure (testReal sTail bits fun i : Fin (k + 1) => (chaff.getD i.val 0 : ZMod q)) =
          opeFullChaffLagrangeDistinguisher q k α₀ pts (List.ofFn fun i : Fin (k + 1) =>
            let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
            let yC := (chaff.getD i.val 0 : ZMod q).val
            if bits.getD i.val false then (yC, yR) else (yR, yC)) := by
      simp only [opeFullChaffLagrangeDistinguisher, testReal, opeLagrangeMaskPred]
      refine congrArg PMF.pure (Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact exists_congr fun mask => iff_of_eq (congrArg (· = α₀ % q)
          (congrArg (opeInterpolateZeroNat q (pts.take (k + 1)))
            (List.ext_getElem (by simp) fun i hi _ => by
              rw [List.getElem_ofFn, List.getElem_ofFn, hgetD _ i (by simpa using hi)])))))
    rw [hR]
    refine opeFullChaffLagrangeDistinguisher_congr fun i => ?_
    have hi : i.val < pts.length := by omega
    rw [opeBuildChaffPairs_getD hcLen hbLen hi, hgetD _ i.val i.isLt]
    simp only [List.getD_eq_getElem?_getD, hcLen ▸ hi, hbLen ▸ hi, getElem?_pos,
      Option.getD_some, ZMod.val_natCast]
    cases bits[i.val]'(hbLen ▸ hi) <;> simp [q]
  let idealGame : Game :=
    (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind fun sTail =>
      (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).map (testReal sTail bits)
  have hadv : Game.advantage realGame idealGame ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [heq_game]
    peel_binds
    have h1 := Game.closeTo_iff_advantage_le.mp
      ((closeTo_project_replicate_sampleExp_fin F n d hcard).map (testReal sTail bits))
    rwa [PMF.map_comp, ← PMF.bind_pure_comp] at h1
  exact (Game.succProbability_le_add_of_advantage_le (g₀ := _) (g₁ := idealGame) le_rfl).trans
    (add_le_add (Game.succProbability_bind_le_of_support _ _ fun sTail hsTail =>
      Game.succProbability_bind_le_of_support _ _ fun bits _ =>
        succProbability_opeFullChaffLagrange_other_uniform_le hcard hpts hnonzero hne sTail
          ((ProbComp.mem_support_replicate_iff _ _ _).mp hsTail).1 bits) hadv)

/-- **Quantitative `k + 1`-row chaff-table separation (upgrading `opeChaffTable_full_ne_of_ne`):**
for any `k + 1` distinct nonzero coordinates modulo `q = F.order d` and distinct secrets
`(α₀ : ZMod q) ≠ α₁`, `opeFullChaffLagrangeDistinguisher` achieves distinguishing advantage at least
`1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`. -/
theorem advantage_opeChaffTable_full_ge (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (1 : ℝ≥0) - ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
        ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (((ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts))
        (((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) := by
  have h0 := succProbability_opeFullChaffLagrange_self F n d hcard hpts (α₀ := α₀)
  have h1 := succProbability_opeFullChaffLagrange_other_le F n d hcard hpts hnonzero hne
  have hbound := Game.succProbability_le_add_of_advantage_le
    (g₀ := ((ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd).bind
      (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts))
    (g₁ := ((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
      (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) le_rfl
  rw [h0] at hbound
  refine tsub_le_iff_right.mpr (tsub_le_iff_right.mpr ?_)
  exact (hbound.trans (add_le_add h1 le_rfl)).trans_eq (by ring)

/-- Refutes concrete local receiver `IndistinguishableWithin` as soon as the inspected index set
`I` covers the first `k + 1` coordinates (`pts.length ≥ k + 1`, violating `I.card ≤ k`) and
`ε < 1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`. -/
theorem not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d)))
    {ε : ℝ≥0}
    (hε : ε < (1 : ℝ≥0) - ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
      ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) :
    let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
    ¬ Game.IndistinguishableWithin
      (fun (D : (I → ZMod (F.order d) × ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d k α₀ pts)).map fun res (i : I) =>
          let p := res.2.getD i.val.val (0, 0)
          ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind D)
      (fun (D : (I → ZMod (F.order d) × ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d k α₁ pts)).map fun res (i : I) =>
          let p := res.2.getD i.val.val (0, 0)
          ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) := by
  dsimp only
  let q := F.order d
  let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
  let proj : (I → ZMod q × ZMod q) → List (ℕ × ℕ) := fun tbl =>
    List.ofFn fun i : Fin (k + 1) =>
      let p := tbl ⟨Fin.castLE hcard i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      (p.1.val, p.2.val)
  let D : (I → ZMod q × ZMod q) → Game := fun tbl =>
    opeFullChaffLagrangeDistinguisher q k α₀ pts (proj tbl)
  have hlaw (α : ℕ) :
      (((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res (i : I) =>
          let p := res.2.getD i.val.val (0, 0)
          ((p.1 : ZMod q), (p.2 : ZMod q))).bind D) =
        (((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher q k α₀ pts)) := by
    have : Fact q.Prime := ⟨F.prime_order d⟩
    simp only [D, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ =>
      opeFullChaffLagrangeDistinguisher_congr fun i => ?_
    dsimp only [proj]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.getD_some,
      List.getElem_ofFn]
    simp [ZMod.val_natCast]
  refine Game.IndistinguishableWithin.not_of_lt n () D trivial ?_
  rw [hlaw α₀, hlaw α₁]
  exact hε.trans_le (advantage_opeChaffTable_full_ge F n d hcard hpts hnonzero hne)

/-- Fixed valid input choice for plain-model fixed-group separation (`dP = 1, k = 0, dR = 0,
m = 1`): `P(y) = y`, `α = 0`, `pts = [1]`, `chaff = [1]`, `bits = [false]`, `recvCoins = [0]`. -/
@[expose] def opeExpZeroBranchChoice : OPEExpSenderChoice :=
  { pCoeffs := [0, 1]
    secret := 0
    sTail := []
    pts := [1]
    chaff := [1]
    bits := [false]
    recvCoins := [0]
    state := [] }

/-- Empty ciphertext-pair fallback used by `List.headD` in `opeExpZeroBranchDistinguisher`. -/
@[expose] def opeExpEmptyOTPair : OPEExpOTPair :=
  ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- Concrete uniform finite-control adversary for fixed-group non-vacuity: outputs
`opeExpZeroBranchChoice` and checks `uWord = F.encode d 0` and `(ctPairs.headD ...).branch1.body =
F.encode d (F.generator d)`. -/
@[expose] noncomputable def opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    OPEExpSenderAdversary F :=
  { choose := fun _ _ => pure opeExpZeroBranchChoice
    guess := fun _ d _ uWord ctPairs =>
      pure (decide (uWord = F.encode d 0) &&
        decide ((ctPairs.headD opeExpEmptyOTPair).branch1.body = F.encode d (F.generator d))) }

/-- `opeExpZeroBranchDistinguisher` is uniform strict PPT. -/
theorem isPPT_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    (opeExpZeroBranchDistinguisher F).IsPPT := by
  rw [OPEExpSenderAdversary.isPPT_iff]
  constructor
  · realize_ppt [opeExpZeroBranchDistinguisher]
  · have hhead : ComputableInPolyTime
        (fun x : OPEExpSenderGuessIn F => x.ctPairs.headD opeExpEmptyOTPair)
        (encOPEExpSenderGuessIn F) encOPEExpOTPair :=
      ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (.const opeExpEmptyOTPair)
    realize_ppt [opeExpZeroBranchDistinguisher]

/-- Certified `Encryption.StageControlProfile` realization of `opeExpZeroBranchDistinguisher`. -/
theorem exists_withinOPEExpControl_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) :=
  (isPPT_opeExpZeroBranchDistinguisher F).exists_withinOPEExpControl

private theorem eval_opeExpSenderRealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).map fun a : ℕ => decide ((a : ZMod (F.order d)) = 0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold opeExpSenderRealGame opeExpZeroBranchDistinguisher opeExpSenderReply
    opeExpSenderReplyWithCoins opeExpReceiverKeys opeBuildChaffPairs opeSenderEvalPairs
    opeEvalPointNat opePolyEvalNat opeExpEncryptBranch
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    ↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_mod, Nat.one_mul, Nat.mul_one,
    Nat.mod_eq_of_lt (F.prime_order d).one_lt, Bool.false_eq_true, List.headD_cons, F.smul_encode,
    F.add_encode, F.wordSub_encode, Nat.cast_zero, zero_smul, sub_zero, Nat.cast_one, one_smul]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp_apply, (F.encode_injective d).eq_iff, smul_eq_zero,
    F.generator_ne_zero d, or_false]
  by_cases ha : (a : ZMod (F.order d)) = 0 <;> simp [ha, PMF.bind_const]

private theorem eval_opeExpSenderIdealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        (ProbComp.eval (F.sampleExp n d)).map fun zU : ℕ =>
          decide ((a : ZMod (F.order d)) = 0) && decide ((zU : ZMod (F.order d)) = 1) := by
  unfold opeExpSenderIdealGame opeExpZeroBranchDistinguisher opeExpSimCiphertexts
    opeExpSimCiphertextsWithCoins
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    ↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    Bool.false_eq_true, List.headD_cons, F.smul_encode, (F.encode_injective d).eq_iff,
    smul_eq_zero, F.generator_ne_zero d, or_false, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun zU => ?_)
  have h1 : ((zU : ZMod (F.order d)) • F.generator d = F.generator d) ↔
      (zU : ZMod (F.order d)) = 1 := by
    simpa only [one_smul] using (F.smul_generator_injective d).eq_iff (a := (zU : ZMod (F.order d)))
      (b := 1)
  simp only [Function.comp_apply, h1]

private theorem advantage_unif_zero_and_one {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    let uReal : Game := (PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)
    let uIdeal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)
    Game.advantage uReal uIdeal = ((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0) ^ 2 := by
  dsimp only
  have h1 : Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)) =
      (q : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have h2 : Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)) =
      (q : ℝ≥0)⁻¹ ^ 2 := by
    have h := PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true
      (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q)) 0 1
    simp only [PMF.uniformOfFintype_apply, ZMod.card, ← sq] at h
    ennreal_to_nnreal [Game.succProbability, PMF.map, Function.comp_def] using h
  apply NNReal.coe_injective
  rw [Game.coe_advantage, h1, h2]
  have hle : ((q : ℝ)⁻¹ ^ 2) ≤ (q : ℝ)⁻¹ :=
    pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))) (by norm_num)
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp

/-- **Quantitative concrete fixed-group separation for plain-model OPE (`WithinOPEExpControl`):**
against the constant-group setup `fun _ => PMF.pure d`, `opeExpZeroBranchDistinguisher F`
achieves distinguishing advantage at least `(F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at
every security parameter `n`. -/
theorem advantage_opeExpSenderGame_zeroBranch_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeExpZeroBranchDistinguisher F) n)
        (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeExpZeroBranchDistinguisher F) n) := by
  let q := F.order d
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  set GReal := opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (opeExpZeroBranchDistinguisher F) n
  set GIdeal := opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 1) (opeExpZeroBranchDistinguisher F) n
  let uReal : Game := (PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)
  let uIdeal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)
  have hr : Game.advantage uReal GReal ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [show GReal = _ from eval_opeExpSenderRealGame_zeroBranch F d n]
    have hc := (F.closeTo_uniform_sampleExp n d).map (fun a : ZMod q => decide (a = 0))
    rw [PMF.map_comp] at hc
    exact Game.closeTo_iff_advantage_le.mp (by simpa [Function.comp_def] using hc)
  have hi : Game.advantage GIdeal uIdeal ≤ (2 : ℝ≥0) / 2 ^ n := by
    rw [show GIdeal = _ from eval_opeExpSenderIdealGame_zeroBranch F d n]
    have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun a =>
      (ProbComp.eval (F.sampleExp n d)).map fun zU : ℕ =>
        decide (a = 0) && decide ((zU : ZMod q) = 1)
    have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod q)) fun a _ =>
      ((F.closeTo_uniform_sampleExp n d).symm).map fun zU => decide (a = 0) && decide (zU = 1)
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def] at h1 h2
    exact Game.closeTo_iff_advantage_le.mp
      ((by rw [← ENNReal.coe_add, ← add_div]; congr 1; norm_num :
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
          ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) ▸ (h1.trans h2))
  have htri : Game.advantage uReal uIdeal ≤
      (1 : ℝ≥0) / 2 ^ n + Game.advantage GReal GIdeal + (2 : ℝ≥0) / 2 ^ n := by
    game_trans GReal, GIdeal using [hr, le_rfl, hi]
  rw [advantage_unif_zero_and_one (F.prime_order d).two_le] at htri
  refine tsub_le_iff_right.mpr (htri.trans_eq ?_)
  rw [add_right_comm, ← add_div, add_comm]
  norm_num

/-- Concrete single-parameter refutation of fixed-group `IndistinguishableWithin` for
plain-model OPE whenever `ε n B < (F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at a
certified profile `B` of `opeExpZeroBranchDistinguisher`. -/
theorem not_opeExpSender_indistinguishableWithin_const_at (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∃ B : Encryption.StageControlProfile, ∃ n,
      WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) ∧
        ε n B < ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      WithinOPEExpControl ε := by
  obtain ⟨B, n, hw, hlt⟩ := hneg
  exact Game.IndistinguishableWithin.not_of_lt n B (opeExpZeroBranchDistinguisher F) hw
    (hlt.trans_le (advantage_opeExpSenderGame_zeroBranch_ge F d n))

/-- Concrete asymptotic refutation: no error surface `ε` that is negligible for polynomially
bounded `Encryption.StageControlProfile`s can witness `IndistinguishableWithin` on a fixed group
`PMF.pure d` (showing that the computational `DDH` hardness assumption is load-bearing). -/
theorem not_opeExpSender_indistinguishableWithin_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∀ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile →
      PolynomiallyBounded B.guess.profile → Negligible fun n => ε n B) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      WithinOPEExpControl ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := exists_withinOPEExpControl_opeExpZeroBranchDistinguisher F
  intro hind
  have hε := hneg B hBc hBg
  have hconst : Negligible fun _ : ℕ =>
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
    have hle : ∀ n, ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
        ε n B + (3 : ℝ≥0) / 2 ^ n := fun n =>
      tsub_le_iff_right.mp ((advantage_opeExpSenderGame_zeroBranch_ge F d n).trans
        (hind n B (opeExpZeroBranchDistinguisher F) (hw n)))
    negligible using hle
  refine not_negligible_const (div_ne_zero ?_ ?_) hconst
  · exact_mod_cast Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt
  · exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)

end

end Cslib.Crypto.ObliviousPolyEval
