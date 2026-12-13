/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.UniformPoint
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

1. **Unconditional statistical concrete bounds & `< 1` regimes:**
   `opeOTHybridSenderPrivacy_indistinguishableWithin`,
   `opeLocalReceiverPrivacy_indistinguishableWithin`, and
   `opeExpReceiverKeysPrivacy_indistinguishableWithin` certify explicit `(2 * dR) / 2 ^ n`,
   `(4 * k) / 2 ^ n`, and `(2 * m) / 2 ^ n` concrete `Game.IndistinguishableWithin` bounds against
   unbounded distinguishers together with `opeOTHybridConcreteError_lt_one`,
   `opeLocalReceiverConcreteError_lt_one`, and `opeExpReceiverKeysConcreteError_lt_one`.
2. **Plain-model finite-control reduction overhead & `OPEExpSenderPrivacy`:**
   `OPEExpControlProfile` and `WithinOPEExpControl` assign separate finite-control resource
   profiles `(choose, guess)` to two-stage `OPEExpSenderAdversary` attackers.
   `exists_withinControlProfile_opeExpToDDHDistinguisher` proves that `opeExpToDDHDistinguisher`
   preserves finite control inside `PrimeOrderGroupFamily.WithinDDHControl` with additive
   tape/state constants and polynomial step schedule `opeExpWrapperSteps` independent of the
   adversary and `n`. `opeExpSender_indistinguishableWithin_of_control` and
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

/-- Parameter-regime condition guaranteeing `opeOTHybridConcreteError dR n < 1`:
`2 * dR < 2 ^ n`. -/
theorem opeOTHybridConcreteError_lt_one {dR n : ℕ} (h : 2 * dR < 2 ^ n) :
    opeOTHybridConcreteError dR n < 1 := by
  unfold opeOTHybridConcreteError
  rw [div_lt_one (pow_pos (by norm_num) n)]
  exact_mod_cast h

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

/-- Parameter-regime condition guaranteeing `opeLocalReceiverConcreteError k n < 1`:
`4 * k < 2 ^ n`. -/
theorem opeLocalReceiverConcreteError_lt_one {k n : ℕ} (h : 4 * k < 2 ^ n) :
    opeLocalReceiverConcreteError k n < 1 := by
  unfold opeLocalReceiverConcreteError
  rw [div_lt_one (pow_pos (by norm_num) n)]
  exact_mod_cast h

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

/-- Parameter-regime condition guaranteeing `opeExpReceiverKeysConcreteError m n < 1`:
`2 * m < 2 ^ n`. -/
theorem opeExpReceiverKeysConcreteError_lt_one {m n : ℕ} (h : 2 * m < 2 ^ n) :
    opeExpReceiverKeysConcreteError m n < 1 := by
  unfold opeExpReceiverKeysConcreteError
  rw [div_lt_one (pow_pos (by norm_num) n)]
  exact_mod_cast h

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

/-- Two-stage finite-control profile for an `OPEExpSenderAdversary` (`choose` and `guess`). -/
structure OPEExpControlProfile where
  /-- Finite-control profile for stage 1 (`choose`). -/
  choose : ControlProfile
  /-- Finite-control profile for stage 2 (`guess`). -/
  guess : ControlProfile

/-- Concrete two-stage finite-control admissibility predicate for `OPEExpSenderAdversary`:
separately constrains tape count, control-state cardinality, and halting step profile
on `choose` and `guess`. -/
@[expose] def WithinOPEExpControl {F : PrimeOrderGroupFamily} (n : ℕ)
    (B : OPEExpControlProfile) (A : OPEExpSenderAdversary F) : Prop :=
  WithinControlProfile (encProd encUnary F.encDesc) encOPEExpSenderChoice n B.choose
      (fun p => A.choose p.1 p.2) ∧
    WithinControlProfile (encOPEExpSenderGuessIn F) encBool n B.guess
      (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)

/-- Extract polynomially bounded `OPEExpControlProfile` realizations for both stages of any
uniform strict-PPT `OPEExpSenderAdversary`. -/
theorem OPEExpSenderAdversary.IsPPT.exists_withinOPEExpControl {F : PrimeOrderGroupFamily}
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    ∃ B : OPEExpControlProfile, PolynomiallyBounded B.choose.profile ∧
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

/-- Step charge of the adversary-independent pre-sampling stage in `opeExpToDDHDistinguisher`.
-/
@[expose] def opeExpPreStep (c d len : ℕ) : ℕ :=
  2 * gluePoly c d len

/-- Step charge of polynomial-time preprocessing plus an adversary stage with schedule `t` and
polynomial-time retention (`keep`) at input length `len`. -/
@[expose] def opeExpStageStep (c d : ℕ) (t : ℕ → ℕ) (len : ℕ) : ℕ :=
  3 * gluePoly c d len + stepEnvelope t (gluePoly c d len) + 4

/-- Explicit step schedule achieved by wrapping an `OPEExpSenderAdversary` inside
`opeExpToDDHDistinguisher`. -/
@[expose] def opeExpWrapperSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime
      (seqTime (opeExpPreStep c d) (opeExpStageStep c d tChoose))
      (opeExpStageStep c d tGuess))
    (gluePoly c d)

/-- Finite-control `DDHDistinguisher` resource profile achieved by `opeExpToDDHDistinguisher` for
reduction overheads `(kGlue, sGlue, c, d)` and two-stage adversary profile `B`. -/
@[expose] def opeExpWrapperControlProfile (kGlue sGlue c d : ℕ)
    (B : OPEExpControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := opeExpWrapperSteps c d B.choose.profile B.guess.profile

private theorem opeExpStageStep_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (opeExpStageStep c d t) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    simp only [opeExpStageStep]
    omega

private theorem opeExpStageStep_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (len : ℕ) :
    opeExpStageStep c d t len ≤ opeExpStageStep c' d' t' len := by
  have h₁ := gluePoly_mono hc hd (le_refl len)
  have h₂ : stepEnvelope t (gluePoly c d len) ≤ stepEnvelope t' (gluePoly c' d' len) :=
    stepEnvelope_le fun k hk => (ht k).trans (le_stepEnvelope t' (hk.trans h₁))
  simp only [opeExpStageStep]
  omega

/-- Polynomial closure of `opeExpWrapperSteps` whenever both adversary stage profiles are
polynomially bounded. -/
theorem polynomiallyBounded_opeExpWrapperSteps {c d : ℕ} {tChoose tGuess : ℕ → ℕ}
    (hChoose : PolynomiallyBounded tChoose) (hGuess : PolynomiallyBounded tGuess) :
    PolynomiallyBounded (opeExpWrapperSteps c d tChoose tGuess) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hstage (t : ℕ → ℕ) (ht : PolynomiallyBounded t) :
      PolynomiallyBounded (opeExpStageStep c d t) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  unfold opeExpWrapperSteps opeExpPreStep
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg)
        (hstage tChoose hChoose))
      (hstage tGuess hGuess))
    hg

/-- Adversary-independent pre-sampled values drawn in the first stage of the finite-control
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

private theorem isPPTOn_opeExpSampPre (F : PrimeOrderGroupFamily) {dR m : ℕ → ℕ}
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    IsPPTOn F.encDDHInput encOPEExpPreData (opeExpSampPre F dR m) := by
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
  exact hprog.congr fun x => by
    simp [opeExpSampPre, OracleComp.replicate_map, bind_map_left]

private theorem exists_keepWith_prep_controlTime {α β κ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {keepEnc : κ ↪ List Bool}
    {prepare : α → β} {keep : α → κ}
    (hprep : ComputableInPolyTime prepare input middle)
    (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd keepEnc output) (tp + t₀) (sp + s₀)
        (fun a => opeExpStageStep c d T (input a).length)
        (fun a => (fun b => (keep a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_controlTime hkeep
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  refine ((h2 (h1 hprog)).mono (by omega) (by omega) fun a => ?_)
  have h₁_le := gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
    (le_refl (input a).length)
  have h₂_le := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
    (le_refl (input a).length)
  have hstep := stepEnvelope_mono T h₁_le
  simp only [opeExpStageStep]
  omega

private theorem eval_opeExpToDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (x : F.DDHInput) :
    ProbComp.eval (opeExpToDDHDistinguisher F dP k dR m A x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (do
        let pre ← opeExpSampPre F dR m x
        let ch ← A.choose x.secParam x.groupParameters
        let valid := OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch
        let ctPairs := opeExpEmbedDDHPairs F x.groupParameters ch pre.rTail pre.tChosen
          pre.ddhWords
        let bit ← A.guess x.secParam x.groupParameters ch.state
          (F.encode x.groupParameters x.leftPublic) ctPairs
        return valid && bit) := by
  unfold opeExpToDDHDistinguisher opeExpToSingleSecretMultiDDH
    PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher opeExpSampPre
  simp only [ProbComp.eval_bind]
  peel_binds ddhPairs
  pmf_swap with ch
  by_cases hv : OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch
  · simp only [hv, Bool.true_and, ↓reduceIte, ProbComp.eval_bind]
    peel_binds rTail
    peel_binds tChosen
    simp [ProbComp.eval_pure]
  · simp only [hv, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

private theorem opeExpControl_stage1_stage2_stage3 (F : PrimeOrderGroupFamily)
    {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ (t₁ s₁ t₂ s₂ t₃ s₃ t₄ s₄ c d : ℕ), 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn F.encDDHInput (encProd F.encDDHInput encOPEExpPreData) t₁ s₁
        (fun x => opeExpPreStep c d (F.encDDHInput x).length)
        (fun x => (fun pre => (x, pre)) <$> opeExpSampPre F dR m x) ∧
      (∀ A : OPEExpSenderAdversary F, ∀ B : OPEExpControlProfile,
        WithinOPEExpControl 0 B A →
        ComputesInControlTimeOn (encProd F.encDDHInput encOPEExpPreData)
          (encProd (encProd F.encDDHInput encOPEExpPreData) encOPEExpSenderChoice)
          (B.choose.tapes + t₂) (B.choose.states + s₂)
          (fun z => opeExpStageStep c d B.choose.profile
            ((encProd F.encDDHInput encOPEExpPreData) z).length)
          (fun z => (fun ch => (z, ch)) <$> A.choose z.1.secParam z.1.groupParameters) ∧
        ComputesInControlTimeOn
          (encProd (encProd F.encDDHInput encOPEExpPreData) encOPEExpSenderChoice)
          (encProd encBool encBool) (B.guess.tapes + t₃) (B.guess.states + s₃)
          (fun w => opeExpStageStep c d B.guess.profile
            ((encProd (encProd F.encDDHInput encOPEExpPreData) encOPEExpSenderChoice) w).length)
          (fun w =>
            let valid := OPEExpValid (dP w.1.1.secParam) (k w.1.1.secParam) (m w.1.1.secParam) w.2
            let ctPairs := opeExpEmbedDDHPairs F w.1.1.groupParameters w.2 w.1.2.rTail
              w.1.2.tChosen w.1.2.ddhWords
            (fun bit => (valid, bit)) <$> A.guess w.1.1.secParam w.1.1.groupParameters
              w.2.state (F.encode w.1.1.groupParameters w.1.1.leftPublic) ctPairs)) ∧
      ComputesInControlTimeOn (encProd encBool encBool) encBool t₄ s₄
        (fun vb => gluePoly c d ((encProd encBool encBool) vb).length)
        (fun vb : Bool × Bool => pure (vb.1 && vb.2)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_keep_ppt_controlTime (isPPTOn_opeExpSampPre F hdR hm)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keepWith_prep_controlTime
    (prepare := fun z : F.DDHInput × OPEExpPreData => (z.1.secParam, z.1.groupParameters))
    (keep := id) (by realize_ppt) (ComputableInPolyTime.of_eq fun _ => rfl)
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keepWith_prep_controlTime
    (prepare := fun w : (F.DDHInput × OPEExpPreData) × OPEExpSenderChoice =>
      ({ secParam := w.1.1.secParam,
         desc := w.1.1.groupParameters,
         state := w.2.state,
         senderKey := F.encode w.1.1.groupParameters w.1.1.leftPublic,
         ctPairs := opeExpEmbedDDHPairs F w.1.1.groupParameters w.2 w.1.2.rTail
           w.1.2.tChosen w.1.2.ddhWords } : OPEExpSenderGuessIn F))
    (keep := fun w : (F.DDHInput × OPEExpPreData) × OPEExpSenderChoice =>
      OPEExpValid (dP w.1.1.secParam) (k w.1.1.secParam) (m w.1.1.secParam) w.2)
    (by realize_ppt) (by realize_ppt)
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime
    (f := fun vb : Bool × Bool => vb.1 && vb.2) (by realize_ppt)
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₁, s₁, t₂, s₂, t₃, s₃, t₄, s₄, c, d, by omega, by omega, ?_, ?_, ?_⟩
  · refine h1.mono le_rfl le_rfl fun _ => ?_
    simp only [opeExpPreStep]
    exact Nat.mul_le_mul_left 2 (gluePoly_mono (by omega) (by omega) le_rfl)
  · intro A B ⟨hchoose, hguess⟩
    exact ⟨(h2 hchoose).mono le_rfl le_rfl fun _ =>
        opeExpStageStep_le (by omega) (by omega) (fun _ => le_rfl) _,
      (h3 hguess).mono le_rfl le_rfl fun _ =>
        opeExpStageStep_le (by omega) (by omega) (fun _ => le_rfl) _⟩
  · exact h4.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl

/-- **Finite-control reduction overhead for `opeExpToDDHDistinguisher`:** there exist fixed
machine-dimension and polynomial-step constants `(kGlue, sGlue, c, d)` (depending only on `F` and
parameter schedules `dP, k, dR, m`, never on `n` or the adversary `A`) lifting every two-stage
`WithinOPEExpControl` adversary `A` to `PrimeOrderGroupFamily.WithinDDHControl` on
`opeExpToDDHDistinguisher` with profile `opeExpWrapperControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : OPEExpControlProfile)
      (A : OPEExpSenderAdversary F),
      WithinOPEExpControl n B A →
      PrimeOrderGroupFamily.WithinDDHControl F n (opeExpWrapperControlProfile kGlue sGlue c d B)
        (opeExpToDDHDistinguisher F dP k dR m A) := by
  obtain ⟨t₁, s₁, t₂, s₂, t₃, s₃, t₄, s₄, c, d, hc, hd, hs1, hs23, hs4⟩ :=
    opeExpControl_stage1_stage2_stage3 F hdP hk hdR hm
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    c, d, hc, hd, fun n B A hB => ?_⟩
  obtain ⟨hs2, hs3⟩ := hs23 A B (by simpa [WithinOPEExpControl, WithinControlProfile] using hB)
  have hs12 := hs1.bind_seqTime (opeExpStageStep_mono c d B.choose.profile) hs2
  have hs123 := hs12.bind_seqTime (opeExpStageStep_mono c d B.guess.profile) hs3
  have hcomb := hs123.bind_seqTime (gluePoly_mono_right c d) hs4
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [opeExpWrapperControlProfile]
    omega
  · dsimp only [opeExpWrapperControlProfile]
    omega
  · rw [eval_opeExpToDDHDistinguisher_eq]
    simp [opeExpSampPre]

/-- **Concrete plain-model exponent-domain OPE sender privacy (general setup):** under
finite-control DDH security `PrimeOrderGroupFamily.WithinDDHControl`,
there exist adversary-independent constants `(kGlue, sGlue, c, d)` such that every
`WithinOPEExpControl` attacker has advantage at most
`opeExpConcreteError (εDDH n (opeExpWrapperControlProfile ... B))` plus expected inverse order
and sampling loss. -/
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
      (fun n B => opeExpConcreteError (εDDH n (opeExpWrapperControlProfile kGlue sGlue c d B))
        (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_opeExpToDDHDistinguisher F hdP hk hdR hm
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have h1 := advantage_opeExpSenderPrivacy_le F setup dP k dR m A n (hdeg n)
  have h2 := hDDH n (opeExpWrapperControlProfile kGlue sGlue c d B)
    (opeExpToDDHDistinguisher F dP k dR m A) (hmap n B A hA)
  refine h1.trans (le_trans (add_le_add (add_le_add h2 le_rfl) le_rfl) ?_)
  rfl

/-- Concrete expected-inverse-order bound: if every descriptor in `setup.support` has order at
least `qMin` (`0 < qMin`), then `(∑' desc, setup desc * (F.order desc)⁻¹).toNNReal ≤
(qMin : ℝ≥0)⁻¹`. -/
theorem toNNReal_tsum_inv_order_le_of_ge (F : PrimeOrderGroupFamily) (setup : PMF F.Desc)
    {qMin : ℕ} (hq : 0 < qMin) (hge : ∀ desc ∈ setup.support, qMin ≤ F.order desc) :
    (∑' desc, setup desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal ≤ (qMin : ℝ≥0)⁻¹ := by
  have htsum : ∑' desc, setup desc * (F.order desc : ℝ≥0∞)⁻¹ ≤ (qMin : ℝ≥0∞)⁻¹ := by
    calc
      ∑' desc, setup desc * (F.order desc : ℝ≥0∞)⁻¹
        ≤ ∑' desc, setup desc * (qMin : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun desc => ?_
          by_cases h0 : setup desc = 0
          · simp [h0]
          · have hmem : desc ∈ setup.support := (PMF.mem_support_iff setup desc).mpr h0
            gcongr
            exact_mod_cast hge desc hmem
      _ = (∑' desc, setup desc) * (qMin : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (qMin : ℝ≥0∞)⁻¹ := by rw [setup.tsum_coe, one_mul]
  ennreal_to_nnreal using htsum

/-- **Concrete plain-model exponent-domain OPE sender privacy (order-bounded setup):** replaces the
expected-inverse-order `tsum` by `(qMin n)⁻¹` when all descriptors sampled at security parameter
`n` have order at least `qMin n`. -/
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
        (εDDH n (opeExpWrapperControlProfile kGlue sGlue c d B)) (qMin n) (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hconc⟩ :=
    opeExpSender_indistinguishableWithin_of_control F setup dP k dR m hdP hk hdR hm hdeg hDDH
  refine ⟨kGlue, sGlue, c, d, hc, hd, hconc.mono fun n B => ?_⟩
  unfold opeExpConcreteError opeExpOrderConcreteError
  have hord := toNNReal_tsum_inv_order_le_of_ge F (setup n) (hq n) (hge n)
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
    OPEExpSenderPrivacy F setup dP k dR m := by
  have hDDH_asym : F.DDH setup := PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg
  have hord := hDDH_asym.negligible_expected_inv_order
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    opeExpSender_indistinguishableWithin_of_control F setup dP k dR m hdP hk hdR hm hdeg hDDH
  intro A hA
  obtain ⟨B, hBc, hBg, hw⟩ := hA.exists_withinOPEExpControl
  have hprof : PolynomiallyBounded (opeExpWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_opeExpWrapperSteps hBc hBg
  have hε := hneg _ hprof
  negligible using fun n => by
    simpa [opeExpConcreteError, Nat.cast_add, Nat.cast_mul] using
      hconc n B A (hw n)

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
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (α : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeOTHybridReceiverView F m d 0 [0, 1] α [1] [1, 2] [0, 0]
          [false, false])).bind D)
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeSimEvalView F m d 0 [1, 2]
          (opePolyEvalNat (F.order d) [0, 1] α))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt n () opeOTHybridLowDegDistinguisher trivial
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

private theorem list_prod_ne_zero {R : Type*} [Ring R] [IsDomain R] {l : List R}
    (h : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self) fun ht =>
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ht

private theorem lagrangeWeightNat_zero_ne_zero {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnonzero : ∀ x ∈ nodes, (x : ZMod q) ≠ 0) {j : ℕ} :
    (PrimeOrderGroupFamily.lagrangeWeightNat q nodes j 0 : ZMod q) ≠ 0 := by
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast]
  refine list_prod_ne_zero fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨j', hj', rfl⟩ := hy
  by_cases heq : (j' : ZMod q) = j
  · simp [heq]
  · simp only [heq, ↓reduceIte, Nat.cast_zero, zero_sub, ne_eq, div_eq_zero_iff, neg_eq_zero]
    rintro (h0 | h0)
    · exact hnonzero j' hj' h0
    · exact heq (sub_eq_zero.mp h0).symm

private theorem succProbability_uniformOfFintype_sum_mul_eq {q m : ℕ} [Fact q.Prime]
    (f : Fin m → ZMod q) (j : Fin m) (hj : f j ≠ 0) (c : ZMod q) :
    Game.succProbability
      ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun u => decide (∑ i, f i * u i = c)) =
      (q : ℝ≥0)⁻¹ := by
  classical
  let ψ : (Fin m → ZMod q) ≃ (Fin m → ZMod q) :=
    { toFun := fun w i =>
        if i = j then (f j)⁻¹ * (w j - ∑ i' ∈ Finset.univ.erase j, f i' * w i') else w i
      invFun := fun v i => if i = j then ∑ i', f i' * v i' else v i
      left_inv := fun w => funext fun i => by
        by_cases hi : i = j
        · subst i
          have hsub : ∑ i' ∈ Finset.univ.erase j,
              f i' * (if i' = j then (f j)⁻¹ * (w j - ∑ k ∈ Finset.univ.erase j, f k * w k)
                else w i') =
              ∑ i' ∈ Finset.univ.erase j, f i' * w i' :=
            Finset.sum_congr rfl fun i' hi' => by simp [(Finset.mem_erase.mp hi').1]
          dsimp only
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsub]
          simp only [↓reduceIte]
          rw [mul_inv_cancel_left₀ hj, sub_add_cancel]
        · simp [hi]
      right_inv := fun v => funext fun i => by
        by_cases hi : i = j
        · subst i
          have hsub : ∑ i' ∈ Finset.univ.erase j,
              f i' * (if i' = j then ∑ k, f k * v k else v i') =
              ∑ i' ∈ Finset.univ.erase j, f i' * v i' :=
            Finset.sum_congr rfl fun i' hi' => by simp [(Finset.mem_erase.mp hi').1]
          dsimp only
          simp only [↓reduceIte, hsub]
          rw [← Finset.add_sum_erase Finset.univ (fun k => f k * v k) (Finset.mem_univ j),
            add_sub_cancel_right, inv_mul_cancel_left₀ hj]
        · simp [hi] }
  have hsum : ∀ w, (∑ i, f i * ψ w i) = w j := fun w => by
    have hsub : ∑ i' ∈ Finset.univ.erase j, f i' * ψ w i' =
        ∑ i' ∈ Finset.univ.erase j, f i' * w i' :=
      Finset.sum_congr rfl fun i' hi' => by simp [ψ, (Finset.mem_erase.mp hi').1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsub]
    simp only [ψ, Equiv.coe_fn_mk, ↓reduceIte]
    rw [mul_inv_cancel_left₀ hj, sub_add_cancel]
  have hunif : PMF.uniformOfFintype (Fin m → ZMod q) =
      (PMF.uniformOfFintype (Fin m → ZMod q)).map ψ := by
    relabel_uniform ψ
  rw [hunif, PMF.map_comp]
  have hproj : ((PMF.uniformOfFintype (Fin m → ZMod q)).map
      (fun w => decide (∑ i, f i * ψ w i = c))) =
      ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x = c)) := by
    simp_rw [hsum]
    rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin m => ZMod q) j, PMF.map_comp]
    rfl
  rw [show (fun x => decide (∑ i, f i * x i = c)) ∘ ψ =
      fun w => decide (∑ i, f i * ψ w i = c) from rfl, hproj, Game.succProbability,
    PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

private theorem succProbability_map_exists_le_sum {α ι : Type*}
    (μ : PMF α) (s : Finset ι) (P : α → ι → Bool) (test : α → Bool)
    (htest : ∀ a, test a = true → ∃ i ∈ s, P a i = true) :
    Game.succProbability (μ.map test) ≤
      ∑ i ∈ s, Game.succProbability (μ.map fun a => P a i) := by
  have hsum_tsum (s : Finset ι) (f : α → ι → ℝ≥0∞) :
      (∑' a, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a, f a i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, tsum_add, ih]
  have hle : (μ.map test) true ≤ ∑ i ∈ s, (μ.map fun a => P a i) true := by
    simp only [PMF.map_apply]
    refine (tsum_le_tsum fun a => ?_).trans_eq (hsum_tsum s _)
    by_cases ha : test a = true
    · obtain ⟨i₀, hi₀, hpi₀⟩ := htest a ha
      simpa [ha, hpi₀] using Finset.single_le_sum
        (f := fun i => if true = P a i then μ a else 0) (fun _ _ => by simp) hi₀
    · simp [Ne.symm ha]
  ennreal_to_nnreal [Game.succProbability] using hle

private theorem opeInterpolateZeroNat_ofFn_cast {q : ℕ} [Fact q.Prime]
    (pts : List ℕ) {n : ℕ} (hlen : pts.length = n) (f : Fin n → ℕ) :
    ((opeInterpolateZeroNat q pts (List.ofFn f) : ℕ) : ZMod q) =
      ∑ i : Fin n,
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts (pts[i.val]'(by omega)) 0 : ZMod q) *
          (f i : ZMod q) := by
  subst hlen
  unfold opeInterpolateZeroNat
  have hgen (l : List (ℕ × ℕ)) (acc : ℕ) :
      ((l.foldl (fun a p =>
          (a + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q) acc : ℕ) :
          ZMod q) =
        (acc : ZMod q) + (l.map fun p =>
          (PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 : ZMod q) * (p.2 : ZMod q)).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
        Nat.cast_mul]
      ring
  have hmap :
      ((pts.zip (List.ofFn f)).map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin pts.length =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts pts[i.val] 0 : ZMod q) * (f i : ZMod q) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rw [hgen, Nat.cast_zero, zero_add, hmap, List.sum_ofFn]

private theorem length_eq_of_mem_support_replicate {α : Type} {m : ℕ}
    {c : ProbComp α} {l : List α} (hl : l ∈ (ProbComp.eval (OracleComp.replicate m c)).support) :
    l.length = m := by
  rw [ProbComp.eval_replicate_iid] at hl
  supp_cases hl with ⟨v, _, rfl⟩
  simp

private theorem length_eq_of_mem_support_sampleList {m : ℕ} {bits : List Bool}
    (hb : bits ∈ (BitString.sampleList m).eval.support) : bits.length = m := by
  rw [BitString.eval_sampleList, BitString.uniformList] at hb
  supp_cases hb with ⟨v, _, rfl⟩
  simp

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
  unfold opeBuildChaffPairs
  simp only [List.getElem_map, List.getElem_zip]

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
    have hsLen := length_eq_of_mem_support_replicate hsTail
    have hcLen := length_eq_of_mem_support_replicate hchaff
    have hbLen := length_eq_of_mem_support_sampleList hbits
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
          have hi' : i < k + 1 := by simpa [hlen] using hi
          have hi_pts : i < pts.length := by omega
          simp only [List.getElem_ofFn, opeBuildChaffPairs_getD hcLen hbLen hi_pts,
            List.getElem_take]
          cases bits[i]
          · simp [opePolyEvalNat_cast_eq]
          · simp [opePolyEvalNat_cast_eq]
      simp only [opePolyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul, add_zero] at hcast
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
      rwa [Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (F.prime_order d).pos _ _)] at hmod
    unfold opeFullChaffLagrangeDistinguisher
    rw [decide_eq_true hmask]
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
    let coeff : Fin (k + 1) → ZMod q := fun i => if mask i = mask₀ i then 0 else lam i
    let base : ZMod q := ∑ i : Fin (k + 1), if mask i = mask₀ i then lam i * realVal i else 0
    opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask =
      decide (∑ i : Fin (k + 1), coeff i * u i = (α₀ : ZMod q) - base) := by
  dsimp only [opeLagrangeMaskPred]
  have hpts'_len : (pts.take (k + 1)).length = k + 1 := List.length_take_of_le hcard
  have hcast_eq : opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn fun i : Fin (k + 1) =>
      let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
      let yC := (u i).val
      let p := if bits.getD i.val false then (yC, yR) else (yR, yC)
      if mask i then p.2 else p.1) = α₀ % q ↔
      ((opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn fun i : Fin (k + 1) =>
        let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
        let yC := (u i).val
        let p := if bits.getD i.val false then (yC, yR) else (yR, yC)
        if mask i then p.2 else p.1) : ℕ) : ZMod q) = (α₀ : ZMod q) := by
    rw [← ZMod.natCast_mod α₀ q, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Fact.out : q.Prime).pos)]
  have hlin : ((opeInterpolateZeroNat q (pts.take (k + 1)) (List.ofFn fun i : Fin (k + 1) =>
      let yR := opePolyEvalNat q (α₁ :: sTail) (pts[i.val]'(by omega))
      let yC := (u i).val
      let p := if bits.getD i.val false then (yC, yR) else (yR, yC)
      if mask i then p.2 else p.1) : ℕ) : ZMod q) =
      (∑ i : Fin (k + 1), if mask i = bits.getD i.val false then lam i * realVal i else 0) +
        ∑ i : Fin (k + 1), (if mask i = bits.getD i.val false then 0 else lam i) * u i := by
    rw [opeInterpolateZeroNat_ofFn_cast (pts.take (k + 1)) hpts'_len, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hlam i]
    by_cases hm_i : mask i = bits.getD i.val false
    · simp only [hm_i, zero_mul, add_zero, ↓reduceIte, hreal i]
      cases bits.getD i.val false
      · simp
      · simp
    · simp only [hm_i, ↓reduceIte, zero_add]
      cases hbi : bits.getD i.val false <;> cases hmi : mask i <;>
        simp_all
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hcast_eq, hlin,
    add_comm (∑ i : Fin (k + 1), if mask i = bits.getD i.val false then lam i * realVal i else 0)]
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
        (WithBot.coe_lt_coe.mpr ((natDegree_opePolyOfList_le q (α₁ :: sTail)).trans_lt (by
          simp [hsLen, hpts'_len])))) 0
    rw [show (opePolyOfList q (α₁ :: sTail)).eval ((0 : ℕ) : ZMod q) = (α₁ : ZMod q) by
      simp [opePolyOfList]] at h0
    rw [show (pts'.map fun j =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts' j 0 : ZMod q) *
          (opePolyOfList q (α₁ :: sTail)).eval (j : ZMod q)) =
        List.ofFn fun i : Fin (k + 1) => lam i * realVal i from
      List.ext_getElem (by simp [hpts'_len]) fun _ _ _ => by
        simp only [lam, realVal, List.getElem_map, List.getElem_ofFn],
      List.sum_ofFn] at h0
    exact h0.symm
  have htp (mask : Fin (k + 1) → Bool) (u : Fin (k + 1) → ZMod q) :
      opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask =
        decide (∑ i : Fin (k + 1), (if mask i = mask₀ i then 0 else lam i) * u i =
          (α₀ : ZMod q) - ∑ i : Fin (k + 1), if mask i = mask₀ i then lam i * realVal i else 0) :=
    opeInterpolateZeroNat_mask_eq_decide (α₀ := α₀) (α₁ := α₁) hcard sTail bits lam realVal
      (fun _ => rfl) (fun i => by simp [realVal, pts', opePolyEvalNat_cast_eq, List.getElem_take])
      mask u
  have hrewrite : ∀ u,
      decide (∃ mask, opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true) = true →
      ∃ mask ∈ Finset.univ.erase mask₀,
        opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true := fun u hu => by
    obtain ⟨mask, hm⟩ := decide_eq_true_iff.mp hu
    by_cases heq : mask = mask₀
    · subst heq
      simp only [htp mask₀ u, ↓reduceIte, zero_mul, Finset.sum_const_zero, hzero_real,
        decide_eq_true_eq] at hm
      exact absurd (sub_eq_zero.mp hm.symm) hne
    · exact ⟨mask, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩, hm⟩
  refine (succProbability_map_exists_le_sum (PMF.uniformOfFintype (Fin (k + 1) → ZMod q))
    (Finset.univ.erase mask₀) (opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits)
    (fun u => decide (∃ mask, opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true))
    hrewrite).trans ?_
  have hterm : ∀ mask ∈ Finset.univ.erase mask₀,
      Game.succProbability ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).map fun u =>
        opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask) = (q : ℝ≥0)⁻¹ :=
    fun mask hm => by
      obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), mask j ≠ mask₀ j :=
        not_forall.mp fun h => (Finset.mem_erase.mp hm).1 (funext h)
      simp_rw [htp mask]
      exact succProbability_uniformOfFintype_sum_mul_eq
        (fun i => if mask i = mask₀ i then 0 else lam i) j (by simp [hj, hlam_nz j]) _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    div_eq_mul_inv]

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
  have hclose_chaff := closeTo_project_replicate_sampleExp_fin F n d hcard
  let testReal : List ℕ → List Bool → (Fin (k + 1) → ZMod q) → Bool := fun sTail bits u =>
    decide (∃ mask : Fin (k + 1) → Bool,
      opeLagrangeMaskPred q k α₀ α₁ pts hcard sTail bits u mask = true)
  have heq_game :
      (((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher q k α₀ pts)) =
      (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind fun sTail =>
        (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
          (ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).bind fun chaff =>
            PMF.pure (testReal sTail bits
              fun i : Fin (k + 1) => (chaff.getD i.val 0 : ZMod q)) := by
    unfold opeReceiverPrepare
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
      PMF.pure_bind, PMF.pure_map]
    refine PMF.bind_congr_on_support _ _ _ fun sTail _ => ?_
    rw [show ((ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).bind
          fun c => (ProbComp.eval (BitString.sampleList pts.length)).bind fun b =>
            opeFullChaffLagrangeDistinguisher q k α₀ pts (opeBuildChaffPairs q α₁ sTail pts c b)) =
        (ProbComp.eval (BitString.sampleList pts.length)).bind fun b =>
          (ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).bind fun c =>
            opeFullChaffLagrangeDistinguisher q k α₀ pts (opeBuildChaffPairs q α₁ sTail pts c b)
        by pmf_swap]
    refine PMF.bind_congr_on_support _ _ _ fun bits hbits =>
      PMF.bind_congr_on_support _ _ _ fun chaff hchaff => ?_
    have hcLen := length_eq_of_mem_support_replicate hchaff
    have hbLen := length_eq_of_mem_support_sampleList hbits
    simp only [opeFullChaffLagrangeDistinguisher, testReal, opeLagrangeMaskPred]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [decide_eq_true_eq]
    refine exists_congr fun mask =>
      iff_of_eq (congrArg (· = α₀ % q) (congrArg (opeInterpolateZeroNat q (pts.take (k + 1))) ?_))
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < pts.length := Nat.lt_of_lt_of_le (by simpa using hi₁) hcard
    simp only [List.getElem_ofFn, ZMod.val_natCast]
    rw [opeBuildChaffPairs_getD hcLen hbLen hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcLen ▸ hi),
      List.getElem?_eq_getElem (hbLen ▸ hi), Option.getD_some]
  let idealGame : Game :=
    (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind fun sTail =>
      (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).map (testReal sTail bits)
  have hadv : Game.advantage
      (((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher q k α₀ pts)) idealGame ≤
      ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [heq_game]
    peel_binds
    have h1 := Game.closeTo_iff_advantage_le.mp (hclose_chaff.map (testReal sTail bits))
    rwa [PMF.map_comp, ← PMF.bind_pure_comp] at h1
  exact (Game.succProbability_le_add_of_advantage_le (g₀ := _) (g₁ := idealGame) le_rfl).trans
    (add_le_add (Game.succProbability_bind_le_of_support _ _ fun sTail hsTail =>
      Game.succProbability_bind_le_of_support _ _ fun bits _ =>
        succProbability_opeFullChaffLagrange_other_uniform_le hcard hpts hnonzero hne sTail
          (length_eq_of_mem_support_replicate hsTail) bits) hadv)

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
  exact hbound.trans (add_le_add h1 le_rfl) |>.trans_eq (by ring)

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
    simp only [D, opeFullChaffLagrangeDistinguisher, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
    supp_cases hres [opeReceiverPrepare] with
      ⟨sTail, _, chaff, hchaff, bits, hbits, rfl⟩
    have hcLen := length_eq_of_mem_support_replicate hchaff
    have hbLen := length_eq_of_mem_support_sampleList hbits
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [decide_eq_true_eq]
    refine exists_congr fun mask =>
      iff_of_eq (congrArg (· = α₀ % q) (congrArg (opeInterpolateZeroNat q (pts.take (k + 1))) ?_))
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < k + 1 := by simpa using hi₁
    have hi_pts : i < pts.length := by omega
    have h1lt : opePolyEvalNat q (α :: sTail) pts[i] < q :=
      opePolyEvalNat_lt (F.prime_order d).pos _ _
    have h2lt : chaff[i] % q < q := Nat.mod_lt _ (F.prime_order d).pos
    have hp_eq :
        (proj fun j : I =>
          let p := (opeBuildChaffPairs q α sTail pts chaff bits).getD j.val.val (0, 0)
          ((p.1 : ZMod q), (p.2 : ZMod q))).getD i (0, 0) =
        (opeBuildChaffPairs q α sTail pts chaff bits).getD i (0, 0) := by
      simp only [proj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
        Option.getD_some]
      simp only [List.getElem_ofFn, ZMod.val_natCast, Fin.val_castLE,
        opeBuildChaffPairs_getD hcLen hbLen hi_pts]
      cases bits[i]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt]
      · simp only [↓reduceIte, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt h1lt]
    simp only [List.getElem_ofFn]
    rw [hp_eq]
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

/-- Certified `OPEExpControlProfile` realization of `opeExpZeroBranchDistinguisher`. -/
theorem exists_withinOPEExpControl_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    ∃ B : OPEExpControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) :=
  (isPPT_opeExpZeroBranchDistinguisher F).exists_withinOPEExpControl

private theorem eval_opeExpSenderRealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).map fun a : ℕ => decide ((a : ZMod (F.order d)) = 0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h1mod : 1 % F.order d = 1 := Nat.mod_eq_of_lt (F.prime_order d).one_lt
  have hv : OPEExpValid 1 0 1 opeExpZeroBranchChoice = true := by decide
  unfold opeExpSenderRealGame opeExpZeroBranchDistinguisher opeExpSenderReply
    opeExpSenderReplyWithCoins opeExpReceiverKeys opeBuildChaffPairs opeSenderEvalPairs
    opeEvalPointNat opePolyEvalNat opeExpEncryptBranch
  rw [PMF.monad_bind_eq_bind]
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind]
  rw [hv]
  simp only [↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Nat.zero_mod, Nat.add_zero, Nat.one_mul, Nat.mul_one, h1mod, Bool.false_eq_true,
    List.headD_cons, F.smul_encode, F.add_encode, F.wordSub_encode, Nat.cast_zero, zero_smul,
    sub_zero, Nat.cast_one, one_smul]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext a
  simp only [Function.comp_apply, (F.encode_injective d).eq_iff, smul_eq_zero,
    F.generator_ne_zero d, or_false]
  by_cases ha : (a : ZMod (F.order d)) = 0
  · simp [ha, PMF.bind_const]
  · simp [ha, PMF.bind_const]

private theorem eval_opeExpSenderIdealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        (ProbComp.eval (F.sampleExp n d)).map fun zU : ℕ =>
          decide ((a : ZMod (F.order d)) = 0) && decide ((zU : ZMod (F.order d)) = 1) := by
  have hv : OPEExpValid 1 0 1 opeExpZeroBranchChoice = true := by decide
  unfold opeExpSenderIdealGame opeExpZeroBranchDistinguisher opeExpSimCiphertexts
    opeExpSimCiphertextsWithCoins
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind]
  rw [hv]
  simp only [↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, Bool.false_eq_true, List.headD_cons,
    F.smul_encode, (F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero d, or_false,
    PMF.bind_const]
  congr 1
  funext a
  rw [← PMF.bind_pure_comp]
  congr 1
  funext zU
  have h1 : ((zU : ZMod (F.order d)) • F.generator d = F.generator d) ↔
      (zU : ZMod (F.order d)) = 1 := by
    conv_lhs =>
      rhs
      rw [← one_smul (ZMod (F.order d)) (F.generator d)]
    exact (F.smul_generator_injective d).eq_iff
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
    have hq_enn : ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)) true =
        (q : ℝ≥0∞)⁻¹ ^ 2 := by
      simp [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
        ite_and, Finset.sum_ite_eq', sq]
    ennreal_to_nnreal [Game.succProbability] using hq_enn
  apply NNReal.coe_injective
  rw [Game.coe_advantage, h1, h2]
  have hq_inv : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hle : ((q : ℝ)⁻¹ ^ 2) ≤ (q : ℝ)⁻¹ := by nlinarith
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  field_simp [hq0]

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
  let uReal : Game := (PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)
  let uIdeal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)
  have hr : Game.advantage uReal
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n) ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [eval_opeExpSenderRealGame_zeroBranch]
    have hc := (F.closeTo_uniform_sampleExp n d).map (fun a : ZMod q => decide (a = 0))
    rw [PMF.map_comp] at hc
    exact Game.closeTo_iff_advantage_le.mp (by simpa [Function.comp_def] using hc)
  have hi : Game.advantage
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n) uIdeal ≤ (2 : ℝ≥0) / 2 ^ n := by
    rw [eval_opeExpSenderIdealGame_zeroBranch]
    have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun a =>
      (ProbComp.eval (F.sampleExp n d)).map fun zU : ℕ =>
        decide (a = 0) && decide ((zU : ZMod q) = 1)
    have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod q)) fun a _ =>
      ((F.closeTo_uniform_sampleExp n d).symm).map fun zU =>
        decide (a = 0) && decide (zU = 1)
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def] at h1 h2
    have hsum : (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) =
        (((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
      rw [← ENNReal.coe_add, ← add_div]
      congr 1
      ring
    exact Game.closeTo_iff_advantage_le.mp (hsum ▸ (h1.trans h2))
  have htri : Game.advantage uReal uIdeal ≤
      (1 : ℝ≥0) / 2 ^ n +
        Game.advantage
          (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
            (fun _ => 1) (opeExpZeroBranchDistinguisher F) n)
          (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
            (fun _ => 1) (opeExpZeroBranchDistinguisher F) n) +
        (2 : ℝ≥0) / 2 ^ n := by
    game_trans
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n),
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n)
      using [hr, le_rfl, hi]
  rw [advantage_unif_zero_and_one (F.prime_order d).two_le] at htri
  refine tsub_le_iff_right.mpr (htri.trans_eq ?_)
  have h12 : (1 : ℝ≥0) / 2 ^ n + (2 : ℝ≥0) / 2 ^ n = (3 : ℝ≥0) / 2 ^ n := by
    rw [← add_div]
    congr 1
    norm_num
  rw [← h12]
  ac_rfl

/-- Concrete single-parameter refutation of fixed-group `IndistinguishableWithin` for
plain-model OPE whenever `ε n B < (F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at the
certified profile `B` of `opeExpZeroBranchDistinguisher`. -/
theorem not_opeExpSender_indistinguishableWithin_const_at (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → OPEExpControlProfile → ℝ≥0}
    (hneg : ∃ B : OPEExpControlProfile,
      (∀ n, WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F)) ∧
        ∃ n, ε n B < ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      WithinOPEExpControl ε := by
  obtain ⟨B, hw, n, hlt⟩ := hneg
  exact Game.IndistinguishableWithin.not_of_lt n B (opeExpZeroBranchDistinguisher F) (hw n)
    (hlt.trans_le (advantage_opeExpSenderGame_zeroBranch_ge F d n))

/-- Concrete asymptotic refutation: no error surface `ε` that is negligible for polynomially
bounded `OPEExpControlProfile`s can witness `IndistinguishableWithin` on a fixed group
`PMF.pure d` (showing that the computational `DDH` hardness assumption is load-bearing). -/
theorem not_opeExpSender_indistinguishableWithin_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → OPEExpControlProfile → ℝ≥0}
    (hneg : ∀ B : OPEExpControlProfile, PolynomiallyBounded B.choose.profile →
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
