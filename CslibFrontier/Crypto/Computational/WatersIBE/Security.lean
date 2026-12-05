/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform.ZModSMul
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# Adaptive-ID IND-ID-CPA Security of Waters IBE under Decision BDH

This module proves that the standard-model Waters-style identity-based encryption schemes in
`CslibFrontier.Crypto.Computational.WatersIBE.Scheme` (`watersEncodedIBE`, `watersBitIBE`, and
`watersWordIBE`) satisfy full adaptive-ID semantic security (`Encryption.IBESemanticOn`, and hence
selective-ID security `Encryption.IBESelectiveOn`) under the standard-model Decision BDH assumption
(`PairingGroupFamily.DecisionBDH`) over any `P : PairingGroupFamily` (supporting both symmetric and
asymmetric pairings without any additional assumptions or random oracles).

Following Waters (EUROCRYPT 2005) together with the non-aborting partition analysis of Bellare and
Ristenpart (EUROCRYPT 2009), the reduction avoids artificial abort estimation altogether by directly
using the non-abort window `γ - Δ ≤ Pr[good] ≤ γ` across uniform dyadic partition parameters
`(kIdx, xH, xT)` and deriving the inverse-order bound
`Negligible (fun n => (P.G₀.order (d n))⁻¹)` from `DecisionBDH`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE`: adaptive-ID
  IND-ID-CPA security of `watersEncodedIBE P d ℓ` under `P.DecisionBDH (fun n => PMF.pure (d n))`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersEncodedIBE`: selective-ID
  corollary for `watersEncodedIBE P d ℓ`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE` and
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersBitIBE`: single-bit security.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE` and
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersWordIBE`: arbitrary bitstring
  message security via a bitwise hybrid reduction.

## Scope

* Unregistered development step (no `register_result` entry is included; `manual/`,
  `scripts/reduction_witnesses_baseline.json`, and `references.bib` are untouched).
* No primary-source section, theorem, or page locators are claimed: neither paper was consulted
  locally for exact bibliography metadata or locator verification.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005.
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009.
-/

public section

namespace Cslib.Crypto

open Cslib Probability Turing.MultiTapeTM Encryption WatersIBE
open scoped ENNReal NNReal

namespace WatersIBE

/-! ### Group-Order Bound from Decision BDH -/

/-- Trivial Decision BDH distinguisher testing whether the candidate target element is the
identity `0 ∈ GT`. -/
private noncomputable def dbdhZeroDistinguisher (P : PairingGroupFamily) : P.DBDHDistinguisher :=
  fun _ d _ _ _ _ z => pure (decide (P.GT.encode d z = P.GT.encode d 0))

private theorem isPPT_dbdhZeroDistinguisher (P : PairingGroupFamily) :
    (dbdhZeroDistinguisher P).IsPPT := by
  let E := P.encDBDHInput
  have hd : ComputableInPolyTime (fun x : P.DBDHInput => x.groupParameters) E P.G₀.encDesc :=
    P.encDBDHInput_groupParameters_polyTime ComputableInPolyTime.id'
  have hz : ComputableInPolyTime
      (fun x : P.DBDHInput => P.GT.encode x.groupParameters x.candidateTarget) E encBits :=
    P.encDBDHInput_candidateTarget_polyTime ComputableInPolyTime.id'
  have hzero : ComputableInPolyTime (fun x : P.DBDHInput => P.GT.encode x.groupParameters 0)
      E encBits := P.GT.computableInPolyTime_encode_zero hd
  have hcheck : ComputableInPolyTime
      (fun x : P.DBDHInput => decide (P.GT.encode x.groupParameters x.candidateTarget =
        P.GT.encode x.groupParameters 0)) E encBool :=
    (hz.beq hzero).of_enc_eq fun x => congrArg encBool <| by
      simp only [beq_eq_decide]
  exact hcheck.isPPTOn

private theorem bind_uniform_decide_mul3_eq_zero (q : ℕ) [Fact (Nat.Prime q)] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a : ZMod q =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b : ZMod q =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c : ZMod q =>
          PMF.pure (decide (a * b * c = 0))) true =
      (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) *
        ((PMF.uniformOfFintype (ZMod q)).bind fun a : ZMod q =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b : ZMod q =>
            PMF.pure (decide (a * b = 0))) true := by
  let u := PMF.uniformOfFintype (ZMod q)
  have hinner (a b : ZMod q) :
      ((u.bind fun c => PMF.pure (decide (a * b * c = 0))) true) =
        (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * (PMF.pure (decide (a * b = 0)) true) := by
    by_cases hab : a * b = 0
    · simp only [hab, zero_mul, decide_true, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
      have hle : (q : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr
        (by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le)
      exact (add_tsub_cancel_of_le hle).symm
    · simp only [hab, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero,
        add_zero, mul_eq_zero, false_or]
      symm
      simpa only [u, ZMod.card, eq_comm] using
        _root_.Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  have hsum1 (f : ZMod q → ℝ≥0∞) : (∑' a, u a * ((q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * f a)) =
      (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * ∑' a, u a * f a := by
    have hmul : (fun a => u a * ((q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * f a)) =
        fun a => u a * (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * (u a * f a) := by
      funext a; ring
    rw [hmul, tsum_add, ENNReal.tsum_mul_right, u.tsum_coe,
      one_mul, ENNReal.tsum_mul_left]
  have hstep (a : ZMod q) :
      ((u.bind fun b => u.bind fun c => PMF.pure (decide (a * b * c = 0))) true) =
        (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) *
          ((u.bind fun b => PMF.pure (decide (a * b = 0))) true) := by
    rw [PMF.bind_apply, PMF.bind_apply]
    simp_rw [hinner]
    exact hsum1 (fun b => PMF.pure (decide (a * b = 0)) true)
  rw [PMF.bind_apply]
  change (∑' a, u a *
    ((u.bind fun b => u.bind fun c => PMF.pure (decide (a * b * c = 0))) true)) = _
  simp_rw [hstep]
  rw [hsum1 (fun a => (u.bind fun b => PMF.pure (decide (a * b = 0))) true)]
  rfl

private theorem inv_le_two_mul_advantage_dbdhZero (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ((P.G₀.order (d n) : ℝ≥0))⁻¹ ≤
      2 * Game.advantage (P.dbdhRealGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n)
        (P.dbdhRandomGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n) := by
  let q := P.G₀.order (d n)
  let _ : Fact (Nat.Prime q) := ⟨P.G₀.prime_order (d n)⟩
  let u := PMF.uniformOfFintype (ZMod q)
  set p2 := ((u.bind fun a => u.bind fun b => PMF.pure (decide (a * b = 0))) true) with hp2
  have hinj (a : P.GT.Carrier (d n)) :
      (P.GT.encode (d n) a = P.GT.encode (d n) 0) ↔ a = 0 :=
    (P.GT.encode_injective (d n)).eq_iff
  have hreal :
      (P.dbdhRealGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n) true =
        (q : ℝ≥0∞)⁻¹ + (1 - (q : ℝ≥0∞)⁻¹) * p2 := by
    simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup, eval_dbdhRealExperiment,
      dbdhZeroDistinguisher, ProbComp.eval_pure, PMF.pure_bind, hinj, smul_eq_zero,
      P.GT.generator_ne_zero, or_false]
    exact bind_uniform_decide_mul3_eq_zero q
  have hrand :
      (P.dbdhRandomGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n) true =
        (q : ℝ≥0∞)⁻¹ := by
    simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup, eval_dbdhRandomExperiment,
      dbdhZeroDistinguisher, ProbComp.eval_pure, PMF.pure_bind, hinj, smul_eq_zero,
      P.GT.generator_ne_zero, or_false, PMF.bind_const]
    simpa only [ZMod.card, eq_comm] using
      _root_.Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  have hp2_ge : (q : ℝ≥0∞)⁻¹ ≤ p2 := by
    rw [hp2, PMF.bind_apply]
    refine le_trans ?_ (le_tsum (fun a => u a * ((u.bind fun b =>
      PMF.pure (decide (a * b = 0))) true)) (0 : ZMod q))
    simp only [zero_mul, decide_true, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one,
      u, PMF.uniformOfFintype_apply, ZMod.card, le_refl]
  have hp2_top : p2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hdiff_enn : (q : ℝ≥0∞)⁻¹ ≤ 2 * ((1 - (q : ℝ≥0∞)⁻¹) * p2) := by
    have hq2 : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast (P.G₀.prime_order (d n)).two_le
    have hinv_le : (q : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.mpr hq2
    have hhalf : (2⁻¹ : ℝ≥0∞) ≤ 1 - (q : ℝ≥0∞)⁻¹ := by
      have h12 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      have hle : (q : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := h12 ▸ add_le_add_left hinv_le 2⁻¹
      exact ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by
        exact_mod_cast (P.G₀.prime_order (d n)).ne_zero))
        ((add_comm ((q : ℝ≥0∞)⁻¹) (2⁻¹ : ℝ≥0∞)) ▸ hle)
    calc
      (q : ℝ≥0∞)⁻¹ = 2 * (2⁻¹ * (q : ℝ≥0∞)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * ((1 - (q : ℝ≥0∞)⁻¹) * p2) := by gcongr
  have hrem_top : (1 - (q : ℝ≥0∞)⁻¹) * p2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hp2_top
  have hadv : ((1 - (q : ℝ≥0∞)⁻¹) * p2).toNNReal =
      Game.advantage (P.dbdhRealGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n)
        (P.dbdhRandomGame (fun k => PMF.pure (d k)) (dbdhZeroDistinguisher P) n) := by
    apply NNReal.eq
    rw [Game.coe_advantage]
    unfold Game.succProbability
    rw [hreal, hrand, ENNReal.toNNReal_add (hrand ▸ PMF.apply_ne_top _ _) hrem_top,
      NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
  rw [← hadv]
  have hinv_toNNReal : ((P.G₀.order (d n) : ℝ≥0))⁻¹ = ((q : ℝ≥0∞)⁻¹).toNNReal := by
    simp [q, ENNReal.toNNReal_inv]
  rw [hinv_toNNReal, ← ENNReal.toNNReal_ofNat, ← ENNReal.toNNReal_mul]
  exact ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hrem_top) hdiff_enn

/-- **Expected inverse group order is negligible under deterministic `DecisionBDH`**: testing
whether `candidateTarget = 0` gives advantage at least `(2 * q)⁻¹`. -/
private theorem negligible_inv_order_of_decisionBDH (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) :
    Negligible fun n => ((P.G₀.order (d n) : ℝ≥0))⁻¹ :=
  negligible_of_le
    ((hDBDH (dbdhZeroDistinguisher P) (isPPT_dbdhZeroDistinguisher P)).const_mul 2)
    (inv_le_two_mul_advantage_dbdhZero P d)

/-! ### Bellare–Ristenpart Waters Hash Counting Lemmas -/

/-- Natural-number positive sum `∑_{i : id[i] = true} xT[i]` matching `watersHashWord`. -/
private def watersSumXT (xT : List ℕ) (ident : List Bool) : ℕ :=
  (ident.zip xT).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0

@[simp]
private theorem watersSumXT_nil (xT : List ℕ) : watersSumXT xT [] = 0 := rfl

private theorem watersSumXT_cons (b : Bool) (hd : ℕ) (tl : List ℕ) (rest : List Bool) :
    watersSumXT (hd :: tl) (b :: rest) = (if b then hd else 0) + watersSumXT tl rest := by
  have hshift : ∀ (init : ℕ) (xs : List (Bool × ℕ)),
      xs.foldl (fun acc p => if p.1 then acc + p.2 else acc) init =
        init + xs.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      cases x.1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
      | true => simp only [↓reduceIte]; rw [Nat.zero_add, ih (init + x.2), ih x.2]; omega
  unfold watersSumXT
  simp only [List.zip_cons_cons, List.foldl_cons]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  | true => simp only [↓reduceIte, Nat.zero_add]; exact hshift hd _

private theorem watersSumXT_le_mul (xT : List ℕ) (ident : List Bool) (m : ℕ)
    (hxT : ∀ x ∈ xT, x < m) :
    watersSumXT xT ident ≤ ident.length * (m - 1) := by
  induction ident generalizing xT with
  | nil => simp
  | cons b rest ih =>
    cases xT with
    | nil => simp [watersSumXT]
    | cons hd tl =>
      rw [watersSumXT_cons, List.length_cons, Nat.succ_mul]
      have hhd : (if b then hd else 0) ≤ m - 1 := by
        cases b
        · simp
        · exact Nat.le_sub_one_of_lt (hxT hd List.mem_cons_self)
      have htl := ih tl (fun x hx => hxT x (List.mem_cons_of_mem hd hx))
      omega

private theorem watersSumFold_lt_two_pow (xs : List (Bool × ℕ)) :
    xs.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 <
      2 ^ (encList (encProd encBool encNat) xs).length := by
  have hshift : ∀ (init : ℕ) (ys : List (Bool × ℕ)),
      ys.foldl (fun acc p => if p.1 then acc + p.2 else acc) init =
        init + ys.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons]
      cases y.1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
      | true => simp only [↓reduceIte]; rw [Nat.zero_add, ih (init + y.2), ih y.2]; omega
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons]
    have hhd : (if x.1 then x.2 else 0) < 2 ^ (encNat x.2).length := by
      have hlt : x.2 < 2 ^ (encNat x.2).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mp le_rfl
      cases x.1 <;> [exact Nat.two_pow_pos _; exact hlt]
    have htail_lt : tl.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 <
        2 ^ (encList (encProd encBool encNat) tl).length := ih
    have hsum_val : tl.foldl (fun acc p => if p.1 then acc + p.2 else acc)
        (if x.1 then x.2 else 0) =
        (if x.1 then x.2 else 0) + tl.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 :=
      hshift _ tl
    have hlen : (encNat x.2).length + (encList (encProd encBool encNat) tl).length + 1 ≤
        (encList (encProd encBool encNat) (x :: tl)).length := by
      simp only [encList_cons, List.length_append, length_delimit, length_encProd]
      omega
    have hpow1 : (encNat x.2).length ≤ (encList (encProd encBool encNat) (x :: tl)).length - 1 := by
      omega
    have hpow2 : (encList (encProd encBool encNat) tl).length ≤
        (encList (encProd encBool encNat) (x :: tl)).length - 1 := by omega
    have hsum_bound : (if x.1 then x.2 else 0) +
        tl.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 <
        2 * 2 ^ ((encList (encProd encBool encNat) (x :: tl)).length - 1) := by
      have h1 := lt_of_lt_of_le hhd (Nat.pow_le_pow_right (by norm_num) hpow1)
      have h2 := lt_of_lt_of_le htail_lt (Nat.pow_le_pow_right (by norm_num) hpow2)
      omega
    have hpow_eq : 2 * 2 ^ ((encList (encProd encBool encNat) (x :: tl)).length - 1) =
        2 ^ (encList (encProd encBool encNat) (x :: tl)).length := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [Nat.zero_add, hsum_val]; omega

private theorem computableInPolyTime_watersSumXT {α : Type} {encIn : α ↪ List Bool}
    {xT : α → List ℕ} {ident : α → List Bool}
    (hxT : ComputableInPolyTime xT encIn (encList encNat))
    (hid : ComputableInPolyTime ident encIn encBits) :
    ComputableInPolyTime (fun a => watersSumXT (xT a) (ident a)) encIn encNat := by
  let E := encProd (encList encNat) encBits
  have hx0 : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1) E (encList encNat) := by
    fun_prop
  have hid0 : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2) E encBits := by
    fun_prop
  have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2.zip p.1) E
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.zip encBool encNat).comp
      ((ComputableInPolyTime.bitsToList.comp hid0).prod hx0)
  let EP := encProd encNat (encProd encBool encNat)
  have hstep : ComputableInPolyTime (fun q : ℕ × (Bool × ℕ) => if q.2.1 then q.1 + q.2.2 else q.1)
      EP encNat :=
    ComputableInPolyTime.ite (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1) EP encBool)
      (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop))
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.1) EP encNat)
  have hsum : ComputableInPolyTime (fun p : List ℕ × List Bool => watersSumXT p.1 p.2) E encNat :=
    ComputableInPolyTime.foldl' hzip (ComputableInPolyTime.const 0) hstep
      (B := fun p => (encList (encProd encBool encNat) (p.2.zip p.1)).length)
      hzip.polyBounded_length fun p i _ => by
        refine length_encNat_le_of_lt_two_pow ?_
        exact lt_of_lt_of_le (watersSumFold_lt_two_pow ((p.2.zip p.1).take i))
          (Nat.pow_le_pow_right (by norm_num) (length_encList_take_le _ _ i))
  exact hsum.comp (hxT.prod hid)

private theorem watersSumXT_ofFn_congr {len m : ℕ} {f g : Fin len → Fin m} {ident : List Bool}
    (hlen : ident.length = len) (hdiff : ∀ i : Fin len, ident[i.val] = true → f i = g i) :
    watersSumXT (List.ofFn fun i => (f i).val) ident =
      watersSumXT (List.ofFn fun i => (g i).val) ident := by
  induction ident generalizing len with
  | nil => subst hlen; simp
  | cons b rest ih =>
    cases len with
    | zero => simp at hlen
    | succ k =>
      have hlen' : rest.length = k := Nat.succ.inj hlen
      simp only [List.ofFn_succ, watersSumXT_cons]
      have ih' := ih (f := fun i => f i.succ) (g := fun i => g i.succ) hlen' fun i hi =>
        hdiff i.succ (by simpa using hi)
      cases b with
      | false => simpa using ih'
      | true =>
        have h0 : f 0 = g 0 := hdiff 0 (by simp)
        simpa [h0] using ih'

private theorem watersSumXT_ofFn_eq_add {len m : ℕ} (f : Fin len → Fin m) {ident : List Bool}
    (hlen : ident.length = len) (j : Fin len) (hj : ident[j.val] = true) :
    ∃ sRest : ℕ,
      (∀ g : Fin len → Fin m, (∀ i : Fin len, i ≠ j → g i = f i) →
        watersSumXT (List.ofFn fun i => (g i).val) ident = (g j).val + sRest) := by
  induction ident generalizing len with
  | nil => cases len with
    | zero => exact Fin.elim0 j
    | succ _ => simp at hlen
  | cons b rest ih =>
    cases len with
    | zero => exact Fin.elim0 j
    | succ k =>
      have hlen' : rest.length = k := Nat.succ.inj hlen
      cases j using Fin.cases with
      | zero =>
        refine ⟨watersSumXT (List.ofFn fun i : Fin k => (f i.succ).val) rest, fun g hg => ?_⟩
        have hb : b = true := by simpa only [Fin.val_zero, List.getElem_cons_zero] using hj
        subst hb
        have hcong : watersSumXT (List.ofFn fun i : Fin k => (g i.succ).val) rest =
            watersSumXT (List.ofFn fun i : Fin k => (f i.succ).val) rest :=
          watersSumXT_ofFn_congr hlen' fun i _ => hg i.succ (Fin.succ_ne_zero i)
        simp [List.ofFn_succ, watersSumXT_cons, hcong]
      | succ j' =>
        have hj' : rest[j'.val] = true := by
          simpa only [Fin.val_succ, List.getElem_cons_succ] using hj
        obtain ⟨sRest, hsRest⟩ := ih (fun i => f i.succ) hlen' j' hj'
        refine ⟨(if b then (f 0).val else 0) + sRest, fun g hg => ?_⟩
        have h0 : g 0 = f 0 := hg 0 (Fin.succ_ne_zero j').symm
        have ihg := hsRest (fun i => g i.succ) fun i hi =>
          hg i.succ (fun h => hi (Fin.succ_inj.mp h))
        simp [List.ofFn_succ, watersSumXT_cons, h0, ihg]; omega

/-- Predicate that a dyadic hash seed `(kIdx, xH, xT)` hits `0` on `ident`. -/
private def watersSeedZero (L m len : ℕ) (ident : List Bool)
    (p : Fin L × Fin m × (Fin len → Fin m)) : Prop :=
  p.2.1.val + watersSumXT (List.ofFn fun i => (p.2.2 i).val) ident = p.1.val * m

private instance (L m len : ℕ) (ident : List Bool) :
    DecidablePred (watersSeedZero L m len ident) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

private theorem watersSeedZero_unique {L m len : ℕ}
    (ident : List Bool) (xT : Fin len → Fin m) {k1 k2 : Fin L} {h1 h2 : Fin m}
    (hp1 : watersSeedZero L m len ident (k1, h1, xT))
    (hp2 : watersSeedZero L m len ident (k2, h2, xT)) :
    k1 = k2 ∧ h1 = h2 := by
  dsimp only [watersSeedZero] at hp1 hp2
  have hk : k1.val = k2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : k1.val + 1 ≤ k2.val := hlt
      have hmul : k1.val * m + m ≤ k2.val * m := by nlinarith
      omega
    · have hle : k2.val + 1 ≤ k1.val := hlt
      have hmul : k2.val * m + m ≤ k1.val * m := by nlinarith
      omega
  have hkm : k1.val * m = k2.val * m := congrArg (· * m) hk
  exact ⟨Fin.ext hk, Fin.ext (by omega)⟩

private theorem card_watersSeedZero {L m len : ℕ} (hm : 0 < m) (hL : len < L)
    (ident : List Bool) (hlen : ident.length = len) :
    (Finset.univ.filter (watersSeedZero L m len ident)).card = m ^ len := by
  have hsum_le (xT : Fin len → Fin m) :
      watersSumXT (List.ofFn fun i => (xT i).val) ident ≤ len * (m - 1) := by
    have h := watersSumXT_le_mul (List.ofFn fun i => (xT i).val) ident m fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (xT i).isLt
    rwa [hlen] at h
  let mapFn : (Fin len → Fin m) → Fin L × Fin m × (Fin len → Fin m) := fun xT =>
    let s := watersSumXT (List.ofFn fun i => (xT i).val) ident
    let k := (s + m - 1) / m
    have hk : k < L := by
      have hmul : s + m - 1 < m * (len + 1) := by
        have hsub : s + m - 1 ≤ len * (m - 1) + (m - 1) := by
          have := hsum_le xT; omega
        have hlt : (len + 1) * (m - 1) < (len + 1) * m :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm zero_lt_one) (Nat.succ_pos len)
        nlinarith
      have hkl : k < len + 1 := Nat.div_lt_of_lt_mul hmul
      omega
    have hs_le : s ≤ k * m := by
      have hmod : k * m + (s + m - 1) % m = s + m - 1 := Nat.div_add_mod' (s + m - 1) m
      have hr := Nat.mod_lt (s + m - 1) hm
      omega
    have hh : k * m - s < m := by
      have hmod : k * m + (s + m - 1) % m = s + m - 1 := Nat.div_add_mod' (s + m - 1) m
      have hr := Nat.mod_lt (s + m - 1) hm
      omega
    (⟨k, hk⟩, ⟨k * m - s, hh⟩, xT)
  have hbij : (Finset.univ : Finset (Fin len → Fin m)).card =
      (Finset.univ.filter (watersSeedZero L m len ident)).card := by
    refine Finset.card_bij (fun xT _ => mapFn xT) (fun xT _ => ?_) (fun xT₁ _ xT₂ _ h => ?_)
      (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, watersSeedZero]
      set s := watersSumXT (List.ofFn fun i => (xT i).val) ident
      have hmod := Nat.div_add_mod' (s + m - 1) m
      have hr := Nat.mod_lt (s + m - 1) hm
      change ((s + m - 1) / m * m - s) + s = (s + m - 1) / m * m
      omega
    · exact congrArg (fun q => q.2.2) h
    · refine ⟨p.2.2, Finset.mem_univ _, ?_⟩
      have hp' : watersSeedZero L m len ident p := (Finset.mem_filter.mp hp).2
      have hmap : watersSeedZero L m len ident (mapFn p.2.2) := by
        simp only [watersSeedZero]
        set s := watersSumXT (List.ofFn fun i => (p.2.2 i).val) ident
        have hmod := Nat.div_add_mod' (s + m - 1) m
        have hr := Nat.mod_lt (s + m - 1) hm
        change ((s + m - 1) / m * m - s) + s = (s + m - 1) / m * m
        omega
      have hun := watersSeedZero_unique ident p.2.2 hmap hp'
      exact Prod.ext hun.1 (Prod.ext hun.2 rfl)
  rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem card_watersSeedZero_pair_le {L m len : ℕ}
    (id1 id2 : List Bool) (h1 : id1.length = len) (h2 : id2.length = len) (hne : id1 ≠ id2) :
    (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      watersSeedZero L m len id1 p ∧ watersSeedZero L m len id2 p).card ≤ m ^ (len - 1) := by
  have hex : ∃ j : Fin len, id1[j.val] ≠ id2[j.val] := by
    by_contra h
    push Not at h
    exact hne (List.ext_getElem (h1.trans h2.symm) fun i hi1 _ => h ⟨i, h1 ▸ hi1⟩)
  obtain ⟨j, hj⟩ := hex
  let π : (Fin L × Fin m × (Fin len → Fin m)) → ({i : Fin len // i ≠ j} → Fin m) :=
    fun p i => p.2.2 i.val
  have hinj : ∀ {idF idT : List Bool} (hF : idF.length = len) (hT : idT.length = len),
      idF[j.val] = false → idT[j.val] = true →
      Set.InjOn π ↑(Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
        watersSeedZero L m len idF p ∧ watersSeedZero L m len idT p) := by
    intro idF idT hF hT hjF hjT p1 hp1 p2 hp2 hπ
    have hπ' : ∀ i : Fin len, i ≠ j → p1.2.2 i = p2.2.2 i := fun i hi =>
      congrFun hπ ⟨i, hi⟩
    have hF1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2.1
    have hF2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2.1
    have hT1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2.2
    have hT2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2.2
    have hsumF : watersSumXT (List.ofFn fun i => (p1.2.2 i).val) idF =
        watersSumXT (List.ofFn fun i => (p2.2.2 i).val) idF :=
      watersSumXT_ofFn_congr hF fun i hi =>
        hπ' i (fun hij => by simp [hij, hjF] at hi)
    have hF2' : watersSeedZero L m len idF (p2.1, p2.2.1, p1.2.2) := by
      simpa only [watersSeedZero, ← hsumF] using hF2
    obtain ⟨hk, hh⟩ := watersSeedZero_unique idF p1.2.2 hF1 hF2'
    obtain ⟨sRest, hsRest⟩ := watersSumXT_ofFn_eq_add p1.2.2 hT j hjT
    have hT1' : p1.2.1.val + ((p1.2.2 j).val + sRest) = p1.1.val * m := by
      simpa only [watersSeedZero, hsRest p1.2.2 fun _ _ => rfl] using hT1
    have hT2' : p2.2.1.val + ((p2.2.2 j).val + sRest) = p2.1.val * m := by
      simpa only [watersSeedZero, hsRest p2.2.2 fun i hi => (hπ' i hi).symm] using hT2
    have hjt : p1.2.2 j = p2.2.2 j := Fin.ext (by
      have hkm : p1.1.val * m = p2.1.val * m := congrArg (·.val * m) hk
      have hhVal : p1.2.1.val = p2.2.1.val := congrArg Fin.val hh
      omega)
    refine Prod.ext hk (Prod.ext hh (funext fun i => ?_))
    by_cases hi : i = j <;> [exact hi ▸ hjt; exact hπ' i hi]
  have hcardTarget : (Finset.univ : Finset ({i : Fin len // i ≠ j} → Fin m)).card =
      m ^ (len - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {i : Fin len // i ≠ j} = len - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {i : Fin len // i = j} = 1 :=
        Fintype.card_unique
      rw [h1]
    rw [hsub]
  rw [← hcardTarget]
  cases hb1 : id1[j.val] with
  | false =>
    have hb2 : id2[j.val] = true := by cases hb : id2[j.val] <;> simp_all
    exact Finset.card_le_card_of_injOn π (fun _ _ => Finset.mem_univ _) (hinj h1 h2 hb1 hb2)
  | true =>
    have hb2 : id2[j.val] = false := by cases hb : id2[j.val] <;> simp_all
    have hswap :
        (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
          watersSeedZero L m len id1 p ∧ watersSeedZero L m len id2 p) =
        Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
          watersSeedZero L m len id2 p ∧ watersSeedZero L m len id1 p := by
      ext p; simp [and_comm]
    rw [hswap]
    exact Finset.card_le_card_of_injOn π (fun _ _ => Finset.mem_univ _) (hinj h2 h1 hb2 hb1)

private theorem watersSeedZero_iff_zmod {L m len q : ℕ} (hq : (L + len + 1) * m < q)
    (kIdx : Fin L) (xH : Fin m) (xT : Fin len → Fin m) (ident : List Bool)
    (hlen : ident.length = len) :
    ((xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident : ZMod q) -
        ((kIdx.val * m : ℕ) : ZMod q) = 0) ↔
      watersSeedZero L m len ident (kIdx, xH, xT) := by
  let pos := xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident
  let neg := kIdx.val * m
  have hm_pos : 0 < m := Fin.pos xH
  have hsum_le : watersSumXT (List.ofFn fun i => (xT i).val) ident ≤ len * (m - 1) := by
    have h := watersSumXT_le_mul (List.ofFn fun i => (xT i).val) ident m fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (xT i).isLt
    rwa [hlen] at h
  have hpos_lt : pos < q := by
    have hxH : xH.val ≤ m - 1 := Nat.le_sub_one_of_lt xH.isLt
    have hle1 : pos ≤ (len + 1) * (m - 1) := by
      dsimp only [pos]; nlinarith
    have hle2 : (len + 1) * (m - 1) ≤ (len + 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
    have hle3 : (len + 1) * m ≤ (L + len + 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hneg_lt : neg < q := by
    have hk : kIdx.val + 1 ≤ L := kIdx.isLt
    have hmul : neg ≤ L * m := by dsimp only [neg]; nlinarith
    have hmul2 : L * m ≤ (L + len + 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  dsimp only [watersSeedZero]
  rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  change pos ≡ neg [MOD q] ↔ pos = neg
  constructor
  · intro hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt hneg_lt] at hmod
  · intro heq; rw [heq]

/-! ### Waters Reduction Simulator and Strict-PPT Distinguisher -/

private structure WatersSimState where
  aborted : Bool
  queried : List (List Bool)
  deriving DecidableEq

private enc_structure encWatersSimState : WatersSimState where
  aborted : encBool,
  queried : (encList encBits)

private structure WatersSimCaller (P : PairingGroupFamily) where
  secParam : ℕ
  desc : P.G₀.Desc
  rightZeroWord : List Bool
  mpk : List Bool
  kIdx : ℕ
  mMod : ℕ
  xH : ℕ
  xT : List ℕ
  yH : ℕ
  yT : List ℕ
  u0Words : List (List Bool)

private enc_structure encWatersSimCaller (P : PairingGroupFamily) : WatersSimCaller P where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  rightZeroWord : encBits,
  mpk : encBits,
  kIdx : encNat,
  mMod : encNat,
  xH : encNat,
  xT : (encList encNat),
  yH : encNat,
  yT : (encList encNat),
  u0Words : (encList encBits)

/-- Deterministic simulated Waters key extraction step given randomness exponent `r`. -/
private noncomputable def watersSimKeyWord (P : PairingGroupFamily) (c : WatersSimCaller P)
    (ident : List Bool) (r : ℕ) : List Bool × Bool :=
  let q := P.G₀.order c.desc
  let pos := c.xH + watersSumXT c.xT ident
  let negMod := (c.kIdx * c.mMod) % q
  let fMod := (pos + (q - negMod)) % q
  if fMod == 0 then
    ([], true)
  else
    let invF := BinaryGcd.modInv fMod q
    let coeff2 := (q - invF % q) % q
    let jMod := (c.yH + watersSumXT c.yT ident) % q
    let coeff1 := (q - (jMod * invF) % q) % q
    let h0Word := watersHashWord P.G₀ c.desc c.u0Words ident
    let g0Word := P.G₀.encode c.desc (P.G₀.generator c.desc)
    let d1Word := P.G₀.add (c.desc, P.G₀.smul (c.desc, r, h0Word),
      P.G₀.smul (c.desc, coeff1, c.rightZeroWord))
    let d2Word := P.G₀.add (c.desc, P.G₀.smul (c.desc, r, g0Word),
      P.G₀.smul (c.desc, coeff2, c.rightZeroWord))
    (packSK d1Word d2Word, false)

private theorem computableInPolyTime_watersSimKeyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : WatersSimCaller P × List Bool × ℕ => watersSimKeyWord P p.1 p.2.1 p.2.2)
      (encProd (encWatersSimCaller P) (encProd encBits encNat)) (encProd encBits encBool) := by
  let E := encProd (encWatersSimCaller P) (encProd encBits encNat)
  have hc : ComputableInPolyTime (fun p : _ => p.1) E (encWatersSimCaller P) := by fun_prop
  have hid : ComputableInPolyTime (fun p : _ => p.2.1) E encBits := by fun_prop
  have hr : ComputableInPolyTime (fun p : _ => p.2.2) E encNat := by fun_prop
  have hd : ComputableInPolyTime (fun p : _ => p.1.desc) E P.G₀.encDesc := by fun_prop
  have hxT : ComputableInPolyTime (fun p : _ => p.1.xT) E (encList encNat) := by fun_prop
  have hyT : ComputableInPolyTime (fun p : _ => p.1.yT) E (encList encNat) := by fun_prop
  have hq : ComputableInPolyTime (fun p : _ => P.G₀.order p.1.desc) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hpos := ComputableInPolyTime.binary_add'
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.xH) E encNat)
    (computableInPolyTime_watersSumXT hxT hid)
  have hnegMod := (ComputableInPolyTime.binary_mul'
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.kIdx) E encNat)
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.mMod) E encNat)).binary_mod' hq
  have hfMod := (hpos.binary_add' (hq.binary_sub' hnegMod)).binary_mod' hq
  have hinvF := ComputableInPolyTime.binary_modInv' hfMod hq
  have hcoeff2 := (hq.binary_sub' (hinvF.binary_mod' hq)).binary_mod' hq
  have hjMod := (ComputableInPolyTime.binary_add'
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.yH) E encNat)
    (computableInPolyTime_watersSumXT hyT hid)).binary_mod' hq
  have hcoeff1 := (hq.binary_sub' ((hjMod.binary_mul' hinvF).binary_mod' hq)).binary_mod' hq
  have hh0 := (computableInPolyTime_watersHashWord P.G₀).comp (hd.prod
    ((by fun_prop : ComputableInPolyTime (fun p : _ => p.1.u0Words) E (encList encBits)).prod
      hid))
  have hg0 := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hrz : ComputableInPolyTime (fun p : _ => p.1.rightZeroWord) E encBits := by fun_prop
  have hd1 := P.G₀.computableInPolyTime_add.comp (hd.prod
    ((P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hh0))).prod
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hcoeff1.prod hrz)))))
  have hd2 := P.G₀.computableInPolyTime_add.comp (hd.prod
    ((P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hg0))).prod
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hcoeff2.prod hrz)))))
  have hfalse : ComputableInPolyTime (fun _ : _ => false) E encBool :=
    ComputableInPolyTime.const false
  have hsk := (computableInPolyTime_packSK hd1 hd2).prod hfalse
  have hnil : ComputableInPolyTime (fun _ : _ => (([] : List Bool), true)) E
      (encProd encBits encBool) := ComputableInPolyTime.const _
  exact ((hfMod.beq (ComputableInPolyTime.const 0)).ite hnil hsk).of_enc_eq fun _ => rfl

/-- Stateful simulated KeyGen oracle handler for Waters IBE. -/
private noncomputable def watersSimKeyHandler (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    ProbComp (List Bool × WatersSimState) :=
  if request.2.length == ℓ c.secParam then do
    let r ← P.G₀.sampleExp c.secParam c.desc
    let res := watersSimKeyWord P c request.2 r
    return (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)
  else
    return ([], ⟨state.aborted, request.2 :: state.queried⟩)

private theorem isPPTOn_watersSimKeyHandler (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encHandlerCall (encWatersSimCaller P) encUnit encWatersSimState)
      (encProd encBits encWatersSimState)
      (fun ⟨c, request, state⟩ => watersSimKeyHandler P ℓ c request state) := by
  let E := encHandlerCall (encWatersSimCaller P) encUnit encWatersSimState
  have hcond : ComputableInPolyTime
      (fun p : WatersSimCaller P × (Unit × List Bool) × WatersSimState =>
        p.2.1.2.length == ℓ p.1.secParam) E encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.length_bits.comp (by fun_prop))
      (hℓ.comp (by fun_prop))
  have hsamp : IsPPTOn E encNat
      (fun p : WatersSimCaller P × (Unit × List Bool) × WatersSimState =>
        P.G₀.sampleExp p.1.secParam p.1.desc) :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  let EP := encProd E encNat
  have hp : ComputableInPolyTime
      (fun q : (WatersSimCaller P × (Unit × List Bool) × WatersSimState) × ℕ =>
        (q.1.1, q.1.2.1.2, q.2))
      EP (encProd (encWatersSimCaller P) (encProd encBits encNat)) := by fun_prop
  have hres := (computableInPolyTime_watersSimKeyWord P).comp hp
  have hab : ComputableInPolyTime
      (fun q : _ => q.1.2.2.aborted || (watersSimKeyWord P q.1.1 q.1.2.1.2 q.2).2) EP encBool :=
    ComputableInPolyTime.bool_or' (by fun_prop) (by fun_prop)
  have hlog : ComputableInPolyTime
      (fun q : _ => q.1.2.1.2 :: q.1.2.2.queried) EP (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2.1.2) EP encBits).prod
        (by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2.2.queried) EP (encList encBits)))
  have hst := (encWatersSimState_mk_polyTime hab hlog).of_enc_eq fun _ => rfl
  have htrue : IsPPTOn E (encProd encBits encWatersSimState)
      (fun p => do
        let r ← P.G₀.sampleExp p.1.secParam p.1.desc
        let res := watersSimKeyWord P p.1 p.2.1.2 r
        return (res.1, ⟨p.2.2.aborted || res.2, p.2.1.2 :: p.2.2.queried⟩)) :=
    (hsamp.map_with (f := fun p r =>
      let res := watersSimKeyWord P p.1 p.2.1.2 r
      (res.1, ⟨p.2.2.aborted || res.2, p.2.1.2 :: p.2.2.queried⟩))
      ((by fun_prop : ComputableInPolyTime (fun q : _ =>
        (watersSimKeyWord P q.1.1 q.1.2.1.2 q.2).1) EP encBits).prod hst)).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  have hlogF : ComputableInPolyTime
      (fun p : _ => p.2.1.2 :: p.2.2.queried) E (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((by fun_prop : ComputableInPolyTime (fun p : _ => p.2.1.2) E encBits).prod (by fun_prop))
  have hfalse : IsPPTOn E (encProd encBits encWatersSimState)
      (fun p => return ([], ⟨p.2.2.aborted, p.2.1.2 :: p.2.2.queried⟩)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod
      ((encWatersSimState_mk_polyTime (by fun_prop) hlogF).of_enc_eq fun _ => rfl)).isPPTOn
  refine (IsPPTOn.ite hcond htrue hfalse).congr fun p => ?_
  dsimp only [watersSimKeyHandler]
  by_cases hc : p.2.1.2.length = ℓ p.1.secParam
  · simp only [hc, beq_self_eq_true, ↓reduceIte]
  · simp only [hc, beq_iff_eq, ↓reduceIte]

private noncomputable def watersSimKeyResources (P : PairingGroupFamily)
    (cR dR cS dS : ℕ) (c : WatersSimCaller P) (req : List Bool) : ℕ :=
  cR * (2 * (encWatersSimCaller P c).length + 2 * req.length +
    cS * (2 * (encUnary c.secParam).length + (P.G₀.encDesc c.desc).length + 4) ^ dS + 16) ^
    dR + 2 * req.length + 16

private theorem computableInPolyTime_watersSimKeyResources (P : PairingGroupFamily)
    (cR dR cS dS : ℕ) :
    ComputableInPolyTime
      (fun p : WatersSimCaller P × List Bool => watersSimKeyResources P cR dR cS dS p.1 p.2)
      (encProd (encWatersSimCaller P) encBits) encUnary := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
  let E := encProd (encWatersSimCaller P) encBits
  let k (x : ℕ) := const (encIn := E) (encOut := encUnary) x
  have hcLen := (encoding_length (encWatersSimCaller P)).comp (fst (encWatersSimCaller P) encBits)
  have hrLen := length_bits.comp (snd (encWatersSimCaller P) encBits)
  have hnLen := length_bits.comp (encoding_comp (by fun_prop :
    ComputableInPolyTime (fun p : WatersSimCaller P × List Bool => p.1.secParam) E encUnary))
  have hdLen := (encoding_length P.G₀.encDesc).comp (by fun_prop :
    ComputableInPolyTime (fun p : WatersSimCaller P × List Bool => p.1.desc) E P.G₀.encDesc)
  have hsBound := unary_mul' (k cS) ((unary_pow dS).comp
    (unary_add' (unary_add' (unary_mul' (k 2) hnLen) hdLen) (k 4)))
  exact unary_add' (unary_add' (unary_mul' (k cR) ((unary_pow dR).comp
    (unary_add' (unary_add' (unary_add' (unary_mul' (k 2) hcLen) (unary_mul' (k 2) hrLen))
      hsBound) (k 16))))
    (unary_mul' (k 2) hrLen)) (k 16)

private theorem watersSimKeyHandler_resources (P : PairingGroupFamily) {ℓ : ℕ → ℕ} :
    ∃ resources : WatersSimCaller P → List Bool → ℕ,
      ComputableInPolyTime (fun p : WatersSimCaller P × List Bool => resources p.1 p.2)
        (encProd (encWatersSimCaller P) encBits) encUnary ∧
      (∀ c (request : Unit × List Bool) (state : WatersSimState)
          (result : List Bool × WatersSimState),
        result ∈ (ProbComp.eval (watersSimKeyHandler P ℓ c request state)).support →
        result.1.length ≤ resources c request.2 ∧
        (encWatersSimState result.2).length ≤
          (encWatersSimState state).length + resources c request.2) := by
  obtain ⟨cR, dR, hlenR⟩ := (computableInPolyTime_watersSimKeyWord P).polyBounded_length.exists_le
  obtain ⟨cS, dS, hlenS⟩ := (P.G₀.isPPTOn_sampleExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)).length_le
  refine ⟨watersSimKeyResources P cR dR cS dS,
    computableInPolyTime_watersSimKeyResources P cR dR cS dS, ?_⟩
  intro c request state result hmem
  dsimp only [watersSimKeyHandler] at hmem
  have hstateAdd (b : Bool) :
      (encWatersSimState ⟨b, request.2 :: state.queried⟩).length ≤
        (encWatersSimState state).length + (2 * request.2.length + 16) := by
    have hbool : ∀ x : Bool, (encBool x).length = 1 := fun x => by cases x <;> rfl
    simp only [encWatersSimState_apply, length_encProd, hbool, encList_cons, List.length_append,
      length_delimit, encBits_apply]
    omega
  by_cases hc : request.2.length == ℓ c.secParam
  · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨r, hr, rfl⟩ := hmem
    have hrLen := hlenS (c.secParam, c.desc) r hr
    have hwLen := hlenR (c, request.2, r)
    have hreply : (watersSimKeyWord P c request.2 r).1.length ≤
        watersSimKeyResources P cR dR cS dS c request.2 := by
      have h1 : (encProd encBits encBool (watersSimKeyWord P c request.2 r)).length ≤
          cR * ((encProd (encWatersSimCaller P) (encProd encBits encNat)
            (c, request.2, r)).length + 1) ^ dR := hwLen
      have hboolR : (encBool (watersSimKeyWord P c request.2 r).2).length = 1 := by
        cases (watersSimKeyWord P c request.2 r).2 <;> rfl
      have h0 : (watersSimKeyWord P c request.2 r).1.length ≤
          (encProd encBits encBool (watersSimKeyWord P c request.2 r)).length := by
        simp only [length_encProd, encBits_apply, hboolR]; omega
      have hpowS : ((encProd encUnary P.G₀.encDesc (c.secParam, c.desc)).length + 1) ≤
          2 * (encUnary c.secParam).length + (P.G₀.encDesc c.desc).length + 4 := by
        simp only [length_encProd]; omega
      have hrBound : (encNat r).length ≤
          cS * (2 * (encUnary c.secParam).length + (P.G₀.encDesc c.desc).length + 4) ^ dS :=
        hrLen.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hpowS dS))
      have hpow : (encProd (encWatersSimCaller P) (encProd encBits encNat)
            (c, request.2, r)).length + 1 ≤
          2 * (encWatersSimCaller P c).length + 2 * request.2.length +
            cS * (2 * (encUnary c.secParam).length + (P.G₀.encDesc c.desc).length + 4) ^ dS +
            16 := by
        simp only [length_encProd, encBits_apply]; omega
      refine h0.trans (h1.trans (le_trans (Nat.mul_le_mul_left cR
        (Nat.pow_le_pow_left hpow dR)) (by dsimp only [watersSimKeyResources]; omega)))
    exact ⟨hreply, (hstateAdd _).trans (by dsimp only [watersSimKeyResources]; omega)⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨Nat.zero_le _, (hstateAdd state.aborted).trans
      (by dsimp only [watersSimKeyResources]; omega)⟩

/-- Stage-1 Waters simulation randomness packer `(kIdx, xH, xT, yH, yT)`. -/
private noncomputable def watersSimPack (P : PairingGroupFamily) (ℓ M_bound : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) : ProbComp (ℕ × ℕ × List ℕ × ℕ × List ℕ) := do
  let kIdx ← ProbComp.sampleDyadicIndex (ℓ n)
  let xH ← ProbComp.sampleDyadicIndex (M_bound n)
  let xT ← OracleComp.replicate (ℓ n) (ProbComp.sampleDyadicIndex (M_bound n))
  let yH ← P.G₀.sampleExp n desc
  let yT ← OracleComp.replicate (ℓ n) (P.G₀.sampleExp n desc)
  return (kIdx, xH, xT, yH, yT)

/-- Pure assembly of `WatersSimCaller P` from DBDH public inputs and sampled seeds. -/
private noncomputable def watersSimBuild (P : PairingGroupFamily) (M_bound : ℕ → ℕ)
    (x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool)
    (y : ℕ × ℕ × List ℕ × ℕ × List ℕ) : WatersSimCaller P :=
  let n := x.1
  let desc := x.2.1
  let u0Word := x.2.2.1
  let u1Word := x.2.2.2.1
  let v0Word := x.2.2.2.2
  let q := P.G₀.order desc
  let mMod := Cslib.Probability.dyadicSize (M_bound n)
  let g0Word := P.G₀.encode desc (P.G₀.generator desc)
  let g1Word := P.G₁.encode desc (P.G₁.generator desc)
  let fH := (y.2.1 + (q - (y.1 * mMod) % q)) % q
  let u0Head := P.G₀.add (desc, P.G₀.smul (desc, fH, u0Word), P.G₀.smul (desc, y.2.2.2.1, g0Word))
  let u1Head := P.G₁.add (desc, P.G₁.smul (desc, fH, u1Word), P.G₁.smul (desc, y.2.2.2.1, g1Word))
  let u0Tail := (y.2.2.1.zip y.2.2.2.2).map fun p =>
    P.G₀.add (desc, P.G₀.smul (desc, p.1, u0Word), P.G₀.smul (desc, p.2, g0Word))
  let u1Tail := (y.2.2.1.zip y.2.2.2.2).map fun p =>
    P.G₁.add (desc, P.G₁.smul (desc, p.1, u1Word), P.G₁.smul (desc, p.2, g1Word))
  ⟨n, desc, v0Word, packMPK u1Word v0Word (u0Head :: u0Tail) (u1Head :: u1Tail),
    y.1, mMod, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2, u0Head :: u0Tail⟩

/-- Stage-1 Waters simulation setup sampling `(kIdx, xH, xT, yH, yT)` from DBDH `(u₀, u₁, v₀)`.
-/
private noncomputable def watersSimSetup (P : PairingGroupFamily) (ℓ M_bound : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (u0Word u1Word v0Word : List Bool) :
    ProbComp (WatersSimCaller P) := do
  let y ← watersSimPack P ℓ M_bound n desc
  return watersSimBuild P M_bound (n, desc, u0Word, u1Word, v0Word) y

private theorem isPPTOn_sampleDyadicNat {α : Type} {input : α ↪ List Bool} {bound : α → ℕ}
    (hbound : ComputableInPolyTime bound input encUnary) :
    IsPPTOn input encNat (fun a => ProbComp.sampleDyadicIndex (bound a)) :=
  ((isPPTOn_sampleDyadicIndex hbound).map ComputableInPolyTime.unary_to_binary).congr fun a => by
    simp only [ProbComp.eval_map]
    exact PMF.map_id _

private theorem isPPTOn_watersSimSeedX_kh {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn encUnary (encProd encNat encNat)
      (fun n => do
        let kIdx ← ProbComp.sampleDyadicIndex (ℓ n)
        (fun xH => (kIdx, xH)) <$> ProbComp.sampleDyadicIndex (M_bound n)) := by
  have hk := isPPTOn_sampleDyadicNat hℓ
  have hxH := isPPTOn_sampleDyadicNat hM
  have hsec := (hxH.preprocess (ComputableInPolyTime.fst encUnary encNat)).pair
    (ComputableInPolyTime.snd encUnary encNat)
  exact hk.bind_with hsec

private theorem isPPTOn_watersSimSeedX_bind {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn encUnary (encProd encNat (encProd encNat (encList encNat)))
      (fun n => do
        let p ← (do
          let kIdx ← ProbComp.sampleDyadicIndex (ℓ n)
          (fun xH => (kIdx, xH)) <$> ProbComp.sampleDyadicIndex (M_bound n))
        (fun xT => (p.1, p.2, xT)) <$>
          OracleComp.replicate (ℓ n) (ProbComp.sampleDyadicIndex (M_bound n))) := by
  have hkH := isPPTOn_watersSimSeedX_kh hℓ hM
  have hxT := (isPPTOn_sampleDyadicNat hM).replicate hℓ
  let E := encProd encUnary (encProd encNat encNat)
  have hfirst : ComputableInPolyTime (fun r : ℕ × ℕ × ℕ => (r.2.1, r.2.2)) E
      (encProd encNat encNat) :=
    (ComputableInPolyTime.id' (encIn := E)).snd'
  have hsec := (hxT.preprocess (ComputableInPolyTime.fst encUnary (encProd encNat encNat))).map_with
    (f := fun p (xT : List ℕ) => (p.2.1, p.2.2, xT))
    ((ComputableInPolyTime.id' (encIn := encProd E (encList encNat))).fst'.snd'.fst'.prod
      ((ComputableInPolyTime.id' (encIn := encProd E (encList encNat))).fst'.snd'.snd'.prod
        (ComputableInPolyTime.snd E (encList encNat))))
  exact hkH.bind_with hsec

private theorem isPPTOn_watersSimSeedX {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn encUnary (encProd encNat (encProd encNat (encList encNat)))
      (fun n => do
        let kIdx ← ProbComp.sampleDyadicIndex (ℓ n)
        let xH ← ProbComp.sampleDyadicIndex (M_bound n)
        let xT ← OracleComp.replicate (ℓ n) (ProbComp.sampleDyadicIndex (M_bound n))
        return (kIdx, xH, xT)) := by
  refine (isPPTOn_watersSimSeedX_bind hℓ hM).congr fun n => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_watersSimSeedY_base (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p : ℕ × P.G₀.Desc => P.G₀.sampleExp p.1 p.2) :=
  P.G₀.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)

private theorem isPPTOn_watersSimSeedY_tail (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encList encNat)
      (fun p : ℕ × P.G₀.Desc => OracleComp.replicate (ℓ p.1) (P.G₀.sampleExp p.1 p.2)) :=
  (isPPTOn_watersSimSeedY_base P).replicate
    (hℓ.comp (ComputableInPolyTime.fst encUnary P.G₀.encDesc))

private theorem isPPTOn_watersSimSeedY_pair (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary P.G₀.encDesc) encNat) (encProd encNat (encList encNat))
      (fun a => (fun yT => (a.2, yT)) <$>
        OracleComp.replicate (ℓ a.1.1) (P.G₀.sampleExp a.1.1 a.1.2)) :=
  ((isPPTOn_watersSimSeedY_tail P hℓ).preprocess
    (ComputableInPolyTime.fst (encProd encUnary P.G₀.encDesc) encNat)).pair
    (ComputableInPolyTime.snd (encProd encUnary P.G₀.encDesc) encNat)

private theorem isPPTOn_watersSimSeedY_bind (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encNat (encList encNat))
      (fun p : ℕ × P.G₀.Desc => do
        let yH ← P.G₀.sampleExp p.1 p.2
        (fun yT => (yH, yT)) <$> OracleComp.replicate (ℓ p.1) (P.G₀.sampleExp p.1 p.2)) :=
  (isPPTOn_watersSimSeedY_base P).bind_with (isPPTOn_watersSimSeedY_pair P hℓ)

private theorem isPPTOn_watersSimSeedY (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encNat (encList encNat))
      (fun p : ℕ × P.G₀.Desc => do
        let yH ← P.G₀.sampleExp p.1 p.2
        let yT ← OracleComp.replicate (ℓ p.1) (P.G₀.sampleExp p.1 p.2)
        return (yH, yT)) := by
  refine (isPPTOn_watersSimSeedY_bind P hℓ).congr fun p => ?_
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun yH => ?_)
  rw [ProbComp.eval_map, ← PMF.bind_pure_comp, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure, Function.comp_def]

private theorem isPPTOn_watersSimPack_map (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd
        (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
        (encProd encNat (encProd encNat (encList encNat))))
      (encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat)))))
      (fun q => (fun (z : ℕ × List ℕ) => (q.2.1, q.2.2.1, q.2.2.2, z.1, z.2)) <$>
        (do
          let yH ← P.G₀.sampleExp q.1.1 q.1.2.1
          let yT ← OracleComp.replicate (ℓ q.1.1) (P.G₀.sampleExp q.1.1 q.1.2.1)
          return (yH, yT))) := by
  let EIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  let EX := encProd encNat (encProd encNat (encList encNat))
  let EY := encProd encNat (encList encNat)
  let EAll := encProd (encProd EIn EX) EY
  have hy := (isPPTOn_watersSimSeedY P hℓ).preprocess
    ((ComputableInPolyTime.id' (encIn := encProd EIn EX)).fst'.fst'.prod
      ((ComputableInPolyTime.id' (encIn := encProd EIn EX)).fst'.snd'.fst'))
  have hall : ComputableInPolyTime (fun r : _ => r) EAll EAll := ComputableInPolyTime.id'
  exact hy.map_with
    (hall.fst'.snd'.fst'.prod (hall.fst'.snd'.snd'.fst'.prod
      (hall.fst'.snd'.snd'.snd'.prod hall.snd')))

private theorem isPPTOn_watersSimPack_bind (P : PairingGroupFamily) {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      (encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat)))))
      (fun p => do
        let qx ← (do
          let kIdx ← ProbComp.sampleDyadicIndex (ℓ p.1)
          let xH ← ProbComp.sampleDyadicIndex (M_bound p.1)
          let xT ← OracleComp.replicate (ℓ p.1) (ProbComp.sampleDyadicIndex (M_bound p.1))
          return (kIdx, xH, xT))
        (fun (z : ℕ × List ℕ) => (qx.1, qx.2.1, qx.2.2, z.1, z.2)) <$>
          (do
            let yH ← P.G₀.sampleExp p.1 p.2.1
            let yT ← OracleComp.replicate (ℓ p.1) (P.G₀.sampleExp p.1 p.2.1)
            return (yH, yT))) :=
  ((isPPTOn_watersSimSeedX hℓ hM).preprocess
    (ComputableInPolyTime.fst encUnary
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))).bind_with
    (isPPTOn_watersSimPack_map P hℓ)

private theorem isPPTOn_watersSimPack (P : PairingGroupFamily) {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      (encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat)))))
      (fun p => watersSimPack P ℓ M_bound p.1 p.2.1) := by
  refine (isPPTOn_watersSimPack_bind P hℓ hM).congr fun p => ?_
  simp only [watersSimPack, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private theorem computableInPolyTime_watersSimTails (P : PairingGroupFamily) :
    let EIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
    let ESamp :=
      encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat))))
    let E := encProd EIn ESamp
    ComputableInPolyTime
      (fun x : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) ×
          (ℕ × ℕ × List ℕ × ℕ × List ℕ) =>
        ((x.2.2.2.1.zip x.2.2.2.2.2).map fun p =>
          P.G₀.add (x.1.2.1, P.G₀.smul (x.1.2.1, p.1, x.1.2.2.1),
            P.G₀.smul (x.1.2.1, p.2, P.G₀.encode x.1.2.1 (P.G₀.generator x.1.2.1))),
        (x.2.2.2.1.zip x.2.2.2.2.2).map fun p =>
          P.G₁.add (x.1.2.1, P.G₁.smul (x.1.2.1, p.1, x.1.2.2.2.1),
            P.G₁.smul (x.1.2.1, p.2, P.G₁.encode x.1.2.1 (P.G₁.generator x.1.2.1)))))
      E (encProd (encList encBits) (encList encBits)) := by
  let EIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  let ESamp :=
    encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat))))
  let E := encProd EIn ESamp
  have hid : ComputableInPolyTime (fun x : _ => x) E E := ComputableInPolyTime.id'
  have hxys := (ComputableInPolyTime.zip encNat encNat).comp
    (hid.snd'.snd'.snd'.fst'.prod hid.snd'.snd'.snd'.snd'.snd')
  let EP := encProd E (encProd encNat encNat)
  have hep : ComputableInPolyTime (fun q : _ => q) EP EP := ComputableInPolyTime.id'
  have hdp : ComputableInPolyTime (fun q : _ => q.1.1.2.1) EP P.G₀.encDesc :=
    hep.fst'.fst'.snd'.fst'
  have hu0Step : ComputableInPolyTime
      (fun q : _ => P.G₀.add (q.1.1.2.1, P.G₀.smul (q.1.1.2.1, q.2.1, q.1.1.2.2.1),
        P.G₀.smul (q.1.1.2.1, q.2.2, P.G₀.encode q.1.1.2.1 (P.G₀.generator q.1.1.2.1))))
      EP encBits :=
    P.G₀.computableInPolyTime_add.comp (hdp.prod
      ((P.G₀.computableInPolyTime_smul.comp (hdp.prod
          (hep.snd'.fst'.prod hep.fst'.fst'.snd'.snd'.fst'))).prod
        (P.G₀.computableInPolyTime_smul.comp (hdp.prod
          (hep.snd'.snd'.prod (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hdp))))))
  have hu1Step : ComputableInPolyTime
      (fun q : _ => P.G₁.add (q.1.1.2.1, P.G₁.smul (q.1.1.2.1, q.2.1, q.1.1.2.2.2.1),
        P.G₁.smul (q.1.1.2.1, q.2.2, P.G₁.encode q.1.1.2.1 (P.G₁.generator q.1.1.2.1))))
      EP encBits :=
    P.G₁.computableInPolyTime_add.comp (hdp.prod
      ((P.G₁.computableInPolyTime_smul.comp (hdp.prod
          (hep.snd'.fst'.prod hep.fst'.fst'.snd'.snd'.snd'.fst'))).prod
        (P.G₁.computableInPolyTime_smul.comp (hdp.prod
          (hep.snd'.snd'.prod (P.G₁.computableInPolyTime_encode_generator hdp))))))
  exact (ComputableInPolyTime.mapWithInput hxys hu0Step).prod
    (ComputableInPolyTime.mapWithInput hxys hu1Step)

private theorem computableInPolyTime_watersSimBuild (P : PairingGroupFamily)
    {M_bound : ℕ → ℕ} (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    ComputableInPolyTime
      (fun x : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) ×
          (ℕ × ℕ × List ℕ × ℕ × List ℕ) =>
        watersSimBuild P M_bound x.1 x.2)
      (encProd (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
        (encProd encNat
          (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat))))))
      (encWatersSimCaller P) := by
  let EIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  let ESamp :=
    encProd encNat (encProd encNat (encProd (encList encNat) (encProd encNat (encList encNat))))
  let E := encProd EIn ESamp
  have hid : ComputableInPolyTime (fun x : _ => x) E E := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : _ => x.1.1) E encUnary := hid.fst'.fst'
  have hd : ComputableInPolyTime (fun x : _ => x.1.2.1) E P.G₀.encDesc := hid.fst'.snd'.fst'
  have hu0W : ComputableInPolyTime (fun x : _ => x.1.2.2.1) E encBits := hid.fst'.snd'.snd'.fst'
  have hu1W : ComputableInPolyTime (fun x : _ => x.1.2.2.2.1) E encBits :=
    hid.fst'.snd'.snd'.snd'.fst'
  have hv0W : ComputableInPolyTime (fun x : _ => x.1.2.2.2.2) E encBits :=
    hid.fst'.snd'.snd'.snd'.snd'
  have hkIdx : ComputableInPolyTime (fun x : _ => x.2.1) E encNat := hid.snd'.fst'
  have hxH : ComputableInPolyTime (fun x : _ => x.2.2.1) E encNat := hid.snd'.snd'.fst'
  have hxT : ComputableInPolyTime (fun x : _ => x.2.2.2.1) E (encList encNat) :=
    hid.snd'.snd'.snd'.fst'
  have hyH : ComputableInPolyTime (fun x : _ => x.2.2.2.2.1) E encNat :=
    hid.snd'.snd'.snd'.snd'.fst'
  have hyT : ComputableInPolyTime (fun x : _ => x.2.2.2.2.2) E (encList encNat) :=
    hid.snd'.snd'.snd'.snd'.snd'
  have hq : ComputableInPolyTime (fun x : _ => P.G₀.order x.1.2.1) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hmMod : ComputableInPolyTime
      (fun x : _ => Cslib.Probability.dyadicSize (M_bound x.1.1)) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp (hM.comp hn)) (ComputableInPolyTime.const 1))
  have hfH :=
    (hxH.binary_add' (hq.binary_sub' ((hkIdx.binary_mul' hmMod).binary_mod' hq))).binary_mod' hq
  have hg0 := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hg1 := P.G₁.computableInPolyTime_encode_generator hd
  have hu0Head := P.G₀.computableInPolyTime_add.comp (hd.prod
    ((P.G₀.computableInPolyTime_smul.comp (hd.prod (hfH.prod hu0W))).prod
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hyH.prod hg0)))))
  have hu1Head := P.G₁.computableInPolyTime_add.comp (hd.prod
    ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hfH.prod hu1W))).prod
      (P.G₁.computableInPolyTime_smul.comp (hd.prod (hyH.prod hg1)))))
  have htails := computableInPolyTime_watersSimTails P
  have hu0 := (ComputableInPolyTime.cons encBits).comp (hu0Head.prod htails.fst')
  have hu1 := (ComputableInPolyTime.cons encBits).comp (hu1Head.prod htails.snd')
  have hmpk := computableInPolyTime_packMPK hu1W hv0W hu0 hu1
  exact (encWatersSimCaller_mk_polyTime P hn hd hv0W hmpk hkIdx hmMod hxH hxT hyH hyT hu0).of_enc_eq
    fun _ => rfl

private theorem isPPTOn_watersSimSetup (P : PairingGroupFamily) {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      (encWatersSimCaller P)
      (fun p => watersSimSetup P ℓ M_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  ((isPPTOn_watersSimPack P hℓ hM).map_with
    (f := fun p y => watersSimBuild P M_bound p y)
    (computableInPolyTime_watersSimBuild P hM)).congr fun _ => by
    simp only [watersSimSetup, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl

/-- Deterministic Waters challenge ciphertext embedded from `w₁` (`c • g₁`) and `z` (DBDH target).
-/
private def watersSimChallengeCT (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w1Word zWord mWord : List Bool) (yH : ℕ) (yT : List ℕ) (ident : List Bool) : List Bool :=
  let ySum := (yH + watersSumXT yT ident) % P.G₀.order desc
  let c0 := P.GT.add (desc, mWord, zWord)
  let c2 := P.G₁.smul (desc, ySum, w1Word)
  packCT c0 w1Word c2

private theorem computableInPolyTime_watersSimChallengeCT (P : PairingGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {desc : α → P.G₀.Desc} {w1Word zWord mWord : α → List Bool}
    {yH : α → ℕ} {yT : α → List ℕ} {ident : α → List Bool}
    (hd : ComputableInPolyTime desc encIn P.G₀.encDesc)
    (hw1 : ComputableInPolyTime w1Word encIn encBits)
    (hz : ComputableInPolyTime zWord encIn encBits)
    (hm : ComputableInPolyTime mWord encIn encBits)
    (hyH : ComputableInPolyTime yH encIn encNat)
    (hyT : ComputableInPolyTime yT encIn (encList encNat))
    (hid : ComputableInPolyTime ident encIn encBits) :
    ComputableInPolyTime
      (fun a => watersSimChallengeCT P (desc a) (w1Word a) (zWord a) (mWord a) (yH a) (yT a)
        (ident a))
      encIn encBits := by
  have hySum := (hyH.binary_add' (computableInPolyTime_watersSumXT hyT hid)).binary_mod'
    (P.G₀.computableInPolyTime_order.comp hd)
  have hc0 := P.GT.computableInPolyTime_add.comp (hd.prod (hm.prod hz))
  have hc2 := P.G₁.computableInPolyTime_smul.comp (hd.prod (hySum.prod hw1))
  exact (computableInPolyTime_packCT hc0 hw1 hc2).of_enc_eq fun _ => rfl

/-- Waters (2005) Decision BDH distinguisher wrapping an adaptive encoded-message adversary. -/
private noncomputable def watersDBDHDistinguisher (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n desc u0 u1 v0 w1 z => do
    let u0Word := P.G₀.encode desc u0
    let u1Word := P.G₁.encode desc u1
    let v0Word := P.G₀.encode desc v0
    let w1Word := P.G₁.encode desc w1
    let zWord := P.GT.encode desc z
    let caller ← watersSimSetup P ℓ M_bound n desc u0Word u1Word v0Word
    let out1 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (watersSimKeyHandler P ℓ caller))
      (adv.choose n caller.mpk)).run ⟨false, []⟩
    let ident := out1.1.1.1
    let m0 := out1.1.1.2.1
    let m1 := out1.1.1.2.2
    let state1 := out1.1.2
    let ct := watersSimChallengeCT P desc w1Word zWord (if bit then m1 else m0)
      caller.yH caller.yT ident
    let out2 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (watersSimKeyHandler P ℓ caller))
      (adv.guess n state1 ct)).run out1.2
    let fZero := (caller.xH + watersSumXT caller.xT ident +
      (P.G₀.order desc - (caller.kIdx * caller.mMod) % P.G₀.order desc)) % P.G₀.order desc == 0
    return !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
      !(out2.2.queried.contains ident) && fZero && out2.1

private theorem computableInPolyTime_watersSimPost (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun q : ((P.DBDHInput × WatersSimCaller P) ×
            (((List Bool × List Bool × List Bool) × List Bool) × WatersSimState)) ×
          (Bool × WatersSimState) =>
        let caller := q.1.1.2
        let ident := q.1.2.1.1.1
        let m0 := q.1.2.1.1.2.1
        let m1 := q.1.2.1.1.2.2
        let desc := q.1.1.1.groupParameters
        let fZero := (caller.xH + watersSumXT caller.xT ident +
          (P.G₀.order desc - (caller.kIdx * caller.mMod) % P.G₀.order desc)) %
          P.G₀.order desc == 0
        !q.2.2.aborted &&
          watersValidEncoded P d ℓ isElemT q.1.1.1.secParam caller.mpk (ident, m0) (ident, m1) &&
          !(q.2.2.queried.contains ident) && fZero && q.2.1)
      (encProd
        (encProd (encProd P.encDBDHInput (encWatersSimCaller P))
          (encProd (encProd (encProd encBits (encProd encBits encBits)) encBits) encWatersSimState))
        (encProd encBool encWatersSimState))
      encBool := by
  let E1 := encProd P.encDBDHInput (encWatersSimCaller P)
  let EOut1 := encProd (encProd (encProd encBits (encProd encBits encBits)) encBits)
    encWatersSimState
  let E3 := encProd (encProd E1 EOut1) (encProd encBool encWatersSimState)
  have he3 : ComputableInPolyTime (fun q : _ => q) E3 E3 := ComputableInPolyTime.id'
  have hx : ComputableInPolyTime (fun q : _ => q.1.1.1) E3 P.encDBDHInput := he3.fst'.fst'.fst'
  have hcaller : ComputableInPolyTime (fun q : _ => q.1.1.2) E3 (encWatersSimCaller P) :=
    he3.fst'.fst'.snd'
  have hident : ComputableInPolyTime (fun q : _ => q.1.2.1.1.1) E3 encBits :=
    he3.fst'.snd'.fst'.fst'.fst'
  have hvalid := (computableInPolyTime_watersValidEncoded P hd hℓ hisElem).comp
    ((P.encDBDHInput_secParam_polyTime hx).prod
      ((encWatersSimCaller_mpk_polyTime P hcaller).prod
        ((hident.prod he3.fst'.snd'.fst'.fst'.snd'.fst').prod
         (hident.prod he3.fst'.snd'.fst'.fst'.snd'.snd'))))
  have hq : ComputableInPolyTime (fun q : _ => P.G₀.order q.1.1.1.groupParameters) E3 encNat :=
    P.G₀.computableInPolyTime_order.comp (P.encDBDHInput_groupParameters_polyTime hx)
  have hpos := ComputableInPolyTime.binary_add'
    (encWatersSimCaller_xH_polyTime P hcaller)
    (computableInPolyTime_watersSumXT (encWatersSimCaller_xT_polyTime P hcaller) hident)
  have hneg := (ComputableInPolyTime.binary_mul'
    (encWatersSimCaller_kIdx_polyTime P hcaller)
    (encWatersSimCaller_mMod_polyTime P hcaller)).binary_mod' hq
  have hfZero := ((hpos.binary_add' (hq.binary_sub' hneg)).binary_mod' hq).beq
    (ComputableInPolyTime.const 0)
  have hnotMem := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.contains (encWatersSimState_queried_polyTime he3.snd'.snd') hident)
  have hnotAb := ComputableInPolyTime.bool_not.comp
    (encWatersSimState_aborted_polyTime he3.snd'.snd')
  exact ((((hnotAb.bool_and' hvalid).bool_and' hnotMem).bool_and' hfZero).bool_and'
    he3.snd'.fst').of_enc_eq fun _ => rfl

private theorem isPPTOn_watersSimKeyHandler_stage2 (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn
      (encHandlerCall
        (encProd (encWatersSimCaller P) (encProd (encProd encBits encBits) encWatersSimState))
        encUnit encWatersSimState)
      (encProd encBits encWatersSimState)
      (fun x => watersSimKeyHandler P ℓ x.1.1 x.2.1 x.2.2) := by
  let E := encProd (encWatersSimCaller P) (encProd (encProd encBits encBits) encWatersSimState)
  have hcall : ComputableInPolyTime
      (fun p : (WatersSimCaller P × (List Bool × List Bool) × WatersSimState) ×
          (Unit × List Bool) × WatersSimState => (p.1.1, p.2))
      (encHandlerCall E encUnit encWatersSimState)
      (encHandlerCall (encWatersSimCaller P) encUnit encWatersSimState) :=
    (ComputableInPolyTime.fst E _).fst'.prod (ComputableInPolyTime.snd E _)
  exact (isPPTOn_watersSimKeyHandler P hℓ).preprocess hcall

private theorem isPPTOn_watersSimStage2_core (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hadv : adv.IsPPT encBits) :
    IsPPTOn (encProd (encWatersSimCaller P) (encProd (encProd encBits encBits) encWatersSimState))
      (encProd encBool encWatersSimState)
      (fun q : WatersSimCaller P × (List Bool × List Bool) × WatersSimState =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ q.1))
          (adv.guess q.1.secParam q.2.1.1 q.2.1.2)).run q.2.2) := by
  obtain ⟨res, hresCPT, hresBound⟩ := watersSimKeyHandler_resources P (ℓ := ℓ)
  let E := encProd (encWatersSimCaller P) (encProd (encProd encBits encBits) encWatersSimState)
  have he : ComputableInPolyTime (fun q : _ => q) E E := ComputableInPolyTime.id'
  have hprep : ComputableInPolyTime
      (fun q : WatersSimCaller P × (List Bool × List Bool) × WatersSimState =>
        (q.1.secParam, q.2.1.1, q.2.1.2))
      E (encProd encUnary (encProd encBits encBits)) :=
    (encWatersSimCaller_secParam_polyTime P he.fst').prod he.snd'.fst'
  have hresPre : ComputableInPolyTime
      (fun p : (WatersSimCaller P × (List Bool × List Bool) × WatersSimState) × List Bool =>
        res p.1.1 p.2)
      (encProd E encBits) encUnary :=
    hresCPT.comp (((ComputableInPolyTime.fst E encBits).fst').prod
      (ComputableInPolyTime.snd E encBits))
  have hrun := hadv.guess.run_interpret_preprocess
    (input := E)
    (stateEncoding := encWatersSimState)
    (prepare := fun q => (q.1.secParam, q.2.1.1, q.2.1.2))
    (handler := fun q => watersSimKeyHandler P ℓ q.1)
    (initial := fun q => q.2.2)
    (resources := fun q req => res q.1 req)
    (invariant := fun _ _ => True)
    hprep
    (isPPTOn_watersSimKeyHandler_stage2 P hℓ)
    he.snd'.snd'
    (fun _ => trivial)
    hresPre
    (fun q req st _ out hmem => ⟨trivial, hresBound q.1 req st out hmem⟩)
  exact hrun

private theorem isPPTOn_watersSimStage2 (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hadv : adv.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encWatersSimCaller P))
        (encProd (encProd (encProd encBits (encProd encBits encBits)) encBits) encWatersSimState))
      (encProd encBool encWatersSimState)
      (fun q =>
        let ct := watersSimChallengeCT P q.1.1.groupParameters
          (P.G₁.encode q.1.1.groupParameters q.1.1.thirdOne)
          (P.GT.encode q.1.1.groupParameters q.1.1.candidateTarget)
          (if bit then q.2.1.1.2.2 else q.2.1.1.2.1) q.1.2.yH q.1.2.yT q.2.1.1.1
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ q.1.2))
          (adv.guess q.1.2.secParam q.2.1.2 ct)).run q.2.2) := by
  let E1 := encProd P.encDBDHInput (encWatersSimCaller P)
  let EOut1 := encProd (encProd (encProd encBits (encProd encBits encBits)) encBits)
    encWatersSimState
  let E2 := encProd E1 EOut1
  have he2 : ComputableInPolyTime (fun q : _ => q) E2 E2 := ComputableInPolyTime.id'
  have hx : ComputableInPolyTime (fun q : _ => q.1.1) E2 P.encDBDHInput := he2.fst'.fst'
  have hc : ComputableInPolyTime (fun q : _ => q.1.2) E2 (encWatersSimCaller P) := he2.fst'.snd'
  have hid : ComputableInPolyTime (fun q : _ => q.2.1.1.1) E2 encBits := he2.snd'.fst'.fst'.fst'
  have hm : ComputableInPolyTime (fun q : _ => if bit then q.2.1.1.2.2 else q.2.1.1.2.1)
      E2 encBits := by
    cases bit <;> [exact he2.snd'.fst'.fst'.snd'.fst'; exact he2.snd'.fst'.fst'.snd'.snd']
  have hct := computableInPolyTime_watersSimChallengeCT P
    (P.encDBDHInput_groupParameters_polyTime hx)
    (P.encDBDHInput_thirdOne_polyTime hx)
    (P.encDBDHInput_candidateTarget_polyTime hx)
    hm (encWatersSimCaller_yH_polyTime P hc) (encWatersSimCaller_yT_polyTime P hc) hid
  have hpre : ComputableInPolyTime
      (fun q : (P.DBDHInput × WatersSimCaller P) ×
          (((List Bool × List Bool × List Bool) × List Bool) × WatersSimState) =>
        (q.1.2, (q.2.1.2, watersSimChallengeCT P q.1.1.groupParameters
          (P.G₁.encode q.1.1.groupParameters q.1.1.thirdOne)
          (P.GT.encode q.1.1.groupParameters q.1.1.candidateTarget)
          (if bit then q.2.1.1.2.2 else q.2.1.1.2.1) q.1.2.yH q.1.2.yT q.2.1.1.1), q.2.2))
      E2 (encProd (encWatersSimCaller P) (encProd (encProd encBits encBits) encWatersSimState)) :=
    hc.prod ((he2.snd'.fst'.snd'.prod hct).prod he2.snd'.snd')
  exact (isPPTOn_watersSimStage2_core P hℓ hadv).preprocess hpre

private theorem isPPTOn_watersSimStage1 (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hadv : adv.IsPPT encBits) :
    IsPPTOn (encProd P.encDBDHInput (encWatersSimCaller P))
      (encProd (encProd (encProd encBits (encProd encBits encBits)) encBits) encWatersSimState)
      (fun p : P.DBDHInput × WatersSimCaller P =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ p.2))
          (adv.choose p.2.secParam p.2.mpk)).run ⟨false, []⟩) := by
  obtain ⟨res, hresCPT, hresBound⟩ := watersSimKeyHandler_resources P (ℓ := ℓ)
  have hhandler : IsPPTOn (encHandlerCall (encWatersSimCaller P) encUnit encWatersSimState)
      (encProd encBits encWatersSimState)
      (fun x => watersSimKeyHandler P ℓ x.1 x.2.1 x.2.2) :=
    isPPTOn_watersSimKeyHandler P hℓ
  have hcore : IsPPTOn (encWatersSimCaller P)
      (encProd (encProd (encProd encBits (encProd encBits encBits)) encBits) encWatersSimState)
      (fun c : WatersSimCaller P =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ c))
          (adv.choose c.secParam c.mpk)).run ⟨false, []⟩) := by
    have hc : ComputableInPolyTime (fun c : WatersSimCaller P => c)
        (encWatersSimCaller P) (encWatersSimCaller P) := ComputableInPolyTime.id'
    exact hadv.choose.run_interpret_preprocess
      (prepare := fun c : WatersSimCaller P => (c.secParam, c.mpk))
      (handler := fun c => watersSimKeyHandler P ℓ c)
      (initial := fun _ => ⟨false, []⟩)
      (resources := fun c req => res c req)
      (invariant := fun _ _ => True)
      ((encWatersSimCaller_secParam_polyTime P hc).prod (encWatersSimCaller_mpk_polyTime P hc))
      hhandler
      (ComputableInPolyTime.const _)
      (fun _ => trivial)
      hresCPT
      (fun c req st _ out hmem => ⟨trivial, hresBound c req st out hmem⟩)
  exact hcore.preprocess (ComputableInPolyTime.snd P.encDBDHInput (encWatersSimCaller P))

private theorem isPPTOn_watersSimSetupDBDH (P : PairingGroupFamily) {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn P.encDBDHInput (encWatersSimCaller P)
      (fun x : P.DBDHInput => watersSimSetup P ℓ M_bound x.secParam x.groupParameters
        (P.G₀.encode x.groupParameters x.leftZero)
        (P.G₁.encode x.groupParameters x.leftOne)
        (P.G₀.encode x.groupParameters x.rightZero)) := by
  have hpre : ComputableInPolyTime
      (fun x : P.DBDHInput => (x.secParam, x.groupParameters,
        P.G₀.encode x.groupParameters x.leftZero,
        P.G₁.encode x.groupParameters x.leftOne,
        P.G₀.encode x.groupParameters x.rightZero))
      P.encDBDHInput
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))) :=
    (P.encDBDHInput_secParam_polyTime ComputableInPolyTime.id').prod
      ((P.encDBDHInput_groupParameters_polyTime ComputableInPolyTime.id').prod
        ((P.encDBDHInput_leftZero_polyTime ComputableInPolyTime.id').prod
          ((P.encDBDHInput_leftOne_polyTime ComputableInPolyTime.id').prod
            (P.encDBDHInput_rightZero_polyTime ComputableInPolyTime.id'))))
  have h := (isPPTOn_watersSimSetup P hℓ hM).preprocess hpre
  exact h

private theorem isPPTOn_watersSimStage2_map (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encWatersSimCaller P))
        (encProd (encProd (encProd encBits (encProd encBits encBits)) encBits) encWatersSimState))
      encBool
      (fun q =>
        (fun out2 =>
          let caller := q.1.2
          let ident := q.2.1.1.1
          let m0 := q.2.1.1.2.1
          let m1 := q.2.1.1.2.2
          let desc := q.1.1.groupParameters
          let fZero := (caller.xH + watersSumXT caller.xT ident +
            (P.G₀.order desc - (caller.kIdx * caller.mMod) % P.G₀.order desc)) %
            P.G₀.order desc == 0
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT q.1.1.secParam caller.mpk (ident, m0) (ident, m1) &&
            !(out2.2.queried.contains ident) && fZero && out2.1) <$>
        (let ct := watersSimChallengeCT P q.1.1.groupParameters
          (P.G₁.encode q.1.1.groupParameters q.1.1.thirdOne)
          (P.GT.encode q.1.1.groupParameters q.1.1.candidateTarget)
          (if bit then q.2.1.1.2.2 else q.2.1.1.2.1) q.1.2.yH q.1.2.yT q.2.1.1.1
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ q.1.2))
          (adv.guess q.1.2.secParam q.2.1.2 ct)).run q.2.2)) :=
  (isPPTOn_watersSimStage2 P hℓ hadv bit).map_with
    (computableInPolyTime_watersSimPost P hd hℓ hisElem)

private theorem isPPTOn_watersSimRest (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encProd P.encDBDHInput (encWatersSimCaller P)) encBool
      (fun q1 => do
        let out1 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ q1.2))
          (adv.choose q1.2.secParam q1.2.mpk)).run ⟨false, []⟩
        (fun out2 =>
          let caller := q1.2
          let ident := out1.1.1.1
          let m0 := out1.1.1.2.1
          let m1 := out1.1.1.2.2
          let desc := q1.1.groupParameters
          let fZero := (caller.xH + watersSumXT caller.xT ident +
            (P.G₀.order desc - (caller.kIdx * caller.mMod) % P.G₀.order desc)) %
            P.G₀.order desc == 0
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT q1.1.secParam caller.mpk (ident, m0) (ident, m1) &&
            !(out2.2.queried.contains ident) && fZero && out2.1) <$>
        (let ct := watersSimChallengeCT P q1.1.groupParameters
          (P.G₁.encode q1.1.groupParameters q1.1.thirdOne)
          (P.GT.encode q1.1.groupParameters q1.1.candidateTarget)
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) q1.2.yH q1.2.yT out1.1.1.1
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ q1.2))
          (adv.guess q1.2.secParam out1.1.2 ct)).run out1.2)) :=
  (isPPTOn_watersSimStage1 P hℓ hadv).bind_with
    (isPPTOn_watersSimStage2_map P hd hℓ hisElem hadv bit)

private theorem isPPT_watersDBDHDistinguisher_bind (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) (bit : Bool) :
    IsPPTOn P.encDBDHInput encBool
      (fun x => do
        let caller ← watersSimSetup P ℓ M_bound x.secParam x.groupParameters
          (P.G₀.encode x.groupParameters x.leftZero)
          (P.G₁.encode x.groupParameters x.leftOne)
          (P.G₀.encode x.groupParameters x.rightZero)
        let out1 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.choose caller.secParam caller.mpk)).run ⟨false, []⟩
        (fun out2 =>
          let ident := out1.1.1.1
          let m0 := out1.1.1.2.1
          let m1 := out1.1.1.2.2
          let desc := x.groupParameters
          let fZero := (caller.xH + watersSumXT caller.xT ident +
            (P.G₀.order desc - (caller.kIdx * caller.mMod) % P.G₀.order desc)) %
            P.G₀.order desc == 0
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT x.secParam caller.mpk (ident, m0) (ident, m1) &&
            !(out2.2.queried.contains ident) && fZero && out2.1) <$>
        (let ct := watersSimChallengeCT P x.groupParameters
          (P.G₁.encode x.groupParameters x.thirdOne)
          (P.GT.encode x.groupParameters x.candidateTarget)
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess caller.secParam out1.1.2 ct)).run out1.2)) :=
  (isPPTOn_watersSimSetupDBDH P hℓ hM).bind_with
    (isPPTOn_watersSimRest P hd hℓ hisElem hadv bit)

private theorem watersSimSetup_secParam (P : PairingGroupFamily) (ℓ M_bound : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (u0 u1 v0 : List Bool) (caller : WatersSimCaller P)
    (hmem : caller ∈ (ProbComp.eval (watersSimSetup P ℓ M_bound n desc u0 u1 v0)).support) :
    caller.secParam = n := by
  simp only [watersSimSetup, watersSimBuild, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  rfl

private theorem isPPT_watersDBDHDistinguisher (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) (bit : Bool) :
    (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit).IsPPT := by
  refine (isPPT_watersDBDHDistinguisher_bind P hd hℓ hM hisElem hadv bit).congr fun x => ?_
  rw [watersDBDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_bind]
  refine PMF.ext fun b => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun caller => ?_
  by_cases hmem : caller ∈ (ProbComp.eval (watersSimSetup P ℓ M_bound x.secParam x.groupParameters
      (P.G₀.encode x.groupParameters x.leftZero)
      (P.G₁.encode x.groupParameters x.leftOne)
      (P.G₀.encode x.groupParameters x.rightZero))).support
  · have hsec := watersSimSetup_secParam P ℓ M_bound x.secParam x.groupParameters _ _ _ caller hmem
    refine congrArg (fun p : PMF Bool => _ * p b) ?_
    rw [hsec, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun out1 => ?_)
    rw [ProbComp.eval_map, ← PMF.bind_pure_comp, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure, Function.comp_def]
  · have hzero : (ProbComp.eval (watersSimSetup P ℓ M_bound x.secParam x.groupParameters
        (P.G₀.encode x.groupParameters x.leftZero)
        (P.G₁.encode x.groupParameters x.leftOne)
        (P.G₀.encode x.groupParameters x.rightZero))) caller = 0 := by
      simpa [PMF.mem_support_iff] using hmem
    rw [hzero, zero_mul, zero_mul]

private theorem eval_dbdhRandom_swap (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun zS : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit n (d n)
        (a • P.G₀.generator (d n)) (a • P.G₁.generator (d n)) (b • P.G₀.generator (d n))
        (c • P.G₁.generator (d n)) (zS • P.GT.generator (d n)))) =
    (ProbComp.eval (watersSimSetup P ℓ M_bound n (d n)
      (P.G₀.encode (d n) (a • P.G₀.generator (d n)))
      (P.G₁.encode (d n) (a • P.G₁.generator (d n)))
      (P.G₀.encode (d n) (b • P.G₀.generator (d n))))).bind fun caller =>
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (watersSimKeyHandler P ℓ caller))
      (adv.choose n caller.mpk)).run ⟨false, []⟩)).bind fun out1 =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun zS =>
      ProbComp.eval (do
        let ct := watersSimChallengeCT P (d n)
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.GT.encode (d n) (zS • P.GT.generator (d n)))
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n out1.1.2 ct)).run out1.2
        let fZero := (caller.xH + watersSumXT caller.xT out1.1.1.1 +
          (P.G₀.order (d n) - (caller.kIdx * caller.mMod) % P.G₀.order (d n))) %
          P.G₀.order (d n) == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (out1.1.1.1, out1.1.1.2.1)
            (out1.1.1.1, out1.1.1.2.2) &&
          !(out2.2.queried.contains out1.1.1.1) && fZero && out2.1) := by
  simp only [watersDBDHDistinguisher, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun caller => ?_)
  rw [PMF.bind_comm]

private theorem eval_dbdhRandom_mask (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (n : ℕ)
    (caller : WatersSimCaller P) (st1 : WatersSimState) (state1 ident m0 m1 : List Bool)
    (c : ZMod (P.G₀.order (d n))) (mWord : List Bool) (mLog : ZMod (P.G₀.order (d n)))
    (hmW : mWord = P.GT.encode (d n) (mLog • P.GT.generator (d n))) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        fun zS : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (do
        let ct := watersSimChallengeCT P (d n)
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.GT.encode (d n) (zS • P.GT.generator (d n)))
          mWord caller.yH caller.yT ident
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n state1 ct)).run st1
        let fZero := (caller.xH + watersSumXT caller.xT ident +
          (P.G₀.order (d n) - (caller.kIdx * caller.mMod) % P.G₀.order (d n))) %
          P.G₀.order (d n) == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) && fZero && out2.1)) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        fun zS : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (do
        let ct := packCT (P.GT.encode (d n) (zS • P.GT.generator (d n)))
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.G₁.smul (d n, (caller.yH + watersSumXT caller.yT ident) % P.G₀.order (d n),
            P.G₁.encode (d n) (c • P.G₁.generator (d n))))
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n state1 ct)).run st1
        let fZero := (caller.xH + watersSumXT caller.xT ident +
          (P.G₀.order (d n) - (caller.kIdx * caller.mMod) % P.G₀.order (d n))) %
          P.G₀.order (d n) == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) && fZero && out2.1)) := by
  have hadd (zS : ZMod (P.G₀.order (d n))) :
      watersSimChallengeCT P (d n) (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
        (P.GT.encode (d n) (zS • P.GT.generator (d n))) mWord caller.yH caller.yT ident =
      packCT (P.GT.encode (d n) ((mLog + zS) • P.GT.generator (d n)))
        (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
        (P.G₁.smul (d n, (caller.yH + watersSumXT caller.yT ident) % P.G₀.order (d n),
          P.G₁.encode (d n) (c • P.G₁.generator (d n)))) := by
    simp only [watersSimChallengeCT, hmW, P.GT.add_encode, add_smul]
  simp_rw [hadd]
  exact _root_.Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft mLog)
    fun u : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (do
        let ct := packCT (P.GT.encode (d n) (u • P.GT.generator (d n)))
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.G₁.smul (d n, (caller.yH + watersSumXT caller.yT ident) % P.G₀.order (d n),
            P.G₁.encode (d n) (c • P.G₁.generator (d n))))
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n state1 ct)).run st1
        let fZero := (caller.xH + watersSumXT caller.xT ident +
          (P.G₀.order (d n) - (caller.kIdx * caller.mMod) % P.G₀.order (d n))) %
          P.G₀.order (d n) == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) && fZero && out2.1)

private theorem dbdhRandomGame_watersDBDHDistinguisher_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    (adv : IBEAdversaryOf (List Bool)) (n : ℕ) :
    P.dbdhRandomGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n =
      P.dbdhRandomGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n := by
  let dn := d n
  simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup, eval_dbdhRandomExperiment,
    PMF.pure_bind]
  congr 1 with a : 1
  congr 1 with b : 1
  congr 1 with c : 1
  rw [eval_dbdhRandom_swap, eval_dbdhRandom_swap]
  congr 1 with caller : 1
  congr 1 with out1 : 1
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
  by_cases hvalid :
      watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) = true
  · have hv' := hvalid
    simp only [watersValidEncoded, Bool.and_eq_true] at hv'
    obtain ⟨m0G, hm0⟩ := hisElem_sound dn m0 hv'.1.2
    obtain ⟨m1G, hm1⟩ := hisElem_sound dn m1 hv'.2
    obtain ⟨m0Log, rfl⟩ := P.GT.toFamily.smul_generator_surjective dn m0G
    obtain ⟨m1Log, rfl⟩ := P.GT.toFamily.smul_generator_surjective dn m1G
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (eval_dbdhRandom_mask P d ℓ isElemT adv n caller st1 state1 ident m0 m1 c m0 m0Log
      hm0).trans (eval_dbdhRandom_mask P d ℓ isElemT adv n caller st1 state1 ident m0 m1 c m1
      m1Log hm1).symm
  · have hvf : watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hvf, Bool.and_false, Bool.false_and, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]

/-! ### Part 3A: Closeness, uniform-exponent games, and trace coupling -/

private theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  exact List.length_replicate

private theorem length_encList_bits_le (xs : List (List Bool)) (B : ℕ)
    (hB : ∀ x ∈ xs, x.length ≤ B) :
    (encList encBits xs).length ≤ xs.length * (2 * B + 3) := by
  induction xs with
  | nil => simp only [encList_nil, List.length_nil, zero_mul, le_refl]
  | cons x xs ih =>
    have hx : x.length ≤ B := hB x (by simp only [List.mem_cons, true_or])
    have hxs := ih fun y hy => hB y (by simp only [List.mem_cons, hy, or_true])
    simp only [encList_cons, List.length_append, length_delimit, encBits_apply, List.length_cons]
    nlinarith

private theorem poly_monomial_bound (f : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ C D, ∀ n, f n ≤ C * (n + 1) ^ D := by
  obtain ⟨C, D, hle⟩ := hf.polyBounded_length.exists_le
  refine ⟨C, D, fun n => ?_⟩
  have hn := hle n
  simpa only [length_encUnary_eq] using hn

private theorem desc_length_bound {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ∃ C D, ∀ n, (P.G₀.encDesc (d n)).length ≤ C * (n + 1) ^ D := by
  obtain ⟨C, D, hle⟩ := hd.polyBounded_length.exists_le
  refine ⟨C, D, fun n => ?_⟩
  have hn := hle n
  simpa only [length_encUnary_eq] using hn

private theorem polynomiallyBounded_monomial (C D : ℕ) :
    PolynomiallyBounded (fun n => C * (n + 1) ^ D) := by
  refine ⟨D + 1, Filter.eventually_atTop.mpr ⟨max 2 (C * 2 ^ D), fun n hn => ?_⟩⟩
  have h2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hc : C * 2 ^ D ≤ n := (le_max_right _ _).trans hn
  have hadd : n + 1 ≤ 2 * n := by omega
  calc C * (n + 1) ^ D ≤ C * (2 * n) ^ D :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hadd D)
    _ = (C * 2 ^ D) * n ^ D := by rw [mul_pow]; ring
    _ ≤ n * n ^ D := Nat.mul_le_mul_right _ hc
    _ = n ^ (D + 1) := by ring

private theorem computableInPolyTime_monomial (C D : ℕ) :
    ComputableInPolyTime (fun n => C * (n + 1) ^ D) encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C)
    ((ComputableInPolyTime.unary_pow D).comp
      (ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 1)))

private theorem encode_cap_monomial (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ∃ C D, ∀ n,
      elemLenCap P.G₀ (d n) ≤ C * (n + 1) ^ D ∧
      elemLenCap P.G₁.toFamily (d n) ≤ C * (n + 1) ^ D ∧
      elemLenCap P.GT.toFamily (d n) ≤ C * (n + 1) ^ D := by
  obtain ⟨cD, dD, hdesc⟩ := desc_length_bound hd
  let k0 := elemLenCoeff P.G₀
  let k1 := elemLenCoeff P.G₁.toFamily
  let kT := elemLenCoeff P.GT.toFamily
  let eMax := max k0.2 (max k1.2 kT.2)
  let c0 := max (cD + 1) 1
  refine ⟨max k0.1 (max k1.1 kT.1) * c0 ^ eMax, dD * eMax, fun n => ?_⟩
  have hbase (F : PrimeOrderGroupFamily) (df : F.Desc)
      (hk1 : (elemLenCoeff F).1 ≤ max k0.1 (max k1.1 kT.1))
      (hk2 : (elemLenCoeff F).2 ≤ eMax)
      (hfd : (F.encDesc df).length = (P.G₀.encDesc (d n)).length) :
      elemLenCap F df ≤ max k0.1 (max k1.1 kT.1) * c0 ^ eMax * (n + 1) ^ (dD * eMax) := by
    have h1 : (F.encDesc df).length + 1 ≤ c0 * (n + 1) ^ dD := by
      rw [hfd]
      have hdn := hdesc n
      have hpow : 1 ≤ (n + 1) ^ dD := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc (P.G₀.encDesc (d n)).length + 1 ≤ cD * (n + 1) ^ dD + 1 := Nat.add_le_add_right hdn 1
        _ ≤ (cD + 1) * (n + 1) ^ dD := by rw [add_mul, one_mul]; exact Nat.add_le_add_left hpow _
        _ ≤ c0 * (n + 1) ^ dD := Nat.mul_le_mul_right _ (le_max_left _ _)
    calc elemLenCap F df
        = (elemLenCoeff F).1 * ((F.encDesc df).length + 1) ^ (elemLenCoeff F).2 := rfl
      _ ≤ (elemLenCoeff F).1 * (c0 * (n + 1) ^ dD) ^ (elemLenCoeff F).2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ ≤ (elemLenCoeff F).1 * (c0 * (n + 1) ^ dD) ^ eMax :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
            (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
              (Nat.pow_pos (Nat.succ_pos n))) hk2)
      _ ≤ max k0.1 (max k1.1 kT.1) * (c0 * (n + 1) ^ dD) ^ eMax := Nat.mul_le_mul_right _ hk1
      _ = max k0.1 (max k1.1 kT.1) * c0 ^ eMax * (n + 1) ^ (dD * eMax) := by
          rw [mul_pow, ← pow_mul]; ring
  refine ⟨hbase P.G₀ (d n) (le_max_left _ _) (le_max_left _ _) rfl,
    hbase P.G₁.toFamily (d n) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) rfl,
    hbase P.GT.toFamily (d n) ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) rfl⟩

private theorem length_packMPK_le_of_caps {g1 g2 : List Bool} {u0 u1 : List (List Bool)}
    {B L : ℕ} (hg1 : g1.length ≤ B) (hg2 : g2.length ≤ B)
    (hu0len : u0.length ≤ L) (hu1len : u1.length ≤ L)
    (hu0 : ∀ x ∈ u0, x.length ≤ B) (hu1 : ∀ x ∈ u1, x.length ≤ B) :
    (packMPK g1 g2 u0 u1).length ≤ 4 * B + 3 * L * (2 * B + 3) + 12 := by
  have hl0 : (encList encBits u0).length ≤ L * (2 * B + 3) :=
    (length_encList_bits_le u0 B hu0).trans (Nat.mul_le_mul_right _ hu0len)
  have hl1 : (encList encBits u1).length ≤ L * (2 * B + 3) :=
    (length_encList_bits_le u1 B hu1).trans (Nat.mul_le_mul_right _ hu1len)
  have hl2 : 2 * g1.length + 1 + (2 * g2.length + 1 + (2 * (encList encBits u0).length + 1 +
      (encList encBits u1).length)) ≤ 4 * B + 3 * (L * (2 * B + 3)) + 12 := by omega
  calc (packMPK g1 g2 u0 u1).length
      ≤ 4 * B + 3 * (L * (2 * B + 3)) + 12 := by
        simpa only [packMPK, length_encProd, encBits_apply] using hl2
    _ = 4 * B + 3 * L * (2 * B + 3) + 12 := by ring

private theorem length_packCT_le_of_caps {c0 c1 c2 : List Bool} {B : ℕ}
    (hc0 : c0.length ≤ B) (hc1 : c1.length ≤ B) (hc2 : c2.length ≤ B) :
    (packCT c0 c1 c2).length ≤ 6 * B + 8 := by
  simp only [packCT, length_encProd, encBits_apply]
  omega

private structure WatersAdvBounds (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : IBEAdversaryOf (List Bool)) where
  B_cap : ℕ → ℕ
  B_mpk : ℕ → ℕ
  B_ct : ℕ → ℕ
  L_state : ℕ → ℕ
  Q_choose : ℕ → ℕ
  Q_guess : ℕ → ℕ
  hB_cap_cpt : ComputableInPolyTime B_cap encUnary encUnary
  hB_mpk_cpt : ComputableInPolyTime B_mpk encUnary encUnary
  hB_ct_cpt : ComputableInPolyTime B_ct encUnary encUnary
  hL_state_cpt : ComputableInPolyTime L_state encUnary encUnary
  hQ_choose_cpt : ComputableInPolyTime Q_choose encUnary encUnary
  hQ_guess_cpt : ComputableInPolyTime Q_guess encUnary encUnary
  hB_cap_poly : PolynomiallyBounded B_cap
  hB_mpk_poly : PolynomiallyBounded B_mpk
  hB_ct_poly : PolynomiallyBounded B_ct
  hQ_choose_poly : PolynomiallyBounded Q_choose
  hQ_guess_poly : PolynomiallyBounded Q_guess
  cap_g0 : ∀ n, elemLenCap P.G₀ (d n) ≤ B_cap n
  cap_g1 : ∀ n, elemLenCap P.G₁.toFamily (d n) ≤ B_cap n
  cap_gt : ∀ n, elemLenCap P.GT.toFamily (d n) ≤ B_cap n
  mpk_bound : ∀ n {g1 g2 u0 u1},
    g1.length ≤ B_cap n → g2.length ≤ B_cap n →
    u0.length ≤ ℓ n + 1 → u1.length ≤ ℓ n + 1 →
    (∀ x ∈ u0, x.length ≤ B_cap n) → (∀ x ∈ u1, x.length ≤ B_cap n) →
    (packMPK g1 g2 u0 u1).length ≤ B_mpk n
  ct_bound : ∀ n {c0 c1 c2},
    c0.length ≤ B_cap n → c1.length ≤ B_cap n → c2.length ≤ B_cap n →
    (packCT c0 c1 c2).length ≤ B_ct n
  choose_q : ∀ n mpk, mpk.length ≤ B_mpk n →
    ProbOracleComp.IsQueryBounded (adv.choose n mpk) (Q_choose n)
  choose_state : ∀ n mpk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : (List Bool × List Bool × List Bool) × List Bool),
    mpk.length ≤ B_mpk n →
    (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
    res.2.length ≤ L_state n
  guess_q : ∀ n state ct, state.length ≤ L_state n → ct.length ≤ B_ct n →
    ProbOracleComp.IsQueryBounded (adv.guess n state ct) (Q_guess n)

private theorem watersAdv_chooseInput_bound {cm dm n : ℕ} {mpk : List Bool}
    (hm : mpk.length ≤ cm * (n + 1) ^ dm) :
    n + mpk.length + 2 ≤ (2 * (cm + 1) + 4) * (n + 1) ^ max dm 1 ∧
      (encProd encUnary encBits (n, mpk)).length + 1 ≤
        (2 * (cm + 1) + 4) * (n + 1) ^ max dm 1 := by
  have hpow1 : n + 1 ≤ (n + 1) ^ max dm 1 := Nat.le_self_pow (by omega) (n + 1)
  have hpowM : (n + 1) ^ dm ≤ (n + 1) ^ max dm 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hbase : 1 ≤ (n + 1) ^ max dm 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h2n : n + mpk.length + 2 ≤ (encProd encUnary encBits (n, mpk)).length + 1 := by
    simp only [length_encProd, length_encUnary_eq, encBits_apply]
    omega
  have henc : (encProd encUnary encBits (n, mpk)).length + 1 ≤
      (2 * (cm + 1) + 4) * (n + 1) ^ max dm 1 := by
    have hprod : (encProd encUnary encBits (n, mpk)).length + 1 ≤
        2 * (n + 1) + cm * (n + 1) ^ dm + 2 := by
      simp only [length_encProd, length_encUnary_eq, encBits_apply]
      omega
    have hcm : cm * (n + 1) ^ dm ≤ cm * (n + 1) ^ max dm 1 := Nat.mul_le_mul_left _ hpowM
    have hconst : 2 ≤ 2 * (n + 1) ^ max dm 1 := by omega
    calc (encProd encUnary encBits (n, mpk)).length + 1
        ≤ 2 * (n + 1) + cm * (n + 1) ^ dm + 2 := hprod
      _ ≤ 2 * (n + 1) ^ max dm 1 + cm * (n + 1) ^ max dm 1 + 2 * (n + 1) ^ max dm 1 := by omega
      _ ≤ (2 * (cm + 1) + 4) * (n + 1) ^ max dm 1 := by ring_nf; omega
  exact ⟨h2n.trans henc, henc⟩

private theorem watersAdv_packMPK_bound {ℓ : ℕ → ℕ} {cC dC cL dL n : ℕ}
    (hℓ : ℓ n ≤ cL * (n + 1) ^ dL) {g1 g2 : List Bool} {u0 u1 : List (List Bool)}
    (hg1 : g1.length ≤ cC * (n + 1) ^ dC) (hg2 : g2.length ≤ cC * (n + 1) ^ dC)
    (hu0l : u0.length ≤ ℓ n + 1) (hu1l : u1.length ≤ ℓ n + 1)
    (hu0 : ∀ x ∈ u0, x.length ≤ cC * (n + 1) ^ dC)
    (hu1 : ∀ x ∈ u1, x.length ≤ cC * (n + 1) ^ dC) :
    (packMPK g1 g2 u0 u1).length ≤
      (4 * cC + 3 * (cL + 1) * (2 * cC + 3) + 12) * (n + 1) ^ (dL + dC) := by
  have hpowL : 1 ≤ (n + 1) ^ dL := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hL : ℓ n + 1 ≤ (cL + 1) * (n + 1) ^ dL := by
    calc ℓ n + 1 ≤ cL * (n + 1) ^ dL + 1 := Nat.add_le_add_right hℓ 1
      _ ≤ (cL + 1) * (n + 1) ^ dL := by rw [add_mul, one_mul]; exact Nat.add_le_add_left hpowL _
  have h1 := length_packMPK_le_of_caps hg1 hg2 (hu0l.trans hL) (hu1l.trans hL) hu0 hu1
  have hpowC : 1 ≤ (n + 1) ^ dC := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpowM : 1 ≤ (n + 1) ^ (dL + dC) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpow1 : (n + 1) ^ dC ≤ (n + 1) ^ (dL + dC) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left _ _)
  have h2 : 2 * (cC * (n + 1) ^ dC) + 3 ≤ (2 * cC + 3) * (n + 1) ^ dC := by nlinarith
  have hprod : (n + 1) ^ dL * (n + 1) ^ dC = (n + 1) ^ (dL + dC) := by rw [← pow_add]
  have hmid : 3 * ((cL + 1) * (n + 1) ^ dL) * (2 * (cC * (n + 1) ^ dC) + 3) ≤
      3 * (cL + 1) * (2 * cC + 3) * (n + 1) ^ (dL + dC) := by
    calc 3 * ((cL + 1) * (n + 1) ^ dL) * (2 * (cC * (n + 1) ^ dC) + 3)
        ≤ 3 * ((cL + 1) * (n + 1) ^ dL) * ((2 * cC + 3) * (n + 1) ^ dC) :=
          Nat.mul_le_mul_left _ h2
      _ = 3 * (cL + 1) * (2 * cC + 3) * ((n + 1) ^ dL * (n + 1) ^ dC) := by ring
      _ = 3 * (cL + 1) * (2 * cC + 3) * (n + 1) ^ (dL + dC) := by rw [hprod]
  calc (packMPK g1 g2 u0 u1).length
      ≤ 4 * (cC * (n + 1) ^ dC) +
          3 * ((cL + 1) * (n + 1) ^ dL) * (2 * (cC * (n + 1) ^ dC) + 3) + 12 := h1
    _ ≤ 4 * cC * (n + 1) ^ (dL + dC) +
          3 * (cL + 1) * (2 * cC + 3) * (n + 1) ^ (dL + dC) + 12 * (n + 1) ^ (dL + dC) := by
        have h4 : 4 * (cC * (n + 1) ^ dC) ≤ 4 * cC * (n + 1) ^ (dL + dC) := by nlinarith
        have h12 : 12 ≤ 12 * (n + 1) ^ (dL + dC) := by nlinarith
        exact Nat.add_le_add (Nat.add_le_add h4 hmid) h12
    _ = (4 * cC + 3 * (cL + 1) * (2 * cC + 3) + 12) * (n + 1) ^ (dL + dC) := by ring

private theorem watersAdv_guessIn_bound {cS cC dS dC n : ℕ} {state ct : List Bool}
    (hs : state.length ≤ cS * (n + 1) ^ dS) (hct : ct.length ≤ (6 * cC + 8) * (n + 1) ^ dC) :
    (encGuessInput (n, state, ct)).length + 1 ≤
      (2 * (cS + 1) + 2 * (6 * cC + 8) + 8) * (n + 1) ^ max dS (max dC 1) := by
  let d2 := max dS (max dC 1)
  have h1 : 1 ≤ (n + 1) ^ d2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn : n + 1 ≤ (n + 1) ^ d2 := Nat.le_self_pow (by omega) (n + 1)
  have hs' : state.length ≤ cS * (n + 1) ^ d2 :=
    hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
  have hct' : ct.length ≤ (6 * cC + 8) * (n + 1) ^ d2 :=
    hct.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
      ((le_max_left _ _).trans (le_max_right _ _))))
  simp only [encGuessInput, length_encProd, length_encUnary_eq, encBits_apply]
  nlinarith

private theorem watersAdvBounds_exists (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : IBEAdversaryOf (List Bool)} (hadv : adv.IsPPT encBits) :
    Nonempty (WatersAdvBounds P d ℓ adv) := by
  obtain ⟨cC, dC, hcap⟩ := encode_cap_monomial P hd
  obtain ⟨cL, dL, hℓb⟩ := poly_monomial_bound ℓ hℓ
  let cm := 4 * cC + 3 * (cL + 1) * (2 * cC + 3) + 12
  let dm := dL + dC
  obtain ⟨cq1, dq1, hq1⟩ := hadv.choose.query_bounds
  obtain ⟨cs1, ds1, hs1⟩ := hadv.choose.length_le
  obtain ⟨cq2, dq2, hq2⟩ := hadv.guess.query_bounds
  let kc1 := 2 * (cm + 1) + 4
  let d1 := max dm 1
  let d2 := max (d1 * ds1) (max dC 1)
  let kc2 := 2 * (cs1 * kc1 ^ ds1 + 1) + 2 * (6 * cC + 8) + 8
  refine ⟨⟨fun n => cC * (n + 1) ^ dC, fun n => cm * (n + 1) ^ dm,
    fun n => (6 * cC + 8) * (n + 1) ^ dC, fun n => (cs1 * kc1 ^ ds1) * (n + 1) ^ (d1 * ds1),
    fun n => (cq1 * kc1 ^ dq1) * (n + 1) ^ (d1 * dq1),
    fun n => (cq2 * kc2 ^ dq2) * (n + 1) ^ (d2 * dq2),
    computableInPolyTime_monomial _ _, computableInPolyTime_monomial _ _,
    computableInPolyTime_monomial _ _, computableInPolyTime_monomial _ _,
    computableInPolyTime_monomial _ _, computableInPolyTime_monomial _ _,
    polynomiallyBounded_monomial _ _, polynomiallyBounded_monomial _ _,
    polynomiallyBounded_monomial _ _, polynomiallyBounded_monomial _ _,
    polynomiallyBounded_monomial _ _,
    fun n => (hcap n).1, fun n => (hcap n).2.1, fun n => (hcap n).2.2,
    fun n _ _ _ _ hg1 hg2 hu0l hu1l hu0 hu1 =>
      watersAdv_packMPK_bound (hℓb n) hg1 hg2 hu0l hu1l hu0 hu1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro n c0 c1 c2 hc0 hc1 hc2
    have hpow : 1 ≤ (n + 1) ^ dC := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have h1 := length_packCT_le_of_caps hc0 hc1 hc2
    nlinarith
  · intro n mpk hm
    have hbd : cq1 * (n + mpk.length + 2) ^ dq1 ≤ (cq1 * kc1 ^ dq1) * (n + 1) ^ (d1 * dq1) := by
      calc cq1 * (n + mpk.length + 2) ^ dq1
          ≤ cq1 * (kc1 * (n + 1) ^ d1) ^ dq1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (watersAdv_chooseInput_bound hm).1 dq1)
        _ = (cq1 * kc1 ^ dq1) * (n + 1) ^ (d1 * dq1) := by rw [mul_pow, ← pow_mul]; ring
    exact (hq1 n mpk).1.mono hbd
  · intro n mpk State oracle s s' res hm hmem
    have hres := hs1 (n, mpk) State oracle s s' res hmem
    have hlen : res.2.length ≤ (encIBEChoice encBits res).length := by
      simp only [encIBEChoice, length_encProd, encBits_apply]
      omega
    have henc := (watersAdv_chooseInput_bound hm).2
    have hbd : cs1 * ((encProd encUnary encBits (n, mpk)).length + 1) ^ ds1 ≤
        (cs1 * kc1 ^ ds1) * (n + 1) ^ (d1 * ds1) := by
      calc cs1 * ((encProd encUnary encBits (n, mpk)).length + 1) ^ ds1
          ≤ cs1 * (kc1 * (n + 1) ^ d1) ^ ds1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left henc ds1)
        _ = (cs1 * kc1 ^ ds1) * (n + 1) ^ (d1 * ds1) := by rw [mul_pow, ← pow_mul]; ring
    exact hlen.trans (hres.trans hbd)
  · intro n state ct hs hct
    have hbd : cq2 * ((encGuessInput (n, state, ct)).length + 1) ^ dq2 ≤
        (cq2 * kc2 ^ dq2) * (n + 1) ^ (d2 * dq2) := by
      calc cq2 * ((encGuessInput (n, state, ct)).length + 1) ^ dq2
          ≤ cq2 * (kc2 * (n + 1) ^ d2) ^ dq2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (watersAdv_guessIn_bound hs hct) dq2)
        _ = (cq2 * kc2 ^ dq2) * (n + 1) ^ (d2 * dq2) := by rw [mul_pow, ← pow_mul]; ring
    exact (hq2 (n, state, ct)).1.mono hbd

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← PMF.tsum_coe μ, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simp only [Set.indicator_of_notMem hx, zero_le]

private theorem game_succProb_eq_toOuterMeasure (g : Game) :
    (g.succProbability : ℝ) = (g.toOuterMeasure {true}).toReal := by
  have htop : g true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one g true)
  have hmeas : g.toOuterMeasure {true} = g true := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [Fintype.sum_bool, Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff, Bool.false_eq_true,
        not_false_eq_true] : (false : Bool) ∉ ({true} : Set Bool)), add_zero]
  rw [hmeas]
  rfl

private theorem closeTo_map_of_advantage_le {α β : Type} (μ : PMF α) (ν : PMF β)
    (f : α → β) {ε : ℝ≥0}
    (hadv : ∀ k : β → Game, Game.advantage (μ.bind fun a => k (f a)) (ν.bind k) ≤ ε) :
    CloseTo (μ.map f) ν (ε : ℝ≥0∞) := by
  intro event
  classical
  let k : β → Game := fun x => PMF.pure (decide (x ∈ event))
  have hdiff : |((μ.bind fun a => k (f a)) true).toReal - ((ν.bind k) true).toReal| ≤
      (ε : ℝ) := by
    have h1 := hadv k
    rw [← NNReal.coe_le_coe, Game.coe_advantage] at h1
    exact h1
  have hmeas (η : PMF β) : ((η.bind k) true).toReal = (η.toOuterMeasure event).toReal := by
    rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
    congr 1
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ event
    · rw [Set.indicator_of_mem hx, show k x true = 1 from by simp [k, hx], mul_one]
    · rw [Set.indicator_of_notMem hx, show k x true = 0 from by simp [k, hx], mul_zero]
  have hmap : (μ.map f).bind k = μ.bind fun a => k (f a) := by
    simp only [PMF.bind_map, Function.comp_def]
  rw [← hmap, hmeas, hmeas] at hdiff
  have hle : ((μ.map f).toOuterMeasure event).toReal ≤
      (ν.toOuterMeasure event).toReal + (ε : ℝ) := by linarith [(abs_le.mp hdiff).2]
  have hofReal := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ _),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
    ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ _)] at hofReal
  simpa only [ENNReal.ofReal_coe_nnreal] using hofReal

private theorem closeTo_map_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo ((F.sampleExp n d).eval.map (↑· : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_map_of_advantage_le _ _ _ fun k => F.advantage_bind_sampleExp_le n d k

private theorem closeTo_iid_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (len : ℕ) :
    CloseTo
      (PMF.map (fun (f : Fin len → ℕ) (i : Fin len) => (f i : ZMod (F.order d)))
        (PMF.iid (F.sampleExp n d).eval len))
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) len)
      (((len : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_map_of_advantage_le _ _ _ fun k => F.advantage_bind_iid_sampleExp_le n d len k

private theorem game_advantage_le_of_closeTo (g1 g2 : Game) {ε : ℝ≥0}
    (h : CloseTo g1 g2 (ε : ℝ≥0∞)) : g1.advantage g2 ≤ ε := by
  have h' : CloseTo g1 g2 (ENNReal.ofReal (ε : ℝ)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using h
  have hreal := CloseTo.abs_toReal_sub_le (NNReal.coe_nonneg ε) h' {true}
  rw [← NNReal.coe_le_coe, Game.coe_advantage, game_succProb_eq_toOuterMeasure,
    game_succProb_eq_toOuterMeasure]
  exact hreal

private theorem eval_ite {α : Type} (p : Prop) [Decidable p] (a b : ProbComp α) :
    (if p then a else b).eval = if p then a.eval else b.eval := by
  split_ifs <;> rfl

private theorem eval_run_interpret_sumHandler {S α : Type}
    (h : Unit × List Bool → StateT S ProbComp (List Bool))
    (prog : WordOracleComp Unit α) (s : S) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h) prog).run s).eval =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (fun req st => (h req st).eval)) prog).run s := by
  refine OracleComp.induction
    (motive := fun p => ∀ st : S,
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h) p).run st).eval =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
          (fun req st' => (h req st').eval)) p).run st)
    (fun _ st => by simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]; rfl)
    (fun q cont ih st => ?_) prog s
  change ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h)
      (OracleComp.query q >>= cont)).run st).eval =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (fun req st' => (h req st').eval))
      (OracleComp.query q >>= cont)).run st
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, ProbComp.eval_bind,
    OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  congr 1
  · cases q with
    | inl m =>
      simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin]
    | inr qry => simp only
  · funext y; exact ih y.1 y.2

private theorem closeTo_interpret_sumHandler {S α : Type}
    (h1 h2 : Unit × List Bool → StateT S PMF (List Bool)) {ε : ℝ≥0}
    (hstep : ∀ req st, CloseTo ((h1 req).run st) ((h2 req).run st) (ε : ℝ≥0∞))
    {prog : WordOracleComp Unit α} {Q : ℕ} (hq : ProbOracleComp.IsQueryBounded prog Q)
    (s0 : S) :
    CloseTo
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) h1)
        prog).run s0)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) h2)
        prog).run s0)
      ((((Q : ℝ≥0) * ε : ℝ≥0) : ℝ≥0∞)) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ => 0) (fun _ => 1))
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) h1)
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) h2)
    PMF.pure (ε : ℝ≥0∞) ?_ prog hq s0
  · simp only [PMF.map, PMF.pure_bind, Function.comp_def, Prod.mk.eta, PMF.bind_pure] at hsim
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hsim
  · intro q s
    cases q with
    | inl finN =>
      simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, PMF.map, PMF.pure_bind,
        Function.comp_def, Prod.mk.eta, PMF.bind_pure]
      exact CloseTo.refl _
    | inr qry =>
      simp only [Sum.elim_inr, Nat.cast_one, one_mul, PMF.map, PMF.pure_bind,
        Function.comp_def, Prod.mk.eta, PMF.bind_pure]
      exact hstep qry s

private def watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ZMod (P.G₀.order dn)) (zT : Fin len → ZMod (P.G₀.order dn)) :
    List Bool × List Bool :=
  let g1Pub := P.G₁.encode dn (a • P.G₁.generator dn)
  let g2Pub := P.G₀.encode dn (b • P.G₀.generator dn)
  let mskElem := P.G₀.encode dn ((a * b) • P.G₀.generator dn)
  let uZero := P.G₀.encode dn (zH • P.G₀.generator dn) ::
    List.ofFn fun i => P.G₀.encode dn (zT i • P.G₀.generator dn)
  let uOne := P.G₁.encode dn (zH • P.G₁.generator dn) ::
    List.ofFn fun i => P.G₁.encode dn (zT i • P.G₁.generator dn)
  (packMPK g1Pub g2Pub uZero uOne, packMSK mskElem uZero)

private theorem watersSetupDet_of_nat (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ℕ) (zT : Fin len → ℕ) :
    (let g0Word := P.G₀.encode dn (P.G₀.generator dn)
     let g1Word := P.G₁.encode dn (P.G₁.generator dn)
     let zAll := zH :: List.ofFn zT
     (packMPK (P.G₁.smul (dn, a, g1Word)) (P.G₀.smul (dn, b, g0Word))
       (zAll.map fun z => P.G₀.smul (dn, z, g0Word))
       (zAll.map fun z => P.G₁.smul (dn, z, g1Word)),
      packMSK (P.G₀.smul (dn, a * b, g0Word))
       (zAll.map fun z => P.G₀.smul (dn, z, g0Word)))) =
      watersSetupDet P dn len a b zH (fun i => zT i) := by
  simp only [watersSetupDet, List.map_cons, List.map_ofFn, Function.comp_def,
    P.G₀.smul_encode, P.G₁.smul_encode, Nat.cast_mul]

private noncomputable def watersSetupUnif (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len : ℕ) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun zH =>
        (PMF.uniformOfFintype (Fin len → ZMod (P.G₀.order dn))).map fun zT =>
          watersSetupDet P dn len a b zH zT

private noncomputable def watersKeyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) (r : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hZero := watersHashWord P.G₀ dn (mskUZero msk) ident
    let d1 := P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r.val, hZero))
    let d2 := P.G₀.smul (dn, r.val, P.G₀.encode dn (P.G₀.generator dn))
    packSK d1 d2
  else []

private theorem watersKeyGenDet_of_nat (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ZMod (P.G₀.order dn)) (zT : Fin len → ZMod (P.G₀.order dn))
    (ident : List Bool) (r : ℕ) :
    have msk := (watersSetupDet P dn len a b zH zT).2
    (if ident.length == len then
      packSK (P.G₀.add (dn, mskSecretWord msk,
        P.G₀.smul (dn, r, watersHashWord P.G₀ dn (mskUZero msk) ident)))
        (P.G₀.smul (dn, r, P.G₀.encode dn (P.G₀.generator dn)))
    else []) = watersKeyGenDet P dn len msk ident r := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro msk
  dsimp only [watersKeyGenDet]
  by_cases hc : ident.length = len
  · have hhash : watersHashWord P.G₀ dn (mskUZero msk) ident =
        P.G₀.encode dn (watersTypedHash (zH • P.G₀.generator dn)
          (List.ofFn fun i => zT i • P.G₀.generator dn) ident) := by
      dsimp only [msk, watersSetupDet]
      rw [mskUZero_packMSK, show (List.ofFn fun i => P.G₀.encode dn (zT i • P.G₀.generator dn)) =
          List.map (P.G₀.encode dn) (List.ofFn fun i => zT i • P.G₀.generator dn) from
        (List.map_ofFn).symm, ← List.map_cons, watersHashWord_encode]
    simp only [hc, beq_self_eq_true, ↓reduceIte, hhash, P.G₀.smul_encode, ZMod.natCast_zmod_val]
  · simp only [hc, beq_iff_eq, ↓reduceIte]

private noncomputable def watersKeyGenUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersKeyGenDet P dn len msk ident)
  else PMF.pure []

private noncomputable def watersEncryptDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) (t : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hOne := watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c0 := P.GT.add (dn, mWord, P.GT.smul (dn, t.val, pairGT))
    let c1 := P.G₁.smul (dn, t.val, P.G₁.encode dn (P.G₁.generator dn))
    let c2 := P.G₁.smul (dn, t.val, hOne)
    packCT c0 c1 c2
  else []

private theorem watersEncryptDet_of_nat (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ZMod (P.G₀.order dn)) (zT : Fin len → ZMod (P.G₀.order dn))
    (ident mWord : List Bool) (t : ℕ) :
    have mpk := (watersSetupDet P dn len a b zH zT).1
    (if ident.length == len then
      packCT (P.GT.add (dn, mWord, P.GT.smul (dn, t,
        P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk))))
        (P.G₁.smul (dn, t, P.G₁.encode dn (P.G₁.generator dn)))
        (P.G₁.smul (dn, t, watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident))
    else []) = watersEncryptDet P dn len mpk ident mWord t := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro mpk
  dsimp only [watersEncryptDet]
  by_cases hc : ident.length = len
  · have hpair : P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk) =
        P.GT.encode dn (P.pair dn (b • P.G₀.generator dn) (a • P.G₁.generator dn)) := by
      dsimp only [mpk, watersSetupDet]
      rw [mpkG2Zero_packMPK, mpkG1One_packMPK]
      exact P.pairEncoded_encode dn _ _
    have hhash : watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident =
        P.G₁.encode dn (watersTypedHash (zH • P.G₁.generator dn)
          (List.ofFn fun i => zT i • P.G₁.generator dn) ident) := by
      dsimp only [mpk, watersSetupDet]
      rw [mpkUOne_packMPK,
        show (List.ofFn fun i => P.G₁.encode dn (zT i • P.G₁.generator dn)) =
          List.map (P.G₁.encode dn) (List.ofFn fun i => zT i • P.G₁.generator dn) from
        (List.map_ofFn).symm, ← List.map_cons, watersHashWord_encode]
    simp only [hc, beq_self_eq_true, ↓reduceIte, hpair, hhash, P.GT.smul_encode,
      P.G₁.smul_encode, ZMod.natCast_zmod_val]
  · simp only [hc, beq_iff_eq, ↓reduceIte]

private noncomputable def watersEncryptUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersEncryptDet P dn len mpk ident mWord)
  else PMF.pure []

private theorem iid_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) :
    PMF.iid (PMF.uniformOfFintype α) m = PMF.uniformOfFintype (Fin m → α) := by
  ext f
  simp only [PMF.iid_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, ENNReal.inv_pow, Nat.cast_pow]

private theorem closeTo_watersSetup_unif (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) :
    CloseTo (ProbComp.eval (watersSetup P d ℓ n)) (watersSetupUnif P (d n) (ℓ n))
      ((((3 + ℓ n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let dn := d n
  let q := P.G₀.order dn
  have _ : NeZero q := ⟨(P.G₀.prime_order dn).ne_zero⟩
  let s1 := (P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)
  let sL := PMF.map (fun (f : Fin (ℓ n) → ℕ) i => (f i : ZMod q))
    (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n))
  let u1 := PMF.uniformOfFintype (ZMod q)
  let uL := PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)
  have hsL (f : (Fin (ℓ n) → ZMod q) → List Bool × List Bool) :
      sL.map f = (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun zT =>
        PMF.pure (f fun i => (zT i : ZMod q)) := by
    rw [PMF.map, PMF.bind_map]
    rfl
  have h1 : ProbComp.eval (watersSetup P d ℓ n) =
      s1.bind fun a => s1.bind fun b => s1.bind fun zH =>
        sL.map fun zT => watersSetupDet P dn (ℓ n) a b zH zT := by
    dsimp only [watersSetup, s1]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid,
      PMF.bind_map, Function.comp_def, hsL]
    congr 1 with a : 1
    congr 1 with b : 1
    congr 1 with zH : 1
    congr 1 with zT : 1
    exact congrArg PMF.pure (watersSetupDet_of_nat P dn (ℓ n) a b zH zT)
  have h2 : watersSetupUnif P dn (ℓ n) =
      u1.bind fun a => u1.bind fun b => u1.bind fun zH =>
        uL.map fun zT => watersSetupDet P dn (ℓ n) a b zH zT := rfl
  have ha := closeTo_map_sampleExp P.G₀ n dn
  have hb := closeTo_iid_sampleExp P.G₀ n dn (ℓ n)
  rw [iid_uniformOfFintype] at hb
  have hc4 (a b zH : ZMod q) := hb.map (watersSetupDet P dn (ℓ n) a b zH)
  have hc3 (a b : ZMod q) := ha.bind fun zH _ => hc4 a b zH
  have hc2 (a : ZMod q) := ha.bind fun b _ => hc3 a b
  have hc1 := ha.bind fun a _ => hc2 a
  rw [h1, h2]
  refine hc1.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
  exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private theorem closeTo_watersKeyGen_unif (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (a b zH : ZMod (P.G₀.order (d n)))
    (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) (ident : List Bool) :
    have msk := (watersSetupDet P (d n) (ℓ n) a b zH zT).2
    CloseTo (ProbComp.eval (watersKeyGen P d ℓ n msk ident))
      (watersKeyGenUnif P (d n) (ℓ n) msk ident)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro msk
  let dn := d n
  dsimp only [watersKeyGen, watersKeyGenUnif]
  by_cases hc : ident.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hmap : ((P.G₀.sampleExp n dn).eval.bind fun r =>
          PMF.pure (packSK (P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r,
            watersHashWord P.G₀ dn (mskUZero msk) ident)))
            (P.G₀.smul (dn, r, P.G₀.encode dn (P.G₀.generator dn))))) =
        ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))).map
          (watersKeyGenDet P dn (ℓ n) msk ident) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      congr 1 with r : 1
      have hk := watersKeyGenDet_of_nat P dn (ℓ n) a b zH zT ident r
      simpa only [hc, beq_self_eq_true, ↓reduceIte] using congrArg PMF.pure hk
    rw [hmap]
    exact (closeTo_map_sampleExp P.G₀ n dn).map _
  · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_pure]
    exact CloseTo.mono (CloseTo.refl _) bot_le

private theorem closeTo_watersEncrypt_unif (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (a b zH : ZMod (P.G₀.order (d n)))
    (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) (ident mWord : List Bool) :
    have mpk := (watersSetupDet P (d n) (ℓ n) a b zH zT).1
    CloseTo (ProbComp.eval (watersEncryptEncoded P d ℓ n mpk ident mWord))
      (watersEncryptUnif P (d n) (ℓ n) mpk ident mWord)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro mpk
  let dn := d n
  dsimp only [watersEncryptEncoded, watersEncryptUnif]
  by_cases hc : ident.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hmap : ((P.G₀.sampleExp n dn).eval.bind fun t =>
          PMF.pure (packCT (P.GT.add (dn, mWord, P.GT.smul (dn, t,
            P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk))))
            (P.G₁.smul (dn, t, P.G₁.encode dn (P.G₁.generator dn)))
            (P.G₁.smul (dn, t, watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident)))) =
        ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))).map
          (watersEncryptDet P dn (ℓ n) mpk ident mWord) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      congr 1 with t : 1
      have he := watersEncryptDet_of_nat P dn (ℓ n) a b zH zT ident mWord t
      simpa only [hc, beq_self_eq_true, ↓reduceIte] using congrArg PMF.pure he
    rw [hmap]
    exact (closeTo_map_sampleExp P.G₀ n dn).map _
  · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_pure]
    exact CloseTo.mono (CloseTo.refl _) bot_le

private noncomputable def ibeKeyOracleUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk : List Bool) (request : Unit × List Bool) (queried : List (List Bool)) :
    PMF (List Bool × List (List Bool)) :=
  (watersKeyGenUnif P dn len msk request.2).map fun sk => (sk, request.2 :: queried)

private noncomputable def watersIBEUnifGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool) (adv : IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) : Game :=
  (watersSetupUnif P (d n) (ℓ n)).bind fun keys =>
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (ibeKeyOracleUnif P (d n) (ℓ n) keys.2))
      (adv.choose n keys.1)).run []).bind fun out1 =>
    match out1.1 with
    | ((ident, m0, m1), state1) =>
      if watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = true then
        (watersEncryptUnif P (d n) (ℓ n) keys.1 ident (if bit = true then m1 else m0)).bind
          fun ct =>
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (ibeKeyOracleUnif P (d n) (ℓ n) keys.2))
          (adv.guess n state1 ct)).run out1.2).map fun out2 =>
          out2.1 && !(out2.2.contains ident)
      else PMF.pure false

private theorem watersSetupDet_mpk_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSetupDet P (d n) (ℓ n) a b zH zT).1.length ≤ B.B_mpk n := by
  refine B.mpk_bound n ?_ ?_ ?_ ?_ ?_ ?_
  · exact (length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n)
  · exact (length_encode_le_elemLenCap P.G₀ (d n) _).trans (B.cap_g0 n)
  · simp only [List.length_cons, List.length_ofFn, le_refl]
  · simp only [List.length_cons, List.length_ofFn, le_refl]
  · intro x hx
    simp only [List.mem_cons, List.mem_ofFn] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact (length_encode_le_elemLenCap P.G₀ (d n) _).trans (B.cap_g0 n)
    · exact (length_encode_le_elemLenCap P.G₀ (d n) _).trans (B.cap_g0 n)
  · intro x hx
    simp only [List.mem_cons, List.mem_ofFn] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact (length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n)
    · exact (length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n)

private theorem watersEncryptDet_ct_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n)))
    (ident : List Bool) {mWord : List Bool} (mLog : P.GT.Carrier (d n))
    (hm : mWord = P.GT.encode (d n) mLog) (t : ZMod (P.G₀.order (d n))) :
    let mpk := (watersSetupDet P (d n) (ℓ n) a b zH zT).1
    (watersEncryptDet P (d n) (ℓ n) mpk ident mWord t).length ≤ B.B_ct n := by
  intro mpk
  dsimp only [watersEncryptDet]
  by_cases hc : ident.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte]
    have hp : P.pairEncoded (d n, mpkG2Zero mpk, mpkG1One mpk) =
        P.GT.encode (d n) (P.pair (d n) (b • P.G₀.generator (d n)) (a • P.G₁.generator (d n))) := by
      dsimp only [mpk, watersSetupDet]
      rw [mpkG2Zero_packMPK, mpkG1One_packMPK]
      exact P.pairEncoded_encode (d n) _ _
    have hhash : watersHashWord P.G₁.toFamily (d n) (mpkUOne mpk) ident =
        P.G₁.encode (d n) (watersTypedHash (zH • P.G₁.generator (d n))
          (List.ofFn fun i => zT i • P.G₁.generator (d n)) ident) := by
      dsimp only [mpk, watersSetupDet]
      rw [mpkUOne_packMPK,
        show (List.ofFn fun i => P.G₁.encode (d n) (zT i • P.G₁.generator (d n))) =
          List.map (P.G₁.encode (d n)) (List.ofFn fun i => zT i • P.G₁.generator (d n)) from
        (List.map_ofFn).symm, ← List.map_cons, watersHashWord_encode]
    rw [hm, hp, hhash, P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode, P.G₁.smul_encode]
    exact B.ct_bound n ((length_encode_le_elemLenCap P.GT.toFamily (d n) _).trans (B.cap_gt n))
      ((length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n))
      ((length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n))
  · simp only [hc, beq_iff_eq, ↓reduceIte, List.length_nil, Nat.zero_le]

private theorem runWith_eq_run_interpret {ι σ α : Type} {spec : OracleSpec ι}
    (oracle : (q : ι) → StateT σ PMF (spec q)) (prog : OracleComp spec α) (s : σ) :
    OracleComp.runWith oracle prog s = (OracleComp.interpret oracle prog).run s := by
  refine OracleComp.induction
    (motive := fun p => ∀ st : σ,
      OracleComp.runWith oracle p st = (OracleComp.interpret oracle p).run st)
    (fun _ _ => rfl) (fun q cont ih st => ?_) prog s
  change (oracle q st).bind (fun r => OracleComp.runWith oracle (cont r.1) r.2) =
    (OracleComp.interpret oracle (OracleComp.query q >>= cont)).run st
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  congr 1; funext r; exact ih r.1 r.2

private theorem probOracleComp_runWith_eq_run_interpret {S α : Type}
    (oracle : Unit × List Bool → StateT S PMF (List Bool))
    (prog : WordOracleComp Unit α) (s : S) :
    ProbOracleComp.runWith oracle prog s =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) oracle)
        prog).run s := by
  rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
  rfl

private theorem closeTo_ibeKeyOracle_unif (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (n : ℕ) (a b zH : ZMod (P.G₀.order (d n)))
    (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) (req : Unit × List Bool)
    (q : List (List Bool)) :
    have msk := (watersSetupDet P (d n) (ℓ n) a b zH zT).2
    CloseTo (((ibeKeyOracle (watersEncodedIBE P d ℓ) n msk req).run q).eval)
      (ibeKeyOracleUnif P (d n) (ℓ n) msk req q)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro msk
  simp only [run_ibeKeyOracle, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (closeTo_watersKeyGen_unif P d ℓ n a b zH zT req.2).map (·, req.2 :: q)

private theorem closeTo_privateIBEGameOn_afterSetup (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
    CloseTo
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (fun req st => ((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run st).eval))
          (adv.choose n keys.1)).run []).bind fun out1 =>
        match out1.1 with
        | ((ident, m0, m1), state1) =>
          if watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = true then
            (ProbComp.eval ((watersEncodedIBE P d ℓ n).encrypt keys.1 ident
              (if bit = true then m1 else m0))).bind fun ct =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
                (fun req st =>
                  ((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run st).eval))
              (adv.guess n state1 ct)).run out1.2).map fun out2 =>
              out2.1 && !(out2.2.contains ident)
          else PMF.pure false)
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (ibeKeyOracleUnif P (d n) (ℓ n) keys.2))
          (adv.choose n keys.1)).run []).bind fun out1 =>
        match out1.1 with
        | ((ident, m0, m1), state1) =>
          if watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = true then
            (watersEncryptUnif P (d n) (ℓ n) keys.1 ident
              (if bit = true then m1 else m0)).bind fun ct =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
                (ibeKeyOracleUnif P (d n) (ℓ n) keys.2))
              (adv.guess n state1 ct)).run out1.2).map fun out2 =>
              out2.1 && !(out2.2.contains ident)
          else PMF.pure false)
      ((((B.Q_choose n + (1 + B.Q_guess n) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro keys
  have hmpk : keys.1.length ≤ B.B_mpk n := watersSetupDet_mpk_len P B n a b zH zT
  have hstep : ∀ req q, CloseTo (((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run q).eval)
      (ibeKeyOracleUnif P (d n) (ℓ n) keys.2 req q) ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0)) : ℝ≥0∞) :=
    closeTo_ibeKeyOracle_unif P n a b zH zT
  have hch := closeTo_interpret_sumHandler
    (fun req st => ((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run st).eval)
    (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) hstep (B.choose_q n keys.1 hmpk) []
  refine (hch.bind (δ := ((((1 + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    fun out1 hout1 => ?_).mono (le_of_eq ?_)
  · rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
    by_cases hv : watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = true
    · simp only [hv, ↓reduceIte]
      have hv' := hv
      simp only [watersValidEncoded, Bool.and_eq_true] at hv'
      have hm : ∃ mLog : P.GT.Carrier (d n),
          (if bit = true then m1 else m0) = P.GT.encode (d n) mLog := by
        cases bit
        · exact hisElem_sound (d n) m0 hv'.1.2
        · exact hisElem_sound (d n) m1 hv'.2
      obtain ⟨mLog, hmW⟩ := hm
      have hstate : state1.length ≤ B.L_state n :=
        B.choose_state n keys.1 (List (List Bool)) (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
          [] st1 ((ident, m0, m1), state1) hmpk
          (by rw [probOracleComp_runWith_eq_run_interpret]; exact hout1)
      have henc := closeTo_watersEncrypt_unif P d ℓ n a b zH zT ident
        (if bit = true then m1 else m0)
      refine CloseTo.mono
        (henc.bind (δ := ((((B.Q_guess n : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞))
          fun ct hct => ?_)
        (le_of_eq ?_)
      · have hctLen : ct.length ≤ B.B_ct n := by
          dsimp only [watersEncryptUnif] at hct
          by_cases hc : ident.length = ℓ n
          · have hcb : (ident.length == ℓ n) = true := beq_iff_eq.mpr hc
            simp only [hcb, ↓reduceIte, PMF.mem_support_map_iff] at hct
            obtain ⟨t, _, rfl⟩ := hct
            exact watersEncryptDet_ct_len P B n a b zH zT ident mLog hmW t
          · have hcb : (ident.length == ℓ n) = false := beq_false_of_ne hc
            simp only [hcb, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hct
            subst hct
            exact Nat.zero_le _
        have hgu := closeTo_interpret_sumHandler
          (fun req st => ((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run st).eval)
          (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) hstep (B.guess_q n state1 ct hstate hctLen) st1
        exact hgu.map _
      · rw [← ENNReal.coe_add]
        exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)
    · have hvf : watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = false :=
        Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      exact CloseTo.mono (CloseTo.refl _) bot_le
  · rw [← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private theorem advantage_privateIBEGameOn_watersIBEUnifGame_le (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ) :
    Game.advantage (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
        adv.toPrivate bit n).eval
      (watersIBEUnifGame P d ℓ isElemT adv bit n) ≤
      ((4 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n := by
  refine game_advantage_le_of_closeTo _ _ ?_
  rw [privateIBEGameOn_toPrivate]
  dsimp only [watersIBEUnifGame]
  simp only [ProbComp.eval_bind, watersEncodedIBE, ProbComp.eval_pure, eval_ite,
    eval_run_interpret_sumHandler]
  have hsetup := closeTo_watersSetup_unif P d ℓ n
  refine CloseTo.mono
    (hsetup.bind
      (δ := ((((B.Q_choose n + (1 + B.Q_guess n) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
      fun keys hk => ?_)
    (le_of_eq ?_)
  · dsimp only [watersSetupUnif] at hk
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨a, _, b, _, zH, _, zT, _, rfl⟩ := hk
    have h0 := closeTo_privateIBEGameOn_afterSetup P hisElem_sound B bit n a b zH zT
    dsimp only [watersEncodedIBE, StateT.run] at h0 ⊢
    simp only [PMF.map, Function.comp_def] at h0 ⊢
    exact h0
  · rw [← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private noncomputable def watersSimCallerUnifM (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n mMod : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ZMod (P.G₀.order dn)) (yT : Fin len → ZMod (P.G₀.order dn)) : WatersSimCaller P :=
  let q := P.G₀.order dn
  let g0Word := P.G₀.encode dn (P.G₀.generator dn)
  let g1Word := P.G₁.encode dn (P.G₁.generator dn)
  let u0Word := P.G₀.encode dn (a • P.G₀.generator dn)
  let u1Word := P.G₁.encode dn (a • P.G₁.generator dn)
  let v0Word := P.G₀.encode dn (b • P.G₀.generator dn)
  let fH := (xH + (q - (kIdx * mMod) % q)) % q
  let yTList := List.ofFn fun i => (yT i).val
  let u0Head := P.G₀.add (dn, P.G₀.smul (dn, fH, u0Word), P.G₀.smul (dn, yH.val, g0Word))
  let u1Head := P.G₁.add (dn, P.G₁.smul (dn, fH, u1Word), P.G₁.smul (dn, yH.val, g1Word))
  let u0Tail := (xT.zip yTList).map fun p =>
    P.G₀.add (dn, P.G₀.smul (dn, p.1, u0Word), P.G₀.smul (dn, p.2, g0Word))
  let u1Tail := (xT.zip yTList).map fun p =>
    P.G₁.add (dn, P.G₁.smul (dn, p.1, u1Word), P.G₁.smul (dn, p.2, g1Word))
  ⟨n, dn, v0Word, packMPK u1Word v0Word (u0Head :: u0Tail) (u1Head :: u1Tail),
    kIdx, mMod, xH, xT, yH.val, yTList, u0Head :: u0Tail⟩

private def watersSimFMod (q kIdx m xH : ℕ) (xT : List ℕ) (ident : List Bool) : ℕ :=
  (xH + watersSumXT xT ident + (q - (kIdx * m) % q)) % q

private noncomputable def watersSimKeyHandlerUnif (P : PairingGroupFamily) (len : ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    PMF (List Bool × WatersSimState) :=
  if request.2.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r : ZMod (P.G₀.order c.desc) =>
      let res := watersSimKeyWord P c request.2 r.val
      (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private noncomputable def watersDBDHDistinguisherUnifGame (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  let dn := d n
  let q := P.G₀.order dn
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
          (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
            (PMF.uniformOfFintype (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind
              fun xT =>
              (PMF.uniformOfFintype (ZMod q)).bind fun yH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
                  let caller := watersSimCallerUnifM P dn (ℓ n) n
                    (Cslib.Probability.dyadicSize (M_bound n)) a b kIdx.val xH.val
                    (List.ofFn fun i => (xT i).val) yH yT
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
                      (watersSimKeyHandlerUnif P (ℓ n) caller))
                    (adv.choose n caller.mpk)).run ⟨false, []⟩).bind fun out1 =>
                  let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
                    (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
                    (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
                      (watersSimKeyHandlerUnif P (ℓ n) caller))
                    (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
                    !out2.2.aborted &&
                      watersValidEncoded P d ℓ isElemT n caller.mpk
                        (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
                      !(out2.2.queried.contains out1.1.1.1) &&
                      (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT
                        out1.1.1.1 == 0) && out2.1

private theorem list_foldl_watersScalar_eq_nat (q : ℕ) (xs : List (Bool × ℕ)) (acc : ℕ) :
    List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a)
      (acc : ZMod q) xs =
      ((List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + p.2 else a) acc xs : ℕ) :
        ZMod q) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = true
    · simp only [List.foldl_cons, hx, ↓reduceIte]
      rw [← Nat.cast_add]
      exact ih (acc + x.2)
    · simp only [List.foldl_cons, Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte]
      exact ih acc

private theorem list_foldl_watersSum_shift (xs : List (Bool × ℕ)) (acc : ℕ) :
    List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + p.2 else a) acc xs =
      acc + List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + p.2 else a) 0 xs := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons x xs ih =>
    by_cases hx : x.1 = true
    · simp only [List.foldl_cons, hx, ↓reduceIte, zero_add]
      rw [ih (acc + x.2), ih x.2]; omega
    · simp only [List.foldl_cons, Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte]
      exact ih acc

private theorem watersScalarHash_eq_nat (q head : ℕ) (tail : List ℕ) (ident : List Bool) :
    watersScalarHash q head tail ident = ((head + watersSumXT tail ident : ℕ) : ZMod q) := by
  dsimp only [watersScalarHash, watersSumXT]
  rw [list_foldl_watersScalar_eq_nat, list_foldl_watersSum_shift]

private theorem list_foldl_waters_congr_zmod {q : ℕ} (bs : List Bool) (acc : ZMod q)
    (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length)
    (hget : ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), (l₁[i] : ZMod q) = (l₂[i] : ZMod q)) :
    List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a)
      acc (bs.zip l₁) =
    List.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a)
      acc (bs.zip l₂) := by
  induction bs generalizing acc l₁ l₂ with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons c cs ih =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp only [List.zip_nil_right, List.foldl_nil]
      | cons _ _ => simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hl
    | cons x₁ xs₁ =>
      cases l₂ with
      | nil => simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hl
      | cons x₂ xs₂ =>
        simp only [List.zip_cons_cons, List.foldl_cons]
        have hx : (x₁ : ZMod q) = (x₂ : ZMod q) :=
          hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hxs : ∀ i (hi₁ : i < xs₁.length) (hi₂ : i < xs₂.length),
            (xs₁[i] : ZMod q) = (xs₂[i] : ZMod q) := fun i hi₁ hi₂ =>
          hget (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂)
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ih acc xs₁ xs₂ (Nat.succ.inj hl) hxs
        · rw [hx]
          exact ih (acc + (x₂ : ZMod q)) xs₁ xs₂ (Nat.succ.inj hl) hxs

private theorem watersSumXT_mod_zmod {q : ℕ} [NeZero q] (len : ℕ) (f : Fin len → ℕ)
    (ident : List Bool) :
    ((watersSumXT (List.ofFn fun i => (f i : ZMod q).val) ident : ℕ) : ZMod q) =
      ((watersSumXT (List.ofFn f) ident : ℕ) : ZMod q) := by
  have h1 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (f i : ZMod q).val) ident
  have h2 := watersScalarHash_eq_nat q 0 (List.ofFn f) ident
  simp only [zero_add] at h1 h2
  rw [← h1, ← h2]
  dsimp only [watersScalarHash]
  simp only [Nat.cast_zero]
  refine list_foldl_waters_congr_zmod ident 0 _ _ (by simp only [List.length_ofFn]) ?_
  intro i _ _
  simp only [List.getElem_ofFn, ZMod.natCast_zmod_val]

private theorem watersSimCallerNat_words (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
      P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
      (kIdx, xH, xT, yH, List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH xT yH (fun i => yT i)
    cNat.mpk = cUnif.mpk ∧ cNat.u0Words = cUnif.u0Words ∧
      (∀ ident, (cNat.yH + watersSumXT cNat.yT ident) % P.G₀.order dn =
        (cUnif.yH + watersSumXT cUnif.yT ident) % P.G₀.order dn) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro m cNat cUnif
  have hs0 (z : ℕ) : P.G₀.smul (dn, (z : ZMod (P.G₀.order dn)).val,
      P.G₀.encode dn (P.G₀.generator dn)) =
      P.G₀.smul (dn, z, P.G₀.encode dn (P.G₀.generator dn)) := by
    rw [P.G₀.smul_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hs1 (z : ℕ) : P.G₁.smul (dn, (z : ZMod (P.G₀.order dn)).val,
      P.G₁.encode dn (P.G₁.generator dn)) =
      P.G₁.smul (dn, z, P.G₁.encode dn (P.G₁.generator dn)) := by
    rw [P.G₁.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hzip0 : ((xT.zip (List.ofFn yT)).map fun p => P.G₀.add (dn,
      P.G₀.smul (dn, p.1, P.G₀.encode dn (a • P.G₀.generator dn)),
      P.G₀.smul (dn, p.2, P.G₀.encode dn (P.G₀.generator dn)))) =
      (xT.zip (List.ofFn fun i : Fin (ℓ n) => ((yT i : ZMod (P.G₀.order dn))).val)).map
        fun p => P.G₀.add (dn,
          P.G₀.smul (dn, p.1, P.G₀.encode dn (a • P.G₀.generator dn)),
          P.G₀.smul (dn, p.2, P.G₀.encode dn (P.G₀.generator dn))) :=
    List.ext_getElem (by simp only [List.length_map, List.length_zip, List.length_ofFn])
      fun i _ _ => by simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, hs0]
  have hzip1 : ((xT.zip (List.ofFn yT)).map fun p => P.G₁.add (dn,
      P.G₁.smul (dn, p.1, P.G₁.encode dn (a • P.G₁.generator dn)),
      P.G₁.smul (dn, p.2, P.G₁.encode dn (P.G₁.generator dn)))) =
      (xT.zip (List.ofFn fun i : Fin (ℓ n) => ((yT i : ZMod (P.G₀.order dn))).val)).map
        fun p => P.G₁.add (dn,
          P.G₁.smul (dn, p.1, P.G₁.encode dn (a • P.G₁.generator dn)),
          P.G₁.smul (dn, p.2, P.G₁.encode dn (P.G₁.generator dn))) :=
    List.ext_getElem (by simp only [List.length_map, List.length_zip, List.length_ofFn])
      fun i _ _ => by simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, hs1]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [cNat, cUnif, watersSimBuild, watersSimCallerUnifM]
    rw [hs0, hs1, hzip0, hzip1]
  · dsimp only [cNat, cUnif, watersSimBuild, watersSimCallerUnifM]
    rw [hs0, hzip0]
  · intro ident
    dsimp only [cNat, cUnif, watersSimBuild, watersSimCallerUnifM]
    have hz : ((yH + watersSumXT (List.ofFn yT) ident : ℕ) : ZMod (P.G₀.order dn)) =
        (((yH : ZMod (P.G₀.order dn)).val +
          watersSumXT (List.ofFn fun i => ((yT i : ZMod (P.G₀.order dn))).val) ident : ℕ) :
            ZMod (P.G₀.order dn)) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, watersSumXT_mod_zmod]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hz

private theorem watersSimCallerNat_key_ct (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
      P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
      (kIdx, xH, xT, yH, List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH xT yH (fun i => yT i)
    (∀ ident r, watersSimKeyWord P cNat ident r =
      watersSimKeyWord P cUnif ident ((r : ZMod (P.G₀.order dn))).val) ∧
    (∀ w1 z mW ident,
      watersSimChallengeCT P dn w1 z mW cNat.yH cNat.yT ident =
        watersSimChallengeCT P dn w1 z mW cUnif.yH cUnif.yT ident) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro m cNat cUnif
  obtain ⟨_, hu0, hjMod⟩ := watersSimCallerNat_words P dn ℓ M_bound n a b kIdx xH xT yH yT
  refine ⟨fun ident r => ?_, fun w1 z mW ident => by
    dsimp only [watersSimChallengeCT]; rw [hjMod ident]⟩
  let q := P.G₀.order dn
  let fH := (xH + (q - (kIdx * m) % q)) % q
  let hd := (fH : ZMod q) • (a • P.G₀.generator dn) + (yH : ZMod q) • P.G₀.generator dn
  let tl := (xT.zip (List.ofFn fun i => (yT i : ZMod q).val)).map fun p =>
    (p.1 : ZMod q) • (a • P.G₀.generator dn) + (p.2 : ZMod q) • P.G₀.generator dn
  have hlist : cUnif.u0Words = P.G₀.encode dn hd :: List.map (P.G₀.encode dn) tl := by
    dsimp only [cUnif, watersSimCallerUnifM, hd, tl, fH, q]
    simp only [P.G₀.smul_encode, P.G₀.add_encode, List.map_map, Function.comp_def,
      ZMod.natCast_zmod_val]
  have hh0 : watersHashWord P.G₀ dn cUnif.u0Words ident =
      P.G₀.encode dn (watersTypedHash hd tl ident) := by
    rw [hlist, ← List.map_cons, watersHashWord_encode]
  dsimp only [watersSimKeyWord]
  rw [show cNat.desc = dn from rfl, show cUnif.desc = dn from rfl, hu0, hjMod ident, hh0]
  dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
  simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]

private theorem watersSimCallerNat_equiv (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
      P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
      (kIdx, xH, xT, yH, List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH xT yH (fun i => yT i)
    cNat.mpk = cUnif.mpk ∧ cNat.u0Words = cUnif.u0Words ∧
    (∀ ident r, watersSimKeyWord P cNat ident r =
      watersSimKeyWord P cUnif ident ((r : ZMod (P.G₀.order dn))).val) ∧
    (∀ w1 z mW ident,
      watersSimChallengeCT P dn w1 z mW cNat.yH cNat.yT ident =
        watersSimChallengeCT P dn w1 z mW cUnif.yH cUnif.yT ident) := by
  have hw := watersSimCallerNat_words P dn ℓ M_bound n a b kIdx xH xT yH yT
  have hkc := watersSimCallerNat_key_ct P dn ℓ M_bound n a b kIdx xH xT yH yT
  exact ⟨hw.1, hw.2.1, hkc.1, hkc.2⟩

private theorem watersSimCallerUnifM_mpk_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n m : ℕ)
    (a b : ZMod (P.G₀.order (d n))) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx xH xT yH yT).mpk.length ≤ B.B_mpk n := by
  let dn := d n
  let q := P.G₀.order dn
  have _ : NeZero q := ⟨(P.G₀.prime_order dn).ne_zero⟩
  dsimp only [watersSimCallerUnifM]
  refine B.mpk_bound n ?_ ?_ ?_ ?_ ?_ ?_
  · exact (length_encode_le_elemLenCap P.G₁.toFamily dn _).trans (B.cap_g1 n)
  · exact (length_encode_le_elemLenCap P.G₀ dn _).trans (B.cap_g0 n)
  · simp only [List.length_cons, List.length_map, List.length_zip, List.length_ofFn]
    exact Nat.succ_le_succ (Nat.min_le_right _ _)
  · simp only [List.length_cons, List.length_map, List.length_zip, List.length_ofFn]
    exact Nat.succ_le_succ (Nat.min_le_right _ _)
  · intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨p, _, rfl⟩
    · rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode]
      exact (length_encode_le_elemLenCap P.G₀ dn _).trans (B.cap_g0 n)
    · rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode]
      exact (length_encode_le_elemLenCap P.G₀ dn _).trans (B.cap_g0 n)
  · intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨p, _, rfl⟩
    · rw [P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.add_encode]
      exact (length_encode_le_elemLenCap P.G₁.toFamily dn _).trans (B.cap_g1 n)
    · rw [P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.add_encode]
      exact (length_encode_le_elemLenCap P.G₁.toFamily dn _).trans (B.cap_g1 n)

private theorem watersSimChallengeCT_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ)
    (c : ZMod (P.G₀.order (d n))) (target : P.GT.Carrier (d n))
    {mWord : List Bool} (mLog : P.GT.Carrier (d n)) (hm : mWord = P.GT.encode (d n) mLog)
    (yH : ℕ) (yT : List ℕ) (ident : List Bool) :
    (watersSimChallengeCT P (d n) (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
      (P.GT.encode (d n) target) mWord yH yT ident).length ≤ B.B_ct n := by
  dsimp only [watersSimChallengeCT]
  rw [hm, P.GT.add_encode, P.G₁.smul_encode]
  exact B.ct_bound n ((length_encode_le_elemLenCap P.GT.toFamily (d n) _).trans (B.cap_gt n))
    ((length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n))
    ((length_encode_le_elemLenCap P.G₁.toFamily (d n) _).trans (B.cap_g1 n))

private theorem closeTo_watersSimKeyHandler (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ)
    (xT : List ℕ) (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
      P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
      (kIdx, xH, xT, yH, List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH xT yH (fun i => yT i)
    ∀ req st, CloseTo (ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
      (watersSimKeyHandlerUnif P (ℓ n) cUnif req st)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro m cNat cUnif req st
  have heq := watersSimCallerNat_equiv P dn ℓ M_bound n a b kIdx xH xT yH yT
  have hsec : cNat.secParam = n := rfl
  have hdc1 : cNat.desc = dn := rfl
  dsimp only [watersSimKeyHandler, watersSimKeyHandlerUnif]
  rw [hsec, hdc1]
  by_cases hc : req.2.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hk : ∀ r : ℕ, watersSimKeyWord P cNat req.2 r =
        watersSimKeyWord P cUnif req.2 (r : ZMod (P.G₀.order dn)).val := heq.2.2.1 req.2
    have hmap : ((P.G₀.sampleExp n dn).eval.bind fun r =>
          PMF.pure ((watersSimKeyWord P cNat req.2 r).1,
            WatersSimState.mk (st.aborted || (watersSimKeyWord P cNat req.2 r).2)
              (req.2 :: st.queried))) =
        ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))).map fun r =>
          ((watersSimKeyWord P cUnif req.2 r.val).1,
            WatersSimState.mk (st.aborted || (watersSimKeyWord P cUnif req.2 r.val).2)
              (req.2 :: st.queried)) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hk]
    rw [hmap]
    exact (closeTo_map_sampleExp P.G₀ n dn).map _
  · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_pure]
    exact CloseTo.mono (CloseTo.refl _) bot_le

private theorem closeTo_watersDBDHDistinguisher_caller (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx xH : ℕ) (xT : Fin (ℓ n) → ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let dn := d n
    let q := P.G₀.order dn
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
      P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
      (kIdx, xH, List.ofFn xT, yH, List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH
      (List.ofFn xT) yH (fun i => yT i)
    CloseTo
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st)))
          (adv.choose n cNat.mpk)).run ⟨false, []⟩).bind fun out1 =>
        let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
          (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) cNat.yH cNat.yT out1.1.1.1
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st)))
          (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT n cNat.mpk
              (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
            !(out2.2.queried.contains out1.1.1.1) &&
            ((cNat.xH + watersSumXT cNat.xT out1.1.1.1 +
              (q - (cNat.kIdx * cNat.mMod) % q)) % q == 0) && out2.1)
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (watersSimKeyHandlerUnif P (ℓ n) cUnif))
          (adv.choose n cUnif.mpk)).run ⟨false, []⟩).bind fun out1 =>
        let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
          (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) cUnif.yH cUnif.yT out1.1.1.1
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (watersSimKeyHandlerUnif P (ℓ n) cUnif))
          (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT n cUnif.mpk
              (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
            !(out2.2.queried.contains out1.1.1.1) &&
            (watersSimFMod q cUnif.kIdx cUnif.mMod cUnif.xH cUnif.xT out1.1.1.1 == 0) && out2.1)
      ((((B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro dn q m cNat cUnif
  have heq := watersSimCallerNat_equiv P dn ℓ M_bound n a b kIdx xH (List.ofFn xT) yH yT
  have hmpk : cUnif.mpk.length ≤ B.B_mpk n :=
    watersSimCallerUnifM_mpk_len P B n m a b kIdx xH (List.ofFn xT) _ _
  have hstep := closeTo_watersSimKeyHandler P dn ℓ M_bound n a b kIdx xH (List.ofFn xT) yH yT
  have hch := closeTo_interpret_sumHandler
    (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
    (watersSimKeyHandlerUnif P (ℓ n) cUnif) hstep (B.choose_q n cUnif.mpk hmpk) ⟨false, []⟩
  rw [heq.1]
  refine CloseTo.mono
    (hch.bind (δ := ((((B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
      fun out1 hout1 => ?_)
    (le_of_eq ?_)
  · rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
    by_cases hv : watersValidEncoded P d ℓ isElemT n cUnif.mpk (ident, m0) (ident, m1) = true
    · have hv' := hv
      simp only [watersValidEncoded, Bool.and_eq_true] at hv'
      have hmW : ∃ mLog : P.GT.Carrier dn,
          (if bit then m1 else m0) = P.GT.encode dn mLog := by
        cases bit
        · exact hisElem_sound dn m0 hv'.1.2
        · exact hisElem_sound dn m1 hv'.2
      obtain ⟨mLog, hmLog⟩ := hmW
      have hstate : state1.length ≤ B.L_state n :=
        B.choose_state n cUnif.mpk WatersSimState (watersSimKeyHandlerUnif P (ℓ n) cUnif)
          ⟨false, []⟩ st1 ((ident, m0, m1), state1) hmpk
          (by rw [probOracleComp_runWith_eq_run_interpret]; exact hout1)
      have hctLen := watersSimChallengeCT_len P B n c ((a * b * c) • P.GT.generator dn)
        mLog hmLog cUnif.yH cUnif.yT ident
      have hgu := closeTo_interpret_sumHandler
        (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
        (watersSimKeyHandlerUnif P (ℓ n) cUnif) hstep
        (B.guess_q n state1 _ hstate hctLen) st1
      rw [heq.2.2.2]
      exact CloseTo.mono (hgu.map (fun out2 : Bool × WatersSimState =>
        !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n cUnif.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) &&
          (watersSimFMod q cUnif.kIdx cUnif.mMod cUnif.xH cUnif.xT ident == 0) && out2.1))
        (le_of_eq (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by rw [mul_one_div])))
    · have hvf : watersValidEncoded P d ℓ isElemT n cUnif.mpk (ident, m0) (ident, m1) = false :=
        Bool.eq_false_iff.mpr hv
      rw [heq.2.2.2]
      dsimp only [cUnif, m] at hvf ⊢
      simp only [hvf, Bool.and_false, Bool.false_and, PMF.map, Function.comp_def, PMF.bind_const]
      exact CloseTo.mono (CloseTo.refl _) bot_le
  · rw [← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private theorem closeTo_watersSim_afterSeedX (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : ℕ) (xH : ℕ) (xT : Fin (ℓ n) → ℕ) :
    let dn := d n
    let q := P.G₀.order dn
    let m := Cslib.Probability.dyadicSize (M_bound n)
    CloseTo
      ((P.G₀.sampleExp n dn).eval.bind fun yH =>
        (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun yT =>
          let cNat := watersSimBuild P M_bound (n, dn, P.G₀.encode dn (a • P.G₀.generator dn),
            P.G₁.encode dn (a • P.G₁.generator dn), P.G₀.encode dn (b • P.G₀.generator dn))
            (kIdx, xH, List.ofFn xT, yH, List.ofFn yT)
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
              (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st)))
            (adv.choose n cNat.mpk)).run ⟨false, []⟩).bind fun out1 =>
          let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
            (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
            (if bit then out1.1.1.2.2 else out1.1.1.2.1) cNat.yH cNat.yT out1.1.1.1
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
              (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st)))
            (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
            !out2.2.aborted &&
              watersValidEncoded P d ℓ isElemT n cNat.mpk
                (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
              !(out2.2.queried.contains out1.1.1.1) &&
              ((cNat.xH + watersSumXT cNat.xT out1.1.1.1 +
                (q - (cNat.kIdx * cNat.mMod) % q)) % q == 0) && out2.1)
      ((PMF.uniformOfFintype (ZMod q)).bind fun yH' =>
        (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT' =>
          let caller := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH
            (List.ofFn xT) yH' yT'
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
              (watersSimKeyHandlerUnif P (ℓ n) caller))
            (adv.choose n caller.mpk)).run ⟨false, []⟩).bind fun out1 =>
          let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
            (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
            (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
              (watersSimKeyHandlerUnif P (ℓ n) caller))
            (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
            !out2.2.aborted &&
              watersValidEncoded P d ℓ isElemT n caller.mpk
                (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
              !(out2.2.queried.contains out1.1.1.1) &&
              (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT
                out1.1.1.1 == 0) && out2.1)
      ((((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro dn q m
  let fUnif (yH' : ZMod q) (yT' : Fin (ℓ n) → ZMod q) : Game :=
    let caller := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH (List.ofFn xT) yH' yT'
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (watersSimKeyHandlerUnif P (ℓ n) caller))
      (adv.choose n caller.mpk)).run ⟨false, []⟩).bind fun out1 =>
    let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
      (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
      (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (watersSimKeyHandlerUnif P (ℓ n) caller))
      (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
      !out2.2.aborted &&
        watersValidEncoded P d ℓ isElemT n caller.mpk
          (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
        !(out2.2.queried.contains out1.1.1.1) &&
        (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT out1.1.1.1 == 0) && out2.1
  have h1 : CloseTo _ ((P.G₀.sampleExp n dn).eval.bind fun yH =>
      (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun yT =>
        fUnif (yH : ZMod q) (fun i => (yT i : ZMod q)))
      ((((B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
    CloseTo.bind_right _ fun yH _ => CloseTo.bind_right _ fun yT _ =>
      closeTo_watersDBDHDistinguisher_caller P M_bound hisElem_sound B bit n a b c kIdx xH xT yH yT
  have h2 : ((P.G₀.sampleExp n dn).eval.bind fun yH =>
        (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun yT =>
          fUnif (yH : ZMod q) (fun i => (yT i : ZMod q))) =
      ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun yH' =>
        (PMF.map (fun (f : Fin (ℓ n) → ℕ) i => (f i : ZMod q))
          (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n))).bind fun yT' => fUnif yH' yT' := by
    simp only [PMF.bind_map, Function.comp_def]
  have ha := closeTo_map_sampleExp P.G₀ n dn
  have hb := closeTo_iid_sampleExp P.G₀ n dn (ℓ n)
  rw [iid_uniformOfFintype] at hb
  have h3 : CloseTo (((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun yH' =>
        (PMF.map (fun (f : Fin (ℓ n) → ℕ) i => (f i : ZMod q))
          (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n))).bind fun yT' => fUnif yH' yT')
      ((PMF.uniformOfFintype (ZMod q)).bind fun yH' =>
        (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT' => fUnif yH' yT')
      ((((1 + ℓ n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine (ha.bind fun yH' _ => hb.bind fun yT' _ => CloseTo.refl _).mono (le_of_eq ?_)
    rw [add_zero, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)
  rw [h2] at h1
  refine (h1.trans h3).mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]
  exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private theorem advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ) :
    Game.advantage (P.dbdhRealGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit) n)
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) ≤
      ((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n := by
  refine game_advantage_le_of_closeTo _ _ ?_
  dsimp only [PairingGroupFamily.dbdhRealGame, Game.withSetup, watersDBDHDistinguisherUnifGame]
  rw [PMF.pure_bind, eval_dbdhRealExperiment]
  refine CloseTo.bind_right _ fun a _ =>
    CloseTo.bind_right _ fun b _ =>
    CloseTo.bind_right _ fun c _ => ?_
  simp only [watersDBDHDistinguisher, watersSimSetup, watersSimPack, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_replicate_iid, ProbComp.eval_sampleDyadicIndex,
    PMF.bind_bind, PMF.bind_map, PMF.pure_bind, iid_uniformOfFintype, PMF.iid_map,
    Function.comp_def, eval_run_interpret_sumHandler]
  refine CloseTo.bind_right _ fun kIdx _ =>
    CloseTo.bind_right _ fun xH _ =>
    CloseTo.bind_right _ fun xT _ => ?_
  exact closeTo_watersSim_afterSeedX P M_bound hisElem_sound B bit n a b c kIdx.val xH.val
    (fun i => (xT i).val)

private theorem zmod_neg_mod (q u : ℕ) [NeZero q] :
    (((q - u % q : ℕ) : ZMod q)) = -(u : ZMod q) := by
  have hlt : u % q < q := Nat.mod_lt u (NeZero.pos q)
  have hsum : (q - u % q) + u % q = q := Nat.sub_add_cancel hlt.le
  have hcast : (((q - u % q : ℕ) : ZMod q) + ((u % q : ℕ) : ZMod q)) = 0 := by
    rw [← Nat.cast_add, hsum, ZMod.natCast_self]
  rw [eq_neg_iff_add_eq_zero]
  simpa only [ZMod.natCast_mod] using hcast

private theorem watersSimCallerUnifM_eq_watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let keys := watersSetupDet P dn len a b zH zT
    c.mpk = keys.1 ∧ c.u0Words = mskUZero keys.2 := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c keys
  have hu0Head : P.G₀.add (dn, P.G₀.smul (dn, fH, P.G₀.encode dn (a • P.G₀.generator dn)),
        P.G₀.smul (dn, yH.val, P.G₀.encode dn (P.G₀.generator dn))) =
      P.G₀.encode dn (zH • P.G₀.generator dn) := by
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val,
      ← mul_smul, ← add_smul]
  have hu1Head : P.G₁.add (dn, P.G₁.smul (dn, fH, P.G₁.encode dn (a • P.G₁.generator dn)),
        P.G₁.smul (dn, yH.val, P.G₁.encode dn (P.G₁.generator dn))) =
      P.G₁.encode dn (zH • P.G₁.generator dn) := by
    rw [P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, ZMod.natCast_zmod_val,
      ← mul_smul, ← add_smul]
  have hu0Tail : ((List.ofFn xT).zip (List.ofFn fun i => (yT i).val)).map (fun p =>
        P.G₀.add (dn, P.G₀.smul (dn, p.1, P.G₀.encode dn (a • P.G₀.generator dn)),
          P.G₀.smul (dn, p.2, P.G₀.encode dn (P.G₀.generator dn)))) =
      List.ofFn fun i : Fin len => P.G₀.encode dn (zT i • P.G₀.generator dn) :=
    List.ext_getElem (by simp only [List.length_map, List.length_zip, List.length_ofFn, min_self])
      fun i _ _ => by
        simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
        rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val,
          ← mul_smul, ← add_smul]
  have hu1Tail : ((List.ofFn xT).zip (List.ofFn fun i => (yT i).val)).map (fun p =>
        P.G₁.add (dn, P.G₁.smul (dn, p.1, P.G₁.encode dn (a • P.G₁.generator dn)),
          P.G₁.smul (dn, p.2, P.G₁.encode dn (P.G₁.generator dn)))) =
      List.ofFn fun i : Fin len => P.G₁.encode dn (zT i • P.G₁.generator dn) :=
    List.ext_getElem (by simp only [List.length_map, List.length_zip, List.length_ofFn, min_self])
      fun i _ _ => by
        simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
        rw [P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, ZMod.natCast_zmod_val,
          ← mul_smul, ← add_smul]
  dsimp only [c, keys, watersSimCallerUnifM, watersSetupDet]
  rw [hu0Head, hu1Head, hu0Tail, hu1Tail, mskUZero_packMSK]
  exact ⟨rfl, rfl⟩

private theorem zmod_watersSimFMod (q kIdx m xH : ℕ) [NeZero q] (xT : List ℕ) (ident : List Bool) :
    ((watersSimFMod q kIdx m xH xT ident : ℕ) : ZMod q) =
      (((xH + (q - (kIdx * m) % q)) % q : ℕ) : ZMod q) +
        (watersSumXT xT ident : ZMod q) := by
  dsimp only [watersSimFMod]
  simp only [ZMod.natCast_mod, Nat.cast_add, zmod_neg_mod]
  ring

private theorem list_foldl_waters_linear_zmod (q : ℕ) [NeZero q] (a : ZMod q) (l : List Bool)
    (accX accY : ZMod q) (fX : List ℕ) (fY fZ' : List (ZMod q))
    (hxy : fX.length = fY.length) (hzy : fZ'.length = fY.length)
    (hpt : ∀ k (hk1 : k < fZ'.length) (hk2 : k < fX.length) (hk3 : k < fY.length),
      fZ'[k] = (fX[k] : ZMod q) * a + fY[k]) :
    List.foldl (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc)
      (accX * a + accY) (l.zip (fZ'.map ZMod.val)) =
    List.foldl (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc)
      accX (l.zip fX) * a +
    List.foldl (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc)
      accY (l.zip (fY.map ZMod.val)) := by
  induction l generalizing accX accY fX fY fZ' with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons bh bt ih =>
    cases fX with
    | nil =>
      obtain rfl : fY = [] := List.length_eq_zero_iff.mp (by rw [← hxy]; rfl)
      obtain rfl : fZ' = [] :=
        List.length_eq_zero_iff.mp (by simpa only [List.length_nil] using hzy)
      simp only [List.map_nil, List.zip_nil_right, List.foldl_nil]
    | cons xh xt =>
      cases fY with
      | nil => simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hxy
      | cons yh yt =>
        cases fZ' with
        | nil => simp only [List.length_cons, List.length_nil] at hzy; omega
        | cons zh zt =>
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
          have h0 : zh = (xh : ZMod q) * a + yh :=
            hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have htail : ∀ k (hk1 : k < zt.length) (hk2 : k < xt.length) (hk3 : k < yt.length),
              zt[k] = (xt[k] : ZMod q) * a + yt[k] := fun k hk1 hk2 hk3 =>
            hpt (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2) (Nat.succ_lt_succ hk3)
          cases bh <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ih accX accY xt yt zt (Nat.succ.inj hxy) (Nat.succ.inj hzy) htail
          · rw [h0, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              show accX * a + accY + ((xh : ZMod q) * a + yh) =
                (accX + (xh : ZMod q)) * a + (accY + yh) by ring]
            exact ih (accX + (xh : ZMod q)) (accY + yh) xt yt zt
              (Nat.succ.inj hxy) (Nat.succ.inj hzy) htail

private theorem watersScalarHash_linear (q len : ℕ) [NeZero q] (a : ZMod q)
    (xT : Fin len → ℕ) (yT zT : Fin len → ZMod q)
    (hz : ∀ i, zT i = (xT i : ZMod q) * a + yT i) (ident : List Bool) :
    (watersSumXT (List.ofFn fun i => (zT i).val) ident : ZMod q) =
      (watersSumXT (List.ofFn xT) ident : ZMod q) * a +
        (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q) := by
  have hx1 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (zT i).val) ident
  have hx2 := watersScalarHash_eq_nat q 0 (List.ofFn xT) ident
  have hx3 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (yT i).val) ident
  simp only [zero_add] at hx1 hx2 hx3
  rw [← hx1, ← hx2, ← hx3]
  dsimp only [watersScalarHash]
  have hfres := list_foldl_waters_linear_zmod q a ident 0 0 (List.ofFn xT) (List.ofFn yT)
    (List.ofFn zT) (by simp only [List.length_ofFn]) (by simp only [List.length_ofFn])
    (fun k _ _ _ => by simp only [List.getElem_ofFn, hz])
  simp only [List.map_ofFn, Function.comp_def, zero_mul, zero_add] at hfres
  simpa only [Nat.cast_zero] using hfres

private theorem watersSim_hash_mskUZero (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len _n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident : List Bool) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let msk := (watersSetupDet P dn len a b zH zT).2
    let fZ : ZMod q := (watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q)
    watersHashWord P.G₀ dn (mskUZero msk) ident =
      P.G₀.encode dn ((fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) •
        P.G₀.generator dn) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT msk fZ
  dsimp only [msk, watersSetupDet]
  have hzHead : zH • P.G₀.generator dn = (zH.val : ZMod q) • P.G₀.generator dn := by
    rw [ZMod.natCast_zmod_val]
  have hzTail : (List.ofFn fun i => P.G₀.encode dn (zT i • P.G₀.generator dn)) =
      List.map (P.G₀.encode dn)
        (List.map (fun z : ℕ => (z : ZMod q) • P.G₀.generator dn)
          (List.ofFn fun i => (zT i).val)) :=
    List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, ZMod.natCast_zmod_val]
  rw [mskUZero_packMSK, hzHead, hzTail, ← List.map_cons,
    watersHashWord_encode, watersTypedHash_smul, watersScalarHash_eq_nat, Nat.cast_add,
    ZMod.natCast_zmod_val, watersScalarHash_linear q len a xT yT zT (fun _ => rfl),
    show (zH : ZMod q) = (fH : ZMod q) * a + yH from rfl]
  rw [show fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) =
    ((fH : ZMod q) + watersSumXT (List.ofFn xT) ident) * a +
      (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) by
    dsimp only [fZ]; rw [zmod_watersSimFMod]]
  congr 2; ring

private theorem watersSimKeyWord_eq_keyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident : List Bool) (hlen : ident.length = len)
    (r : ZMod (P.G₀.order dn))
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) ident ≠ 0) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    let fZ : ZMod q := (watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q)
    watersSimKeyWord P c ident r.val =
      (watersKeyGenDet P dn len msk ident (r - b * fZ⁻¹), false) := by
  have _ : Fact (P.G₀.order dn).Prime := ⟨P.G₀.prime_order dn⟩
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk fZ
  have hpos : 0 < q := (P.G₀.prime_order dn).pos
  have hlt : watersSimFMod q kIdx m xH (List.ofFn xT) ident < q := Nat.mod_lt _ hpos
  have hfZ_ne : fZ ≠ 0 := fun h0 =>
    hf (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ q).mp h0) hlt)
  have hcop : Nat.Coprime (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q :=
    ((P.G₀.prime_order dn).coprime_iff_not_dvd.mpr fun hd =>
      hf (Nat.eq_zero_of_dvd_of_lt hd hlt)).symm
  have hinvF : (BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q : ZMod q) =
      fZ⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hcop, ZMod.natCast_zmod_val]
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn len n m kIdx xH xT a b yH yT
  have hhash := watersSim_hash_mskUZero P dn len n m kIdx xH xT a b yH yT ident
  have hfbeq : (watersSimFMod q kIdx m xH (List.ofFn xT) ident == 0) = false :=
    beq_false_of_ne hf
  have hmskSec : mskSecretWord msk = P.G₀.encode dn ((a * b) • P.G₀.generator dn) := by
    dsimp only [msk, watersSetupDet]; rw [mskSecretWord_packMSK]
  have hdc : c.desc = dn := rfl
  have hfmod : (c.xH + watersSumXT c.xT ident + (q - c.kIdx * c.mMod % q)) % q =
      watersSimFMod q kIdx m xH (List.ofFn xT) ident := rfl
  have hu0 : c.u0Words = mskUZero msk := heqv.2
  have hjMod : (((c.yH + watersSumXT c.yT ident) % q : ℕ) : ZMod q) =
      yH + (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q) := by
    change (((yH.val + watersSumXT (List.ofFn fun i => (yT i).val) ident) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  have hcoeff1 : (((q - ((c.yH + watersSumXT c.yT ident) % q *
      BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q) % q) % q : ℕ) :
      ZMod q) =
      -((yH + (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q)) * fZ⁻¹) := by
    rw [ZMod.natCast_mod, zmod_neg_mod, Nat.cast_mul, hjMod, hinvF]
  have hcoeff2 : (((q - BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q % q) %
      q : ℕ) : ZMod q) = -fZ⁻¹ := by
    rw [ZMod.natCast_mod, zmod_neg_mod, hinvF]
  dsimp only [q] at hfmod hcoeff1 hcoeff2
  dsimp only [watersSimKeyWord, watersKeyGenDet]
  rw [hdc]
  simp only [hfmod]
  rw [hfbeq, hu0, hhash, hmskSec,
    show c.rightZeroWord = P.G₀.encode dn (b • P.G₀.generator dn) from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, beq_self_eq_true, Prod.mk.injEq, and_true,
    P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val, hcoeff1, hcoeff2, ← mul_smul,
    ← add_smul]
  have h1 : r * (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) +
        -((yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) * fZ⁻¹) * b =
      a * b + (r - b * fZ⁻¹) *
        (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) := by
    calc _ = b * (fZ⁻¹ * fZ) * a +
          (r - b * fZ⁻¹) * (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) := by
            ring
      _ = _ := by rw [inv_mul_cancel₀ hfZ_ne, mul_one]; ring
  rw [h1, show r + -fZ⁻¹ * b = r - b * fZ⁻¹ by ring]

private theorem watersSimChallengeCT_eq_encryptDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len _n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b c yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident mWord : List Bool) (hlen : ident.length = len)
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) ident = 0) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let keys := watersSetupDet P dn len a b zH zT
    watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
      (P.GT.encode dn ((a * b * c) • P.GT.generator dn)) mWord yH.val
      (List.ofFn fun i => (yT i).val) ident =
      watersEncryptDet P dn len keys.1 ident mWord c := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT keys
  have hfZ : (watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q) = 0 := by
    rw [hf, Nat.cast_zero]
  have hpair : P.pairEncoded (dn, mpkG2Zero keys.1, mpkG1One keys.1) =
      P.GT.encode dn ((b * a) • P.GT.generator dn) := by
    dsimp only [keys, watersSetupDet]
    rw [mpkG2Zero_packMPK, mpkG1One_packMPK]
    rw [P.pairEncoded_encode, P.pair_smul_generator_smul_generator]
  have hhash : watersHashWord P.G₁.toFamily dn (mpkUOne keys.1) ident =
      P.G₁.encode dn ((yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) •
        P.G₁.generator dn) := by
    dsimp only [keys, watersSetupDet]
    have hzHead : zH • P.G₁.generator dn = (zH.val : ZMod q) • P.G₁.generator dn := by
      rw [ZMod.natCast_zmod_val]
    have hzTail : (List.ofFn fun i => P.G₁.encode dn (zT i • P.G₁.generator dn)) =
        List.map (P.G₁.encode dn)
          (List.map (fun z : ℕ => (z : ZMod q) • P.G₁.generator dn)
            (List.ofFn fun i => (zT i).val)) :=
      List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i _ _ => by
        simp only [List.getElem_map, List.getElem_ofFn, ZMod.natCast_zmod_val]
    rw [mpkUOne_packMPK, hzHead, hzTail, ← List.map_cons,
      watersHashWord_encode, watersTypedHash_smul, watersScalarHash_eq_nat, Nat.cast_add,
      ZMod.natCast_zmod_val, watersScalarHash_linear q len a xT yT zT (fun _ => rfl),
      show (zH : ZMod q) = (fH : ZMod q) * a + yH from rfl]
    have h0 : (fH : ZMod q) + (watersSumXT (List.ofFn xT) ident : ZMod q) = 0 := by
      rw [← zmod_watersSimFMod, hfZ]
    rw [show (fH : ZMod q) * a + yH + ((watersSumXT (List.ofFn xT) ident : ZMod q) * a +
        (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q)) =
        ((fH : ZMod q) + (watersSumXT (List.ofFn xT) ident : ZMod q)) * a +
        (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) by ring, h0, zero_mul, zero_add]
  dsimp only [watersSimChallengeCT, watersEncryptDet]
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  rw [hpair, hhash, P.GT.smul_encode, P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.smul_encode,
    ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ← mul_smul,
    ← mul_smul, ← mul_smul]
  simp only [show c * (b * a) = a * b * c by ring,
    show c * (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) =
      (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) * c by ring]

private noncomputable def realLoggingKeyHandler (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx mMod xH : ℕ) (xT : List ℕ) (msk : List Bool)
    (request : Unit × List Bool) (state : WatersSimState) : PMF (List Bool × WatersSimState) :=
  let q := P.G₀.order dn
  if request.2.length == len then
    let fZero := watersSimFMod q kIdx mMod xH xT request.2 == 0
    (watersKeyGenUnif P dn len msk request.2).map fun sk =>
      (sk, ⟨state.aborted || fZero, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private theorem identicalUntilBad_watersSim_realLogging_zero (P : PairingGroupFamily)
    (dn : P.G₀.Desc) (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (qry : List Bool) (st st' : WatersSimState)
    (hst' : ¬st'.aborted = true)
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) qry = 0)
    (res : List Bool) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b ((fH : ZMod q) * a + yH)
      (fun i => (xT i : ZMod q) * a + yT i)).2
    (PMF.map (fun r : ZMod q => ((watersSimKeyWord P c qry r.val).1,
        ⟨st.aborted || (watersSimKeyWord P c qry r.val).2, qry :: st.queried⟩))
      (PMF.uniformOfFintype (ZMod q))) (res, st') =
    (PMF.map (fun sk => (sk, ⟨st.aborted || (watersSimFMod q kIdx m xH
        (List.ofFn xT) qry == 0), qry :: st.queried⟩))
      (PMF.map (watersKeyGenDet P dn len msk qry) (PMF.uniformOfFintype (ZMod q)))) (res, st') := by
  intro q fH c msk
  have hzeroL : (PMF.map (fun r : ZMod q => ((watersSimKeyWord P c qry r.val).1,
        ⟨st.aborted || (watersSimKeyWord P c qry r.val).2, qry :: st.queried⟩))
      (PMF.uniformOfFintype (ZMod q))) (res, st') = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun r => ?_
    by_cases hprod : ((watersSimKeyWord P c qry r.val).1,
        ⟨st.aborted || (watersSimKeyWord P c qry r.val).2, qry :: st.queried⟩) = (res, st')
    · exfalso
      have hs : (watersSimKeyWord P c qry r.val).2 = true := by
        dsimp only [watersSimKeyWord, c, watersSimCallerUnifM]
        simp only [watersSimFMod] at hf
        simp only [hf, beq_self_eq_true, ↓reduceIte]
      have ha := congrArg (fun p : List Bool × WatersSimState => p.2.aborted) hprod
      simp only [hs, Bool.or_true] at ha
      exact hst' ha.symm
    · simp only [Ne.symm hprod, ↓reduceIte]
  have hzeroR : (PMF.map (fun sk => (sk, ⟨st.aborted || (watersSimFMod q kIdx m xH
        (List.ofFn xT) qry == 0), qry :: st.queried⟩))
      (PMF.map (watersKeyGenDet P dn len msk qry) (PMF.uniformOfFintype (ZMod q))))
      (res, st') = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun sk => ?_
    by_cases hprod : (sk, ⟨st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry == 0),
        qry :: st.queried⟩) = (res, st')
    · exfalso
      have ha := congrArg (fun p : List Bool × WatersSimState => p.2.aborted) hprod
      dsimp only [q] at ha
      rw [hf, beq_self_eq_true, Bool.or_true] at ha
      exact hst' ha.symm
    · simp only [Ne.symm hprod, ↓reduceIte]
  rw [hzeroL, hzeroR]

private theorem absorb_watersSimKeyHandlerUnif (P : PairingGroupFamily) (len : ℕ)
    (c : WatersSimCaller P) :
    ∀ q (s : WatersSimState), s.aborted = true →
      ∀ x ∈ (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (watersSimKeyHandlerUnif P len c) q s).support, x.2.aborted = true := by
  intro q s hs x hx
  cases q with
  | inl finN =>
    simp only [StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨r, _, rfl⟩ := hx
    exact hs
  | inr qry =>
    simp only [watersSimKeyHandlerUnif] at hx
    by_cases hlen : qry.2.length = len
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hx
      obtain ⟨r, _, rfl⟩ := hx
      simp only [hs, Bool.true_or]
    · simp only [hlen, beq_iff_eq, ↓reduceIte, PMF.mem_support_pure_iff] at hx
      rcases hx with rfl
      exact hs

private theorem absorb_realLoggingKeyHandler (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx m xH : ℕ) (xT : List ℕ) (msk : List Bool) :
    ∀ q (s : WatersSimState), s.aborted = true →
      ∀ x ∈ (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (realLoggingKeyHandler P dn len kIdx m xH xT msk) q s).support, x.2.aborted = true := by
  intro q s hs x hx
  cases q with
  | inl finN =>
    simp only [StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨r, _, rfl⟩ := hx
    exact hs
  | inr qry =>
    simp only [realLoggingKeyHandler] at hx
    by_cases hlen : qry.2.length = len
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hx
      obtain ⟨r, _, rfl⟩ := hx
      simp only [hs, Bool.true_or]
    · simp only [hlen, beq_iff_eq, ↓reduceIte, PMF.mem_support_pure_iff] at hx
      rcases hx with rfl
      exact hs

private theorem identicalUntilBad_watersSim_realLogging (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (watersSimKeyHandlerUnif P len c))
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk))
      (fun st => st.aborted = true) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk
  refine ⟨?_, absorb_watersSimKeyHandlerUnif P len c,
    absorb_realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk⟩
  intro req st _ res st' hst'
  cases req with
  | inl finN => rfl
  | inr qry =>
    change (watersSimKeyHandlerUnif P len c qry st) (res, st') =
      (realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk qry st) (res, st')
    dsimp only [watersSimKeyHandlerUnif, realLoggingKeyHandler]
    by_cases hlen : qry.2.length = len
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, watersKeyGenUnif]
      by_cases hf : watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 = 0
      · exact identicalUntilBad_watersSim_realLogging_zero P dn len n m kIdx xH xT a b yH yT
          qry.2 st st' hst' hf res
      · change (PMF.map (fun r : ZMod q => ((watersSimKeyWord P c qry.2 r.val).1,
            WatersSimState.mk (st.aborted || (watersSimKeyWord P c qry.2 r.val).2)
              (qry.2 :: st.queried))) (PMF.uniformOfFintype (ZMod q))) (res, st') =
          (PMF.map (fun sk => (sk, WatersSimState.mk
            (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
            (qry.2 :: st.queried))) (PMF.map (watersKeyGenDet P dn len msk qry.2)
            (PMF.uniformOfFintype (ZMod q)))) (res, st')
        have heqR (r : ZMod q) : ((watersSimKeyWord P c qry.2 r.val).1,
            WatersSimState.mk (st.aborted || (watersSimKeyWord P c qry.2 r.val).2)
              (qry.2 :: st.queried)) =
            (watersKeyGenDet P dn len msk qry.2 (r - b *
              (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹),
            WatersSimState.mk
              (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
              (qry.2 :: st.queried)) := by
          rw [watersSimKeyWord_eq_keyGenDet P dn len n m kIdx xH xT a b yH yT qry.2 hlen r hf,
            beq_false_of_ne hf]
        simp_rw [heqR]
        rw [PMF.map_comp]
        have he := _root_.Cslib.Probability.PMF.uniformOfFintype_map_equiv
          (Equiv.subRight (b * (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹))
        have hcomp : PMF.map (fun r : ZMod q => (watersKeyGenDet P dn len msk qry.2
              (r - b * (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹),
              WatersSimState.mk
                (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
                (qry.2 :: st.queried))) (PMF.uniformOfFintype (ZMod q)) =
            PMF.map (fun r : ZMod q => (watersKeyGenDet P dn len msk qry.2 r,
              WatersSimState.mk
                (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
                (qry.2 :: st.queried))) (PMF.uniformOfFintype (ZMod q)) := by
          change PMF.map ((fun r : ZMod q => (watersKeyGenDet P dn len msk qry.2 r,
            WatersSimState.mk
              (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
              (qry.2 :: st.queried))) ∘ ⇑(Equiv.subRight (b *
                (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹)))
            (PMF.uniformOfFintype (ZMod q)) = _
          rw [← PMF.map_comp, he]
        exact congrArg (fun p : PMF (List Bool × WatersSimState) => p (res, st')) hcomp
    · simp only [hlen, beq_iff_eq, ↓reduceIte]

private theorem aborted_eq_any_realLogging (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx m xH : ℕ) (xT : List ℕ) (msk : List Bool) :
    ∀ {α : Type} (prog : WordOracleComp Unit α) (st : WatersSimState) (res : α × WatersSimState),
      st.aborted = st.queried.any (fun q => q.length == len &&
        (watersSimFMod (P.G₀.order dn) kIdx m xH xT q == 0)) →
      res ∈ ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
          (realLoggingKeyHandler P dn len kIdx m xH xT msk))
        prog).run st).support →
      res.2.aborted = res.2.queried.any (fun q => q.length == len &&
        (watersSimFMod (P.G₀.order dn) kIdx m xH xT q == 0)) := by
  intro α prog st res hinv hmem
  refine OracleComp.induction
    (motive := fun p => ∀ st' : WatersSimState,
      st'.aborted = st'.queried.any (fun q => q.length == len &&
        (watersSimFMod (P.G₀.order dn) kIdx m xH xT q == 0)) →
      res ∈ ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
          (realLoggingKeyHandler P dn len kIdx m xH xT msk))
        p).run st').support →
      res.2.aborted = res.2.queried.any (fun q => q.length == len &&
        (watersSimFMod (P.G₀.order dn) kIdx m xH xT q == 0)))
    (fun _ st' hinv' hmem' => by
      simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff] at hmem'
      rcases hmem' with ⟨rfl, rfl⟩
      exact hinv')
    (fun q cont ih st' hinv' hmem' => ?_) prog st hinv hmem
  change res ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
        (realLoggingKeyHandler P dn len kIdx m xH xT msk))
      (OracleComp.query q >>= cont)).run st').support at hmem'
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem'
  obtain ⟨y, hy, hy2⟩ := hmem'
  refine ih y.1 y.2 ?_ hy2
  cases q with
  | inl finN =>
    simp only [StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨r, _, rfl⟩ := hy
    exact hinv'
  | inr qry =>
    simp only [realLoggingKeyHandler] at hy
    by_cases hlen : qry.2.length = len
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hy
      obtain ⟨sk, _, rfl⟩ := hy
      simp only [List.any_cons, hlen, beq_self_eq_true, Bool.true_and, ← hinv', Bool.or_comm]
    · simp only [hlen, beq_iff_eq, ↓reduceIte, PMF.mem_support_pure_iff] at hy
      rcases hy with rfl
      have hbf : (qry.2.length == len) = false := beq_false_of_ne hlen
      simp only [List.any_cons, hbf, Bool.false_and, Bool.false_or, hinv']

private theorem map_queried_run_interpret_realLogging (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx m xH : ℕ) (xT : List ℕ) (msk : List Bool) {α : Type}
    (prog : WordOracleComp Unit α) (st : WatersSimState) :
    PMF.map (fun x : α × WatersSimState => (x.1, x.2.queried))
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
            (realLoggingKeyHandler P dn len kIdx m xH xT msk))
          prog).run st) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
          (ibeKeyOracleUnif P dn len msk))
        prog).run st.queried := by
  have hsim := OracleComp.run_interpret_simulation
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
      (realLoggingKeyHandler P dn len kIdx m xH xT msk))
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
      (ibeKeyOracleUnif P dn len msk))
    (fun s => PMF.pure s.queried) ?_ prog st
  · simpa only [PMF.map, PMF.pure_bind, Function.comp_def] using hsim
  · intro q s
    cases q with
    | inl finN =>
      simp only [StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
      rfl
    | inr qry =>
      simp only [realLoggingKeyHandler, ibeKeyOracleUnif, PMF.pure_bind]
      by_cases hlen : qry.2.length = len
      · simp only [hlen, beq_self_eq_true, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
      · simp only [hlen, beq_iff_eq, ↓reduceIte, PMF.map, PMF.pure_bind, Function.comp_def,
          watersKeyGenUnif]

private theorem waters_run_interpret_absorb {ι α : Type} {spec : ι → Type}
    (h : (q : ι) → StateT WatersSimState PMF (spec q))
    (habsorb : ∀ q s, s.aborted = true → ∀ x ∈ (h q s).support, x.2.aborted = true)
    (prog : OracleComp spec α) (s : WatersSimState) (a : α) (s' : WatersSimState)
    (hst : s.aborted = true)
    (hmem : (a, s') ∈ ((OracleComp.interpret h prog).run s).support) : s'.aborted = true := by
  refine OracleComp.induction
    (motive := fun p => ∀ st : WatersSimState, st.aborted = true →
      (a, s') ∈ ((OracleComp.interpret h p).run st).support → s'.aborted = true)
    (fun x st hst' hm => by
      simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨rfl, rfl⟩; exact hst')
    (fun q cont ih st hst' hm => ?_) prog s hst hmem
  change (a, s') ∈ ((OracleComp.interpret h (OracleComp.query q >>= cont)).run st).support at hm
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hm
  obtain ⟨y, hy, hy2⟩ := hm
  exact ih y.1 y.2 (habsorb q st hst' y hy) hy2

private theorem queried_len_le_of_isQueryBounded {S α : Type}
    (qlist : S → List (List Bool))
    (h : Unit × List Bool → StateT S PMF (List Bool))
    (hstep : ∀ req st x, x ∈ ((h req).run st).support →
      (qlist x.2).length ≤ (qlist st).length + 1)
    {prog : WordOracleComp Unit α} {Q : ℕ} (hq : ProbOracleComp.IsQueryBounded prog Q) :
    ∀ (s : S) (res : α × S),
      res ∈ ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1)))) h)
        prog).run s).support →
      (qlist res.2).length ≤ (qlist s).length + Q := by
  induction hq with
  | pure a n =>
    intro s res hmem
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hmem
    subst hmem; exact Nat.le_add_right _ _
  | liftBind q cont m _ ih =>
    intro s res hmem
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨y, hy, hy2⟩ := hmem
    have ih' := ih y.1 y.2 res hy2
    cases q with
    | inl finN =>
      simp only [StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
      obtain ⟨r, _, rfl⟩ := hy
      simpa only [Sum.elim_inl, Nat.add_zero] using ih'
    | inr qry =>
      have hy' := hstep qry s y hy
      simp only [Sum.elim_inr]
      omega

private def goodWatersSeedPred (q len kIdx m xH : ℕ) (xT : List ℕ)
    (ident : List Bool) (queried : List (List Bool)) : Bool :=
  (watersSimFMod q kIdx m xH xT ident == 0) &&
    queried.all (fun qry => !(qry.length == len && watersSimFMod q kIdx m xH xT qry == 0))

private noncomputable def watersSimBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    PMF Bool :=
  let dn := d n
  let q := P.G₀.order dn
  let caller := watersSimCallerUnifM P dn (ℓ n) n (Cslib.Probability.dyadicSize (M_bound n))
    a b kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH yT
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
      (watersSimKeyHandlerUnif P (ℓ n) caller))
    (adv.choose n caller.mpk)).run ⟨false, []⟩).bind fun out1 =>
  let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
    (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
    (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
      (watersSimKeyHandlerUnif P (ℓ n) caller))
    (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
    !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n caller.mpk
        (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
      !(out2.2.queried.contains out1.1.1.1) &&
      (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT out1.1.1.1 == 0) &&
      out2.1

private noncomputable def watersLogBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    PMF Bool :=
  let dn := d n
  let q := P.G₀.order dn
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
  let zH := (fH : ZMod q) * a + yH
  let zT := fun i => (xT i : ZMod q) * a + yT i
  let xTList := List.ofFn fun i => (xT i).val
  let keys := watersSetupDet P dn (ℓ n) a b zH zT
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
      (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
    (adv.choose n keys.1)).run ⟨false, []⟩).bind fun out1 =>
  let ct := watersEncryptDet P dn (ℓ n) keys.1 out1.1.1.1
    (if bit then out1.1.1.2.2 else out1.1.1.2.1) c
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
      (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
    (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
    !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n keys.1
        (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
      !(out2.2.queried.contains out1.1.1.1) &&
      (watersSimFMod q kIdx.val m xH.val xTList out1.1.1.1 == 0) &&
      out2.1

private theorem watersSim_term_eq_realLogging (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n)))
    (out1 : ((List Bool × List Bool × List Bool) × List Bool) × WatersSimState)
    (out2 : Bool × WatersSimState) :
    let dn := d n
    let q := P.G₀.order dn
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    let xTList := List.ofFn fun i => (xT i).val
    let caller := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx.val xH.val xTList yH yT
    let keys := watersSetupDet P dn (ℓ n) a b zH zT
    let hSim := OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
      (watersSimKeyHandlerUnif P (ℓ n) caller)
    let hLog := OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
      (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2)
    let ctSim := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
      (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
      (if bit then out1.1.1.2.2 else out1.1.1.2.1) caller.yH caller.yT out1.1.1.1
    let ctLog := watersEncryptDet P dn (ℓ n) keys.1 out1.1.1.1
      (if bit then out1.1.1.2.2 else out1.1.1.2.1) c
    let cond : Bool := !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n keys.1
        (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
      !(out2.2.queried.contains out1.1.1.1) &&
      (watersSimFMod q kIdx.val m xH.val xTList out1.1.1.1 == 0) && out2.1
    ((OracleComp.interpret hSim (adv.choose n caller.mpk)).run ⟨false, []⟩) out1 *
      (if cond = true then
        ((OracleComp.interpret hSim (adv.guess n out1.1.2 ctSim)).run out1.2) out2
      else 0) =
    ((OracleComp.interpret hLog (adv.choose n keys.1)).run ⟨false, []⟩) out1 *
      (if cond = true then
        ((OracleComp.interpret hLog (adv.guess n out1.1.2 ctLog)).run out1.2) out2
      else 0) := by
  intro dn q m fH zH zT xTList caller keys hSim hLog ctSim ctLog cond
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  have hib := identicalUntilBad_watersSim_realLogging P dn (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  by_cases hcond : cond = true
  · simp only [hcond, ↓reduceIte]
    have hcond' := hcond
    dsimp only [cond] at hcond'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond'
    have hna2 : ¬out2.2.aborted = true := by simp [hcond'.1.1.1.1]
    have hvalid : watersValidEncoded P d ℓ isElemT n keys.1
        (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true := hcond'.1.1.1.2
    have hlen : out1.1.1.1.length = ℓ n := by
      simp only [watersValidEncoded, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.1.1.1
    have hf0 : watersSimFMod q kIdx.val m xH.val xTList out1.1.1.1 = 0 :=
      beq_iff_eq.mp hcond'.1.2
    have hct : ctSim = ctLog := watersSimChallengeCT_eq_encryptDet P dn (ℓ n) n m kIdx.val xH.val
      (fun i => (xT i).val) a b c yH yT out1.1.1.1
      (if bit then out1.1.1.2.2 else out1.1.1.2.1) hlen hf0
    by_cases hna1 : out1.2.aborted = true
    · have h0S : ((OracleComp.interpret hSim (adv.guess n out1.1.2 ctSim)).run out1.2) out2 = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hna2 (waters_run_interpret_absorb hSim
          (absorb_watersSimKeyHandlerUnif P (ℓ n) caller) _ _ out2.1 out2.2 hna1 hm)
      have h0L : ((OracleComp.interpret hLog (adv.guess n out1.1.2 ctLog)).run out1.2) out2 = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hna2 (waters_run_interpret_absorb hLog
          (absorb_realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2)
          _ _ out2.1 out2.2 hna1 hm)
      rw [h0S, h0L, mul_zero, mul_zero]
    · rw [heqv.1, hct, hib.run_apply (adv.choose n keys.1) ⟨false, []⟩ out1.1 out1.2 hna1,
        hib.run_apply (adv.guess n out1.1.2 ctLog) out1.2 out2.1 out2.2 hna2]
  · have hcf : cond = false := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, mul_zero]

private theorem watersSimBody_eq_realLogging (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true =
      (watersLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true := by
  let dn := d n
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let xTList := List.ofFn fun i => (xT i).val
  let caller := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx.val xH.val xTList yH yT
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  dsimp only [watersSimBody, watersLogBody, PMF.map]
  simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, mul_ite, mul_one, mul_zero]
  refine tsum_congr fun out1 => ?_
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun out2 => ?_
  have hterm := watersSim_term_eq_realLogging P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT
    yH yT out1 out2
  dsimp only at hterm
  simp only [mul_ite, mul_zero, eq_comm (a := true)]
  conv_lhs =>
    arg 1
    rw [heqv.1, show caller.kIdx = kIdx.val from rfl, show caller.mMod = m from rfl,
      show caller.xH = xH.val from rfl, show caller.xT = xTList from rfl]
  simpa only [mul_ite, mul_zero] using hterm

private noncomputable def watersOutcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    PMF (Bool × List Bool × List (List Bool)) :=
  let dn := d n
  let keys := watersSetupDet P dn (ℓ n) a b zH zT
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
      (ibeKeyOracleUnif P dn (ℓ n) keys.2))
    (adv.choose n keys.1)).run []).bind fun out1 =>
  match out1.1 with
  | ((ident, m0, m1), state1) =>
    if watersValidEncoded P d ℓ isElemT n keys.1 (ident, m0) (ident, m1) = true then
      let ct := watersEncryptDet P dn (ℓ n) keys.1 ident (if bit then m1 else m0) c
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (PMF.uniformOfFintype (Fin (m + 1))))
          (ibeKeyOracleUnif P dn (ℓ n) keys.2))
        (adv.guess n state1 ct)).run out1.2).map fun out2 =>
        (out2.1 && !(out2.2.contains ident), ident, out2.2)
    else PMF.pure (false, ident, out1.2)

private theorem watersLogBody_guess_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n)))
    (out1 : ((List Bool × List Bool × List Bool) × List Bool) × WatersSimState)
    (hab1 : out1.2.aborted = out1.2.queried.any fun qry =>
      qry.length == ℓ n &&
      watersSimFMod (P.G₀.order (d n)) kIdx.val (Cslib.Probability.dyadicSize (M_bound n))
        xH.val (List.ofFn fun i => (xT i).val) qry == 0) :
    let dn := d n
    let q := P.G₀.order dn
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    let xTList := List.ofFn fun i => (xT i).val
    let keys := watersSetupDet P dn (ℓ n) a b zH zT
    let ct := watersEncryptDet P dn (ℓ n) keys.1 out1.1.1.1
      (if bit then out1.1.1.2.2 else out1.1.1.2.1) c
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
        (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
      (adv.guess n out1.1.2 ct)).run out1.2).map (fun out2 =>
        !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n keys.1
            (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
          !(out2.2.queried.contains out1.1.1.1) &&
          (watersSimFMod q kIdx.val m xH.val xTList out1.1.1.1 == 0) && out2.1) =
    PMF.map (fun x : Bool × List (List Bool) =>
        if watersValidEncoded P d ℓ isElemT n keys.1
            (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true then
          x.1 && !(x.2.contains out1.1.1.1) &&
            goodWatersSeedPred q (ℓ n) kIdx.val m xH.val xTList out1.1.1.1 x.2
        else false)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
          (ibeKeyOracleUnif P dn (ℓ n) keys.2))
        (adv.guess n out1.1.2 ct)).run out1.2.queried) := by
  intro dn q m fH zH zT xTList keys ct
  rw [← map_queried_run_interpret_realLogging P dn (ℓ n) kIdx.val m xH.val xTList keys.2
    (adv.guess n out1.1.2 ct) out1.2, PMF.map_comp]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun out2 ho2 => ?_
  have hab2 := aborted_eq_any_realLogging P dn (ℓ n) kIdx.val m xH.val xTList keys.2
    (adv.guess n out1.1.2 ct) out1.2 out2 hab1 ho2
  have hnot : (!out2.2.aborted) = out2.2.queried.all (fun qry =>
      !(qry.length == ℓ n && watersSimFMod q kIdx.val m xH.val xTList qry == 0)) := by
    rw [hab2]
    cases hAny : out2.2.queried.any (fun qry =>
        qry.length == ℓ n && watersSimFMod q kIdx.val m xH.val xTList qry == 0)
    · simp only [Bool.not_false]
      symm
      rw [List.all_eq_true]
      intro qry hq
      have hf := List.any_eq_false.mp hAny qry hq
      simp only [Bool.not_eq_true', hf]
    · simp only [Bool.not_true]
      obtain ⟨qry, hq, hp⟩ := List.any_eq_true.mp hAny
      exact (Bool.eq_false_iff.mpr fun hall => by
        have h := List.all_eq_true.mp hall qry hq
        simp only [hp, Bool.not_true, Bool.false_eq_true] at h).symm
  dsimp only [Function.comp_def, goodWatersSeedPred]
  rw [hnot]
  by_cases hv : watersValidEncoded P d ℓ isElemT n keys.1
      (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true
  · simp only [hv, ↓reduceIte, Bool.and_true, Bool.and_assoc]
    exact (by decide : ∀ A B C D : Bool,
      (A && (B && (C && D))) = (D && (B && (C && A)))) _ _ _ _
  · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Bool.false_and]

private theorem watersLogBody_eq_outcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    let dn := d n
    let q := P.G₀.order dn
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    let xTList := List.ofFn fun i => (xT i).val
    watersLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT =
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
        r.1 && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val xTList r.2.1 r.2.2 := by
  intro dn q m fH zH zT xTList
  let keys := watersSetupDet P dn (ℓ n) a b zH zT
  dsimp only [watersLogBody, watersOutcomeStep]
  have h1 :
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
          (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
        (adv.choose n keys.1)).run ⟨false, []⟩).bind (fun out1 =>
          let ct := watersEncryptDet P dn (ℓ n) keys.1 out1.1.1.1
            (if bit then out1.1.1.2.2 else out1.1.1.2.1) c
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
              (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
            (adv.guess n out1.1.2 ct)).run out1.2).map fun out2 =>
            !out2.2.aborted &&
              watersValidEncoded P d ℓ isElemT n keys.1
                (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) &&
              !(out2.2.queried.contains out1.1.1.1) &&
              (watersSimFMod q kIdx.val m xH.val xTList out1.1.1.1 == 0) && out2.1) =
      (PMF.map (fun x : ((List Bool × List Bool × List Bool) × List Bool) × WatersSimState =>
          (x.1, x.2.queried))
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
            (realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2))
          (adv.choose n keys.1)).run ⟨false, []⟩)).bind fun out1 =>
        let ct := watersEncryptDet P dn (ℓ n) keys.1 out1.1.1.1
          (if bit then out1.1.1.2.2 else out1.1.1.2.1) c
        PMF.map (fun x : Bool × List (List Bool) =>
            if watersValidEncoded P d ℓ isElemT n keys.1
                (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true then
              x.1 && !(x.2.contains out1.1.1.1) &&
                goodWatersSeedPred q (ℓ n) kIdx.val m xH.val xTList out1.1.1.1 x.2
            else false)
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (PMF.uniformOfFintype (Fin (k + 1))))
              (ibeKeyOracleUnif P dn (ℓ n) keys.2))
            (adv.guess n out1.1.2 ct)).run out1.2) := by
    rw [PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out1 ho1 => ?_
    have hab1 := aborted_eq_any_realLogging P dn (ℓ n) kIdx.val m xH.val xTList keys.2
      (adv.choose n keys.1) ⟨false, []⟩ out1 rfl ho1
    exact watersLogBody_guess_eq P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT out1 hab1
  rw [h1, map_queried_run_interpret_realLogging, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun out1 => ?_)
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, q1⟩
  dsimp only [keys, dn]
  by_cases hv : watersValidEncoded P d ℓ isElemT n
      (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (ident, m0) (ident, m1) = true
  · simp only [hv, ↓reduceIte, PMF.map_comp, Function.comp_def, Bool.and_assoc]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    trans PMF.pure false
    · exact PMF.map_const _ false
    · dsimp only [PMF.map]; rw [PMF.pure_bind]
      simp only [Function.comp_def, Bool.false_and]

private noncomputable def watersOutcomePMF (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    PMF (Bool × List Bool × List (List Bool)) :=
  let q := P.G₀.order (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
            watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT

private theorem watersIBEUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    watersIBEUnifGame P d ℓ isElemT adv bit n =
      (watersOutcomePMF P d ℓ isElemT adv bit n).map Prod.fst := by
  let dn := d n
  let q := P.G₀.order dn
  dsimp only [watersIBEUnifGame, watersSetupUnif, watersOutcomePMF, watersOutcomeStep]
  simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun b => ?_))
  conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  refine congrArg (PMF.bind _) (funext fun zH => ?_)
  conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  refine congrArg (PMF.bind _) (funext fun zT => ?_)
  conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  refine congrArg (PMF.bind _) (funext fun out1 => ?_)
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
  dsimp only [dn, q]
  by_cases hv : watersValidEncoded P d ℓ isElemT n
      (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (ident, m0) (ident, m1) = true
  · have hlen : (ident.length == ℓ n) = true := by
      simp only [watersValidEncoded, Bool.and_eq_true] at hv; exact hv.1.1.1
    dsimp only [watersEncryptUnif]
    simp only [hv, ↓reduceIte, hlen, PMF.bind_map, PMF.map_comp, Function.comp_def]
  · have hvf : watersValidEncoded P d ℓ isElemT n
        (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (ident, m0) (ident, m1) = false :=
      Bool.eq_false_iff.mpr hv
    dsimp only [PMF.map]
    simp only [hvf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_const,
      Function.comp_def]

private theorem watersLog_shift_eq_outcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n))) :
    let q := P.G₀.order (d n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    ((PMF.uniformOfFintype (ZMod q)).bind fun yH =>
      (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
        watersLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun zH =>
      (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
        (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
          r.1 && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val
            (List.ofFn fun i => (xT i).val) r.2.1 r.2.2) := by
  intro q m
  let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
  simp only [watersLogBody_eq_outcomeStep]
  refine Eq.trans ?_ (_root_.Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    (Equiv.addLeft ((fH : ZMod q) * a)) _)
  refine congrArg (PMF.bind _) (funext fun yH => ?_)
  rw [show (Equiv.addLeft ((fH : ZMod q) * a)) yH = (fH : ZMod q) * a + yH from rfl]
  have hT := _root_.Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    (Equiv.addLeft fun i => (xT i : ZMod q) * a)
    (fun zT => (watersOutcomeStep P d ℓ isElemT adv bit n a b c
      ((fH : ZMod q) * a + yH) zT).map fun r =>
        r.1 && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val
          (List.ofFn fun i => (xT i).val) r.2.1 r.2.2)
  simpa only [show ∀ yT : Fin (ℓ n) → ZMod q,
      (Equiv.addLeft fun i => (xT i : ZMod q) * a) yT =
        fun i => (xT i : ZMod q) * a + yT i from fun _ => rfl] using hT

private theorem watersDBDHDistinguisherUnifGame_unroll (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    let q := P.G₀.order (d n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype (ZMod q)).bind fun c =>
            (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
              (PMF.uniformOfFintype (Fin m)).bind fun xH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → Fin m)).bind fun xT =>
                  (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
                    (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
                      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
                        r.1 && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val
                          (List.ofFn fun i => (xT i).val) r.2.1 r.2.2) true := by
  intro q m
  change ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
          (PMF.uniformOfFintype (Fin m)).bind fun xH =>
            (PMF.uniformOfFintype (Fin (ℓ n) → Fin m)).bind fun xT =>
              (PMF.uniformOfFintype (ZMod q)).bind fun yH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
                  watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true = _
  simp only [PMF.bind_apply, watersSimBody_eq_realLogging]
  refine tsum_congr fun a => congrArg _ (tsum_congr fun b => congrArg _ (tsum_congr fun c =>
    congrArg _ (tsum_congr fun kIdx => congrArg _ (tsum_congr fun xH => congrArg _
      (tsum_congr fun xT => congrArg _ ?_)))))
  simpa only [PMF.bind_apply] using congrArg (fun p : PMF Bool => p true)
    (watersLog_shift_eq_outcomeStep P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT)

private theorem watersOutcomePMF_comm_seed (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    let q := P.G₀.order (d n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    (PMF.uniformOfFintype (ZMod q)).bind (fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
            (PMF.uniformOfFintype (Fin m)).bind fun xH =>
              (PMF.uniformOfFintype (Fin (ℓ n) → Fin m)).bind fun xT =>
                (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
                  (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
                    (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
                      r.1 && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val
                        (List.ofFn fun i => (xT i).val) r.2.1 r.2.2) =
      (watersOutcomePMF P d ℓ isElemT adv bit n).bind fun r =>
        if r.1 then
          ((PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
            (PMF.uniformOfFintype (Fin m)).bind fun xH =>
              (PMF.uniformOfFintype (Fin (ℓ n) → Fin m)).map fun xT =>
                goodWatersSeedPred q (ℓ n) kIdx.val m xH.val
                  (List.ofFn fun i => (xT i).val) r.2.1 r.2.2)
        else PMF.pure false := by
  intro q m
  dsimp only [watersOutcomePMF]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
    congrArg (PMF.bind _) (funext fun c => ?_)))
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (ℓ n) → Fin m))
      (PMF.uniformOfFintype (ZMod q)),
    PMF.bind_comm (PMF.uniformOfFintype (Fin m)) (PMF.uniformOfFintype (ZMod q)),
    PMF.bind_comm (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n))))
      (PMF.uniformOfFintype (ZMod q))]
  refine congrArg (PMF.bind _) (funext fun zH => ?_)
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (ℓ n) → Fin m))
      (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)),
    PMF.bind_comm (PMF.uniformOfFintype (Fin m)) (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)),
    PMF.bind_comm (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n))))
      (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q))]
  refine congrArg (PMF.bind _) (funext fun zT => ?_)
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (ℓ n) → Fin m))
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT),
    PMF.bind_comm (PMF.uniformOfFintype (Fin m))
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT),
    PMF.bind_comm (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n))))
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT)]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  cases hr : r.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, PMF.bind_const]
  · simp only [↓reduceIte, Bool.true_and]

private theorem watersDBDHDistinguisherUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) true =
      ((watersOutcomePMF P d ℓ isElemT adv bit n).bind fun r =>
        if r.1 then
          ((PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
            (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
              (PMF.uniformOfFintype
                  (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).map
                fun xT => goodWatersSeedPred (P.G₀.order (d n)) (ℓ n) kIdx.val
                  (Cslib.Probability.dyadicSize (M_bound n)) xH.val (List.ofFn fun i => (xT i).val)
                  r.2.1 r.2.2)
        else PMF.pure false) true := by
  rw [watersDBDHDistinguisherUnifGame_unroll]
  exact congrArg (fun p : PMF Bool => p true)
    (watersOutcomePMF_comm_seed P d ℓ M_bound isElemT adv bit n)

private theorem watersSimFMod_eq_zero_iff_seedZero {L m len q : ℕ} (hq : (L + len + 1) * m < q)
    (kIdx : Fin L) (xH : Fin m) (xT : Fin len → Fin m) (ident : List Bool)
    (hlen : ident.length = len) :
    watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident = 0 ↔
      watersSeedZero L m len ident (kIdx, xH, xT) := by
  have hm_pos : 0 < m := Fin.pos xH
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have _ : NeZero q := ⟨hq_pos.ne_zero⟩
  have hlt : watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident < q :=
    Nat.mod_lt _ hq_pos
  have hz : (watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident = 0) ↔
      ((xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident : ZMod q) -
        ((kIdx.val * m : ℕ) : ZMod q) = 0) := by
    rw [show ((xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident : ZMod q) -
        ((kIdx.val * m : ℕ) : ZMod q)) =
        ((watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident : ℕ) : ZMod q)
      from by rw [zmod_watersSimFMod, ZMod.natCast_mod, Nat.cast_add, zmod_neg_mod]; ring]
    constructor
    · intro h; rw [h, Nat.cast_zero]
    · intro h; exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ q).mp h) hlt
  exact hz.trans (watersSeedZero_iff_zmod hq kIdx xH xT ident hlen)

private theorem goodWatersSeed_filter_card {L m len q Q : ℕ} (hq : (L + len + 1) * m < q)
    (hm : 0 < m) (hL : len < L) {ident : List Bool} (hident : ident.length = len)
    {queried : List (List Bool)} (hnq : ¬queried.contains ident) (hqlen : queried.length ≤ Q) :
    let goodFin := Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      goodWatersSeedPred q len p.1.val m p.2.1.val (List.ofFn fun i => (p.2.2 i).val)
        ident queried = true
    goodFin.card ≤ m ^ len ∧
      (len = 0 → goodFin.card = 1) ∧
      (0 < len → m ^ len - Q * m ^ (len - 1) ≤ goodFin.card) := by
  intro goodFin
  let seedSet := Finset.univ.filter (watersSeedZero L m len ident)
  let badQ := (queried.filter fun qry => qry.length == len).toFinset
  let badUnion := badQ.biUnion fun qry =>
    Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      watersSeedZero L m len ident p ∧ watersSeedZero L m len qry p
  have hmem_badQ : ∀ qry ∈ badQ, qry.length = len ∧ qry ≠ ident := by
    intro qry hq'
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hq')
    refine ⟨beq_iff_eq.mp hf.2, fun heq => hnq (List.contains_iff_mem.mpr (heq ▸ hf.1))⟩
  have heqSet : goodFin = seedSet \ badUnion := by
    ext p
    simp only [goodFin, seedSet, badUnion, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, goodWatersSeedPred, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_iff, badQ, List.mem_toFinset,
      List.mem_filter]
    rw [watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 ident hident]
    constructor
    · rintro ⟨h0, hall⟩
      refine ⟨h0, fun ⟨qry, ⟨hqm, hqlen'⟩, _, hqz⟩ => ?_⟩
      rcases hall qry hqm with hlenf | hfne
      · simp only [hqlen', beq_self_eq_true, Bool.true_eq_false] at hlenf
      · have heqz := (watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 qry hqlen').mpr hqz
        simp only [heqz, beq_self_eq_true, Bool.true_eq_false] at hfne
    · rintro ⟨h0, hno⟩
      refine ⟨h0, fun qry hqm => ?_⟩
      by_cases hl : qry.length = len
      · right
        exact Bool.eq_false_iff.mpr fun hf0 => hno ⟨qry, ⟨hqm, hl⟩, h0,
          (watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 qry hl).mp (beq_iff_eq.mp hf0)⟩
      · left; exact beq_false_of_ne hl
  have hseed : seedSet.card = m ^ len := card_watersSeedZero hm hL ident hident
  rw [heqSet]
  refine ⟨(Finset.card_le_card Finset.sdiff_subset).trans_eq hseed, fun hl0 => ?_, fun hlpos => ?_⟩
  · have hEmpty : badQ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun qry hq' => by
      obtain ⟨hql, hne⟩ := hmem_badQ qry hq'
      exact hne (List.length_eq_zero_iff.mp (hql.trans hl0) |>.trans
        (List.length_eq_zero_iff.mp (hident.trans hl0)).symm)
    simp only [badUnion, hEmpty, Finset.biUnion_empty, Finset.sdiff_empty, hseed, hl0, pow_zero]
  · have hbad : badUnion.card ≤ Q * m ^ (len - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ qry ∈ badQ, (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
          watersSeedZero L m len ident p ∧ watersSeedZero L m len qry p).card ≤ m ^ (len - 1) := by
        intro qry hq'
        obtain ⟨hql, hne⟩ := hmem_badQ qry hq'
        exact card_watersSeedZero_pair_le ident qry hident hql hne.symm
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans
        ((List.length_filter_le _ _).trans hqlen))
    have hss : seedSet ⊆ (seedSet \ badUnion) ∪ badUnion := fun x hx =>
      if hx' : x ∈ badUnion then Finset.mem_union_right _ hx'
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
    have hdiff : seedSet.card - badUnion.card ≤ (seedSet \ badUnion).card :=
      Nat.sub_le_of_le_add ((Finset.card_le_card hss).trans (Finset.card_union_le _ _))
    exact (Nat.sub_le_sub_left hbad _).trans (hseed ▸ hdiff)

private theorem uniformOfFintype_triple_bool {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (p : A → B → C → Bool) :
    ((PMF.uniformOfFintype A).bind fun a =>
      (PMF.uniformOfFintype B).bind fun b =>
        (PMF.uniformOfFintype C).map fun c => p a b c) true =
      ((Finset.univ.filter fun x : A × B × C => p x.1 x.2.1 x.2.2 = true).card : ℝ≥0∞) /
        (Fintype.card (A × B × C) : ℝ≥0∞) := by
  dsimp only [PMF.map]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Function.comp_def,
    tsum_fintype, Fintype.card_prod, Nat.cast_mul, mul_ite, mul_one, mul_zero]
  have hinv : (Fintype.card A : ℝ≥0∞)⁻¹ * ((Fintype.card B : ℝ≥0∞)⁻¹ *
      (Fintype.card C : ℝ≥0∞)⁻¹) =
      ((Fintype.card A : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞))⁻¹ := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero),
      ← ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero),
      ← ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero),
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_inv (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos Fintype.card_pos
        Fintype.card_pos) Fintype.card_pos).ne')]
    congr 1; simp only [mul_inv, mul_assoc]
  rw [show (∑ a : A, (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ b : B, (Fintype.card B : ℝ≥0∞)⁻¹ *
        ∑ c : C, if true = p a b c then (Fintype.card C : ℝ≥0∞)⁻¹ else 0) =
      ((Fintype.card A : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞))⁻¹ *
        ∑ a : A, ∑ b : B, ∑ c : C, (if true = p a b c then (1 : ℝ≥0∞) else 0) from by
    rw [← hinv]
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]]
  rw [div_eq_mul_inv, mul_comm, Finset.card_filter, Nat.cast_sum]
  congr 1
  · simp only [Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      eq_comm (a := true)]
  · simp only [mul_assoc]

private theorem goodWatersSeed_prob_window {L m len q Q : ℕ} [NeZero L] [NeZero m]
    (hq : (L + len + 1) * m < q) (hm : 0 < m) (hL : len < L) (hqm : Q ≤ m)
    {ident : List Bool} (hident : ident.length = len)
    {queried : List (List Bool)} (hnq : ¬queried.contains ident) (hqlen : queried.length ≤ Q) :
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := (Q : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    let prob : ℝ≥0∞ := ((PMF.uniformOfFintype (Fin L)).bind fun kIdx =>
      (PMF.uniformOfFintype (Fin m)).bind fun xH =>
        (PMF.uniformOfFintype (Fin len → Fin m)).map fun xT =>
          goodWatersSeedPred q len kIdx.val m xH.val (List.ofFn fun i => (xT i).val)
            ident queried) true
    (((γ - δ : ℝ≥0) : ℝ≥0∞) ≤ prob ∧ prob ≤ (γ : ℝ≥0∞)) := by
  intro γ δ prob
  have hc := goodWatersSeed_filter_card hq hm hL hident hnq hqlen
  have hprob : prob =
      ((Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
        goodWatersSeedPred q len p.1.val m p.2.1.val (List.ofFn fun i => (p.2.2 i).val)
          ident queried = true).card : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) := by
    dsimp only [prob]
    rw [uniformOfFintype_triple_bool]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']
  have hLpos : (0 : ℝ≥0) < L := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hL
  have hmpos : (0 : ℝ≥0) < m := by exact_mod_cast hm
  have hmpow : (0 : ℝ≥0) < (m : ℝ≥0) ^ len := pow_pos hmpos _
  have hup : prob ≤ (γ : ℝ≥0∞) := by
    rw [hprob, show (γ : ℝ≥0∞) = ((m ^ len : ℕ) : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) from
      by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div
        (by exact_mod_cast (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hL)
          (pow_pos hm _)).ne_zero)]
      congr 1; push_cast [γ, pow_succ']; field_simp]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hc.1) _
  refine ⟨?_, hup⟩
  rcases Nat.eq_zero_or_pos len with rfl | hlpos
  · rw [hprob, hc.2.1 rfl, pow_one]
    have h1 : (1 : ℝ≥0∞) / ((L * m : ℕ) : ℝ≥0∞) = (γ : ℝ≥0∞) := by
      rw [one_div, ← ENNReal.coe_natCast]
      exact (ENNReal.coe_inv (by exact_mod_cast (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hL)
        hm).ne' : ((L * m : ℕ) : ℝ≥0) ≠ 0)).symm
    rw [Nat.cast_one, h1]
    exact ENNReal.coe_le_coe.mpr tsub_le_self
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne_zero
    have hpow : m ^ len - Q * m ^ (len - 1) = (m - Q) * m ^ k := by
      rw [hk, Nat.succ_sub_one, pow_succ', Nat.mul_sub_right_distrib]
    have hδγ : δ ≤ γ := by
      have hpos : (0 : ℝ≥0) < ((L * m * m : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hL) hm) hm
      rw [show γ = (m : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) from by
        apply NNReal.eq; push_cast [γ]
        have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) hL).ne'
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hL0, hm0]]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hqm) hpos.le
    have hsub : ((γ - δ : ℝ≥0) : ℝ≥0∞) =
        (((m - Q) * m ^ k : ℕ) : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div
        (by exact_mod_cast (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hL)
          (pow_pos hm _)).ne_zero)]
      congr 1; apply NNReal.eq
      rw [NNReal.coe_sub hδγ]
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) hL).ne'
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hqmN : (Q : ℝ≥0) ≤ m := by exact_mod_cast hqm
      push_cast [γ, δ, hk, pow_succ]
      rw [NNReal.coe_sub hqmN, NNReal.coe_natCast, NNReal.coe_natCast]
      field_simp [hL0, hm0]
    rw [hsub, hprob]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hpow ▸ hc.2.2 hlpos)) _

private theorem watersOutcomePMF_support_spec (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (bit : Bool) (n : ℕ)
    {r : Bool × List Bool × List (List Bool)}
    (hr : r ∈ (watersOutcomePMF P d ℓ isElemT adv bit n).support) (hr1 : r.1 = true) :
    r.2.1.length = ℓ n ∧ ¬r.2.2.contains r.2.1 ∧ r.2.2.length ≤ B.Q_choose n + B.Q_guess n := by
  dsimp only [watersOutcomePMF, watersOutcomeStep] at hr
  simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨a, _, b, _, c, _, zH, _, zT, _, out1, ho1, hr'⟩ := hr
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  by_cases hv : watersValidEncoded P d ℓ isElemT n
      (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (ident, m0) (ident, m1) = true
  · simp only [hv, ↓reduceIte, PMF.mem_support_map_iff] at hr'
    obtain ⟨out2, ho2, rfl⟩ := hr'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr1
    have hident : ident.length = ℓ n := by
      simp only [watersValidEncoded, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1
    have hmpk : keys.1.length ≤ B.B_mpk n := watersSetupDet_mpk_len P B n a b zH zT
    have hstepQ : ∀ (req : Unit × List Bool) (st : List (List Bool)) x,
        x ∈ (ibeKeyOracleUnif P (d n) (ℓ n) keys.2 req st).support →
        x.2.length ≤ st.length + 1 := by
      intro req st x hx
      simp only [ibeKeyOracleUnif, PMF.mem_support_map_iff] at hx
      obtain ⟨sk, _, rfl⟩ := hx; simp only [List.length_cons, le_refl]
    have hq1 : st1.length ≤ B.Q_choose n := by
      simpa only [id_eq, List.length_nil, zero_add] using
        queried_len_le_of_isQueryBounded id (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) hstepQ
          (B.choose_q n keys.1 hmpk) [] (((ident, m0, m1), state1), st1) ho1
    have hstate : state1.length ≤ B.L_state n :=
      B.choose_state n keys.1 (List (List Bool)) (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
        [] st1 ((ident, m0, m1), state1) hmpk
        (by rw [probOracleComp_runWith_eq_run_interpret]; exact ho1)
    have hctLen : (watersEncryptDet P (d n) (ℓ n) keys.1 ident
        (if bit then m1 else m0) c).length ≤ B.B_ct n := by
      have hmLog : ∃ mLog : P.GT.Carrier (d n),
          (if bit then m1 else m0) = P.GT.encode (d n) mLog := by
        simp only [watersValidEncoded, Bool.and_eq_true] at hv
        cases bit
        · exact hisElem_sound (d n) m0 hv.1.2
        · exact hisElem_sound (d n) m1 hv.2
      obtain ⟨mLog, hm⟩ := hmLog
      exact watersEncryptDet_ct_len P B n a b zH zT ident mLog hm c
    have hq2 : out2.2.length ≤ st1.length + B.Q_guess n :=
      queried_len_le_of_isQueryBounded id (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) hstepQ
        (B.guess_q n state1 _ hstate hctLen) st1 out2 ho2
    dsimp only; exact ⟨hident, Bool.eq_false_iff.mp hr1.2, by omega⟩
  · have hvf : watersValidEncoded P d ℓ isElemT n
        (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (ident, m0) (ident, m1) = false :=
      Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hr'
    rw [hr'] at hr1
    exact absurd hr1 Bool.false_ne_true

private theorem waters_decouple_bit_bound (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) (b : Bool)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.Q_choose n + B.Q_guess n ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    ((γ : ℝ) - (δ : ℝ)) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ∧
    ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ≤
      (γ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal := by
  intro L m γ δ
  have hm : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hL : ℓ n < L := Cslib.Probability.lt_dyadicSize _
  have hδγ : δ ≤ γ := by
    have hpos : (0 : ℝ≥0) < ((L * m * m : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hL) hm) hm
    rw [show γ = (m : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) from by
      apply NNReal.eq; push_cast [γ]
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) hL).ne'
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hL0, hm0]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hqm) hpos.le
  have hbit :
      ((γ - δ : ℝ≥0) : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ∧
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ≤
        (γ : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true := by
    rw [watersIBEUnifGame_eq_watersOutcome, watersDBDHDistinguisherUnifGame_eq_watersOutcome]
    dsimp only [PMF.map]
    simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, ← ENNReal.tsum_mul_left]
    refine ⟨tsum_le_tsum fun r => ?_, tsum_le_tsum fun r => ?_⟩
    · by_cases hsupp : r ∈ (watersOutcomePMF P d ℓ isElemT adv b n).support
      · by_cases hr1 : r.1 = true
        · obtain ⟨hident, hnq, hqlen⟩ :=
            watersOutcomePMF_support_spec P hisElem_sound B b n hsupp hr1
          have : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) hL).ne'⟩
          have : NeZero m := ⟨hm.ne'⟩
          have hw := goodWatersSeed_prob_window hq hm hL hqm hident hnq hqlen
          simp only [hr1, ↓reduceIte, mul_one]
          rw [mul_comm _ ((watersOutcomePMF P d ℓ isElemT adv b n) r)]
          gcongr; exact hw.1
        · have hrf : r.1 = false := Bool.eq_false_iff.mpr hr1
          simp only [hrf, Bool.false_eq_true, eq_comm (a := true), ↓reduceIte, PMF.pure_apply,
            mul_zero, le_refl]
      · have hz : watersOutcomePMF P d ℓ isElemT adv b n r = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp only [hz, zero_mul, mul_zero, le_refl]
    · by_cases hsupp : r ∈ (watersOutcomePMF P d ℓ isElemT adv b n).support
      · by_cases hr1 : r.1 = true
        · obtain ⟨hident, hnq, hqlen⟩ :=
            watersOutcomePMF_support_spec P hisElem_sound B b n hsupp hr1
          have : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) hL).ne'⟩
          have : NeZero m := ⟨hm.ne'⟩
          have hw := goodWatersSeed_prob_window hq hm hL hqm hident hnq hqlen
          simp only [hr1, ↓reduceIte, mul_one]
          rw [mul_comm _ ((watersOutcomePMF P d ℓ isElemT adv b n) r)]
          gcongr; exact hw.2
        · have hrf : r.1 = false := Bool.eq_false_iff.mpr hr1
          simp only [hrf, Bool.false_eq_true, eq_comm (a := true), ↓reduceIte, PMF.pure_apply,
            mul_zero, le_refl]
      · have hz : watersOutcomePMF P d ℓ isElemT adv b n r = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp only [hz, zero_mul, mul_zero, le_refl]
  have ht1 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hbit.1
  have ht2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
    hbit.2
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub hδγ] at ht1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at ht2
  exact ⟨ht1, ht2⟩

private theorem waters_decouple_window (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.Q_choose n + B.Q_guess n ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) + (δ : ℝ) := by
  intro L m γ δ
  have hreal (b : Bool) :=
    waters_decouple_bit_bound P hisElem_sound (M_bound := M_bound) B n b hq hqm
  have hS_le : ∀ b : Bool, ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤ 1 := fun b =>
    by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hδS : ∀ b : Bool, (δ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤ δ :=
    fun b => mul_le_of_le_one_right (NNReal.coe_nonneg δ) (hS_le b)
  dsimp only [L, m, γ, δ] at hreal hδS ⊢
  rw [Game.coe_advantage, Game.coe_advantage]
  change (γ : ℝ) * |((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal -
      ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal| ≤
    |((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n) true).toReal -
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) true).toReal| + (δ : ℝ)
  have hb1 : (γ : ℝ) * (((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal -
      ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal) ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n) true).toReal -
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) true).toReal +
        (δ : ℝ) := by
    have ha := (hreal true).2; have hb := (hreal false).1; have hs := hδS false
    dsimp only [L, m, γ, δ] at ha hb hs ⊢
    rw [sub_mul] at hb; rw [mul_sub]; linarith
  have hb2 : (γ : ℝ) * (((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal -
      ((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal) ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) true).toReal -
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n) true).toReal +
        (δ : ℝ) := by
    have ha := (hreal false).2; have hb := (hreal true).1; have hs := hδS true
    dsimp only [L, m, γ, δ] at ha hb hs ⊢
    rw [sub_mul] at hb; rw [mul_sub]; linarith
  rcases le_total ((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal
      ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    linarith [neg_le_abs (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
      true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n)
      true).toReal)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [le_abs_self (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
      true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n)
      true).toReal)]

private theorem waters_poly_div_two_pow_eventually_le (C D C' D' : ℕ) :
    ∀ᶠ n in Filter.atTop,
      ((C * (n + 1) ^ D : ℕ) : ℝ≥0) / 2 ^ n ≤
        ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0)⁻¹ := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp
    (negligible_geometric (by norm_num : (2⁻¹ : ℝ≥0) < 1)) (D + D' + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ (D + D') * 8 * (C' + 1) + 1)]
    with n hlt hn
  have hn1 : 1 ≤ n := by omega
  have h2pow : (2⁻¹ : ℝ≥0) ^ n < 1 / (n : ℝ≥0) ^ (D + D' + 1) := by simpa only [pow_add] using hlt
  have hn_pos : (0 : ℝ≥0) < n := by exact_mod_cast hn1
  have h2_lt : ((n : ℝ≥0) ^ (D + D' + 1)) < 2 ^ n := by
    rw [inv_pow, one_div, inv_lt_inv₀ (pow_pos (by norm_num) _) (pow_pos hn_pos _)] at h2pow
    exact h2pow
  have hn1_le : n + 1 ≤ 2 * n := by omega
  have hpowLe : (n + 1) ^ D * (n + 1) ^ D' ≤ 2 ^ (D + D') * n ^ (D + D') := by
    rw [← pow_add, ← mul_pow]
    exact Nat.pow_le_pow_left hn1_le _
  have hmul : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ n * n ^ (D + D') := by
    calc (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D')
        = (C * 8 * (C' + 1)) * ((n + 1) ^ D * (n + 1) ^ D') := by ring
      _ ≤ (C * 8 * (C' + 1)) * (2 ^ (D + D') * n ^ (D + D')) := Nat.mul_le_mul_left _ hpowLe
      _ = (C * 2 ^ (D + D') * 8 * (C' + 1)) * n ^ (D + D') := by ring
      _ ≤ n * n ^ (D + D') := Nat.mul_le_mul_right _ (by omega)
  have hpowN : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ 2 ^ n := by
    have hmulR : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) * ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) <
        2 ^ n := by
      have h1 : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) * ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) ≤
          ((n * n ^ (D + D') : ℕ) : ℝ≥0) := by exact_mod_cast hmul
      refine lt_of_le_of_lt h1 ?_
      simpa only [Nat.cast_mul, Nat.cast_pow, pow_succ'] using h2_lt
    exact_mod_cast hmulR.le
  have hden : (0 : ℝ≥0) < ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (Nat.succ_pos C'))
      (pow_pos (Nat.succ_pos n) D')
  rw [div_le_iff₀ (pow_pos (by norm_num) _), le_inv_mul_iff₀ hden]
  exact_mod_cast (show (8 * (C' + 1) * (n + 1) ^ D') * (C * (n + 1) ^ D) ≤ 2 ^ n by
    rw [mul_comm]; exact hpowN)

private theorem waters_group_order_eventually_gt (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n)) (C D : ℕ) :
    ∀ᶠ n in Filter.atTop, C * (n + 1) ^ D < P.G₀.order (d n) := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp
    (negligible_inv_order_of_decisionBDH P hDBDH) (D + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ D + 1)] with n hlt hn
  have hq_pos : (0 : ℝ≥0) < P.G₀.order (d n) := by exact_mod_cast (P.G₀.prime_order (d n)).pos
  have hn_pos : (0 : ℝ≥0) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlt' : (n : ℝ≥0) ^ (D + 1) < P.G₀.order (d n) := by
    rw [one_div, inv_lt_inv₀ hq_pos (pow_pos hn_pos _)] at hlt
    exact hlt
  have hleN : C * (n + 1) ^ D ≤ n ^ (D + 1) := by
    calc C * (n + 1) ^ D ≤ C * (2 * n) ^ D := by gcongr; omega
      _ = (C * 2 ^ D) * n ^ D := by rw [mul_pow]; ring
      _ ≤ n * n ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (D + 1) := by rw [pow_succ']
  have hleR : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) ≤ (n : ℝ≥0) ^ (D + 1) := by exact_mod_cast hleN
  exact_mod_cast lt_of_le_of_lt hleR hlt'

private theorem waters_ibe_unif_adv_lo (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k n : ℕ) (hn1 : 1 ≤ n)
    (hnadv : 1 / (n : ℝ≥0) ^ k ≤ Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (herr1 : (2 * ((4 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0)) / 2 ^ n ≤
      ((8 * (n + 1) ^ k : ℕ) : ℝ≥0)⁻¹) :
    ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) := by
  have hpow1 : (n : ℝ≥0) ^ k ≤ (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) k
  have hadv_lo : (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤ Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval := by
    have hpos : (0 : ℝ≥0) < (n : ℝ≥0) ^ k := pow_pos (by exact_mod_cast hn1) k
    exact (inv_anti₀ hpos hpow1).trans (by simpa only [one_div] using hnadv)
  have hadv_ibe0 := advantage_privateIBEGameOn_watersIBEUnifGame_le P hisElem_sound B false n
  have hadv_ibe1 := advantage_privateIBEGameOn_watersIBEUnifGame_le P hisElem_sound B true n
  have htA := Game.advantage_triangle
    (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
      (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
    (watersIBEUnifGame P d ℓ isElemT adv false n)
    (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
      (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval
  have htB := Game.advantage_triangle
    (watersIBEUnifGame P d ℓ isElemT adv false n)
    (watersIBEUnifGame P d ℓ isElemT adv true n)
    (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
      (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval
  rw [Game.advantage_comm (watersIBEUnifGame P d ℓ isElemT adv true n)
    (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
      (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval] at htB
  have hdr_le : (2 * ((4 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0) / 2 ^ n) ≤
      (4 : ℝ≥0)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ := by
    refine herr1.trans ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [mul_inv]; gcongr; norm_num
  have hloR := NNReal.coe_le_coe.mpr hadv_lo
  have htAR := NNReal.coe_le_coe.mpr htA
  have htBR := NNReal.coe_le_coe.mpr htB
  have hi0R := NNReal.coe_le_coe.mpr hadv_ibe0
  have hi1R := NNReal.coe_le_coe.mpr hadv_ibe1
  have hdrR := NNReal.coe_le_coe.mpr hdr_le
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat,
    NNReal.coe_pow] at hloR htAR htBR hi0R hi1R hdrR
  rw [mul_div_assoc] at hdrR
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_inv]
  linarith [hloR, htAR, htBR, hi0R, hi1R, hdrR]

private theorem waters_dbdh_adv_sum_hi (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) :
    (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) ≤
      ((Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) : ℝ) +
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) : ℝ)) +
      2 * (((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ) / 2 ^ n) := by
  have ha1 := advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le P M_bound hisElem_sound B
    false n
  have ha2 := advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le P M_bound hisElem_sound B
    true n
  have htA := Game.advantage_triangle
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n)
  have htB := Game.advantage_triangle
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n)
  have htC := Game.advantage_triangle
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
    (P.dbdhRandomGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
  rw [dbdhRandomGame_watersDBDHDistinguisher_eq P d ℓ M_bound isElemT hisElem_sound adv n,
    Game.advantage_comm
      (P.dbdhRandomGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
      (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)] at htC
  rw [Game.advantage_comm
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
    (P.dbdhRealGame (fun j => PMF.pure (d j))
      (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)] at htA
  rw [dbdhRandomGame_watersDBDHDistinguisher_eq P d ℓ M_bound isElemT hisElem_sound adv n]
  have h1 := NNReal.coe_le_coe.mpr ha1
  have h2 := NNReal.coe_le_coe.mpr ha2
  have htAR := NNReal.coe_le_coe.mpr htA
  have htBR := NNReal.coe_le_coe.mpr htB
  have htCR := NNReal.coe_le_coe.mpr htC
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast] at h1 h2 htAR htBR htCR
  linarith [h1, h2, htAR, htBR, htCR]

private theorem waters_dbdh_delta_le {Q L m k n : ℕ} (hLpos : 0 < L) (hmpos : 0 < m)
    (hm_gt : 8 * (Q + 1) * (n + 1) ^ k < m) :
    (((Q : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) : ℝ) ≤
      (8 : ℝ)⁻¹ * ((((L * m : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
  have hnkR : (0 : ℝ) < ((n + 1 : ℕ) ^ k : ℕ) := by exact_mod_cast pow_pos (Nat.succ_pos n) k
  have hmulN : Q * 8 * (L * m) * (n + 1) ^ k ≤ L * m ^ 2 := by
    have h1 : 8 * Q * (n + 1) ^ k ≤ m := by
      have := Nat.one_le_pow k (n + 1) (Nat.succ_pos n); nlinarith [hm_gt]
    calc Q * 8 * (L * m) * (n + 1) ^ k = L * m * (8 * Q * (n + 1) ^ k) := by ring
      _ ≤ L * m * m := Nat.mul_le_mul_left _ h1
      _ = L * m ^ 2 := by ring
  have hmulR : (Q : ℝ) * 8 * (L * m : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ) ≤ (L : ℝ) * (m : ℝ) ^ 2 :=
    by exact_mod_cast hmulN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  rw [div_le_iff₀ (by positivity)]
  simp only [NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_mul]
  field_simp [hLR.ne', hmR.ne', hnkR.ne']; exact hmulR

private theorem waters_dbdh_err2_le {cLm dLm k L m n : ℕ} (hLpos : 0 < L) (hmpos : 0 < m)
    (hLm_le : L * m ≤ cLm * (n + 1) ^ dLm) {E : ℝ}
    (herr2 : E ≤ (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹) :
    E ≤ (8 : ℝ)⁻¹ * ((((L * m : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
  have hLmR : ((L * m : ℕ) : ℝ) ≤ (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ) := by
    exact_mod_cast hLm_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hgamma_floor :
      (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ ≤ ((((L * m : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
      inv_anti₀ (by exact_mod_cast Nat.mul_pos hLpos hmpos) hLmR
  have hnk : (0 : ℝ) ≤ (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hsplit : (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹ =
      (8 : ℝ)⁻¹ * (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      pow_add, mul_inv]; ring
  exact (herr2.trans_eq hsplit).trans (by gcongr)

private theorem waters_dbdh_step_at_n (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k cLm dLm n : ℕ)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hm_gt : 8 * (B.Q_choose n + B.Q_guess n + 1) * (n + 1) ^ k <
      Cslib.Probability.dyadicSize (M_bound n))
    (hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm)
    (hunif_lo : ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n))
    (herr2 : 2 * (((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ) / 2 ^ n) ≤
      (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹) :
    ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) := by
  let L := Cslib.Probability.dyadicSize (ℓ n)
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
  have hLpos : 0 < L := Cslib.Probability.dyadicSize_pos _
  have hmpos : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hqm : B.Q_choose n + B.Q_guess n ≤ m := by
    have := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    exact (lt_trans (by nlinarith) hm_gt).le
  have hdec := waters_decouple_window P hisElem_sound (M_bound := M_bound) B n hq hqm
  have hδ_le := waters_dbdh_delta_le hLpos hmpos hm_gt
  have hgam_lo : ((5 : ℝ) / 8) * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) := by
    have hunifR := NNReal.coe_le_coe.mpr hunif_lo
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_inv,
      NNReal.coe_natCast] at hunifR
    have h1 : (3 : ℝ) / 4 * ((γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹) ≤
        (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
          (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) :=
      (by ring : (3 : ℝ) / 4 * ((γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹) =
        (γ : ℝ) * (3 / 4 * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹)).trans_le
        (mul_le_mul_of_nonneg_left hunifR (NNReal.coe_nonneg γ))
    dsimp only [L, m, γ] at h1 hdec hδ_le ⊢
    rw [NNReal.coe_div] at hdec; rw [mul_assoc (8 : ℝ)⁻¹] at hδ_le; rw [mul_assoc ((5 : ℝ) / 8)]
    linarith [h1, hdec, hδ_le]
  have hgamma_floor : (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ ≤ (γ : ℝ) := by
    simpa only [γ, NNReal.coe_inv, NNReal.coe_natCast] using inv_anti₀
      (by exact_mod_cast Nat.mul_pos hLpos hmpos)
      (by exact_mod_cast hLm_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have herr2' := waters_dbdh_err2_le hLpos hmpos hLm_le herr2
  have hfin : (2 : ℝ)⁻¹ * (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ *
        (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ ≤
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) : ℝ) +
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) : ℝ) := by
    have hnkp : (0 : ℝ) ≤ (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by positivity
    have hmul : (2 : ℝ)⁻¹ * (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ *
          (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ ≤
        (2 : ℝ)⁻¹ * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by gcongr
    dsimp only [L, m, γ] at herr2' hmul ⊢
    linarith [hmul, hgam_lo, waters_dbdh_adv_sum_hi P M_bound hisElem_sound B n, herr2']
  have h64 : (((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ)⁻¹) ≤
      (2 : ℝ)⁻¹ * (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ *
        (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    norm_cast
    exact (by ring : 2 * ((cLm + 1) * (n + 1) ^ dLm) * (n + 1) ^ k =
        (2 * (cLm + 1)) * ((n + 1) ^ dLm * (n + 1) ^ k)).trans_le
      ((Nat.mul_le_mul_right _ (by omega : 2 * (cLm + 1) ≤ 64 * (cLm + 1))).trans_eq
        (by rw [pow_add]))
  exact_mod_cast h64.trans hfin

private theorem waters_dbdh_pigeonhole {f0 f1 : ℕ → ℝ≥0} {A E : ℕ}
    (hsum : ∃ᶠ n in Filter.atTop, ((64 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n + f1 n) :
    (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n) ∨
      (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f1 n) := by
  rw [← Filter.frequently_or_distrib]
  refine hsum.mono fun n hn => ?_
  have h64' : (((64 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) =
      2 * (((128 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) := by push_cast; ring
  have hn' : 2 * (((128 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) ≤ (f0 n : ℝ) + (f1 n : ℝ) :=
    h64'.symm ▸ (by exact_mod_cast hn)
  by_contra hboth
  push Not at hboth
  have ha : (f0 n : ℝ) < (((128 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) := by exact_mod_cast hboth.1
  have hb : (f1 n : ℝ) < (((128 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) := by exact_mod_cast hboth.2
  linarith

private theorem waters_ibe_sumFreq_exists (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k : ℕ)
    (hfreq : ∃ᶠ (n : ℕ) in Filter.atTop,
      1 / (n : ℝ≥0) ^ k ≤ Game.advantage
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (hM_cpt : ComputableInPolyTime (fun n => 8 * (B.Q_choose n + B.Q_guess n + 1) * (n + 1) ^ k)
      encUnary encUnary) :
    ∃ cLm dLm : ℕ, ∃ᶠ n in Filter.atTop,
      ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ
            (fun m => 8 * (B.Q_choose m + B.Q_guess m + 1) * (m + 1) ^ k) isElemT adv false) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ
              (fun m => 8 * (B.Q_choose m + B.Q_guess m + 1) * (m + 1) ^ k) isElemT adv false) n) +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ
            (fun m => 8 * (B.Q_choose m + B.Q_guess m + 1) * (m + 1) ^ k) isElemT adv true) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ
              (fun m => 8 * (B.Q_choose m + B.Q_guess m + 1) * (m + 1) ^ k)
              isElemT adv true) n) := by
  let Q (n : ℕ) : ℕ := B.Q_choose n + B.Q_guess n
  let M_bound (n : ℕ) : ℕ := 8 * (Q n + 1) * (n + 1) ^ k
  have hQ_cpt : ComputableInPolyTime Q encUnary encUnary :=
    ComputableInPolyTime.unary_add' B.hQ_choose_cpt B.hQ_guess_cpt
  obtain ⟨cL, dL, hℓb⟩ := poly_monomial_bound ℓ hℓ
  obtain ⟨cQ, dQ, hQb⟩ := poly_monomial_bound Q hQ_cpt
  obtain ⟨cDyL, dDyL, hDyLb⟩ := poly_monomial_bound (fun n => Cslib.Probability.dyadicSize (ℓ n))
    (ComputableInPolyTime.unary_dyadicSize.comp hℓ)
  obtain ⟨cDyM, dDyM, hDyMb⟩ := poly_monomial_bound
    (fun n => Cslib.Probability.dyadicSize (M_bound n))
    (ComputableInPolyTime.unary_dyadicSize.comp hM_cpt)
  let cLm := cDyL * cDyM
  let dLm := dDyL + dDyM
  have hOrd := waters_group_order_eventually_gt P hDBDH ((cDyL + cL + 1) * cDyM)
    (max dDyL dL + dDyM)
  have hErr1 := waters_poly_div_two_pow_eventually_le (2 * (4 + cL + cQ)) (max dL dQ) 0 k
  have hErr2 := waters_poly_div_two_pow_eventually_le (2 * (1 + cL + cQ)) (max dL dQ)
    cLm (dLm + k)
  refine ⟨cLm, dLm, (hfreq.and_eventually ((Filter.eventually_ge_atTop 1).and
    (hOrd.and (hErr1.and hErr2)))).mono fun n ⟨hnadv, hn1, hord, herr1, herr2⟩ => ?_⟩
  have h1 := (hℓb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
    (le_max_left dL dQ)))
  have h2 := (hQb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
    (le_max_right dL dQ)))
  have hp1 : 1 ≤ (n + 1) ^ max dL dQ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  dsimp only [Q] at h2
  have herr1' : (2 * ((4 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0)) / 2 ^ n ≤
      ((8 * (n + 1) ^ k : ℕ) : ℝ≥0)⁻¹ := by
    have hnum : (2 * ((4 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0)) ≤
        ((2 * (4 + cL + cQ) * (n + 1) ^ max dL dQ : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_two, ← Nat.cast_mul]; exact_mod_cast (by nlinarith :
        2 * (4 + ℓ n + B.Q_choose n + B.Q_guess n) ≤ 2 * (4 + cL + cQ) * (n + 1) ^ max dL dQ)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (by simpa only [zero_add, mul_one] using herr1)
  have hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm :=
    (Nat.mul_le_mul (hDyLb n) (hDyMb n)).trans_eq (by rw [pow_add]; dsimp only [cLm, dLm]; ring)
  have hq_lt : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n) := by
    have hp' : 1 ≤ (n + 1) ^ max dDyL dL := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have ha' := (hDyLb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
      (le_max_left dDyL dL)))
    have hb' := (hℓb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
      (le_max_right dDyL dL)))
    have hsumL : Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1 ≤
        (cDyL + cL + 1) * (n + 1) ^ max dDyL dL := by nlinarith
    exact lt_of_le_of_lt ((Nat.mul_le_mul hsumL (hDyMb n)).trans_eq (by rw [pow_add]; ring)) hord
  have herr2' : 2 * (((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ) / 2 ^ n) ≤
      (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹ := by
    have hnum2 : (2 * ((1 + ℓ n + B.Q_choose n + B.Q_guess n : ℕ) : ℝ≥0)) ≤
        ((2 * (1 + cL + cQ) * (n + 1) ^ max dL dQ : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_two, ← Nat.cast_mul]; exact_mod_cast (by nlinarith :
        2 * (1 + ℓ n + B.Q_choose n + B.Q_guess n) ≤ 2 * (1 + cL + cQ) * (n + 1) ^ max dL dQ)
    have hR := NNReal.coe_le_coe.mpr
      ((div_le_div_of_nonneg_right hnum2 (by positivity)).trans herr2)
    simpa only [← mul_div_assoc, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv] using hR
  exact waters_dbdh_step_at_n P M_bound hisElem_sound B k cLm dLm n hq_lt
    (Cslib.Probability.lt_dyadicSize _) hLm_le
    (waters_ibe_unif_adv_lo P hisElem_sound B k n hn1 hnadv herr1') herr2'

end WatersIBE

namespace PairingGroupFamily

open Turing.MultiTapeTM Encryption WatersIBE

/-- **Adaptive-ID IND-ID-CPA security of `watersEncodedIBE`** (Waters, EUROCRYPT 2005;
non-aborting analysis following Bellare and Ristenpart, EUROCRYPT 2009) under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSemanticOn_watersEncodedIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_cpt : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m) :
    Encryption.IBESemanticOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) := by
  intro adv hadv
  by_contra hnot
  obtain ⟨B⟩ := watersAdvBounds_exists P hd hℓ hadv
  have hnotLt : ∃ k : ℕ, ∃ᶠ (n : ℕ) in Filter.atTop,
      1 / (n : ℝ≥0) ^ k ≤ Game.advantage
        (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
          adv.toPrivate false n).eval
        (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
          adv.toPrivate true n).eval := by
    by_contra hno
    push Not at hno
    exact hnot (negligible_iff_eventually_lt_inv_pow.mpr hno)
  obtain ⟨k, hfreq⟩ := hnotLt
  let Q (n : ℕ) : ℕ := B.Q_choose n + B.Q_guess n
  let M_bound (n : ℕ) : ℕ := 8 * (Q n + 1) * (n + 1) ^ k
  have hQ_cpt : ComputableInPolyTime Q encUnary encUnary :=
    ComputableInPolyTime.unary_add' B.hQ_choose_cpt B.hQ_guess_cpt
  have hM_cpt : ComputableInPolyTime M_bound encUnary encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
        (ComputableInPolyTime.unary_add' hQ_cpt (ComputableInPolyTime.const 1)))
      ((ComputableInPolyTime.unary_pow k).comp
        (ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 1)))
  obtain ⟨cLm, dLm, hsumFreq⟩ :=
    waters_ibe_sumFreq_exists P hDBDH hℓ hisElem_sound B k hfreq hM_cpt
  have hpoly : PolynomiallyBoundedNNReal fun n =>
      ((128 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0) :=
    PolynomiallyBoundedNNReal.natCast
      ((Cslib.PolynomiallyBounded.const (128 * (cLm + 1))).mul
        ((Cslib.PolynomiallyBounded.id.add (.const 1)).pow (dLm + k)))
  rcases waters_dbdh_pigeonhole hsumFreq with hF | hT
  · exact not_negligible_of_frequently_inv_le hpoly (hF.mono fun n hn => ⟨by positivity, hn⟩)
      (hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false)
        (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv false))
  · exact not_negligible_of_frequently_inv_le hpoly (hT.mono fun n hn => ⟨by positivity, hn⟩)
      (hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true)
        (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv true))

/-- **Selective-ID IND-ID-CPA security of `watersEncodedIBE`** under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSelectiveOn_watersEncodedIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_cpt : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m) :
    Encryption.IBESelectiveOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) :=
  (DecisionBDH.ibeSemanticOn_watersEncodedIBE P hDBDH hd hℓ hisElem_cpt
    hisElem_sound).ibeSelectiveOn

/-! ### Part 4: Single-Bit Waters IBE Security (`watersBitIBE`) -/

private def watersBitIsElem (P : PairingGroupFamily) : P.G₀.Desc × List Bool → Bool :=
  fun p => (p.2 == bitToGTWord P p.1 false) || (p.2 == bitToGTWord P p.1 true)

private theorem computableInPolyTime_watersBitIsElem (P : PairingGroupFamily) :
    ComputableInPolyTime (watersBitIsElem P) (encProd P.G₀.encDesc encBits) encBool := by
  have hF : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => bitToGTWord P p.1 false)
      (encProd P.G₀.encDesc encBits) encBits :=
    (computableInPolyTime_bitToGTWord P).comp
      ((ComputableInPolyTime.fst P.G₀.encDesc encBits).prod (ComputableInPolyTime.const false))
  have hT : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => bitToGTWord P p.1 true)
      (encProd P.G₀.encDesc encBits) encBits :=
    (computableInPolyTime_bitToGTWord P).comp
      ((ComputableInPolyTime.fst P.G₀.encDesc encBits).prod (ComputableInPolyTime.const true))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd P.G₀.encDesc encBits) hF)
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd P.G₀.encDesc encBits) hT)

private theorem watersBitIsElem_sound (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (w : List Bool) (hw : watersBitIsElem P (dn, w) = true) :
    ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m := by
  rcases Bool.or_eq_true_iff.mp hw with h | h <;> rw [beq_iff_eq] at h
  · exact ⟨0, h⟩
  · exact ⟨P.GT.generator dn, h⟩

private theorem watersBitIsElem_bitToGTWord (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (b : Bool) : watersBitIsElem P (dn, bitToGTWord P dn b) = true := by
  cases b <;> simp [watersBitIsElem, bitToGTWord]

private def watersBitToEncodedAdv (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (adv : Encryption.IBEAdversaryOf Bool) : Encryption.IBEAdversaryOf (List Bool) where
  choose n mpk :=
    (fun c => ((c.1.1, bitToGTWord P (d n) c.1.2.1, bitToGTWord P (d n) c.1.2.2), c.2)) <$>
      adv.choose n mpk
  guess := adv.guess

private theorem isPPT_watersBitToEncodedAdv (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {adv : Encryption.IBEAdversaryOf Bool}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBool adv) :
    Encryption.IBEAdversaryOf.IsPPT encBits (watersBitToEncodedAdv P d adv) where
  choose := by
    let EIn := encProd encUnary encBits
    let E := encProd EIn (Encryption.encIBEChoice encBool)
    have hd' : ComputableInPolyTime (fun p : (ℕ × List Bool) × ((List Bool × Bool × Bool) ×
        List Bool) => d p.1.1) E P.G₀.encDesc :=
      hd.comp (by fun_prop)
    have hb0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ((List Bool × Bool × Bool) ×
        List Bool) => bitToGTWord P (d p.1.1) p.2.1.2.1) E encBits :=
      (computableInPolyTime_bitToGTWord P).comp (hd'.prod (by fun_prop))
    have hb1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ((List Bool × Bool × Bool) ×
        List Bool) => bitToGTWord P (d p.1.1) p.2.1.2.2) E encBits :=
      (computableInPolyTime_bitToGTWord P).comp (hd'.prod (by fun_prop))
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((List Bool × Bool × Bool) × List Bool) =>
          ((p.2.1.1, bitToGTWord P (d p.1.1) p.2.1.2.1, bitToGTWord P (d p.1.1) p.2.1.2.2),
            p.2.2)) E (Encryption.encIBEChoice encBits) := by
      dsimp only [Encryption.encIBEChoice]
      exact (((ComputableInPolyTime.id'.comp (by fun_prop)).prod (hb0.prod hb1)).prod
        (by fun_prop))
    exact (hadv.choose.on.map_with hf).isOraclePPT
  guess := hadv.guess

private theorem eval_privateIBEGameOn_watersBitIBE (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf Bool)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        adv.toPrivate bit n) =
      ProbComp.eval (Encryption.privateIBEGameOn
        (watersValidEncoded P d ℓ (watersBitIsElem P)) (watersEncodedIBE P d ℓ)
        (watersBitToEncodedAdv P d adv).toPrivate bit n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersBitToEncodedAdv, watersBitIBE, watersEncodedIBE, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  simp only [Functor.map_map, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
  rcases out₁ with ⟨⟨⟨ident, b₀, b₁⟩, state⟩, log₁⟩
  dsimp only [Prod.map]
  simp only [watersValidEncoded, watersValid, watersBitIsElem_bitToGTWord, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (ident.length == ℓ n)
  · simp only [hv, ↓reduceIte]
    cases bit <;> rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- **Adaptive-ID IND-ID-CPA security of `watersBitIBE`** under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSemanticOn_watersBitIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) := by
  have hEnc := DecisionBDH.ibeSemanticOn_watersEncodedIBE P hDBDH hd hℓ
    (computableInPolyTime_watersBitIsElem P) (watersBitIsElem_sound P)
  intro adv hadv
  simpa only [eval_privateIBEGameOn_watersBitIBE] using
    hEnc (watersBitToEncodedAdv P d adv) (isPPT_watersBitToEncodedAdv P hd hadv)

/-- **Selective-ID IND-ID-CPA security of `watersBitIBE`** under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSelectiveOn_watersBitIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESelectiveOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) :=
  (DecisionBDH.ibeSemanticOn_watersBitIBE P hDBDH hd hℓ).ibeSelectiveOn

/-! ### Part 5: Arbitrary Bitstring Waters IBE Security (`watersWordIBE`) -/

private def watersValidBoundedWord (ℓ maxLen : ℕ → ℕ) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n mpk p₀ p₁ => watersValidWord ℓ n mpk p₀ p₁ && decide (p₀.2.length ≤ maxLen n)

private noncomputable def watersWordSetupAndChoose (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n : ℕ) :
    ProbComp ((List Bool × List Bool) ×
      (((List Bool × List Bool × List Bool) × List Bool) × List (List Bool))) := do
  let keys ← watersSetup P d ℓ n
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
    (adv.choose n keys.1)).run []
  return (keys, out₁)

private noncomputable def watersWordHybridTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  match out₁.1 with
  | ((ident, m₀, m₁), state) =>
    if watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) then
      do
        let ct ← (watersWordIBE P d ℓ n).encrypt keys.1 ident
          (m₁.take split ++ m₀.drop split)
        let out₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
          (adv.guess n state ct)).run out₁.2
        return out₂.1 && !(out₂.2.contains ident)
    else
      return false

private noncomputable def watersWordHybridGameOn (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordHybridTail P d ℓ maxLen adv split n p.1 p.2

private theorem exists_watersWord_maxLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    ∃ maxLen : ℕ → ℕ, ComputableInPolyTime maxLen encUnary encUnary ∧
      PolynomiallyBounded maxLen ∧
      ∀ n keys, keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support →
        ∀ out log₁, (out, log₁) ∈
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
            (adv.choose n keys.1) []).support →
          out.1.2.1.length ≤ maxLen n := by
  obtain ⟨cS, dS, hSetupLen⟩ := (isPPTOn_watersSetup P hd hℓ).length_le
  obtain ⟨cC, dC, hChooseLen⟩ := hadv.choose.on.length_le
  let maxLen (n : ℕ) : ℕ := cC * (2 * n + 2 + cS * (n + 1) ^ dS) ^ dC
  have hcpt : ComputableInPolyTime maxLen encUnary encUnary := by
    dsimp only [maxLen]
    fun_prop
  have hpb : PolynomiallyBounded maxLen := by
    dsimp only [maxLen]
    fun_prop
  refine ⟨maxLen, hcpt, hpb, fun n keys hkeys out log₁ hout => ?_⟩
  have hS := hSetupLen n keys hkeys
  rw [length_encProd] at hS
  have hkeys1 : keys.1.length ≤ cS * (n + 1) ^ dS := by
    simp only [encBits_apply, encUnary_apply, List.length_replicate] at hS
    omega
  have hC := hChooseLen (n, keys.1) _ _ [] log₁ out hout
  have hin : (encProd encUnary encBits (n, keys.1)).length + 1 ≤
      2 * n + 2 + cS * (n + 1) ^ dS := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have houtLen : out.1.2.1.length ≤ (Encryption.encIBEChoice encBits out).length := by
    rw [Encryption.encIBEChoice, length_encProd, length_encProd, length_encProd]
    simp only [encBits_apply]
    omega
  exact houtLen.trans (hC.trans (Nat.mul_le_mul_left cC (Nat.pow_le_pow_left hin dC)))

private theorem eval_privateIBEGameOn_watersWordIBE_eq_hybrid_zero (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (n : ℕ)
    (hmax : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ out log₁, (out, log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        out.1.2.1.length ≤ maxLen n) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        adv.toPrivate false n) =
      ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv 0 n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordHybridGameOn, watersWordSetupAndChoose, watersWordHybridTail, watersWordIBE,
    ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  refine PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, state⟩, log₁⟩
  have hm₀ : m₀.length ≤ maxLen n := hmax keys hkeys _ log₁ hout₁
  dsimp only [Function.comp_def, Prod.map, watersValidBoundedWord, watersValidWord]
  simp only [Bool.and_self, hm₀, decide_true, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (m₀.length == m₁.length)
  · simp only [hv, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    refine congrArg (PMF.bind _) (funext fun out₂ => ?_)
    simp only [ProbComp.eval_pure, Bool.and_assoc, Bool.and_self]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private theorem eval_privateIBEGameOn_watersWordIBE_eq_hybrid_top (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (n : ℕ)
    (hmax : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ out log₁, (out, log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        out.1.2.1.length ≤ maxLen n) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        adv.toPrivate true n) =
      ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv (maxLen n) n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordHybridGameOn, watersWordSetupAndChoose, watersWordHybridTail, watersWordIBE,
    ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  refine PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, state⟩, log₁⟩
  have hm₀ : m₀.length ≤ maxLen n := hmax keys hkeys _ log₁ hout₁
  dsimp only [Function.comp_def, Prod.map, watersValidBoundedWord, watersValidWord]
  simp only [Bool.and_self, hm₀, decide_true, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (m₀.length == m₁.length)
  · simp only [hv, ↓reduceIte]
    have hmlen : m₀.length = m₁.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv).2
    have hm₁ : m₁.length ≤ maxLen n := hmlen ▸ hm₀
    rw [List.take_of_length_le hm₁, List.drop_of_length_le hm₀, List.append_nil]
    simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    refine congrArg (PMF.bind _) (funext fun out₂ => ?_)
    simp only [ProbComp.eval_pure, Bool.and_assoc, Bool.and_self]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private abbrev watersWordStateEnc : Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBool (encProd encBits (encProd encBits encBits))

private def watersWordStateDec :
    Turing.MultiTapeTM.Decoder watersWordStateEnc :=
  .pair .bool (.pair .bits (.pair .bits .bits))

private theorem encList_splice_words (front : List (List Bool)) (ct : List Bool)
    (back : List (List Bool)) :
    Encoding.encList encBits front ++ Encoding.encList encBits [ct] ++
        Encoding.encList encBits back =
      Encoding.encList encBits (front ++ ct :: back) := by
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.append_assoc]

private theorem isPPTOn_watersWordEncryptSlice {α : Type} {enc : α ↪ List Bool}
    (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {nFn : α → ℕ} {mpkFn idFn bitsFn : α → List Bool}
    (hn : ComputableInPolyTime nFn enc encUnary)
    (hmpk : ComputableInPolyTime mpkFn enc encBits)
    (hid : ComputableInPolyTime idFn enc encBits)
    (hbits : ComputableInPolyTime bitsFn enc encBits) :
    IsPPTOn enc encBits (fun a => (Encoding.encList encBits) <$>
      (bitsFn a).mapM (fun b => (watersBitIBE P d ℓ (nFn a)).encrypt (mpkFn a) (idFn a) b)) := by
  have hbitsL : ComputableInPolyTime bitsFn enc (encList encBool) :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hbits
  have hd' : ComputableInPolyTime (fun p : α × Bool => d (nFn p.1))
      (encProd enc encBool) P.G₀.encDesc :=
    hd.comp (hn.comp (ComputableInPolyTime.fst enc encBool))
  have hgt : ComputableInPolyTime (fun p : α × Bool => bitToGTWord P (d (nFn p.1)) p.2)
      (encProd enc encBool) encBits :=
    (computableInPolyTime_bitToGTWord P).comp (hd'.prod (ComputableInPolyTime.snd enc encBool))
  have hprep : ComputableInPolyTime
      (fun p : α × Bool => (nFn p.1, mpkFn p.1, idFn p.1, bitToGTWord P (d (nFn p.1)) p.2))
      (encProd enc encBool) (encKeyedInput (encProd encBits encBits)) := by
    refine (hn.comp (ComputableInPolyTime.fst enc encBool)).prod ?_
    exact (hmpk.comp (ComputableInPolyTime.fst enc encBool)).prod
      ((hid.comp (ComputableInPolyTime.fst enc encBool)).prod hgt)
  have hstep : IsPPTOn (encProd enc encBool) encBits (fun p =>
      watersEncryptEncoded P d ℓ (nFn p.1) (mpkFn p.1) (idFn p.1)
        (bitToGTWord P (d (nFn p.1)) p.2)) :=
    (isPPTOn_watersEncryptEncoded P hd hℓ).preprocess hprep
  exact isPPTOn_iff_encoded.mp (IsPPTOn.mapMWith hstep hbitsL)

private noncomputable def watersWordToBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) :
    Encryption.IBEAdversaryOf Bool where
  choose n mpk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (maxLen n))
    let out ← adv.choose n mpk
    let active := (out.1.1.length == ℓ n) && (out.1.2.1.length == out.1.2.2.length) &&
      decide (out.1.2.1.length ≤ maxLen n) && decide (split < out.1.2.1.length)
    if active then
      let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (out.1.2.2.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt mpk out.1.1 b))
      let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (out.1.2.1.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt mpk out.1.1 b))
      return ((out.1.1, out.1.2.1.getD split false, out.1.2.2.getD split false),
        watersWordStateEnc (true, frontBits, backBits, out.2))
    else
      return (([], false, false), watersWordStateEnc (false, [], [], []))
  guess n state ct :=
    let dec := watersWordStateDec.decode state
    if dec.1 then
      adv.guess n dec.2.2.2
        (true :: (dec.2.1 ++ Encoding.encList encBits [ct] ++ dec.2.2.1))
    else
      pure false

private theorem isPPT_watersWordToBit_choose_yes (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) encUnary) (Encryption.encIBEChoice encBits))
      (Encryption.encIBEChoice encBool)
      (fun q => do
        let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (q.2.1.2.2.take q.1.2).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b))
        let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (q.2.1.2.1.drop (q.1.2 + 1)).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b))
        return ((q.2.1.1, q.2.1.2.1.getD q.1.2 false, q.2.1.2.2.getD q.1.2 false),
          watersWordStateEnc (true, frontBits, backBits, q.2.2))) := by
  let E2 := encProd (encProd (encProd encUnary encBits) encUnary) (Encryption.encIBEChoice encBits)
  let E3 := encProd (encProd E2 encBits) encBits
  have hfront := (isPPTOn_watersWordEncryptSlice P hd hℓ (enc := E2)
    (nFn := fun q => q.1.1.1) (mpkFn := fun q => q.1.1.2) (idFn := fun q => q.2.1.1)
    (bitsFn := fun q => q.2.1.2.2.take q.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))).isOraclePPTOn
      (Operation := Unit)
  have hback := (isPPTOn_watersWordEncryptSlice P hd hℓ (enc := encProd E2 encBits)
    (nFn := fun p => p.1.1.1.1) (mpkFn := fun p => p.1.1.1.2) (idFn := fun p => p.1.2.1.1)
    (bitsFn := fun p => p.1.2.1.2.1.drop (p.1.1.2 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.bitsDropWithInput (by fun_prop)
      (ComputableInPolyTime.unary_succ.comp (by fun_prop)))).isOraclePPTOn
      (Operation := Unit)
  have hget0 : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool)) × List Bool) × List Bool =>
      p.1.1.2.1.2.1.getD p.1.1.1.2 false) E3 encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hget1 : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool)) × List Bool) × List Bool =>
      p.1.1.2.1.2.2.getD p.1.1.1.2 false) E3 encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hid : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool)) × List Bool) × List Bool =>
      p.1.1.2.1.1) E3 encBits := by
    fun_prop
  have hst : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool)) × List Bool) × List Bool =>
      watersWordStateEnc (true, p.1.2, p.2, p.1.1.2.2)) E3 encBits :=
    ComputableInPolyTime.encoding_comp (output := watersWordStateEnc) (by fun_prop)
  have hpost : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool)) × List Bool) × List Bool =>
      ((p.1.1.2.1.1, p.1.1.2.1.2.1.getD p.1.1.1.2 false, p.1.1.2.1.2.2.getD p.1.1.1.2 false),
        watersWordStateEnc (true, p.1.2, p.2, p.1.1.2.2))) E3
      (Encryption.encIBEChoice encBool) := by
    dsimp only [Encryption.encIBEChoice]
    exact (hid.prod (hget0.prod hget1)).prod hst
  have hlast : IsOraclePPTOn (Operation := Unit) E3 (Encryption.encIBEChoice encBool)
      (fun p => pure ((p.1.1.2.1.1, p.1.1.2.1.2.1.getD p.1.1.1.2 false,
        p.1.1.2.1.2.2.getD p.1.1.1.2 false),
        watersWordStateEnc (true, p.1.2, p.2, p.1.1.2.2))) :=
    hpost.isPPTOn.isOraclePPTOn
  exact hfront.bind_with (hback.bind_with hlast)

private theorem isPPT_watersWordToBit_choose (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ maxLen : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    IsOraclePPT (Operation := Unit) (Encryption.encIBEChoice encBool)
      (watersWordToBit P d ℓ maxLen adv).choose := by
  let EIn := encProd encUnary encBits
  let E1 := encProd EIn encUnary
  let E2 := encProd E1 (Encryption.encIBEChoice encBits)
  let active := fun q : ((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) ×
      List Bool) => (q.2.1.1.length == ℓ q.1.1.1) && (q.2.1.2.1.length == q.2.1.2.2.length) &&
      decide (q.2.1.2.1.length ≤ maxLen q.1.1.1) && decide (q.1.2 < q.2.1.2.1.length)
  have hc1 : ComputableInPolyTime (fun q => q.2.1.1.length == ℓ q.1.1.1) E2 encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits.comp (by fun_prop))
      (hℓ.comp (by fun_prop))
  have hc2 : ComputableInPolyTime (fun q => q.2.1.2.1.length == q.2.1.2.2.length) E2 encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits.comp (by fun_prop))
      (ComputableInPolyTime.length_bits.comp (by fun_prop))
  have hc3 : ComputableInPolyTime (fun q => decide (q.2.1.2.1.length ≤ maxLen q.1.1.1))
      E2 encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp (by fun_prop))
      (hmax.comp (by fun_prop))
  have hsp : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool) => q.1.2) E2 encUnary := by
    fun_prop
  have hm0len : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) ×
      ((List Bool × List Bool × List Bool) × List Bool) => q.2.1.2.1.length) E2 encUnary :=
    ComputableInPolyTime.length_bits.comp (by fun_prop)
  have hc4 : ComputableInPolyTime (fun q => decide (q.1.2 < q.2.1.2.1.length)) E2 encBool :=
    ComputableInPolyTime.unary_lt.comp (hsp.prod hm0len)
  have hact : ComputableInPolyTime active E2 encBool :=
    ((hc1.bool_and' hc2).bool_and' hc3).bool_and' hc4
  have hyes := isPPT_watersWordToBit_choose_yes P hd hℓ
  have hno : IsOraclePPTOn E2 (Encryption.encIBEChoice encBool) (Operation := Unit)
      (fun _ => pure (([], false, false), watersWordStateEnc (false, [], [], []))) :=
    (ComputableInPolyTime.const (([], false, false),
      watersWordStateEnc (false, [], [], []))).isPPTOn.isOraclePPTOn
  have hsplit : IsOraclePPTOn EIn encUnary (Operation := Unit)
      (fun p => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (maxLen p.1))) :=
    (Probability.isPPTOn_sampleDyadicIndex
      (hmax.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hadvC : IsOraclePPTOn E1 (Encryption.encIBEChoice encBits) (Operation := Unit)
      (fun q => adv.choose q.1.1 q.1.2) :=
    hadv.choose.on.preprocess (ComputableInPolyTime.fst EIn encUnary)
  exact (hsplit.bind_with (hadvC.bind_with (IsOraclePPTOn.cond hact hyes hno))).isOraclePPT

private theorem isPPT_watersWordToBit_guess (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    IsOraclePPTOn (Operation := Unit) Encryption.encGuessInput encBool
      (fun ⟨n, state, ct⟩ => (watersWordToBit P d ℓ maxLen adv).guess n state ct) := by
  let E := Encryption.encGuessInput
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      watersWordStateDec.decode p.2.1) E watersWordStateEnc :=
    watersWordStateDec.computableInPolyTime.comp (by fun_prop)
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (watersWordStateDec.decode p.2.1).1) E encBool :=
    (ComputableInPolyTime.fst _ _).comp hdec
  have hfront : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (watersWordStateDec.decode p.2.1).2.1) E encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hback : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (watersWordStateDec.decode p.2.1).2.2.1) E encBits :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec))
  have hst : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (watersWordStateDec.decode p.2.1).2.2.2) E encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec))
  have hctArg : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
    fun_prop
  have hctOne : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => Encoding.encList encBits [p.2.2]) E encBits :=
    ComputableInPolyTime.encoding_comp (output := encList encBits)
      ((ComputableInPolyTime.cons encBits).comp (hctArg.prod (ComputableInPolyTime.const [])))
  have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      true :: ((watersWordStateDec.decode p.2.1).2.1 ++
        Encoding.encList encBits [p.2.2] ++ (watersWordStateDec.decode p.2.1).2.2.1)) E encBits :=
    ((ComputableInPolyTime.const [true]).bitsAppend
      ((hfront.bitsAppend hctOne).bitsAppend hback)).of_enc_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) E encUnary := by
    fun_prop
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (p.1, (watersWordStateDec.decode p.2.1).2.2.2,
        true :: ((watersWordStateDec.decode p.2.1).2.1 ++
          Encoding.encList encBits [p.2.2] ++
          (watersWordStateDec.decode p.2.1).2.2.1))) E E :=
    hn.prod (hst.prod hct)
  have hyes := hadv.guess.preprocess hprep
  have hno : IsOraclePPTOn (Operation := Unit) E encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn
  exact IsOraclePPTOn.cond hcond hyes hno

private theorem isPPT_watersWordToBit (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ maxLen : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    Encryption.IBEAdversaryOf.IsPPT encBool (watersWordToBit P d ℓ maxLen adv) where
  choose := isPPT_watersWordToBit_choose P hd hℓ hmax hadv
  guess := isPPT_watersWordToBit_guess P d ℓ maxLen hadv

private noncomputable def watersWordToBitTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  match out₁.1 with
  | ((ident, m₀, m₁), stateA) =>
    if (ident.length == ℓ n) && (m₀.length == m₁.length) &&
        decide (m₀.length ≤ maxLen n) && decide (split < m₀.length) then
      do
        let front ← (m₁.take split).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b)
        let back ← (m₀.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b)
        let ct ← (watersBitIBE P d ℓ n).encrypt keys.1 ident
          (if bit then m₁.getD split false else m₀.getD split false)
        let out₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
          (adv.guess n stateA
            (true :: Encoding.encList encBits (front ++ ct :: back)))).run out₁.2
        return out₂.1 && !(out₂.2.contains ident)
    else
      return false

private noncomputable def watersWordToBitAt (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordToBitTail P d ℓ maxLen adv bit split n p.1 p.2

private theorem eval_watersWordToBit_branch (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out : ((List Bool × List Bool × List Bool) × List Bool)) (log₁ : List (List Bool)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2 q s))
      (let active := (out.1.1.length == ℓ n) && (out.1.2.1.length == out.1.2.2.length) &&
        decide (out.1.2.1.length ≤ maxLen n) && decide (split < out.1.2.1.length)
      if active then do
        let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.2.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.1.drop (split + 1)).mapM
            (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        return ((out.1.1, out.1.2.1.getD split false, out.1.2.2.getD split false),
          watersWordStateEnc (true, frontBits, backBits, out.2))
      else
        return (([], false, false), watersWordStateEnc (false, [], [], [])))
      log₁).bind
        (fun out₁ => match out₁.1 with
          | ((ident, b₀, b₁), state) =>
            if watersValid ℓ n keys.1 (ident, b₀) (ident, b₁) then
              (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident
                (if bit then b₁ else b₀))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2))
                ((watersWordToBit P d ℓ maxLen adv).guess n state ct)).run out₁.2)).bind
                fun out₂ =>
                  PMF.pure (out₂.1 && !(out₂.2.contains ident) && !(out₂.2.contains ident))
            else
              PMF.pure false) =
      ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys (out, log₁)) := by
  rcases out with ⟨⟨ident, m₀, m₁⟩, stateA⟩
  dsimp only
  by_cases hact : (ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)
  · simp only [hact, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure]
    have hval : watersValid ℓ n keys.1 (ident, m₀.getD split false)
        (ident, m₁.getD split false) = true := by
      have hlen : (ident.length == ℓ n) = true :=
        (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hact).1).1)).1
      simp only [watersValid, hlen, Bool.and_self]
    simp only [hact, PMF.bind_map, ProbComp.eval_map, Function.comp_def, hval, ↓reduceIte,
      watersWordToBit, watersWordStateDec.decode_enc, watersWordToBitTail, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun front => ?_)
    refine congrArg (PMF.bind _) (funext fun back => ?_)
    refine congrArg (PMF.bind _) (funext fun ct => ?_)
    rw [encList_splice_words]
    unfold Encryption.ibeKeyOracle
    simp only [watersBitIBE, watersWordIBE, Bool.and_assoc, Bool.and_self]
  · have hactF : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
        decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = false :=
      Bool.eq_false_iff.mpr hact
    simp only [hactF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
      watersWordToBitTail, ProbComp.eval_pure]
    by_cases hval : watersValid ℓ n keys.1 ([], false) ([], false) = true
    · simp only [hval, ↓reduceIte, watersWordToBit, watersWordStateDec.decode_enc,
        Bool.false_eq_true, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
        PMF.pure_bind, Bool.false_and, PMF.bind_const]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]

private theorem eval_privateIBEGameOn_watersWordToBit (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        (watersWordToBit P d ℓ maxLen adv).toPrivate bit n) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (maxLen n)))).bind fun split =>
        if split.val < maxLen n then
          ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv bit split.val n)
        else
          PMF.pure false := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordToBit, watersWordToBitAt, watersWordSetupAndChoose, ProbComp.eval_bind]
  conv_lhs =>
    arg 2; ext keys
    rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun split => ?_)
  dsimp only [Function.comp_def]
  by_cases hs : split.val < maxLen n
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    refine congrArg (PMF.bind _) (funext fun ⟨out, log₁⟩ => ?_)
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys out log₁
    simp only [watersWordToBit] at hbr
    simp only [ite_self, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr
  · simp only [hs, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun keys _ => ?_).trans
      (PMF.bind_const _ _)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun p _ => ?_).trans
      (PMF.bind_const _ _)
    have hact : ((p.1.1.1.length == ℓ n) && (p.1.1.2.1.length == p.1.1.2.2.length) &&
        decide (p.1.1.2.1.length ≤ maxLen n) && decide (split.val < p.1.1.2.1.length)) =
        false := by
      cases hle : decide (p.1.1.2.1.length ≤ maxLen n) <;> cases hlt : decide (split.val < _)
      · simp
      · simp
      · simp
      · exfalso; simp only [decide_eq_true_eq] at hle hlt; omega
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys p.1 p.2
    simp only [hact, watersWordToBitTail, Bool.false_eq_true, ↓reduceIte, watersWordToBit,
      ProbComp.eval_pure] at hbr
    simp only [hact, Bool.false_eq_true, ↓reduceIte, ite_self, apply_ite ProbComp.eval,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr

private theorem watersWordToBitTail_active_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (ident m₀ m₁ stateA : List Bool) (log₁ : List (List Bool))
    (hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true)
    (hs : split < m₀.length) :
    ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys
        (((ident, m₀, m₁), stateA), log₁)) =
      ProbComp.eval (watersWordHybridTail P d ℓ maxLen adv (if bit then split + 1 else split) n
        keys (((ident, m₀, m₁), stateA), log₁)) := by
  have hv' := hv
  simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv'
  rcases hv' with ⟨⟨⟨hid, _⟩, hmlen⟩, hmle⟩
  have hs1 : split < m₁.length := hmlen ▸ hs
  have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = true := by
    simp only [hid, beq_iff_eq.mpr hmlen, hmle, hs, beq_self_eq_true, decide_true, Bool.and_self]
  simp only [watersWordToBitTail, hact, ↓reduceIte]
  simp only [watersWordHybridTail, hv, watersWordIBE, watersEncryptWord, hid, beq_self_eq_true,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  let tail (cts : List (List Bool)) : PMF Bool :=
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
      (adv.guess n stateA (true :: Encoding.encList encBits cts))).run log₁)).bind
        fun out₂ => PMF.pure (out₂.1 && !(out₂.2.contains ident))
  let enc (b : Bool) := ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident b)
  let bMid := if bit then m₁.getD split false else m₀.getD split false
  have hcomm : (ProbComp.eval ((m₁.take split).mapM
      (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind (fun front =>
      (ProbComp.eval ((m₀.drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun back =>
      (enc bMid).bind fun ct => tail (front ++ ct :: back)) =
      (enc bMid).bind fun ct =>
      (ProbComp.eval ((m₁.take split).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun front =>
      (ProbComp.eval ((m₀.drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun back =>
        tail (front ++ ct :: back) :=
    (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)
  have hsplice : ((enc bMid).bind fun ct =>
      (ProbComp.eval ((m₁.take split).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun front =>
      (ProbComp.eval ((m₀.drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun back =>
        tail (front ++ ct :: back)) =
      (ProbComp.eval ((m₁.take split ++ bMid :: m₀.drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind tail := by
    simpa only [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind] using
      congrArg (fun p : PMF (List (List Bool)) => p.bind tail)
        (ProbComp.eval_mapM_splice (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b)
          (m₁.take split) bMid (m₀.drop (split + 1)))
  rw [hcomm, hsplice]
  cases bit
  · simp only [bMid, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs, Option.getD_some, List.getElem_cons_drop, watersBitIBE, tail]
  · simp only [bMid, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1,
      Option.getD_some, List.take_add_one, Option.toList_some, List.append_assoc,
      List.singleton_append, watersBitIBE, tail]

private theorem watersWordToBitTail_sub_eq_hybridTail_sub (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    (Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv split n keys out₁)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv (split + 1) n keys out₁)) =
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv false split n keys out₁)) -
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv true split n keys out₁)) := by
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, stateA⟩, log₁⟩
  by_cases hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true
  · by_cases hs : split < m₀.length
    · rw [watersWordToBitTail_active_eq P d ℓ maxLen adv false split n keys ident m₀ m₁
        stateA log₁ hv hs,
        watersWordToBitTail_active_eq P d ℓ maxLen adv true split n keys ident m₀ m₁
          stateA log₁ hv hs]
      rfl
    · have hv' := hv
      simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hv'
      have hm₀ : m₀.length ≤ split := Nat.le_of_not_lt hs
      have hm₁ : m₁.length ≤ split := hv'.1.2 ▸ hm₀
      have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
          decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = false := by
        simp [hs]
      simp only [watersWordToBitTail, hact, Bool.false_eq_true, ↓reduceIte, watersWordHybridTail,
        hv, List.take_of_length_le hm₁, List.drop_of_length_le hm₀,
        List.take_of_length_le (Nat.le_succ_of_le hm₁),
        List.drop_of_length_le (Nat.le_succ_of_le hm₀), sub_self]
  · simp only [Bool.not_eq_true] at hv
    simp only [watersValidBoundedWord, watersValidWord, Bool.and_self] at hv
    simp only [watersWordHybridTail, watersValidBoundedWord, watersValidWord, Bool.and_self, hv,
      Bool.false_eq_true, ↓reduceIte, watersWordToBitTail, Bool.false_and, sub_self]

private theorem coe_succProbability_bind_sub {α : Type*} (μ : PMF α) (f g : α → Game) :
    (Game.succProbability (μ.bind f) : ℝ) - Game.succProbability (μ.bind g) =
      ∑' a, (μ a).toReal * ((Game.succProbability (f a) : ℝ) - Game.succProbability (g a)) := by
  have hsum (h : α → Game) :
      Summable (fun a => (μ a * h a true).toReal) := by
    refine ENNReal.summable_toReal ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun a => mul_le_of_le_one_right (zero_le : 0 ≤ μ a)
        (PMF.coe_le_one _ _)).trans_eq μ.tsum_coe)
  have hval (h : α → Game) : (Game.succProbability (μ.bind h) : ℝ) =
      ∑' a, (μ a).toReal * (Game.succProbability (h a) : ℝ) := by
    change ((μ.bind h) true).toReal = ∑' a, (μ a).toReal * ((h a) true).toReal
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact tsum_congr fun a => ENNReal.toReal_mul
  have hsumm : ∀ h : α → Game,
      Summable (fun a => (μ a).toReal * (Game.succProbability (h a) : ℝ)) :=
    fun h => (hsum h).congr fun a => by
      change (μ a * h a true).toReal = (μ a).toReal * ((h a) true).toReal
      rw [ENNReal.toReal_mul]
  rw [hval f, hval g, ← (hsumm f).tsum_sub (hsumm g)]
  exact tsum_congr fun a => (mul_sub _ _ _).symm

/-- **Adaptive-ID IND-ID-CPA security of `watersWordIBE`** under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSemanticOn_watersWordIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) := by
  have hBit := DecisionBDH.ibeSemanticOn_watersBitIBE P hDBDH hd hℓ
  intro adv hadv
  obtain ⟨maxLen, hmax_cpt, hmax_pb, hmax⟩ := exists_watersWord_maxLen P hd hℓ hadv
  have hadvBit := isPPT_watersWordToBit P hd hℓ hmax_cpt hadv
  have hBitAdv := hBit (watersWordToBit P d ℓ maxLen adv) hadvBit
  have hloss : PolynomiallyBounded (fun n => Probability.dyadicSize (maxLen n)) := by fun_prop
  refine negligible_of_le (hBitAdv.polynomiallyBounded_mul hloss) fun n => ?_
  let : NeZero (Probability.dyadicSize (maxLen n)) := ⟨(Probability.dyadicSize_pos _).ne'⟩
  have hstep : ∀ i < maxLen n,
      (Game.succProbability (ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n)) : ℝ) -
        Game.succProbability (ProbComp.eval
          (watersWordHybridGameOn P d ℓ maxLen adv (i + 1) n)) =
      1 * (Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n)) -
        Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))) := by
    intro i _
    simp only [watersWordHybridGameOn, watersWordToBitAt, ProbComp.eval_bind, one_mul]
    rw [coe_succProbability_bind_sub, coe_succProbability_bind_sub]
    exact tsum_congr fun p => congrArg _ (watersWordToBitTail_sub_eq_hybridTail_sub
      P d ℓ maxLen adv i n p.1 p.2)
  have hred := Game.succProbability_hybrid_reduction
    (games := fun i => ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n))
    (game1 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n))
    (game2 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))
    (maxLen n) (Probability.dyadicSize (maxLen n)) (Probability.lt_dyadicSize _).le 1 hstep
  rw [← eval_privateIBEGameOn_watersWordIBE_eq_hybrid_zero P d ℓ maxLen adv n (hmax n),
    ← eval_privateIBEGameOn_watersWordIBE_eq_hybrid_top P d ℓ maxLen adv n (hmax n),
    ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv false n,
    ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv true n, mul_one] at hred
  have hreal : (Game.advantage (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ)
      (watersWordIBE P d ℓ) adv.toPrivate false n)) (ProbComp.eval
      (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
      adv.toPrivate true n)) : ℝ) ≤ ((Probability.dyadicSize (maxLen n) : ℝ≥0) *
      Game.advantage (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
        (watersBitIBE P d ℓ) (watersWordToBit P d ℓ maxLen adv).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
        (watersBitIBE P d ℓ) (watersWordToBit P d ℓ maxLen adv).toPrivate true n)) : ℝ≥0) := by
    rw [Game.coe_advantage, hred, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      ← Game.coe_advantage]
    exact_mod_cast le_rfl
  exact_mod_cast hreal

/-- **Selective-ID IND-ID-CPA security of `watersWordIBE`** under `P.DecisionBDH`. -/
theorem DecisionBDH.ibeSelectiveOn_watersWordIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESelectiveOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) :=
  (DecisionBDH.ibeSemanticOn_watersWordIBE P hDBDH hd hℓ).ibeSelectiveOn

end PairingGroupFamily

end Cslib.Crypto
