/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.Negligible

/-!
# Computational and Statistical Security of Word-Level Naor–Pinkas OPE

This module proves security for the word-level Naor–Pinkas oblivious polynomial evaluation (OPE)
constructions defined in `CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme`, using only
the standard `PrimeOrderGroupFamily.DDH` assumption (zero new hardness assumptions):

1. **Unconditional statistical sender privacy in the scalar 1-out-of-2 batch-OT hybrid model**
   (`closeTo_opeOTHybridReceiverView_sim`, `negligible_advantage_opeOTHybridSenderPrivacy`):
   given any sender polynomial `P` of degree `≤ dP`, any receiver hiding curve `(α, sTail)` of
   degree `≤ k` with `dP * k ≤ dR`, and any chaff/bits of length `pts.length`, the OT-selected
   receiver view `opeOTHybridReceiverView` is within statistical distance `2 * dR / 2 ^ n` of the
   keyless strict-PPT simulator `opeSimEvalView` (depending only on `dR`, `pts`, and `P(α)`),
   bridging directly to `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_eq_simViewDist`.
2. **Unconditional statistical local `≤ k`-row receiver privacy and full-table boundary**
   (`closeTo_opeChaffTable_restrict_uniform`, `negligible_advantage_opeLocalReceiverPrivacy`,
   `opeChaffTable_full_ne_of_ne`): restricting the receiver's chaff table `opeReceiverPrepare` to
   any subset `I` of at most `k` distinct nonzero coordinates (with `k < pts.length`) gives
   statistical distance at most `(k + I.card) / 2 ^ n` from uniform on `I → ZMod q × ZMod q`
   (independent of `α`), bridging directly to
   `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share`. Conversely,
   on `k + 1` or more distinct coordinates with `F.order d < 2 ^ n`, distinct evaluation points
   `α₀ ≠ α₁` induce strictly distinct full chaff-table distributions
   (`opeChaffTable_full_ne_of_ne`).
3. **Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH`**
   (`closeTo_opeExpReceiverKeys_uniform`, `isPPT_opeExpToDDHDistinguisher`,
   `advantage_opeExpSenderPrivacy_le`, `DDH.opeExpSenderPrivacy`): instantiating the `m` parallel
   1-out-of-2 OTs with ElGamal/DDH-OT over a shared base `u = a • g`:
   * The receiver's `m` Round-2 public keys are within statistical distance `m / 2 ^ n` of `m`
     independent uniform group elements regardless of choice bits (unconditional OT-layer
     choice-bit privacy).
   * Against every uniform strict-PPT semi-honest receiver adversary choosing `(P, α, sTail, pts,
     chaff, bits, recvCoins)` within the degree bounds, the real plain-model ciphertext view is
     computationally indistinguishable from the keyless strict-PPT simulator
     `opeExpSimCiphertexts` (which receives only `F.encode d (P(α) • g)`), reducing directly to
     `PrimeOrderGroupFamily.DDH` via `MultiDDH`'s fixed-`u` rerandomization.

## Mathematical scope and NPR limitation

In Naor–Pinkas OPE (STOC 1999; *SIAM Journal on Computing*, 2006), full `n`-row receiver privacy
for `n ≥ dP * k + 1 > k` (when `dP ≥ 1`) cannot hold information-theoretically (as formalized by
`opeChaffTable_full_ne_of_ne`): hiding `α` across all `n` chaff rows simultaneously relies on the
Noisy Polynomial Interpolation / Reconstruction (NPI/NPR) assumption, which is intentionally not
introduced here as a novel stand-in assumption. Instead, this module proves:
* unconditional statistical `≤ k`-row receiver privacy (`closeTo_opeChaffTable_restrict_uniform`),
* unconditional statistical OT-layer choice-bit privacy (`closeTo_opeExpReceiverKeys_uniform`),
* unconditional OT-hybrid statistical sender privacy (`closeTo_opeOTHybridReceiverView_sim`), and
* plain-model computational sender privacy under `PrimeOrderGroupFamily.DDH`
  (`DDH.opeExpSenderPrivacy`).

These theorems are original standalone computational security formalizations in this library's
`PrimeOrderGroupFamily` framework following Naor–Pinkas (STOC 1999; SICOMP 2006); no proceedings
page or theorem locators are claimed.

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridReceiverView`: OT-hybrid receiver evaluation view.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpValid`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderAdversary`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderRealGame`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderIdealGame`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderPrivacy`: plain-model exponent-domain semi-honest
  sender-privacy game and notion.
* `Cslib.Crypto.ObliviousPolyEval.opeExpToSingleSecretMultiDDH`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpToDDHDistinguisher`: executable PPT reductions to
  `PrimeOrderGroupFamily.DDH`.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeOTHybridReceiverView_sim`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeOTHybridSenderPrivacy`: unconditional
  statistical OT-hybrid sender privacy.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeChaffTable_restrict_uniform`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeLocalReceiverPrivacy`,
  `Cslib.Crypto.ObliviousPolyEval.opeChaffTable_full_ne_of_ne`: unconditional statistical
  `≤ k`-row receiver privacy and full-table non-hiding boundary.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeExpReceiverKeys_uniform`: unconditional OT-layer
  choice-bit privacy.
* `Cslib.Crypto.ObliviousPolyEval.isPPT_opeExpToDDHDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderPrivacy_le`,
  `Cslib.Crypto.ObliviousPolyEval.DDH.opeExpSenderPrivacy`: plain-model computational sender
  privacy under `PrimeOrderGroupFamily.DDH`.
-/

public section

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
  Cslib.Crypto.Protocols.ObliviousPolyEval Turing.MultiTapeTM Polynomial
open scoped NNReal ENNReal

/-! ### Reusable `sampleExp` i.i.d. statistical-closeness helpers -/

private theorem closeTo_iid_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    CloseTo
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
        (v i : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hone : CloseTo
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0) :=
    (F.closeTo_uniform_sampleExp n d).symm
  have hpi := CloseTo.piFin (k := m) fun _ => hone
  rw [PMF.piFin_const, PMF.piFin_const, PMF.iid_map, PMF.iid_uniformOfFintype,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div] at hpi
  exact hpi

private theorem closeTo_replicate_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l =>
        (fun i : Fin m => (l.getD i.val 0 : ZMod (F.order d))))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [ProbComp.eval_replicate_iid, PMF.map_comp]
  have hfn : ((fun l : List ℕ => fun i : Fin m => (l.getD i.val 0 : ZMod (F.order d))) ∘
      List.ofFn) = fun (v : Fin m → ℕ) (i : Fin m) => (v i : ZMod (F.order d)) := by
    funext v i; simp
  rw [hfn]
  exact closeTo_iid_sampleExp F n d m

private theorem closeTo_replicate_sampleExp_list {α : Type*} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (f : List ℕ → α) (g : (Fin m → ZMod (F.order d)) → α)
    (hfg : ∀ l : List ℕ, l.length = m → f l = g (fun i => (l.getD i.val 0 : ZMod (F.order d)))) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map f)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map g)
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have heq : (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map f =
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l =>
        fun i : Fin m => (l.getD i.val 0 : ZMod (F.order d))).map g := by
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun l hl => ?_
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hl
    obtain ⟨v, _, rfl⟩ := hl
    exact hfg _ (by simp)
  rw [heq]
  exact (closeTo_replicate_sampleExp F n d m).map g

/-! ### Section 1: Unconditional statistical sender privacy in the scalar OT-hybrid model -/

/-- The OT-hybrid receiver evaluation view: the sender runs `opeSenderRespond` on the receiver's
chaff pairs and ideal 1-out-of-2 batch OT (`opeSelectOT`) delivers only the receiver's chosen
entries. -/
@[expose] noncomputable def opeOTHybridReceiverView (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (dR : ℕ) (pCoeffs : List ℕ) (α : ℕ) (sTail pts chaff : List ℕ)
    (bits : List Bool) : ProbComp (List ℕ) := do
  let pairs := opeBuildChaffPairs (F.order d) α sTail pts chaff bits
  let evalPairs ← opeSenderRespond F n d dR pCoeffs pts pairs
  return opeSelectOT bits evalPairs

private theorem opeEvalPointNat_eq_val (q : ℕ) [Fact q.Prime] (pCoeffs rTail : List ℕ)
    (x y : ℕ) :
    opeEvalPointNat q pCoeffs rTail x y =
      (evalPoint (opePolyOfList q pCoeffs) (opePolyOfList q (0 :: rTail)) (x : ZMod q)
        (y : ZMod q)).val := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hlt : opeEvalPointNat q pCoeffs rTail x y < q :=
    Nat.mod_lt _ (Fact.out : q.Prime).pos
  rw [← opeEvalPointNat_cast_eq q pCoeffs rTail x y, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem opePolyEvalNat_eq_val (q : ℕ) [Fact q.Prime] (coeffs : List ℕ) (x : ℕ) :
    opePolyEvalNat q coeffs x = ((opePolyOfList q coeffs).eval (x : ZMod q)).val := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hlt : opePolyEvalNat q coeffs x < q := opePolyEvalNat_lt (Fact.out : q.Prime).pos coeffs x
  rw [← opePolyEvalNat_cast_eq q coeffs x, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem tailPolynomial_getD_eq (q : ℕ) [Fact q.Prime] (l : List ℕ) {m : ℕ}
    (hlen : l.length = m) :
    Shamir.Polynomial.tailPolynomial l.length (fun j : Fin l.length => (l[j] : ZMod q)) =
      Shamir.Polynomial.tailPolynomial m (fun j : Fin m => (l.getD j.val 0 : ZMod q)) := by
  subst hlen
  congr 1; funext j
  simp [List.getD_eq_getElem?_getD]

private theorem closeTo_opeOTHybridReceiverView_ideal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) [Fact (F.order d).Prime] {dR α : ℕ} {pCoeffs sTail pts chaff : List ℕ}
    {bits : List Bool} (hchaff : chaff.length = pts.length) (hbits : bits.length = pts.length) :
    CloseTo
      (ProbComp.eval (opeOTHybridReceiverView F n d dR pCoeffs α sTail pts chaff bits))
      ((evalViewDist dR (fun i : Fin pts.length => (pts[i] : ZMod (F.order d)))
        (opePolyOfList (F.order d) pCoeffs) (opePolyOfList (F.order d) (α :: sTail))).map
        fun f => List.ofFn fun i => (f i).val)
      (((dR : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [evalViewDist_eq_map_evalPoint, PMF.map_comp]
  unfold opeOTHybridReceiverView opeSenderRespond opeSampleMask
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  change CloseTo
    ((ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).map fun rTail =>
      opeSelectOT bits (opeSenderEvalPairs (F.order d) pCoeffs rTail pts
        (opeBuildChaffPairs (F.order d) α sTail pts chaff bits))) _ _
  refine closeTo_replicate_sampleExp_list F n d dR _ _ fun rTail hrLen => ?_
  rw [opeSelectOT_senderEvalPairs_chaffPairs (F.order d) α pCoeffs rTail sTail pts chaff bits
    hchaff hbits]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi : i < pts.length := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, opeEvalPointNat_eq_val,
    opePolyEvalNat_cast_eq, opePolyOfList_zero_cons_eq, tailPolynomial_getD_eq _ rTail hrLen]
  rfl

private theorem closeTo_opeSimEvalView_ideal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    [Fact (F.order d).Prime] {dR α : ℕ} {pCoeffs pts : List ℕ} :
    CloseTo
      (ProbComp.eval (opeSimEvalView F n d dR pts (opePolyEvalNat (F.order d) pCoeffs α)))
      ((simViewDist dR (fun i : Fin pts.length => (pts[i] : ZMod (F.order d)))
        ((opePolyOfList (F.order d) pCoeffs).eval (α : ZMod (F.order d)))).map
        fun f => List.ofFn fun i => (f i).val)
      (((dR : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [simViewDist, simCurveDist, PMF.map_comp, PMF.map_comp]
  unfold opeSimEvalView opeSampleMask
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  change CloseTo
    ((ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).map fun uTail =>
      pts.map (opePolyEvalNat (F.order d) (opePolyEvalNat (F.order d) pCoeffs α :: uTail))) _ _
  refine closeTo_replicate_sampleExp_list F n d dR _ _ fun uTail huLen => ?_
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi : i < pts.length := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, opePolyEvalNat_eq_val,
    opePolyOfList_cons_eq_sharingPolynomial, ZMod.natCast_zmod_val,
    tailPolynomial_getD_eq _ uTail huLen]
  rfl

/-- **Unconditional statistical OT-hybrid sender privacy:** for any polynomial `pCoeffs` of degree
`≤ dP`, any receiver hiding curve `(α, sTail)` of degree `≤ k` with `dP * k ≤ dR`, and any
chaff/bits of length `pts.length`, `opeOTHybridReceiverView` is within statistical distance
`2 * dR / 2 ^ n` of the keyless strict-PPT simulator `opeSimEvalView`. -/
theorem closeTo_opeOTHybridReceiverView_sim (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR α : ℕ} {pCoeffs sTail pts chaff : List ℕ} {bits : List Bool}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hdeg : dP * k ≤ dR)
    (hchaff : chaff.length = pts.length) (hbits : bits.length = pts.length) :
    CloseTo
      (ProbComp.eval (opeOTHybridReceiverView F n d dR pCoeffs α sTail pts chaff bits))
      (ProbComp.eval (opeSimEvalView F n d dR pts (opePolyEvalNat (F.order d) pCoeffs α)))
      ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let P := opePolyOfList q pCoeffs
  let S := opePolyOfList q (α :: sTail)
  have hcomp : (P.comp S).degree < (dR + 1 : ℕ) := by
    have hPdeg : P.natDegree ≤ dP := (natDegree_opePolyOfList_le q pCoeffs).trans (by omega)
    have hSdeg : S.natDegree ≤ k :=
      (natDegree_opePolyOfList_le q (α :: sTail)).trans (by simp; omega)
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le (Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul hPdeg hSdeg).trans hdeg))))
  have hS0 : S.eval 0 = (α : ZMod q) := by
    simp only [S, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero]
  have hreal := closeTo_opeOTHybridReceiverView_ideal F n d (dR := dR) (α := α) (pCoeffs := pCoeffs)
    (sTail := sTail) hchaff hbits
  rw [evalViewDist_eq_simViewDist _ hcomp, hS0] at hreal
  have hsim := closeTo_opeSimEvalView_ideal F n d (dR := dR) (α := α) (pCoeffs := pCoeffs)
    (pts := pts)
  have htri := hreal.trans hsim.symm
  have hsum : (((dR : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((dR : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div]
    congr 1; push_cast; ring
  exact hsum ▸ htri

/-- **Asymptotic unconditional OT-hybrid sender privacy:** for any setup law, any polynomially
bounded degree schedule `dR`, any family of valid inputs, and any (possibly unbounded)
distinguisher `D`, distinguishing `opeOTHybridReceiverView` from `opeSimEvalView` has negligible
advantage. -/
theorem negligible_advantage_opeOTHybridSenderPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ)
    (hdR : ∃ c e, ∀ n, dR n ≤ c * (n + 1) ^ e)
    (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts chaff : ℕ → F.Desc → List ℕ) (α : ℕ → F.Desc → ℕ)
    (bits : ℕ → F.Desc → List Bool)
    (hP : ∀ n d, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n d, (sTail n d).length ≤ k n)
    (hchaff : ∀ n d, (chaff n d).length = (pts n d).length)
    (hbits : ∀ n d, (bits n d).length = (pts n d).length)
    (D : ℕ → (d : F.Desc) → List ℕ → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
          (pts n d) (chaff n d) (bits n d))).bind (D n d))
      ((setup n).bind fun d =>
        (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
          (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) := by
  obtain ⟨c, e, hc⟩ := hdR
  have hbound : ∀ n, Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
          (pts n d) (chaff n d) (bits n d))).bind (D n d))
      ((setup n).bind fun d =>
        (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
          (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) ≤
      ((2 * (c * (n + 1) ^ e) : ℕ) : ℝ≥0) / 2 ^ n := by
    intro n
    have h1 : Game.advantage
        ((setup n).bind fun d =>
          (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
            (pts n d) (chaff n d) (bits n d))).bind (D n d))
        ((setup n).bind fun d =>
          (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
            (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) ≤
        ((2 * dR n : ℕ) : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
        ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
          (closeTo_opeOTHybridReceiverView_sim F n d (hP n d) (hS n d) (hdeg n)
            (hchaff n d) (hbits n d)) (D n d))
    refine h1.trans ?_
    gcongr; exact hc n
  have hbound' : ∀ n, Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
          (pts n d) (chaff n d) (bits n d))).bind (D n d))
      ((setup n).bind fun d =>
        (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
          (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) ≤
      (2 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) / 2 ^ n := fun n => by
    simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hbound n
  negligible using hbound'

/-! ### Section 2: Unconditional statistical local `≤ k`-row receiver privacy and boundary -/

private theorem closeTo_project_replicate_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (I : Finset (Fin m)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l (i : I) =>
        (l.getD i.val.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (I → ZMod (F.order d)))
      (((I.card : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hcast : ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l (i : I) =>
      (l.getD i.val.val 0 : ZMod (F.order d))) =
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) I.card).map fun v (j : Fin I.card) =>
        (v j : ZMod (F.order d))).map (fun g (i : I) => g (e.symm i)) := by
    let μ := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
    have h1 : ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l (i : I) =>
        (l.getD i.val.val 0 : ZMod (F.order d))) =
        (PMF.pi fun _ : Fin m => μ).map (fun f (i : I) => f i.val) := by
      rw [ProbComp.eval_replicate_iid, PMF.map_comp, ← PMF.iid_eq_pi, PMF.iid_map, PMF.map_comp]
      congr 1; funext v; funext i; simp
    have h2 : ((PMF.iid (ProbComp.eval (F.sampleExp n d)) I.card).map fun v (j : Fin I.card) =>
        (v j : ZMod (F.order d))) =
        (PMF.pi fun _ : Fin m => μ).map (fun f (j : Fin I.card) => f (e j).val) := by
      rw [← PMF.iid_map, PMF.iid_eq_pi]
      exact (PMF.pi_map_comp_subtypeEquiv (· ∈ I) (fun _ : Fin m => μ) e).symm
    rw [h1, h2, PMF.map_comp]
    congr 1; funext f; funext i; simp
  have hunif : PMF.uniformOfFintype (I → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin I.card → ZMod (F.order d))).map
        (fun g (i : I) => g (e.symm i)) := by
    let eqv : (Fin I.card → ZMod (F.order d)) ≃ (I → ZMod (F.order d)) :=
      Equiv.arrowCongr e (Equiv.refl _)
    have h := PMF.uniformOfFintype_map_equiv eqv
    exact h.symm
  rw [hcast, hunif]
  exact (closeTo_iid_sampleExp F n d I.card).map _

private theorem map_swap_uniform_prod {I : Type*} [Fintype I] [DecidableEq I]
    {G : Type*} [Fintype G] [Nonempty G] (b : I → Bool) :
    ((PMF.uniformOfFintype (I → G)).bind fun v =>
      (PMF.uniformOfFintype (I → G)).map fun u (i : I) =>
        if b i then (u i, v i) else (v i, u i)) =
      PMF.uniformOfFintype (I → G × G) := by
  let e : (I → G) × (I → G) ≃ (I → G × G) :=
    { toFun := fun p i => if b i then (p.2 i, p.1 i) else (p.1 i, p.2 i)
      invFun := fun f =>
        (fun i => if b i then (f i).2 else (f i).1,
         fun i => if b i then (f i).1 else (f i).2)
      left_inv := fun ⟨v, u⟩ => Prod.ext (funext fun i => by cases h : b i <;> simp [h])
        (funext fun i => by cases h : b i <;> simp [h])
      right_inv := fun f => funext fun i => by cases h : b i <;> simp [h] }
  have hpair : ((PMF.uniformOfFintype (I → G)).bind fun v =>
      (PMF.uniformOfFintype (I → G)).map fun u (i : I) =>
        if b i then (u i, v i) else (v i, u i)) =
      (PMF.uniformOfFintype ((I → G) × (I → G))).map e := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    congr 1; funext v
    rw [PMF.map_comp]
    rfl
  rw [hpair, PMF.uniformOfFintype_map_equiv]

private theorem opeChaffTable_restrict_eq_bind (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α : ℕ} {pts : List ℕ} (I : Finset (Fin pts.length)) :
    let q := F.order d
    let combine (v u : I → ZMod q) (bits : List Bool) : I → ZMod q × ZMod q :=
      fun i => if bits.getD i.val.val false then (u i, v i) else (v i, u i)
    ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res (i : I) =>
      let p := res.2.getD i.val.val (0, 0); ((p.1 : ZMod q), (p.2 : ZMod q))) =
    ((ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).map fun sTail (i : I) =>
      (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q)).bind fun v =>
      ((ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).map fun chaff (i : I) =>
        (chaff.getD i.val.val 0 : ZMod q)).bind fun u =>
        (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u) := by
  dsimp only
  unfold opeReceiverPrepare opeSampleCurve
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]
  refine PMF.bind_congr_on_support _ _ _ fun sTail _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun chaff hchaff => ?_
  have hcLen : chaff.length = pts.length := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hchaff
    obtain ⟨v, _, rfl⟩ := hchaff; simp
  refine PMF.map_congr_on_support _ _ _ fun bits hbits => ?_
  have hbLen : bits.length = pts.length := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hbits
    obtain ⟨v, _, rfl⟩ := hbits; simp
  funext i
  have hi : i.val.val < (opeBuildChaffPairs (F.order d) α sTail pts chaff bits).length := by
    simp [opeBuildChaffPairs, hcLen, hbLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i.val.val < bits.length),
    List.getElem?_eq_getElem (by omega : i.val.val < chaff.length), Option.getD_some,
    opeBuildChaffPairs, List.getElem_map, List.getElem_zip]
  cases hbi : bits[i.val.val]'(by omega) <;>
    simp [opePolyEvalNat_cast_eq, ZMod.natCast_mod]

/-- **Unconditional statistical local `≤ k`-row receiver privacy:** restricting the receiver's
chaff table `opeReceiverPrepare` to any subset `I` of at most `k` distinct nonzero evaluation
coordinates (with `k < pts.length`) yields statistical distance at most `(k + I.card) / 2 ^ n` from
exact uniform on `I → ZMod (F.order d) × ZMod (F.order d)`, completely independent of `α`. -/
theorem closeTo_opeChaffTable_restrict_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α : ℕ} {pts : List ℕ} (hklt : k < pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (I : Finset (Fin pts.length)) (hI : I.card ≤ k) :
    CloseTo
      ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res (i : I) =>
        let p := res.2.getD i.val.val (0, 0)
        ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d))))
      (PMF.uniformOfFintype (I → ZMod (F.order d) × ZMod (F.order d)))
      ((((k + I.card : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let params : Shamir.Params (ZMod q) (Fin pts.length) :=
    { threshold := k
      threshold_lt_card := by simpa using hklt
      point := fun i => (pts[i] : ZMod q)
      point_nonzero := fun i => hnonzero pts[i] (List.getElem_mem i.isLt)
      point_injective := fun i j hij =>
        Fin.ext (by
          have hinj := List.nodup_iff_injective_getElem.mp hpts
          have h : (⟨i.val, by simp⟩ : Fin (pts.map (Nat.cast : ℕ → ZMod q)).length) =
              ⟨j.val, by simp⟩ := hinj (by simpa using hij)
          exact Fin.mk.inj h) }
  let combine (v u : I → ZMod q) (bits : List Bool) : I → ZMod q × ZMod q :=
    fun i => if bits.getD i.val.val false then (u i, v i) else (v i, u i)
  have hs : CloseTo
      ((ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).map fun sTail (i : I) =>
        (opePolyOfList q (α :: sTail)).eval (params.point i.val))
      (PMF.uniformOfFintype (I → ZMod q)) (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← Shamir.uniformOfFintype_map_restrict_share params I hI (α : ZMod q)]
    refine closeTo_replicate_sampleExp_list F n d k _ _ fun sTail hsLen => ?_
    funext i
    simp only [opePolyOfList_cons_eq_sharingPolynomial, Shamir.share,
      tailPolynomial_getD_eq _ sTail hsLen]
    rfl
  have hc := closeTo_project_replicate_sampleExp F n d I
  have hideal : ((PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
      (PMF.uniformOfFintype (I → ZMod q)).bind fun u =>
        (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)) =
      PMF.uniformOfFintype (I → ZMod q × ZMod q) := by
    calc _ = (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
          (PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (I → ZMod q)).map fun u => combine v u bits := by
          have h1 : ∀ (v : I → ZMod q),
              ((PMF.uniformOfFintype (I → ZMod q)).bind fun u =>
                (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)) =
              (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
                (PMF.uniformOfFintype (I → ZMod q)).map fun u => combine v u bits := fun v => by
            simp only [← PMF.bind_pure_comp]
            exact PMF.bind_comm _ _ _
          simp only [h1]
          exact PMF.bind_comm _ _ _
      _ = (ProbComp.eval (BitString.sampleList pts.length)).bind fun _ =>
          PMF.uniformOfFintype (I → ZMod q × ZMod q) := by
          congr 1; funext bits
          exact map_swap_uniform_prod (fun i : I => bits.getD i.val.val false)
      _ = PMF.uniformOfFintype (I → ZMod q × ZMod q) := PMF.bind_const _ _
  rw [opeChaffTable_restrict_eq_bind F n d I, ← hideal]
  have h1 := hs.bind_left fun v =>
    ((ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).map fun chaff (i : I) =>
      (chaff.getD i.val.val 0 : ZMod q)).bind fun u =>
      (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (I → ZMod q)) fun v _ =>
    hc.bind_left fun u => (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)
  have hsum : (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((I.card : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((k + I.card : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div]
    congr 1; push_cast; ring
  exact hsum ▸ (h1.trans h2)

/-- **Asymptotic unconditional local `≤ k`-row receiver privacy:** for any polynomially bounded
curve-degree schedule `k`, any two secret inputs `α₀, α₁`, and any unbounded distinguisher seeing
at most `k n` distinct nonzero rows of the chaff table, the distinguishing advantage is
negligible. -/
theorem negligible_advantage_opeLocalReceiverPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ) (hk : ∃ c e, ∀ n, k n ≤ c * (n + 1) ^ e)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (hklt : ∀ n d, k n < (pts n d).length)
    (hpts : ∀ n d, ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n d, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length)) (hI : ∀ n d, (I n d).card ≤ k n)
    (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₀ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₁ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d)) := by
  obtain ⟨c, e, hkc⟩ := hk
  have hbound : ∀ n, Game.advantage
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₀ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₁ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d)) ≤
      (4 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) / 2 ^ n := by
    intro n
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have hc0 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
      (I n d) (hI n d) (α := α₀ n d)
    have hc1 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
      (I n d) (hI n d) (α := α₁ n d)
    have htri := Game.coe_advantage_bind_le_of_closeTo (hc0.trans hc1.symm) (D n d)
    rw [← ENNReal.coe_add] at htri
    refine (ENNReal.coe_le_coe.mp htri).trans ?_
    rw [← add_div]
    have hle : (((k n + (I n d).card : ℕ) : ℝ≥0) + ((k n + (I n d).card : ℕ) : ℝ≥0)) ≤
        (4 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) := by
      have hi := hI n d; have hkn := hkc n
      rw [mul_assoc]
      exact_mod_cast (by omega : (k n + (I n d).card) + (k n + (I n d).card) ≤
        4 * (c * (n + 1) ^ e))
    gcongr
  negligible using hbound

private theorem sampleExp_mem_support_zmod (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (hn : F.order d < 2 ^ n) (z : ZMod (F.order d)) :
    ∃ r ∈ (ProbComp.eval (F.sampleExp n d)).support, (r : ZMod (F.order d)) = z := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  by_contra hno
  push Not at hno
  have hzero : ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))) z = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro r
    by_cases hrz : z = (r : ZMod (F.order d))
    · simp only [hrz, ↓reduceIte]
      by_contra hne
      exact hno r ((PMF.mem_support_iff _ _).mpr hne) hrz.symm
    · simp [hrz]
  have hclose := (F.closeTo_uniform_sampleExp n d) {z}
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card, hzero,
    zero_add] at hclose
  have hlt : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) < (F.order d : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat, one_div]
    exact ENNReal.inv_lt_inv.mpr (by exact_mod_cast hn)
  exact not_lt_of_ge hclose hlt

private theorem opeChaffTable_const_mem_support (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α₁ : ℕ} {pts : List ℕ} (hn : F.order d < 2 ^ n) :
    ∃ r1 : ℕ, (r1 : ZMod (F.order d)) = (α₁ : ZMod (F.order d)) ∧
      List.replicate pts.length (r1 % F.order d, r1 % F.order d) ∈
        ((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).support := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  obtain ⟨r0, hr0, hr0z⟩ := sampleExp_mem_support_zmod F n d hn 0
  obtain ⟨r1, hr1, hr1z⟩ := sampleExp_mem_support_zmod F n d hn (α₁ : ZMod q)
  refine ⟨r1, hr1z, ?_⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨(List.replicate pts.length false, List.replicate pts.length (r1 % q, r1 % q)), ?_, rfl⟩
  unfold opeReceiverPrepare opeSampleCurve
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨List.replicate k r0, ?_, List.replicate pts.length r1, ?_,
    List.replicate pts.length false, ?_, ?_⟩
  · rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff]
    exact ⟨fun _ => r0, by rw [PMF.mem_support_iid_iff]; intro _; exact hr0, by simp⟩
  · rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff]
    exact ⟨fun _ => r1, by rw [PMF.mem_support_iid_iff]; intro _; exact hr1, by simp⟩
  · rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff]
    exact ⟨fun _ => false, PMF.mem_support_uniformOfFintype _, by simp⟩
  · refine Prod.ext rfl (List.ext_getElem (by simp [opeBuildChaffPairs]) fun i hi₁ hi₂ => ?_)
    have hi : i < pts.length := by simpa using hi₁
    simp only [opeBuildChaffPairs, List.getElem_map, List.getElem_zip, List.getElem_replicate,
      Bool.false_eq_true, ↓reduceIte]
    have hcast : ((opePolyEvalNat q (α₁ :: List.replicate k r0) pts[i] : ℕ) : ZMod q) =
        ((r1 % q : ℕ) : ZMod q) := by
      rw [opePolyEvalNat_cast_eq, opePolyOfList_cons_eq_sharingPolynomial,
        Shamir.Polynomial.sharingPolynomial_eval, ZMod.natCast_mod, hr1z]
      have ht : Shamir.Polynomial.tailPolynomial (List.replicate k r0).length
          (fun j => ((List.replicate k r0)[j] : ZMod q)) = 0 := by
        ext m; by_cases hm : m < (List.replicate k r0).length
        · rw [Shamir.Polynomial.tailPolynomial_coeff _ _ ⟨m, hm⟩]; simp [hr0z]
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            ((Shamir.Polynomial.tailPolynomial_degree_lt _ _).trans_le
              (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
      rw [ht, Polynomial.eval_zero, mul_zero, add_zero]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
    rw [Nat.mod_eq_of_lt (opePolyEvalNat_lt (F.prime_order d).pos _ _),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (F.prime_order d).pos)] at hmod
    exact Prod.ext hmod.symm rfl

/-- **Sharp full-table non-hiding boundary:** on `k + 1` or more distinct evaluation coordinates
modulo prime `F.order d`, whenever `F.order d < 2 ^ n`, any two secrets `α₀, α₁` with
`(α₀ : ZMod (F.order d)) ≠ α₁` induce strictly distinct full chaff-table distributions (explaining
why full `n`-row receiver privacy for `n ≥ dP * k + 1 > k` requires Noisy Polynomial
Interpolation / NPR rather than information-theoretic hiding). -/
theorem opeChaffTable_full_ne_of_ne (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : k + 1 ≤ pts.length) (hn : F.order d < 2 ^ n)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  obtain ⟨r1, hr1z, hin1⟩ := opeChaffTable_const_mem_support F n d (k := k) (α₁ := α₁) (pts := pts)
    hn
  intro heq
  rw [← heq, PMF.mem_support_map_iff] at hin1
  obtain ⟨⟨bits, tbl⟩, hsupp, htbl_eq⟩ := hin1
  unfold opeReceiverPrepare opeSampleCurve at hsupp
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsupp
  obtain ⟨sTail, hsTail, chaff, hchaff, bits', hbits', hpair⟩ := hsupp
  have hsLen : sTail.length = k := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hsTail
    obtain ⟨v, _, rfl⟩ := hsTail; simp
  have hcLen : chaff.length = pts.length := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hchaff
    obtain ⟨v, _, rfl⟩ := hchaff; simp
  have hbLen : bits'.length = pts.length := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hbits'
    obtain ⟨v, _, rfl⟩ := hbits'; simp
  have htbl : opeBuildChaffPairs q α₀ sTail pts chaff bits' =
      List.replicate pts.length (r1 % q, r1 % q) := (congrArg Prod.snd hpair).symm.trans htbl_eq
  let S₀ := opePolyOfList q (α₀ :: sTail)
  have hS₀deg : S₀.degree < pts.length :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((natDegree_opePolyOfList_le q (α₀ :: sTail)).trans_lt (by simp [hsLen]; omega)))
  have hCdeg : (Polynomial.C (α₁ : ZMod q)).degree < pts.length :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < pts.length))
  have hS₀eq : S₀ = Polynomial.C (α₁ : ZMod q) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (pts.map (Nat.cast : ℕ → ZMod q)).toFinset ?_ fun x hx => ?_
    · rw [List.toFinset_card_of_nodup hpts, List.length_map]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hS₀deg hCdeg)
    · rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨pt, hpt, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpt
      have hlen_l : i < (opeBuildChaffPairs q α₀ sTail pts chaff bits').length := by
        simp [opeBuildChaffPairs, hcLen, hbLen, hi]
      have hrow := congrArg (fun l => l[i]?) htbl
      rw [List.getElem?_eq_getElem hlen_l, List.getElem?_eq_getElem (by simpa using hi)] at hrow
      have hrow' := Option.some.inj hrow
      simp only [opeBuildChaffPairs, List.getElem_map, List.getElem_zip,
        List.getElem_replicate] at hrow'
      have hreal : opePolyEvalNat q (α₀ :: sTail) pts[i] = r1 % q := by
        cases hbi : bits'[i]'(by omega)
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hrow'
          exact congrArg Prod.fst hrow'
        · simp only [hbi, ↓reduceIte] at hrow'
          exact congrArg Prod.snd hrow'
      rw [Polynomial.eval_C, ← opePolyEvalNat_cast_eq, hreal, ZMod.natCast_mod, hr1z]
  have hev0 := congrArg (fun p => p.eval 0) hS₀eq
  simp only [S₀, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, zero_mul, add_zero] at hev0
  exact hne hev0

/-! ### Section 3: Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH` -/

/-- **Unconditional statistical OT-layer choice-bit privacy:** for any sender Round-1 base `u` and
any choice bits `bits` of length `m`, the receiver's `m` Round-2 branch-0 public keys
`opeExpReceiverKeys` (with `recvCoins ← replicate m (F.sampleExp n d)`) are within statistical
distance `m / 2 ^ n` of `m` independent uniform encoded group elements — completely independent of
`bits`. -/
theorem closeTo_opeExpReceiverKeys_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) (bits : List Bool) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate bits.length (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) bits))
      ((PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map fun r =>
        List.ofFn fun i => F.encode d (r i • F.generator d))
      (((bits.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := F.smul_generator_surjective d u
  let e : (Fin bits.length → ZMod (F.order d)) ≃ (Fin bits.length → ZMod (F.order d)) :=
    Equiv.piCongrRight fun i =>
      if bits[i] then Equiv.subLeft a else Equiv.refl (ZMod (F.order d))
  have hunif : (PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map
      (fun r => List.ofFn fun i => F.encode d (r i • F.generator d)) =
      (PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map
        (fun r => List.ofFn fun i => F.encode d ((e r i) • F.generator d)) := by
    change _ = (PMF.uniformOfFintype _).map
      ((fun r => List.ofFn fun i => F.encode d (r i • F.generator d)) ∘ e)
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  rw [hunif]
  refine closeTo_replicate_sampleExp_list F n d bits.length _ _ fun recvCoins hlen => ?_
  unfold opeExpReceiverKeys
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  have hi : i < bits.length := by simpa [hlen] using hi₁
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, e,
    Equiv.piCongrRight_apply, Pi.map_apply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega : i < recvCoins.length), Option.getD_some]
  cases bits[i] <;> simp [← ha, sub_smul]

/-- Semi-honest environment choice record for plain-model exponent-domain OPE sender privacy. -/
structure OPEExpSenderChoice where
  /-- Sender polynomial coefficients `[p₀, …, p_{dP}]`. -/
  pCoeffs : List ℕ
  /-- Receiver secret evaluation point `α`. -/
  secret : ℕ
  /-- Receiver hiding curve tail coefficients `sTail`. -/
  sTail : List ℕ
  /-- Public evaluation x-coordinates `pts`. -/
  pts : List ℕ
  /-- Receiver chaff values `chaff`. -/
  chaff : List ℕ
  /-- Receiver choice bits `bits`. -/
  bits : List Bool
  /-- Receiver OT secret exponents `recvCoins`. -/
  recvCoins : List ℕ
  /-- Auxiliary distinguisher state passed from `choose` to `guess`. -/
  state : List Bool

/-- Canonical encoding for `OPEExpSenderChoice`. -/
enc_structure encOPEExpSenderChoice : OPEExpSenderChoice where
  pCoeffs : (encList encNat),
  secret : encNat,
  sTail : (encList encNat),
  pts : (encList encNat),
  chaff : (encList encNat),
  bits : (encList encBool),
  recvCoins : (encList encNat),
  state : encBits

/-- Decidable validity predicate on `OPEExpSenderChoice`: degree bounds `pCoeffs.length ≤ dP + 1`,
`sTail.length ≤ k`, and row-count agreement `pts.length = chaff.length = bits.length =
recvCoins.length = m`. -/
@[expose] def OPEExpValid (dP k m : ℕ) (ch : OPEExpSenderChoice) : Bool :=
  decide (ch.pCoeffs.length ≤ dP + 1) &&
  decide (ch.sTail.length ≤ k) &&
  decide (ch.pts.length = m) &&
  decide (ch.chaff.length = m) &&
  decide (ch.bits.length = m) &&
  decide (ch.recvCoins.length = m)

/-- Input record for the second stage (`guess`) of an `OPEExpSenderAdversary`. -/
structure OPEExpSenderGuessIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Distinguisher state saved from `choose`. -/
  state : List Bool
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Sender's Round-3 branch ciphertext pairs. -/
  ctPairs : List OPEExpOTPair

/-- Canonical encoding for `OPEExpSenderGuessIn`. -/
enc_structure encOPEExpSenderGuessIn (F : PrimeOrderGroupFamily) : OPEExpSenderGuessIn F where
  secParam : encUnary,
  desc : F.encDesc,
  state : encBits,
  senderKey : encBits,
  ctPairs : (encList encOPEExpOTPair)

/-- Two-stage semi-honest receiver adversary for plain-model exponent-domain OPE sender privacy. -/
structure OPEExpSenderAdversary (F : PrimeOrderGroupFamily) where
  /-- Stage 1: given `(1^n, d)`, choose all protocol inputs, receiver coins, and state. -/
  choose : ℕ → F.Desc → ProbComp OPEExpSenderChoice
  /-- Stage 2: given `(1^n, d, state, uWord, ctPairs)`, output a distinguishing bit. -/
  guess : ℕ → F.Desc → List Bool → List Bool → List OPEExpOTPair → ProbComp Bool

/-- Uniform strict-PPT predicate for `OPEExpSenderAdversary`. -/
def OPEExpSenderAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : OPEExpSenderAdversary F) : Prop :=
  IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encOPEExpSenderGuessIn F) encBool
    (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)

/-- Characterization of `OPEExpSenderAdversary.IsPPT` in terms of `IsPPTOn`. -/
@[simp] theorem OPEExpSenderAdversary.isPPT_iff {F : PrimeOrderGroupFamily}
    (A : OPEExpSenderAdversary F) :
    A.IsPPT ↔
      IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
      IsPPTOn (encOPEExpSenderGuessIn F) encBool
        (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs) :=
  Iff.rfl

/-- Real game of plain-model exponent-domain OPE sender privacy. -/
@[expose] noncomputable def opeExpSenderRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let ch ← ProbComp.eval (A.choose n d)
  if OPEExpValid (dP n) (k n) (m n) ch then
    let a ← ProbComp.eval (F.sampleExp n d)
    let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
    let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
    let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
    let ctPairs ← ProbComp.eval (opeExpSenderReply F n d (dR n) ch.pCoeffs ch.pts pairs uWord pk0s)
    ProbComp.eval (A.guess n d ch.state uWord ctPairs)
  else PMF.pure false

/-- Ideal game of plain-model exponent-domain OPE sender privacy: replaces `opeExpSenderReply`
with the keyless simulator `opeExpSimCiphertexts` taking only `F.encode d (P(α) • g)`. -/
@[expose] noncomputable def opeExpSenderIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let ch ← ProbComp.eval (A.choose n d)
  if OPEExpValid (dP n) (k n) (m n) ch then
    let a ← ProbComp.eval (F.sampleExp n d)
    let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
    let targetElem :=
      F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
        F.generator d)
    let ctPairs ← ProbComp.eval
      (opeExpSimCiphertexts F n d (dR n) ch.pts targetElem ch.bits ch.recvCoins)
    ProbComp.eval (A.guess n d ch.state uWord ctPairs)
  else PMF.pure false

/-- Plain-model computational semi-honest sender privacy of exponent-domain Naor–Pinkas OPE:
every uniform strict-PPT `OPEExpSenderAdversary` has negligible advantage between
`opeExpSenderRealGame` and `opeExpSenderIdealGame`. -/
@[expose] def OPEExpSenderPrivacy (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (opeExpSenderRealGame F setup dP k dR m)
    (opeExpSenderIdealGame F setup dP k dR m) OPEExpSenderAdversary.IsPPT

private def opeExpEmbedDDHPairs (F : PrimeOrderGroupFamily) (d : F.Desc)
    (ch : OPEExpSenderChoice) (rTail tChosen : List ℕ)
    (ddhWords : List (List Bool × List Bool)) : List OPEExpOTPair :=
  let q := F.order d
  let gW := F.encode d (F.generator d)
  let pairs := opeBuildChaffPairs q ch.secret ch.sTail ch.pts ch.chaff ch.bits
  let evalPairs := opeSenderEvalPairs q ch.pCoeffs rTail ch.pts pairs
  ((evalPairs.zip (ch.bits.zip ch.recvCoins)).zip (tChosen.zip ddhWords)).map fun row =>
    let q0 := row.1.1.1
    let q1 := row.1.1.2
    let b := row.1.2.1
    let r := row.1.2.2
    let tC := row.2.1
    let vW := row.2.2.1
    let wW := row.2.2.2
    let qC := if b then q1 else q0
    let qU := if b then q0 else q1
    let ctC := opeExpEncryptBranch F d (F.smul (d, r, gW)) qC tC
    let ctU : OPEExpOTCiphertext :=
      ⟨vW, F.add (d, F.smul (d, qU, gW), opeWordSub F d wW (F.smul (d, r, vW)))⟩
    if b then ⟨ctU, ctC⟩ else ⟨ctC, ctU⟩

/-- Reduction from plain-model exponent-domain OPE sender privacy to single-secret Multi-DDH (I):
given `(u, [(v₀, w₀), …, (v_{m-1}, w_{m-1})])`, encrypts each chosen branch honestly and embeds
`(vᵢ, wᵢ - rᵢ • vᵢ)` as the ElGamal pad on each unchosen branch. -/
noncomputable def opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.SingleSecretMultiDDHDistinguisher :=
  fun n d u ddhPairs => do
    let ch ← A.choose n d
    if OPEExpValid (dP n) (k n) (m n) ch then
      let rTail ← opeSampleMask F n d (dR n)
      let tChosen ← OracleComp.replicate (m n) (F.sampleExp n d)
      let ddhWords := ddhPairs.map fun p => (F.encode d p.1, F.encode d p.2)
      let ctPairs := opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords
      A.guess n d ch.state (F.encode d u) ctPairs
    else pure false

/-- Direct executable PPT reduction from plain-model exponent-domain OPE sender privacy to
`PrimeOrderGroupFamily.DDH`, obtained by composing `opeExpToSingleSecretMultiDDH` with
`PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher`. -/
noncomputable def opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.DDHDistinguisher :=
  F.singleSecretMultiDDHToDDHDistinguisher m (opeExpToSingleSecretMultiDDH F dP k dR m A)

private theorem computableInPolyTime_boolAnd {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a && g a) enc encBool :=
  (ComputableInPolyTime.ite' hf hg (.const false)).of_enc_eq fun a => by cases f a <;> rfl

private theorem computableInPolyTime_opeExpValid {dP k m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {ch : α → OPEExpSenderChoice}
    (hn : ComputableInPolyTime n enc encUnary)
    (hch : ComputableInPolyTime ch enc encOPEExpSenderChoice) :
    ComputableInPolyTime (fun a => OPEExpValid (dP (n a)) (k (n a)) (m (n a)) (ch a)) enc
      encBool := by
  unfold OPEExpValid
  have h1 : ComputableInPolyTime (fun a => decide ((ch a).pCoeffs.length ≤ dP (n a) + 1)) enc
      encBool := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encNat).comp (encOPEExpSenderChoice_pCoeffs_polyTime hch))
    (ComputableInPolyTime.unary_add' (hdP.comp hn) (.const 1))
  have h2 : ComputableInPolyTime (fun a => decide ((ch a).sTail.length ≤ k (n a))) enc encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encNat).comp (encOPEExpSenderChoice_sTail_polyTime hch))
      (hk.comp hn)
  have h3 : ComputableInPolyTime (fun a => decide ((ch a).pts.length = m (n a))) enc encBool :=
    ComputableInPolyTime.unary_decide_eq
      ((ComputableInPolyTime.length_list encNat).comp (encOPEExpSenderChoice_pts_polyTime hch))
      (hm.comp hn)
  have h4 : ComputableInPolyTime (fun a => decide ((ch a).chaff.length = m (n a))) enc encBool :=
    ComputableInPolyTime.unary_decide_eq
      ((ComputableInPolyTime.length_list encNat).comp (encOPEExpSenderChoice_chaff_polyTime hch))
      (hm.comp hn)
  have h5 : ComputableInPolyTime (fun a => decide ((ch a).bits.length = m (n a))) enc encBool :=
    ComputableInPolyTime.unary_decide_eq
      ((ComputableInPolyTime.length_list encBool).comp (encOPEExpSenderChoice_bits_polyTime hch))
      (hm.comp hn)
  have h6 : ComputableInPolyTime (fun a => decide ((ch a).recvCoins.length = m (n a))) enc
      encBool := ComputableInPolyTime.unary_decide_eq
    ((ComputableInPolyTime.length_list encNat).comp (encOPEExpSenderChoice_recvCoins_polyTime hch))
    (hm.comp hn)
  exact computableInPolyTime_boolAnd
    (computableInPolyTime_boolAnd
      (computableInPolyTime_boolAnd
        (computableInPolyTime_boolAnd (computableInPolyTime_boolAnd h1 h2) h3) h4) h5) h6

private theorem computableInPolyTime_opeExpEmbedZip (F : PrimeOrderGroupFamily) :
    let E0 := encProd (encProd (encProd F.encSingleSecretMultiDDHInput encOPEExpSenderChoice)
      (encList encNat)) (encList encNat)
    ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        let pairs := opeBuildChaffPairs (F.order p.1.1.1.groupParameters) p.1.1.2.secret
          p.1.1.2.sTail p.1.1.2.pts p.1.1.2.chaff p.1.1.2.bits
        let evalPairs := opeSenderEvalPairs (F.order p.1.1.1.groupParameters) p.1.1.2.pCoeffs
          p.1.2 p.1.1.2.pts pairs
        let ddhWords := p.1.1.1.pairs.map fun q =>
          (F.encode p.1.1.1.groupParameters q.1, F.encode p.1.1.1.groupParameters q.2)
        (evalPairs.zip (p.1.1.2.bits.zip p.1.1.2.recvCoins)).zip (p.2.zip ddhWords))
      E0 (encList (encProd (encProd (encProd encNat encNat) (encProd encBool encNat))
        (encProd encNat (encProd encBits encBits)))) := by
  intro E0
  have hx : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        p.1.1.1) E0 F.encSingleSecretMultiDDHInput := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        p.1.1.1.groupParameters) E0 F.encDesc :=
    F.encSingleSecretMultiDDHInput_groupParameters_polyTime hx
  have hch : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        p.1.1.2) E0 encOPEExpSenderChoice := by fun_prop
  have hpairs := computableInPolyTime_opeBuildChaffPairs hd
    (encOPEExpSenderChoice_secret_polyTime hch) (encOPEExpSenderChoice_sTail_polyTime hch)
    (encOPEExpSenderChoice_pts_polyTime hch) (encOPEExpSenderChoice_chaff_polyTime hch)
    (encOPEExpSenderChoice_bits_polyTime hch)
  have heval := computableInPolyTime_opeSenderEvalPairs hd
    (encOPEExpSenderChoice_pCoeffs_polyTime hch)
    (by fun_prop : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        p.1.2) E0 (encList encNat))
    (encOPEExpSenderChoice_pts_polyTime hch) hpairs
  have hddh : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        p.1.1.1.pairs.map fun q =>
          (F.encode p.1.1.1.groupParameters q.1, F.encode p.1.1.1.groupParameters q.2))
      E0 (encList (encProd encBits encBits)) :=
    .of_enc_eq (F.encSingleSecretMultiDDHInput_pairs_polyTime hx) fun p =>
      (F.encList_encCarrierPair p.1.1.1.groupParameters p.1.1.1.pairs).symm
  have htC : ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) => p.2)
      E0 (encList encNat) := by fun_prop
  exact (ComputableInPolyTime.zip (encProd (encProd encNat encNat) (encProd encBool encNat))
    (encProd encNat (encProd encBits encBits))).comp
    (((ComputableInPolyTime.zip (encProd encNat encNat) (encProd encBool encNat)).comp
      (heval.prod ((ComputableInPolyTime.zip encBool encNat).comp
        ((encOPEExpSenderChoice_bits_polyTime hch).prod
          (encOPEExpSenderChoice_recvCoins_polyTime hch))))).prod
      ((ComputableInPolyTime.zip encNat (encProd encBits encBits)).comp (htC.prod hddh)))

private theorem computableInPolyTime_opeExpEmbedDDHPairs (F : PrimeOrderGroupFamily) :
    let E0 := encProd (encProd (encProd F.encSingleSecretMultiDDHInput encOPEExpSenderChoice)
      (encList encNat)) (encList encNat)
    ComputableInPolyTime
      (fun p : (((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) =>
        opeExpEmbedDDHPairs F p.1.1.1.groupParameters p.1.1.2 p.1.2 p.2
          (p.1.1.1.pairs.map fun q =>
            (F.encode p.1.1.1.groupParameters q.1, F.encode p.1.1.1.groupParameters q.2)))
      E0 (encList encOPEExpOTPair) := by
  intro E0
  unfold opeExpEmbedDDHPairs
  refine ComputableInPolyTime.mapWithInput (computableInPolyTime_opeExpEmbedZip F) ?_
  let E := encProd E0 (encProd (encProd (encProd encNat encNat) (encProd encBool encNat))
    (encProd encNat (encProd encBits encBits)))
  have hx' : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.1.1.1.1)
      E F.encSingleSecretMultiDDHInput := by fun_prop
  have hd' := F.encSingleSecretMultiDDHInput_groupParameters_polyTime hx'
  have hg' := F.computableInPolyTime_encode_generator hd'
  have hb : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.2.1.2.1)
      E encBool := by fun_prop
  have hr : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.2.1.2.2)
      E encNat := by fun_prop
  have htC : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.2.2.1)
      E encNat := by fun_prop
  have hvW : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.2.2.2.1)
      E encBits := by fun_prop
  have hwW : ComputableInPolyTime
      (fun q : ((((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ) ×
        (((ℕ × ℕ) × (Bool × ℕ)) × (ℕ × (List Bool × List Bool)))) => q.2.2.2.2)
      E encBits := by fun_prop
  have hqC := ComputableInPolyTime.ite' hb
    (by fun_prop : ComputableInPolyTime (fun q : _ × (((ℕ × ℕ) × (Bool × ℕ)) × _) => q.2.1.1.2)
      E encNat)
    (by fun_prop : ComputableInPolyTime (fun q : _ × (((ℕ × ℕ) × (Bool × ℕ)) × _) => q.2.1.1.1)
      E encNat)
  have hqU := ComputableInPolyTime.ite' hb
    (by fun_prop : ComputableInPolyTime (fun q : _ × (((ℕ × ℕ) × (Bool × ℕ)) × _) => q.2.1.1.1)
      E encNat)
    (by fun_prop : ComputableInPolyTime (fun q : _ × (((ℕ × ℕ) × (Bool × ℕ)) × _) => q.2.1.1.2)
      E encNat)
  have hctC := encOPEExpOTCiphertext_mk_polyTime
    (F.computableInPolyTime_smul_comp hd' htC hg')
    (F.computableInPolyTime_add_comp hd' (F.computableInPolyTime_smul_comp hd' hqC hg')
      (F.computableInPolyTime_smul_comp hd' htC (F.computableInPolyTime_smul_comp hd' hr hg')))
  have hctU := encOPEExpOTCiphertext_mk_polyTime hvW
    (F.computableInPolyTime_add_comp hd' (F.computableInPolyTime_smul_comp hd' hqU hg')
      (computableInPolyTime_opeWordSub hd' hwW (F.computableInPolyTime_smul_comp hd' hr hvW)))
  exact ComputableInPolyTime.ite' hb
    (encOPEExpOTPair_mk_polyTime hctU hctC) (encOPEExpOTPair_mk_polyTime hctC hctU)

/-- `opeExpToSingleSecretMultiDDH` is uniform strict PPT whenever the parameter schedules are
computable in polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily) {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToSingleSecretMultiDDH F dP k dR m A).IsPPT := by
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  unfold opeExpToSingleSecretMultiDDH opeSampleMask
  have hchoose : IsPPTOn F.encSingleSecretMultiDDHInput encOPEExpSenderChoice
      (fun x => A.choose x.secParam x.groupParameters) :=
    hA.1.preprocess
      ((F.encSingleSecretMultiDDHInput_secParam_polyTime (by fun_prop)).prod
        (F.encSingleSecretMultiDDHInput_groupParameters_polyTime (by fun_prop)))
  let E1 := encProd F.encSingleSecretMultiDDHInput encOPEExpSenderChoice
  have hx1 : ComputableInPolyTime
      (fun p : F.SingleSecretMultiDDHInput × OPEExpSenderChoice => p.1)
      E1 F.encSingleSecretMultiDDHInput := by fun_prop
  have hn1 := F.encSingleSecretMultiDDHInput_secParam_polyTime hx1
  have hd1 := F.encSingleSecretMultiDDHInput_groupParameters_polyTime hx1
  have hvalid : ComputableInPolyTime
      (fun p : F.SingleSecretMultiDDHInput × OPEExpSenderChoice =>
        OPEExpValid (dP p.1.secParam) (k p.1.secParam) (m p.1.secParam) p.2) E1 encBool :=
    computableInPolyTime_opeExpValid hdP hk hm hn1 (by fun_prop)
  have hrTail : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate (dR p.1.secParam)
        (F.sampleExp p.1.secParam p.1.groupParameters)) :=
    (F.isPPTOn_sampleExp hn1 hd1).replicate (hdR.comp hn1)
  let E2 := encProd E1 (encList encNat)
  have hx2 : ComputableInPolyTime
      (fun p : (F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ => p.1.1)
      E2 F.encSingleSecretMultiDDHInput := by fun_prop
  have hn2 := F.encSingleSecretMultiDDHInput_secParam_polyTime hx2
  have hd2 := F.encSingleSecretMultiDDHInput_groupParameters_polyTime hx2
  have htChosen : IsPPTOn E2 (encList encNat)
      (fun p => OracleComp.replicate (m p.1.1.secParam)
        (F.sampleExp p.1.1.secParam p.1.1.groupParameters)) :=
    (F.isPPTOn_sampleExp hn2 hd2).replicate (hm.comp hn2)
  let E3 := encProd E2 (encList encNat)
  have hx3 : ComputableInPolyTime
      (fun p : ((F.SingleSecretMultiDDHInput × OPEExpSenderChoice) × List ℕ) × List ℕ => p.1.1.1)
      E3 F.encSingleSecretMultiDDHInput := by fun_prop
  have hguess : IsPPTOn E3 encBool
      (fun p => A.guess p.1.1.1.secParam p.1.1.1.groupParameters p.1.1.2.state
        (F.encode p.1.1.1.groupParameters p.1.1.1.leftPublic)
        (opeExpEmbedDDHPairs F p.1.1.1.groupParameters p.1.1.2 p.1.2 p.2
          (p.1.1.1.pairs.map fun q =>
            (F.encode p.1.1.1.groupParameters q.1, F.encode p.1.1.1.groupParameters q.2)))) :=
    hA.2.preprocess (encOPEExpSenderGuessIn_mk_polyTime F
      (F.encSingleSecretMultiDDHInput_secParam_polyTime hx3)
      (F.encSingleSecretMultiDDHInput_groupParameters_polyTime hx3)
      (by fun_prop) (F.encSingleSecretMultiDDHInput_leftPublic_polyTime hx3)
      (computableInPolyTime_opeExpEmbedDDHPairs F))
  exact hchoose.bind_pair (IsPPTOn.cond hvalid
    (hrTail.bind_pair (htChosen.bind_pair hguess))
    (ComputableInPolyTime.const false).isPPTOn)

/-- `opeExpToDDHDistinguisher` is uniform strict PPT whenever `dP, k, dR, m` are computable in
polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily) {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToDDHDistinguisher F dP k dR m A).IsPPT :=
  F.isPPT_singleSecretMultiDDHToDDHDistinguisher hm
    (isPPT_opeExpToSingleSecretMultiDDH F hdP hk hdR hm hA)

private theorem opeExpValid_iff {dP k m : ℕ} {ch : OPEExpSenderChoice} :
    OPEExpValid dP k m ch = true ↔
      ch.pCoeffs.length ≤ dP + 1 ∧ ch.sTail.length ≤ k ∧
      ch.pts.length = m ∧ ch.chaff.length = m ∧ ch.bits.length = m ∧ ch.recvCoins.length = m := by
  simp [OPEExpValid, and_assoc]

private theorem opeExpEmbed_real_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    {dP k m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true)
    (rTail : List ℕ) (a : ZMod (F.order d))
    (tU : Fin m → ZMod (F.order d)) (tCList tUList : List ℕ)
    (htCLen : tCList.length = m) (htULen : tUList.length = m)
    (htU : ∀ i : Fin m, (tUList[i.val]'(by omega) : ZMod (F.order d)) = tU i) :
    let u := a • F.generator d
    let uWord := F.encode d u
    let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
    let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
    let randPairs := List.ofFn fun i : Fin m =>
      if ch.bits[i.val]'(by have := opeExpValid_iff.mp hv; omega) then
        (tUList[i.val]'(by omega), tCList[i.val]'(by omega))
      else (tCList[i.val]'(by omega), tUList[i.val]'(by omega))
    let ddhWords := List.ofFn fun i : Fin m =>
      (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
    opeExpSenderReplyWithCoins F d ch.pCoeffs rTail ch.pts pairs uWord pk0s randPairs =
      opeExpEmbedDDHPairs F d ch rTail tCList ddhWords := by
  obtain ⟨_, _, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  dsimp only
  unfold opeExpSenderReplyWithCoins opeExpEmbedDDHPairs opeExpReceiverKeys
  refine List.ext_getElem (by simp [opeSenderEvalPairs, opeBuildChaffPairs, hpts, hchaff, hbits,
    hcoins, htCLen]) fun i hi₁ hi₂ => ?_
  have hi : i < m := by
    simpa [opeSenderEvalPairs, opeBuildChaffPairs, hpts, hchaff, hbits, hcoins, htCLen] using hi₁
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, opeExpEncryptBranch,
    F.smul_encode, F.add_encode, opeWordSub_encode]
  have halg (r : ZMod (F.order d)) :
      tU ⟨i, hi⟩ • (a • F.generator d - r • F.generator d) =
        (a * tU ⟨i, hi⟩) • F.generator d - r • (tU ⟨i, hi⟩ • F.generator d) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_comm (tU ⟨i, hi⟩) a, mul_comm (tU ⟨i, hi⟩) r]
  cases ch.bits[i]'(by omega) <;>
    simp [htU ⟨i, hi⟩, opeWordSub_encode, F.smul_encode, F.add_encode, sub_sub_cancel, halg]

private theorem replicate_pair_split_by_bits {α : Type*} (μ : PMF α) (bits : List Bool) :
    (PMF.iid (μ.bind fun t0 => μ.bind fun t1 => PMF.pure (t0, t1)) bits.length).map List.ofFn =
      (PMF.iid μ bits.length).bind fun tC =>
        (PMF.iid μ bits.length).map fun tU =>
          List.ofFn fun i : Fin bits.length =>
            if bits[i] then (tU i, tC i) else (tC i, tU i) := by
  induction bits with
  | nil => simp [PMF.iid]
  | cons b bs ih =>
    simp only [List.length_cons, PMF.iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.pure_bind, PMF.map_comp, Function.comp_def, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]
    have hcomm : ∀ (tc0 : α),
        ((PMF.iid μ bs.length).bind fun tC =>
          μ.bind fun tu0 => (PMF.iid μ bs.length).map fun tU =>
            (if b then (tu0, tc0) else (tc0, tu0)) ::
              List.ofFn fun i : Fin bs.length => if bs[i] then (tU i, tC i) else (tC i, tU i)) =
        μ.bind fun tu0 =>
          ((PMF.iid μ bs.length).bind fun tC =>
            (PMF.iid μ bs.length).map fun tU =>
              List.ofFn fun i : Fin bs.length => if bs[i] then (tU i, tC i) else (tC i, tU i)).map
            ((if b then (tu0, tc0) else (tc0, tu0)) :: ·) := by
      intro tc0
      rw [PMF.bind_comm]
      congr 1; funext tu0
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hcons0 : (b :: bs)[(0 : Fin (bs.length + 1))] = b := rfl
    have hconss (i : Fin bs.length) : (b :: bs)[i.succ] = bs[i] := rfl
    simp only [hcons0, hconss, hcomm, ← ih, PMF.map_comp, Function.comp_def]
    cases b
    · rfl
    · exact PMF.bind_comm _ _ _

private theorem replicate_triple_split {α : Type*} (μ : PMF α) (m : ℕ) :
    (PMF.iid (μ.bind fun a => μ.bind fun b => μ.bind fun c => PMF.pure (a, (b, c))) m).map
        List.ofFn =
      (PMF.iid μ m).bind fun fa =>
        (PMF.iid μ m).bind fun fb =>
          (PMF.iid μ m).map fun fc =>
            List.ofFn fun i : Fin m => (fa i, (fb i, fc i)) := by
  induction m with
  | zero => simp [PMF.iid]
  | succ m ih =>
    simp only [PMF.iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, PMF.map_comp, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1; funext a0
    rw [PMF.bind_comm (PMF.iid μ m) μ]
    congr 1; funext b0
    have hinner (fb : Fin m → α) :
        ((PMF.iid μ m).bind fun fa => μ.bind fun c0 => (PMF.iid μ m).map fun fc =>
          (a0, b0, c0) :: List.ofFn fun i : Fin m => (fa i, fb i, fc i)) =
        μ.bind fun c0 => (PMF.iid μ m).bind fun fa => (PMF.iid μ m).map fun fc =>
          (a0, b0, c0) :: List.ofFn fun i : Fin m => (fa i, fb i, fc i) :=
      PMF.bind_comm _ _ _
    have hswap : ((PMF.iid μ m).bind fun fa =>
        (PMF.iid μ m).bind fun fb =>
          μ.bind fun c0 => (PMF.iid μ m).map fun fc =>
            (a0, b0, c0) :: List.ofFn fun i : Fin m => (fa i, fb i, fc i)) =
        μ.bind fun c0 =>
          ((PMF.iid μ m).bind fun fa =>
            (PMF.iid μ m).bind fun fb =>
              (PMF.iid μ m).map fun fc =>
                List.ofFn fun i : Fin m => (fa i, fb i, fc i)).map ((a0, b0, c0) :: ·) := by
      rw [PMF.bind_comm (PMF.iid μ m) (PMF.iid μ m)]
      simp only [hinner]
      rw [PMF.bind_comm (PMF.iid μ m) μ]
      congr 1; funext c0
      rw [PMF.bind_comm (PMF.iid μ m) (PMF.iid μ m)]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [hswap, ← ih, PMF.map_comp, Function.comp_def]

private theorem opeExpReal_eq_split (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
      let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
      let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
      (ProbComp.eval (opeExpSenderReply F n d dR ch.pCoeffs ch.pts pairs uWord pk0s)).map
        (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun a =>
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tUList (i : Fin m) =>
          (tUList.getD i.val 0 : ZMod (F.order d))).bind fun tU =>
        (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
            let ddhWords := List.ofFn fun i : Fin m =>
              (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d ch rTail tCList ddhWords) := by
  obtain ⟨_, _, hpts, _, hbits, _⟩ := opeExpValid_iff.mp hv
  rw [PMF.bind_map]
  congr 1; funext a
  unfold opeExpSenderReply
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.map_comp,
    ProbComp.eval_replicate_iid, hpts]
  have hrep : (PMF.iid ((ProbComp.eval (F.sampleExp n d)).bind fun t0 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun t1 => PMF.pure (t0, t1)) m).map List.ofFn =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tU =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun tC =>
          List.ofFn fun i : Fin m =>
            if ch.bits[i.val]'(by omega) then (tU i, tC i) else (tC i, tU i) := by
    have h0 := replicate_pair_split_by_bits (ProbComp.eval (F.sampleExp n d)) ch.bits
    subst hbits
    rw [h0]
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  have hmap_rep : ∀ (rTail : List ℕ),
      ((PMF.map List.ofFn (PMF.iid ((ProbComp.eval (F.sampleExp n d)).bind fun t0 =>
        (ProbComp.eval (F.sampleExp n d)).bind fun t1 => PMF.pure (t0, t1)) m)).bind fun rands =>
        PMF.pure (F.encode d ((a : ZMod (F.order d)) • F.generator d),
          opeExpSenderReplyWithCoins F d ch.pCoeffs rTail ch.pts
            (opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits)
            (F.encode d ((a : ZMod (F.order d)) • F.generator d))
            (opeExpReceiverKeys F d (F.encode d ((a : ZMod (F.order d)) • F.generator d))
              ch.bits ch.recvCoins) rands)) =
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tU =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun tC =>
          (F.encode d ((a : ZMod (F.order d)) • F.generator d),
            opeExpSenderReplyWithCoins F d ch.pCoeffs rTail ch.pts
              (opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits)
              (F.encode d ((a : ZMod (F.order d)) • F.generator d))
              (opeExpReceiverKeys F d (F.encode d ((a : ZMod (F.order d)) • F.generator d))
                ch.bits ch.recvCoins)
              (List.ofFn fun i : Fin m =>
                if ch.bits[i.val]'(by omega) then (tU i, tC i) else (tC i, tU i)))) := by
    intro rTail
    rw [hrep]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  simp only [PMF.pure_map, hmap_rep]
  rw [PMF.bind_comm (ProbComp.eval (opeSampleMask F n d dR))]
  simp only [PMF.bind_map, Function.comp_def]
  congr 1; funext tU
  congr 1; funext rTail
  congr 1; funext tC
  refine Prod.ext rfl ?_
  have heq := opeExpEmbed_real_eq F d hv rTail (a : ZMod (F.order d))
    (fun i => (tU i : ZMod (F.order d)))
    (List.ofFn tC) (List.ofFn tU) (by simp) (by simp) (fun i => by simp)
  simpa [List.getD_eq_getElem?_getD] using heq

private theorem closeTo_opeExpReal_multiDDHReal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    let realLaw : PMF (List Bool × List OPEExpOTPair) :=
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
        let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
        (ProbComp.eval (opeExpSenderReply F n d dR ch.pCoeffs ch.pts pairs uWord pk0s)).map
          (uWord, ·)
    let multiLaw : PMF (List Bool × List OPEExpOTPair) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRealTupleLaw d (Fin m) a).bind fun tuple =>
          (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)
    CloseTo realLaw multiLaw ((((1 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  have hmulti_eq :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRealTupleLaw d (Fin m) a).bind fun tuple =>
          (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun tU =>
          (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
              let ddhWords := List.ofFn fun i : Fin m =>
                (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tCList ddhWords) := by
    congr 1; funext a
    rw [PrimeOrderGroupFamily.multiDDHRealTupleLaw, PMF.bind_map]
    congr 1; funext tU
    simp [List.map_ofFn, Function.comp_def]
  rw [opeExpReal_eq_split F n d hv, hmulti_eq]
  have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun a =>
    ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tUList (i : Fin m) =>
      (tUList.getD i.val 0 : ZMod (F.order d))).bind fun tU =>
      (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
        (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
          let ddhWords := List.ofFn fun i : Fin m =>
            (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
          (F.encode d (a • F.generator d),
            opeExpEmbedDDHPairs F d ch rTail tCList ddhWords)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun a _ =>
    (closeTo_replicate_sampleExp F n d m).bind_left fun tU =>
      (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
        (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
          let ddhWords := List.ofFn fun i : Fin m =>
            (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
          (F.encode d (a • F.generator d),
            opeExpEmbedDDHPairs F d ch rTail tCList ddhWords)
  have hsum : (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) =
      ((((1 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div]
    congr 1; push_cast; ring
  exact hsum ▸ (h1.trans h2)

private def opeExpBuildFrom (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (bits : List Bool) (recvCoins : List ℕ) (hbits : bits.length = m)
    (hcoins : recvCoins.length = m)
    (a : ZMod (F.order d)) (qChosen : List ℕ) (tC : Fin m → ℕ)
    (tU zU : Fin m → ZMod (F.order d)) : List Bool × List OPEExpOTPair :=
  let q := F.order d
  (F.encode d (a • F.generator d),
    List.ofFn fun i : Fin m =>
      let b := bits[i.val]'(by omega)
      let r := recvCoins[i.val]'(by omega)
      let qC := qChosen.getD i.val 0
      let ctC : OPEExpOTCiphertext :=
        ⟨F.encode d ((tC i : ZMod q) • F.generator d),
         F.encode d ((qC : ZMod q) • F.generator d +
           (tC i : ZMod q) • ((r : ZMod q) • F.generator d))⟩
      let ctU : OPEExpOTCiphertext :=
        ⟨F.encode d (tU i • F.generator d), F.encode d (zU i • F.generator d)⟩
      if b then ⟨ctU, ctC⟩ else ⟨ctC, ctU⟩)

private theorem opeExpMultiRand_eq_otHybrid (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    have hbits : ch.bits.length = m := (opeExpValid_iff.mp hv).2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRandomTupleLaw d (Fin m)).bind fun tuple =>
        (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
            let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (opeOTHybridReceiverView F n d dR ch.pCoeffs ch.secret ch.sTail ch.pts
        ch.chaff ch.bits)).bind fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun tU =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map fun zU =>
              opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins a qChosen tC tU zU := by
  obtain ⟨_, _, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  dsimp only
  congr 1; funext a
  rw [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, PMF.bind_map]
  unfold opeOTHybridReceiverView opeSenderRespond
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_replicate_iid, Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype _) (ProbComp.eval (opeSampleMask F n d dR))]
  congr 1; funext rTail
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype _) (PMF.iid (ProbComp.eval (F.sampleExp n d)) m)]
  congr 1; funext tC
  let splitE : (Fin m → ZMod q) × (Fin m → ZMod q) ≃ (Fin m → ZMod q × ZMod q) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← PMF.uniformOfFintype_map_equiv splitE, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  congr 1; funext tU
  rw [PMF.bind_map]
  let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
  let evalPairs := opeSenderEvalPairs (F.order d) ch.pCoeffs rTail ch.pts pairs
  let shift : (Fin m → ZMod (F.order d)) ≃ (Fin m → ZMod (F.order d)) :=
    Equiv.piCongrRight fun i =>
      let ev := evalPairs[i.val]'(by
        simp [evalPairs, opeSenderEvalPairs, pairs, opeBuildChaffPairs, hpts, hchaff, hbits])
      let qU : ZMod (F.order d) := if ch.bits[i.val]'(by omega) then ev.1 else ev.2
      Equiv.addRight ((ch.recvCoins[i.val]'(by omega) : ZMod (F.order d)) * tU i - qU)
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
  congr 1; funext z
  simp only [Function.comp_apply, splitE, Equiv.coe_fn_mk]
  congr 1; refine Prod.ext rfl ?_
  unfold opeExpEmbedDDHPairs opeExpBuildFrom
  refine List.ext_getElem (by simp [opeSenderEvalPairs, opeBuildChaffPairs, hpts, hchaff, hbits,
    hcoins]) fun i hi₁ hi₂ => ?_
  have hi : i < m := by simpa using hi₂
  have hsel := opeSelectOT_senderEvalPairs_chaffPairs (F.order d) ch.secret ch.pCoeffs rTail
    ch.sTail ch.pts ch.chaff ch.bits (by omega) (by omega)
  have hshift_alg (qU r tv zv : ZMod (F.order d)) :
      qU • F.generator d + ((zv + (r * tv - qU)) • F.generator d - r • (tv • F.generator d)) =
        zv • F.generator d := by
    rw [smul_smul, ← sub_smul, ← add_smul]; congr 1; ring
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, opeExpEncryptBranch,
    F.smul_encode, F.add_encode, opeWordSub_encode, hsel, List.getD_eq_getElem?_getD,
    shift, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_addRight]
  rw [List.getElem?_eq_getElem (by rw [List.length_map, hpts]; exact hi), Option.getD_some,
    List.getElem_map]
  cases hb : ch.bits[i]'(by omega) <;>
    simp [hb, evalPairs, opeSenderEvalPairs, pairs, opeBuildChaffPairs, hshift_alg]

private theorem opeExpIdeal_eq_simEval (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    have hbits : ch.bits.length = m := (opeExpValid_iff.mp hv).2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2
    let q := F.order d
    let targetElem := F.encode d ((opePolyEvalNat q ch.pCoeffs ch.secret : ZMod q) • F.generator d)
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod q) • F.generator d)
      (ProbComp.eval
        (opeExpSimCiphertexts F n d dR ch.pts targetElem ch.bits ch.recvCoins)).map (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun a =>
      (ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))).bind
        fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
            (v i : ZMod q)).bind fun tU =>
            ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
              (v i : ZMod q)).map fun zU =>
              opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins a qChosen tC tU zU := by
  obtain ⟨_, _, hpts, _, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  dsimp only
  rw [PMF.bind_map]
  congr 1; funext a
  unfold opeExpSimCiphertexts opeSimEvalView
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.map_comp, ProbComp.eval_replicate_iid, hpts]
  congr 1; funext uTail
  rw [replicate_triple_split (ProbComp.eval (F.sampleExp n d)) m]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  congr 1; funext tC; congr 1; funext tU; congr 1; funext zU
  congr 1; refine Prod.ext rfl ?_
  unfold opeExpSimCiphertextsWithCoins opeExpBuildFrom
  refine List.ext_getElem (by simp [hpts, hbits, hcoins]) fun i hi₁ hi₂ => ?_
  have hi : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, F.add_encode,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_map, hpts]; exact hi), Option.getD_some,
    List.getElem_map]
  have hval : ((opePolyEvalNat (F.order d)
        (opePolyEvalNat (F.order d) ch.pCoeffs ch.secret :: uTail)
        (ch.pts[i]'(by omega)) : ℕ) : ZMod (F.order d)) =
      (opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) +
        (opePolyEvalNat (F.order d) (0 :: uTail) (ch.pts[i]'(by omega)) : ZMod (F.order d)) := by
    simp only [opePolyEvalNat_cast_eq, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_zero, map_zero, zero_add]
  cases ch.bits[i]'(by omega) <;> simp [hval, add_smul]

private theorem closeTo_opeExpIdeal_unif (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    have hbits : ch.bits.length = m := (opeExpValid_iff.mp hv).2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2
    let q := F.order d
    let targetElem := F.encode d ((opePolyEvalNat q ch.pCoeffs ch.secret : ZMod q) • F.generator d)
    CloseTo
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (ProbComp.eval
            (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))).bind
          fun qChosen =>
          (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
            (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun tU =>
              (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU =>
                opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins a qChosen tC tU zU)
      ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod q) • F.generator d)
        (ProbComp.eval
          (opeExpSimCiphertexts F n d dR ch.pts targetElem ch.bits ch.recvCoins)).map (uWord, ·))
      ((((1 + 2 * m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨_, _, _, _, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  let bld := opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins
  let simQ := ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))
  dsimp only
  rw [opeExpIdeal_eq_simEval F n d hv]
  have ha := (F.closeTo_uniform_sampleExp n d).bind_left fun a =>
    simQ.bind fun qChosen =>
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
        (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun tU =>
          (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU => bld a qChosen tC tU zU
  have htU := CloseTo.bind_right
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)) fun a _ =>
    CloseTo.bind_right simQ fun qChosen _ =>
      CloseTo.bind_right (PMF.iid (ProbComp.eval (F.sampleExp n d)) m) fun tC _ =>
        (closeTo_iid_sampleExp F n d m).symm.bind_left fun tU =>
          (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU => bld a qChosen tC tU zU
  have hzU := CloseTo.bind_right
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)) fun a _ =>
    CloseTo.bind_right simQ fun qChosen _ =>
      CloseTo.bind_right (PMF.iid (ProbComp.eval (F.sampleExp n d)) m) fun tC _ =>
        CloseTo.bind_right ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
            (v i : ZMod q)) fun tU _ =>
          (closeTo_iid_sampleExp F n d m).symm.map fun zU => bld a qChosen tC tU zU
  have hsum : (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) +
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((1 + 2 * m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← add_div, ← add_div]
    congr 1; push_cast; ring
  exact hsum ▸ ((ha.trans htU).trans hzU)

private theorem closeTo_multiDDHRandom_opeExpIdeal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true)
    (hdeg : dP * k ≤ dR) :
    let multiRandLaw : PMF (List Bool × List OPEExpOTPair) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRandomTupleLaw d (Fin m)).bind fun tuple =>
          (ProbComp.eval (opeSampleMask F n d dR)).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)
    let idealLaw : PMF (List Bool × List OPEExpOTPair) :=
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let targetElem :=
          F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
            F.generator d)
        (ProbComp.eval
          (opeExpSimCiphertexts F n d dR ch.pts targetElem ch.bits ch.recvCoins)).map (uWord, ·)
    CloseTo multiRandLaw idealLaw ((((1 + 2 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hP, hS, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  let bld := opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins
  dsimp only
  rw [opeExpMultiRand_eq_otHybrid F n d hv]
  have hsim :=
    closeTo_opeOTHybridReceiverView_sim F n d (α := ch.secret) hP hS hdeg
      (hchaff.trans hpts.symm) (hbits.trans hpts.symm)
  have hmid : CloseTo
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (ProbComp.eval (opeOTHybridReceiverView F n d dR ch.pCoeffs ch.secret ch.sTail ch.pts
          ch.chaff ch.bits)).bind fun qChosen =>
          (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
            (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun tU =>
              (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU => bld a qChosen tC tU zU)
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (ProbComp.eval (opeSimEvalView F n d dR ch.pts
          (opePolyEvalNat q ch.pCoeffs ch.secret))).bind fun qChosen =>
          (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
            (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun tU =>
              (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU => bld a qChosen tC tU zU)
      ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
    CloseTo.bind_right (PMF.uniformOfFintype (ZMod q)) fun a _ =>
      hsim.bind_left fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun tU =>
            (PMF.uniformOfFintype (Fin m → ZMod q)).map fun zU => bld a qChosen tC tU zU
  have hideal := closeTo_opeExpIdeal_unif F n d (dR := dR) hv
  have hsum : ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      ((((1 + 2 * m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((1 + 2 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div]
    congr 1; push_cast; ring
  exact hsum ▸ (hmid.trans hideal)

private theorem multiDDH_comm_choose (F : PrimeOrderGroupFamily) (d : F.Desc)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ)
    (tupleLaw : ZMod (F.order d) → PMF (Fin (m n) → F.Carrier d × F.Carrier d)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (tupleLaw a).bind fun tuple =>
        ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m A n d (a • F.generator d)
          (List.ofFn tuple))) =
    (ProbComp.eval (A.choose n d)).bind fun ch =>
      if OPEExpValid (dP n) (k n) (m n) ch then
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (tupleLaw a).bind fun tuple =>
            (ProbComp.eval (opeSampleMask F n d (dR n))).bind fun rTail =>
              (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).map fun tC =>
                let ddhW := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
                (F.encode d (a • F.generator d), opeExpEmbedDDHPairs F d ch rTail tC ddhW)).bind
          fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)
      else PMF.pure false := by
  let body (a : ZMod (F.order d)) (tuple : Fin (m n) → F.Carrier d × F.Carrier d)
      (ch : OPEExpSenderChoice) : Game :=
    if OPEExpValid (dP n) (k n) (m n) ch then
      ProbComp.eval (do
        let rTail ← opeSampleMask F n d (dR n)
        let tChosen ← OracleComp.replicate (m n) (F.sampleExp n d)
        let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
        A.guess n d ch.state (F.encode d (a • F.generator d))
          (opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords))
    else PMF.pure false
  have hstep : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (tupleLaw a).bind fun tuple =>
        ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m A n d (a • F.generator d)
          (List.ofFn tuple))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (tupleLaw a).bind fun tuple => (ProbComp.eval (A.choose n d)).bind (body a tuple) := by
    unfold opeExpToSingleSecretMultiDDH
    congr 1; funext a; congr 1; funext tuple
    rw [ProbComp.eval_bind]
    congr 1; funext ch; dsimp only [body]; split_ifs <;> rfl
  have hcomm : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (tupleLaw a).bind fun tuple => (ProbComp.eval (A.choose n d)).bind (body a tuple)) =
      (ProbComp.eval (A.choose n d)).bind fun ch =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (tupleLaw a).bind fun tuple => body a tuple ch := by
    have hinner (a : ZMod (F.order d)) :
        ((tupleLaw a).bind fun tuple => (ProbComp.eval (A.choose n d)).bind (body a tuple)) =
        (ProbComp.eval (A.choose n d)).bind fun ch =>
          (tupleLaw a).bind fun tuple => body a tuple ch := PMF.bind_comm _ _ _
    simp only [hinner]
    exact PMF.bind_comm _ _ _
  rw [hstep, hcomm]
  congr 1; funext ch
  dsimp only [body]
  by_cases hv : OPEExpValid (dP n) (k n) (m n) ch = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

private theorem advantage_multiDDHReal_multiDDHRand_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (D : F.SingleSecretMultiDDHDistinguisher) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (F.multiDDHRealTupleLaw d (Fin (m n)) a).bind fun tuple =>
            ProbComp.eval (D n d (a • F.generator d) (List.ofFn tuple)))
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (F.multiDDHRandomTupleLaw d (Fin (m n))).bind fun tuple =>
            ProbComp.eval (D n d (a • F.generator d) (List.ofFn tuple))) ≤
    Game.advantage
      (F.ddhRealGame setup (F.singleSecretMultiDDHToDDHDistinguisher m D) n)
      (F.ddhRandomGame setup (F.singleSecretMultiDDHToDDHDistinguisher m D) n) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (4 * m n : ℝ≥0) / 2 ^ n := by
  let test (d : F.Desc) (u : F.Carrier d)
      (tuple : Fin (m n) → F.Carrier d × F.Carrier d) : Game :=
    ProbComp.eval (D n d u (List.ofFn tuple))
  let exactReal : Game := (setup n).bind fun d =>
    (F.ddhRealTupleLaw d).bind fun (u, v, w) =>
      (F.multiDDHRerandomizeLaw d (Fin (m n)) u v w).bind (test d u)
  let exactRand : Game := (setup n).bind fun d =>
    (F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
      (F.multiDDHRerandomizeLaw d (Fin (m n)) u v w).bind (test d u)
  let mRand : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRandomTupleLaw d (Fin (m n))).bind (test d (a • F.generator d))
  let gReal : Game := F.ddhRealGame setup (F.singleSecretMultiDDHToDDHDistinguisher m D) n
  let gRand : Game := F.ddhRandomGame setup (F.singleSecretMultiDDHToDDHDistinguisher m D) n
  have hreal_eq : ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRealTupleLaw d (Fin (m n)) a).bind (test d (a • F.generator d))) =
      exactReal := by
    congr 1; funext d
    exact (F.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d (Fin (m n)) (test d)).symm
  have hsamp_r : Game.advantage exactReal gReal ≤ (2 * m n : ℝ≥0) / 2 ^ n := by
    have hddh : gReal = (setup n).bind fun d => (F.ddhRealTupleLaw d).bind fun (u, v, w) =>
        ProbComp.eval (F.singleSecretMultiDDHToDDHDistinguisher m D n d u v w) := by
      simp only [gReal, PrimeOrderGroupFamily.ddhRealGame, Game.withSetup,
        ← F.ddhRealTupleLaw_bind_eq]
    rw [hddh]
    exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
      Game.advantage_bind_le_nnreal (F.ddhRealTupleLaw d) _ _ fun ⟨u, v, w⟩ =>
        F.advantage_multiDDHRerandomizeLaw_singleSecretMultiDDHToDDHDistinguisher_le m D n d u v w
  have hsamp_rand : Game.advantage gRand exactRand ≤ (2 * m n : ℝ≥0) / 2 ^ n := by
    have hddh : gRand = (setup n).bind fun d => (F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
        ProbComp.eval (F.singleSecretMultiDDHToDDHDistinguisher m D n d u v w) := by
      simp only [gRand, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
        ← F.ddhRandomTupleLaw_bind_eq]
    rw [hddh, Game.advantage_comm]
    exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
      Game.advantage_bind_le_nnreal (F.ddhRandomTupleLaw d) _ _ fun ⟨u, v, w⟩ =>
        F.advantage_multiDDHRerandomizeLaw_singleSecretMultiDDHToDDHDistinguisher_le m D n d u v w
  have hideal_r : Game.advantage exactRand mRand ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d =>
      F.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d (Fin (m n)) (test d)
  have htri : Game.advantage exactReal mRand ≤
      (2 * m n : ℝ≥0) / 2 ^ n +
        (Game.advantage gReal gRand +
          ((2 * m n : ℝ≥0) / 2 ^ n + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)) :=
    (Game.advantage_triangle exactReal gReal mRand).trans
      (add_le_add hsamp_r
        ((Game.advantage_triangle gReal gRand mRand).trans
          (add_le_add le_rfl
            ((Game.advantage_triangle gRand exactRand mRand).trans
              (add_le_add hsamp_rand hideal_r)))))
  rw [hreal_eq]
  refine htri.trans_eq ?_
  have h2m : (2 * m n : ℝ≥0) / 2 ^ n + (2 * m n : ℝ≥0) / 2 ^ n = (4 * m n : ℝ≥0) / 2 ^ n := by
    rw [← add_div]; congr 1; ring
  rw [← h2m]; ac_rfl

private theorem advantage_opeExpReal_multiDDHReal_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) :
    Game.advantage (opeExpSenderRealGame F setup dP k dR m A n)
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (F.multiDDHRealTupleLaw d (Fin (m n)) a).bind fun tuple =>
            ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m A n d (a • F.generator d)
              (List.ofFn tuple))) ≤
      (((1 + m n : ℕ) : ℝ≥0) / 2 ^ n) := by
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [multiDDH_comm_choose F d dP k dR m A n (fun a => F.multiDDHRealTupleLaw d (Fin (m n)) a)]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n d)) _ _ fun ch => ?_
  by_cases hv : OPEExpValid (dP n) (k n) (m n) ch = true
  · simp only [hv, ↓reduceIte]
    have hre : (do
        let a ← ProbComp.eval (F.sampleExp n d)
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
        let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
        let ctPairs ← ProbComp.eval
          (opeExpSenderReply F n d (dR n) ch.pCoeffs ch.pts pairs uWord pk0s)
        ProbComp.eval (A.guess n d ch.state uWord ctPairs)) =
        ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
          let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
          let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
          let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
          (ProbComp.eval (opeExpSenderReply F n d (dR n) ch.pCoeffs ch.pts pairs uWord pk0s)).map
            (uWord, ·)).bind fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2) := by
      simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    change Game.advantage _ _ ≤ _
    rw [hre]
    exact ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
      (closeTo_opeExpReal_multiDDHReal F n d hv)
      (fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)))
  · simp [hv]

private theorem advantage_multiDDHRand_opeExpIdeal_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (hdeg : ∀ n, dP n * k n ≤ dR n)
    (A : OPEExpSenderAdversary F) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (F.multiDDHRandomTupleLaw d (Fin (m n))).bind fun tuple =>
            ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m A n d (a • F.generator d)
              (List.ofFn tuple)))
      (opeExpSenderIdealGame F setup dP k dR m A n) ≤
      (((1 + 2 * m n + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [multiDDH_comm_choose F d dP k dR m A n (fun _ => F.multiDDHRandomTupleLaw d (Fin (m n)))]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n d)) _ _ fun ch => ?_
  by_cases hv : OPEExpValid (dP n) (k n) (m n) ch = true
  · simp only [hv, ↓reduceIte]
    have hid : (do
        let a ← ProbComp.eval (F.sampleExp n d)
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let targetElem :=
          F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
            F.generator d)
        let ctPairs ← ProbComp.eval
          (opeExpSimCiphertexts F n d (dR n) ch.pts targetElem ch.bits ch.recvCoins)
        ProbComp.eval (A.guess n d ch.state uWord ctPairs)) =
        ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
          let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
          let targetElem :=
            F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
              F.generator d)
          (ProbComp.eval (opeExpSimCiphertexts F n d (dR n) ch.pts targetElem ch.bits
            ch.recvCoins)).map (uWord, ·)).bind
          fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2) := by
      simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    change Game.advantage _ _ ≤ _
    rw [hid]
    exact ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
      (closeTo_multiDDHRandom_opeExpIdeal F n d hv (hdeg n))
      (fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)))
  · simp [hv]

/-- **Quantitative plain-model exponent-domain OPE sender-privacy reduction to DDH:** for any
setup law, parameter schedules with `dP n * k n ≤ dR n`, and adversary `A`, the distinguishing
advantage between `opeExpSenderRealGame` and `opeExpSenderIdealGame` is bounded by the DDH
advantage of `opeExpToDDHDistinguisher` plus the expected inverse group order and sampling loss
`(2 + 7 * m n + 2 * dR n) / 2 ^ n`. -/
theorem advantage_opeExpSenderPrivacy_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m : ℕ → ℕ) (hdeg : ∀ n, dP n * k n ≤ dR n) (A : OPEExpSenderAdversary F) (n : ℕ) :
    Game.advantage (opeExpSenderRealGame F setup dP k dR m A n)
      (opeExpSenderIdealGame F setup dP k dR m A n) ≤
    Game.advantage
      (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m A) n)
      (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m A) n) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (((2 + 7 * m n + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
  let D := opeExpToSingleSecretMultiDDH F dP k dR m A
  let mReal : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRealTupleLaw d (Fin (m n)) a).bind fun tuple =>
        ProbComp.eval (D n d (a • F.generator d) (List.ofFn tuple))
  let mRand : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRandomTupleLaw d (Fin (m n))).bind fun tuple =>
        ProbComp.eval (D n d (a • F.generator d) (List.ofFn tuple))
  have h1 := advantage_opeExpReal_multiDDHReal_le F setup dP k dR m A n
  have h2 := advantage_multiDDHReal_multiDDHRand_le F setup m D n
  have h3 := advantage_multiDDHRand_opeExpIdeal_le F setup dP k dR m hdeg A n
  have htri := (Game.advantage_triangle _ mReal _).trans
    (add_le_add h1 ((Game.advantage_triangle mReal mRand _).trans (add_le_add h2 h3)))
  refine htri.trans_eq ?_
  dsimp only [opeExpToDDHDistinguisher, D]
  push_cast; ring

/-- **Plain-model exponent-domain Naor–Pinkas OPE sender privacy under
`PrimeOrderGroupFamily.DDH`:** for any setup law satisfying `F.DDH setup` and any polynomial-time
unary parameter schedules with `dP n * k n ≤ dR n`, the plain-model parallel DDH-OT OPE protocol
satisfies `OPEExpSenderPrivacy` with keyless strict-PPT simulator `opeExpSimCiphertexts`
(zero new hardness assumptions). -/
theorem DDH.opeExpSenderPrivacy {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {dP k dR m : ℕ → ℕ} (hDDH : F.DDH setup)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m := by
  intro A hA
  have hddh := hDDH _ (isPPT_opeExpToDDHDistinguisher F hdP hk hdR hm hA)
  have hord := hDDH.negligible_expected_inv_order
  have hbound : ∀ n, Game.advantage (opeExpSenderRealGame F setup dP k dR m A n)
      (opeExpSenderIdealGame F setup dP k dR m A n) ≤
      Game.advantage
        (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m A) n)
        (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m A) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 + 7 * (m n : ℝ≥0) + 2 * (dR n : ℝ≥0)) / 2 ^ n := fun n => by
    simpa [Nat.cast_add, Nat.cast_mul] using
      advantage_opeExpSenderPrivacy_le F setup dP k dR m hdeg A n
  negligible using hbound

end Cslib.Crypto.ObliviousPolyEval
