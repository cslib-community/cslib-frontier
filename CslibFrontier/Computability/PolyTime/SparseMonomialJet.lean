/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.SparseMonomialJet.AffineInput
public import CslibFrontier.Computability.PolyTime.SparseMonomialJet.EquationJet
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Stage-1 sparse monomial `z`-jet substitution and node-`t` Taylor shift

Re-exporting the executable evaluators, polynomial bridges, and Appendix B.2 `ℓ₁`-norm bounds from
`CslibFrontier.Computability.PolyTime.SparseMonomialJet.AffineInput` and
`CslibFrontier.Computability.PolyTime.SparseMonomialJet.EquationJet`, this umbrella module provides
the compositional `@[fun_prop]` multi-tape `ComputableInPolyTime` certificates on all nine top-level
routines from Sections 3.4, 5.3–5.4, and Appendix B.2 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH].

## Main results

* `Cslib.computableInPolyTime_taylorShiftZJet`, `Cslib.computableInPolyTime_combineAffineInputZJet`,
  `Cslib.computableInPolyTime_evalBaselineAt`,
  `Cslib.computableInPolyTime_evalTaylorCorrectionZJet`,
  `Cslib.computableInPolyTime_evalAffineInputZJet`,
  `Cslib.computableInPolyTime_evalAffineInputZJetTable`: polynomial-time certificates for node-`t`
  Taylor shifting and affine-Taylor variable `z`-jet evaluation.
* `Cslib.computableInPolyTime_evalClearedMonomialJet`,
  `Cslib.computableInPolyTime_evalClearedEquationJet`,
  `Cslib.computableInPolyTime_evalEquationParityFactorJet`: polynomial-time certificates for
  Stage-1 cleared monomial/equation evaluation and composite Stage-2 parity-factor jet evaluation.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
-/

public section

namespace Cslib

open Turing MultiTapeTM MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity (encSparseEquation)

variable {α : Type} {encIn : α ↪ List Bool}

private lemma natAbs_succ_le_two_pow_encIntBin (z : ℤ) :
    z.natAbs + 1 ≤ 2 ^ (encIntBin z).length := by
  rw [length_encIntBin]
  exact Nat.succ_le_of_lt
    ((Nat.lt_size_self z.natAbs).trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ _)))

private lemma polyNorm1_truncZJet_getD_le_two_pow (J : ℕ) (varJets : List (List ℤ)) (v : ℕ) :
    polyNorm1 (truncZJet J (varJets.getD v [])) ≤
      2 ^ (2 * (encList (encList encIntBin) varJets).length) := by
  refine polyNorm1_truncZJet_getD_le (fun q hq => ?_) v
  rw [polyNorm1_truncZJet]
  exact (polyNorm1_take_le q J).trans ((polyNorm1_le_two_pow_encList q).trans
    (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left 2 (length_le_encList_of_mem (encList encIntBin) hq))))

/-- Compositional plain polynomial-time certificate for `taylorShiftZJet` on unary `J`. -/
@[fun_prop] theorem computableInPolyTime_taylorShiftZJet {J : α → ℕ} {t : α → ℤ}
    {coeffs : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => taylorShiftZJet (J x) (t x) (coeffs x))
      encIn (encList encIntBin) := by
  have hinit := computableInPolyTime_truncZJet hJ (const [])
  unfold taylorShiftZJet
  have hrev : ComputableInPolyTime (fun x => (coeffs x).reverse)
      encIn (encList encIntBin) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List ℤ) × ℤ =>
        SparseMonomialJet.hornerShiftStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encIntBin) (encList encIntBin)) encIntBin)
      (encList encIntBin) := by
    unfold SparseMonomialJet.hornerShiftStep
    fun_prop
  let bElem (Lt Lc : ℕ) : ℕ := 2 * Lc + Lc * Lt + 2
  let bound (n Lt Lc : ℕ) : ℕ := n * (2 * bElem Lt Lc + 1)
  refine foldlWith (par := fun x => (J x, t x))
    (step := fun par acc c => SparseMonomialJet.hornerShiftStep par.1 par.2 acc c)
    (hJ.prod ht) hrev hinit hstep
    (B := fun x => bound (J x) (encIntBin (t x)).length (encList encIntBin (coeffs x)).length)
    (by growth_poly) fun x i _ => ?_
  set Lt := (encIntBin (t x)).length
  set Lc := (encList encIntBin (coeffs x)).length
  set w := (coeffs x).reverse.take i
  set st := w.foldl (SparseMonomialJet.hornerShiftStep (J x) (t x)) (truncZJet (J x) [])
  obtain ⟨hlen_st, hnorm_st⟩ := foldl_hornerShiftStep_bounds (J x) (t x) w
  have hw_len : w.length ≤ Lc :=
    (List.length_take_le' i (coeffs x).reverse).trans
      (List.length_reverse.trans_le (length_le_length_encList encIntBin (coeffs x)))
  have hw_norm : polyNorm1 w ≤ 2 ^ (2 * Lc) :=
    polyNorm1_take_reverse_le_two_pow_encList (coeffs x) i
  have ht_pow : ((t x).natAbs + 1) ^ w.length ≤ 2 ^ (Lc * Lt) :=
    ((Nat.pow_le_pow_left (natAbs_succ_le_two_pow_encIntBin (t x)) w.length).trans
      (Nat.pow_le_pow_right (by norm_num) hw_len)).trans_eq (by rw [← pow_mul, mul_comm])
  have hcap : polyNorm1 st ≤ 2 ^ (2 * Lc + Lc * Lt) :=
    hnorm_st.trans ((Nat.mul_le_mul hw_norm ht_pow).trans_eq (pow_add 2 _ _).symm)
  exact (length_encList_encIntBin_le_of_polyNorm1_le hcap).trans_eq (by rw [hlen_st])

/-- Compositional plain polynomial-time certificate for `combineAffineInputZJet`. -/
@[fun_prop] theorem computableInPolyTime_combineAffineInputZJet
    {J : α → ℕ} {base : α → ℤ} {corrJet : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hbase : ComputableInPolyTime base encIn encIntBin)
    (hcorr : ComputableInPolyTime corrJet encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a => combineAffineInputZJet (J a) (base a) (corrJet a))
      encIn (encList encIntBin) := by
  simpa only [combineAffineInputZJet, decide_eq_true_eq] using
    (decide_eq' hJ (const 0)).ite' (const [])
      (by fun_prop : ComputableInPolyTime (fun a => base a :: (truncZJet (J a) (corrJet a)).drop 1)
        encIn (encList encIntBin))

/-- Compositional plain polynomial-time certificate for `evalBaselineAt` supporting any sized
Boolean list encoding `encX` (both `encBits` and `encList encBool`). -/
@[fun_prop] theorem computableInPolyTime_evalBaselineAt {encX : List Bool ↪ List Bool}
    {t : α → ℤ} {rowCoeffs : α → List (List ℤ)} {x : α → List Bool}
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hrow : ComputableInPolyTime rowCoeffs encIn encIntTable)
    (hx : ComputableInPolyTime x encIn encX)
    [ListEncoding encBool encX] [SizedListEncoding encBool encX] :
    ComputableInPolyTime (fun a => evalBaselineAt (t a) (rowCoeffs a) (x a)) encIn encIntBin := by
  polytime [evalBaselineAt]

/-- Compositional plain polynomial-time certificate for `evalTaylorCorrectionZJet` supporting any
sized Boolean list encoding `encU` (both `encBits` and `encList encBool`). -/
@[fun_prop] theorem computableInPolyTime_evalTaylorCorrectionZJet {encU : List Bool ↪ List Bool}
    {J : α → ℕ} {t : α → ℤ} {rowCoeffs : α → List (List ℤ)} {U : α → List Bool}
    (hJ : ComputableInPolyTime J encIn encUnary) (ht : ComputableInPolyTime t encIn encIntBin)
    (hrow : ComputableInPolyTime rowCoeffs encIn encIntTable)
    (hU : ComputableInPolyTime U encIn encU)
    [ListEncoding encBool encU] [SizedListEncoding encBool encU] :
    ComputableInPolyTime (fun a => evalTaylorCorrectionZJet (J a) (t a) (rowCoeffs a) (U a))
      encIn (encList encIntBin) := by
  polytime [evalTaylorCorrectionZJet]

/-- Compositional plain polynomial-time certificate for `evalAffineInputZJet` supporting both
`encBits` and `encList encBool` for `(U, x)`. -/
@[fun_prop] theorem computableInPolyTime_evalAffineInputZJet {encU encX : List Bool ↪ List Bool}
    {J : α → ℕ} {t : α → ℤ} {rowCoeffs : α → List (List ℤ)} {U x : α → List Bool}
    (hJ : ComputableInPolyTime J encIn encUnary) (ht : ComputableInPolyTime t encIn encIntBin)
    (hrow : ComputableInPolyTime rowCoeffs encIn encIntTable)
    (hU : ComputableInPolyTime U encIn encU) (hx : ComputableInPolyTime x encIn encX)
    [ListEncoding encBool encU] [SizedListEncoding encBool encU]
    [ListEncoding encBool encX] [SizedListEncoding encBool encX] :
    ComputableInPolyTime (fun a => evalAffineInputZJet (J a) (t a) (rowCoeffs a) (U a) (x a))
      encIn (encList encIntBin) := by
  unfold evalAffineInputZJet
  fun_prop

/-- Compositional plain polynomial-time certificate for `evalAffineInputZJetTable` supporting both
`encBits` and `encList encBool` for `(U, x)`. -/
@[fun_prop] theorem computableInPolyTime_evalAffineInputZJetTable
    {encU encX : List Bool ↪ List Bool}
    {J : α → ℕ} {t : α → ℤ} {rowsCoeffs : α → List (List (List ℤ))} {U x : α → List Bool}
    (hJ : ComputableInPolyTime J encIn encUnary) (ht : ComputableInPolyTime t encIn encIntBin)
    (hrows : ComputableInPolyTime rowsCoeffs encIn (encList encIntTable))
    (hU : ComputableInPolyTime U encIn encU) (hx : ComputableInPolyTime x encIn encX)
    [ListEncoding encBool encU] [SizedListEncoding encBool encU]
    [ListEncoding encBool encX] [SizedListEncoding encBool encX] :
    ComputableInPolyTime (fun a => evalAffineInputZJetTable (J a) (t a) (rowsCoeffs a) (U a) (x a))
      encIn encIntTable :=
  mapWithInput hrows (by fun_prop)

@[local fun_prop]
private theorem prodMonomialJet_polytime {J : α → ℕ} {varJets : α → List (List ℤ)}
    {mon : α → List ℕ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hvarJets : ComputableInPolyTime varJets encIn (encList (encList encIntBin)))
    (hmon : ComputableInPolyTime mon encIn (encList encNat)) :
    ComputableInPolyTime (fun x => SparseMonomialJet.prodMonomialJet (J x) (varJets x) (mon x))
      encIn (encList encIntBin) := by
  have hinit := computableInPolyTime_truncZJet hJ (const [1])
  unfold SparseMonomialJet.prodMonomialJet
  let stepFn (par : ℕ × List (List ℤ)) (acc : List ℤ) (v : ℕ) : List ℤ :=
    mulZJet par.1 acc (truncZJet par.1 (par.2.getD v []))
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList (encList encIntBin))) (encList encIntBin))
        encNat)
      (encList encIntBin) := by
    let encLeft := encProd (encProd encUnary (encList (encList encIntBin))) (encList encIntBin)
    have := listGetD_binary (encA := encList encIntBin) []
      (by polytime : ComputableInPolyTime
        (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.1.2)
        (encProd encLeft encNat) (encList (encList encIntBin))) (snd encLeft encNat)
    polytime [stepFn]
  let bElem (Lv Lm : ℕ) : ℕ := 2 * Lv * Lm + 2
  let bound (n Lv Lm : ℕ) : ℕ := n * (2 * bElem Lv Lm + 1)
  refine foldlWith (par := fun x => (J x, varJets x)) (step := stepFn)
    (hJ.prod hvarJets) hmon hinit hstep
    (B := fun x => bound (J x) (encList (encList encIntBin) (varJets x)).length
      (encList encNat (mon x)).length)
    (by growth_poly) fun x i _ => ?_
  set Lv := (encList (encList encIntBin) (varJets x)).length
  set Lm := (encList encNat (mon x)).length
  set w := (mon x).take i
  set st := SparseMonomialJet.prodMonomialJet (J x) (varJets x) w
  change (encList encIntBin st).length ≤ bound (J x) Lv Lm
  have hw_len : w.length ≤ Lm :=
    (List.length_take_le' i (mon x)).trans (length_le_length_encList encNat (mon x))
  have hnorm : polyNorm1 st ≤ 2 ^ (2 * Lv * Lm) :=
    (polyNorm1_prodMonomialJet_le fun v _ =>
      polyNorm1_truncZJet_getD_le_two_pow (J x) (varJets x) v).trans
      ((Nat.pow_le_pow_right Nat.one_le_two_pow hw_len).trans_eq (pow_mul 2 (2 * Lv) Lm).symm)
  exact (length_encList_encIntBin_le_of_polyNorm1_le hnorm).trans_eq
    (by rw [length_prodMonomialJet])

/-- Compositional plain polynomial-time certificate for `evalClearedMonomialJet` on unary `(J, k)`.
-/
@[fun_prop] theorem computableInPolyTime_evalClearedMonomialJet {J k : α → ℕ} {dDen : α → ℤ}
    {varJets : α → List (List ℤ)} {mon : α → List ℕ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hdDen : ComputableInPolyTime dDen encIn encIntBin)
    (hvarJets : ComputableInPolyTime varJets encIn encIntTable)
    (hmon : ComputableInPolyTime mon encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => evalClearedMonomialJet (J x) (k x) (dDen x) (varJets x) (mon x))
      encIn (encList encIntBin) := by
  polytime [evalClearedMonomialJet]

/-- Compositional plain polynomial-time certificate for `evalClearedEquationJet` on unary `(J, k)`.
-/
@[fun_prop] theorem computableInPolyTime_evalClearedEquationJet {J k : α → ℕ} {dDen : α → ℤ}
    {varJets : α → List (List ℤ)} {eq : α → List (List ℕ)}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hdDen : ComputableInPolyTime dDen encIn encIntBin)
    (hvarJets : ComputableInPolyTime varJets encIn encIntTable)
    (heq : ComputableInPolyTime eq encIn encSparseEquation) :
    ComputableInPolyTime
      (fun x => evalClearedEquationJet (J x) (k x) (dDen x) (varJets x) (eq x))
      encIn (encList encIntBin) := by
  have hinit := computableInPolyTime_truncZJet hJ (const [])
  unfold evalClearedEquationJet
  let stepFn (par : (ℕ × ℕ) × (ℤ × List (List ℤ))) (acc : List ℤ) (mon : List ℕ) : List ℤ :=
    truncZJet par.1.1 (polyAdd acc (evalClearedMonomialJet par.1.1 par.1.2 par.2.1 par.2.2 mon))
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℤ × List (List ℤ))) × List ℤ) × List ℕ =>
        stepFn p.1.1 p.1.2 p.2)
      (encProd
        (encProd (encProd (encProd encUnary encUnary) (encProd encIntBin
          (encList (encList encIntBin)))) (encList encIntBin))
        (encList encNat))
      (encList encIntBin) := by polytime [stepFn]
  let bElem (K Ld Lv Le : ℕ) : ℕ := Le + K * Ld + 2 * Lv * Le + 2
  let bound (n K Ld Lv Le : ℕ) : ℕ := n * (2 * bElem K Ld Lv Le + 1)
  refine foldlWith (par := fun x => ((J x, k x), (dDen x, varJets x))) (step := stepFn)
    (by polytime) heq hinit hstep
    (B := fun x => bound (J x) (k x) (encIntBin (dDen x)).length
      (encList (encList encIntBin) (varJets x)).length (encList (encList encNat) (eq x)).length)
    (by growth_poly) fun x i _ => ?_
  set K := k x
  set Ld := (encIntBin (dDen x)).length
  set Lv := (encList (encList encIntBin) (varJets x)).length
  set Le := (encList (encList encNat) (eq x)).length
  set w := (eq x).take i
  set st := evalClearedEquationJet (J x) K (dDen x) (varJets x) w
  change (encList encIntBin st).length ≤ bound (J x) K Ld Lv Le
  have hw_len : w.length ≤ Le :=
    (List.length_take_le' i (eq x)).trans (length_le_length_encList (encList encNat) (eq x))
  have hd_pow : ∀ m : List ℕ, polyNorm1 ([(dDen x) ^ (K - m.length)].take (J x)) ≤ 2 ^ (K * Ld) :=
    fun m => by
      refine (polyNorm1_take_le _ (J x)).trans ?_
      simp only [polyNorm1_cons, polyNorm1_nil, add_zero, Int.natAbs_pow]
      have hd_le := (Nat.le_succ _).trans (natAbs_succ_le_two_pow_encIntBin (dDen x))
      exact ((Nat.pow_le_pow_left hd_le (K - m.length)).trans
        (Nat.pow_le_pow_right Nat.one_le_two_pow (Nat.sub_le K m.length))).trans_eq
        (by rw [← pow_mul, mul_comm])
  have hmon_norm : ∀ m ∈ w,
      polyNorm1 (evalClearedMonomialJet (J x) K (dDen x) (varJets x) m) ≤
        2 ^ (K * Ld + 2 * Lv * Le) := fun m hm => by
    have hm_eq := List.mem_of_mem_take hm
    have hm_len := (length_le_length_encList encNat m).trans
      (length_le_encList_of_mem (encList encNat) hm_eq)
    have hp_le : polyNorm1 (SparseMonomialJet.prodMonomialJet (J x) (varJets x) m) ≤
        2 ^ (2 * Lv * Le) :=
      (polyNorm1_prodMonomialJet_le fun v _ =>
        polyNorm1_truncZJet_getD_le_two_pow (J x) (varJets x) v).trans
        ((Nat.pow_le_pow_right Nat.one_le_two_pow hm_len).trans_eq (pow_mul 2 (2 * Lv) Le).symm)
    exact (polyNorm1_mulZJet_le (J x) _ _).trans
      ((Nat.mul_le_mul (hd_pow m) ((polyNorm1_take_le _ (J x)).trans hp_le)).trans_eq
        (pow_add 2 _ _).symm)
  have hsum_norm : polyNorm1 st ≤ 2 ^ (Le + K * Ld + 2 * Lv * Le) :=
    (foldl_addJet_norm_le (J x) _ _ w hmon_norm).trans
      ((Nat.mul_le_mul_right _ (hw_len.trans Nat.lt_two_pow_self.le)).trans_eq
        (by rw [← pow_add]; congr 1; omega))
  exact (length_encList_encIntBin_le_of_polyNorm1_le hsum_norm).trans_eq
    (by rw [length_evalClearedEquationJet])

/-- Compositional plain polynomial-time certificate for `evalEquationParityFactorJet`
([OpenAI2026ETH], Appendix B.2) on unary `(J, ℓ, k)`. -/
@[fun_prop] theorem computableInPolyTime_evalEquationParityFactorJet {J ℓ k : α → ℕ}
    {dDen : α → ℤ} {varJets : α → List (List ℤ)} {eq : α → List (List ℕ)}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hdDen : ComputableInPolyTime dDen encIn encIntBin)
    (hvarJets : ComputableInPolyTime varJets encIn encIntTable)
    (heq : ComputableInPolyTime eq encIn encSparseEquation) :
    ComputableInPolyTime
      (fun x => evalEquationParityFactorJet (J x) (ℓ x) (k x) (dDen x) (varJets x) (eq x))
      encIn encIntTable := by
  exact computableInPolyTime_evalParityFactorJet hJ hℓ (intBin_pow' hdDen hk)
    (computableInPolyTime_evalClearedEquationJet hJ hk hdDen hvarJets heq)

end Cslib
