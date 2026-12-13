/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiEncoding
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepthGenerator
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic subexponential-time PIT for constant-depth arithmetic formulas and circuits

This module combines the certified subexponential-time constant-depth hitting-set generator
(`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepthGenerator`) with the
polynomial-time rational formula and bounded-depth circuit evaluators
(`CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiEncoding`) to place deterministic
Polynomial Identity Testing (PIT) for constant-product-depth unbounded-fan-in formulas and simple
circuits over `ℚ` inside `Cslib.Complexity.SUBEXP`:

* `Cslib.Circuits.Arithmetic.ConstantDepthFormulaPIT Δ`: unbounded-fan-in rational formulas of
  product-depth at most `Δ` computing the formal zero polynomial (encoded by `encRatSPFormula`).
* `Cslib.Circuits.Arithmetic.ConstantDepthSimpleCircuitPIT Δ`: single-output simple unbounded-fan-in
  rational circuits of product-depth at most `Δ` computing the formal zero polynomial (encoded by
  `encRatSPCircuit`).

For every fixed product-depth `Δ` and every `ε > 0`, choosing `t = ⌈(ε / 2)⁻¹⌉₊`, widening any
formula or unfolded simple circuit from `n` to `N = max (n + size + 1) N₀` variables (so the
asymptotic threshold `N₀` is always cleared and the polynomial size bound holds unconditionally),
enumerating `constantDepthHittingList c t N`, and testing whether every hitting-set point evaluates
to `0` decides both problems deterministically in native multi-tape Turing-machine time
`O(2 ^ ⌈m ^ ε⌉₊)`, where `m` is the bit-length of the encoded input.

## Relation to the literature

This delivers the subexponential-time derandomization of constant-depth PIT over `ℚ` arising from
the Limaye–Srinivasan–Tavenas superpolynomial lower bound
[LimayeSrinivasanTavenas2021, Corollary 6] via the Kabanets–Impagliazzo / Chou–Kumar–Solomon
hardness-to-hitting-set pipeline [ChouKumarSolomon2019, Theorem 2.3], with explicit native
multi-tape Turing-machine complexity certificates (`SUBEXP`). The stronger quasi-polynomial-time
derandomization via border-complexity / shifted-partial-derivative refinements (cf.
[BhattacharjeeEtAl2025, Theorem 6.1]) is beyond the scope of this module. Primary-source locator
verification and `CslibFrontierResults` registration remain tracked under #891.

## Main definitions

* `Cslib.Circuits.Arithmetic.ConstantDepthFormulaPIT`: constant-product-depth rational formula PIT.
* `Cslib.Circuits.Arithmetic.ConstantDepthSimpleCircuitPIT`: constant-product-depth simple rational
  circuit PIT.

## Main results

* `Cslib.Circuits.Arithmetic.constantDepthFormulaPIT_mem_SUBEXP`:
  `ConstantDepthFormulaPIT Δ ∈ SUBEXP encRatSPFormula` for every `Δ : ℕ`.
* `Cslib.Circuits.Arithmetic.constantDepthSimpleCircuitPIT_mem_SUBEXP`:
  `ConstantDepthSimpleCircuitPIT Δ ∈ SUBEXP encRatSPCircuit` for every `Δ : ℕ`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 rev. 1
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019]
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025] (unrefereed preprint)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Decision problems -/

/-- **Constant-depth formula Polynomial Identity Testing (`ConstantDepthFormulaPIT Δ`)** over `ℚ`:
unbounded-fan-in rational formulas of product-depth at most `Δ` whose formal polynomial in
`MvPolynomial (Fin n) ℚ` is identically zero. -/
@[expose] def ConstantDepthFormulaPIT (Δ : ℕ) : Set (Σ n, SPFormula ℚ n) :=
  {F | F.2.polynomial = 0 ∧ F.2.productDepth ≤ Δ}

/-- **Constant-depth simple circuit Polynomial Identity Testing
(`ConstantDepthSimpleCircuitPIT Δ`)** over `ℚ`: single-output simple unbounded-fan-in rational
circuits of product-depth at most `Δ` whose formal polynomial in `MvPolynomial (Fin n) ℚ` is
identically zero. -/
@[expose] def ConstantDepthSimpleCircuitPIT (Δ : ℕ) : Set (Σ n, SPCircuit ℚ n) :=
  {C | C.2.IsSimple ∧ C.2.polynomial = 0 ∧ C.2.productDepth ≤ Δ}

/-! ### Variable widening for `SPFormula` -/

private def widenSPFormula {K : Type*} {n N : ℕ} (h : n ≤ N) : SPFormula K n → SPFormula K N
  | .input i => .input (Fin.castLE h i)
  | .gate op args => .gate op fun j => widenSPFormula h (args j)

private theorem nodeCount_widenSPFormula {K : Type*} {n N : ℕ} (h : n ≤ N) (F : SPFormula K n) :
    (widenSPFormula h F).nodeCount = F.nodeCount := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [widenSPFormula, Formula.nodeCount_gate]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ih j

private theorem productDepth_widenSPFormula {K : Type*} {n N : ℕ} (h : n ≤ N)
    (F : SPFormula K n) :
    (widenSPFormula h F).productDepth = F.productDepth := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | add _ _ =>
      change Finset.univ.sup (fun j => SPFormula.productDepth (widenSPFormula h (args j))) =
        Finset.univ.sup (fun j => SPFormula.productDepth (args j))
      exact Finset.sup_congr rfl fun j _ => ih j
    | mul _ =>
      change Finset.univ.sup (fun j => SPFormula.productDepth (widenSPFormula h (args j))) + 1 =
        Finset.univ.sup (fun j => SPFormula.productDepth (args j)) + 1
      exact congrArg (· + 1) (Finset.sup_congr rfl fun j _ => ih j)

private theorem polynomial_widenSPFormula {K : Type*} [CommSemiring K] {n N : ℕ} (h : n ≤ N)
    (F : SPFormula K n) :
    (widenSPFormula h F).polynomial = MvPolynomial.rename (Fin.castLE h) F.polynomial := by
  induction F with
  | input i =>
    simp [widenSPFormula, SPFormula.polynomial, MvPolynomial.rename_X]
  | gate op args ih =>
    cases op with
    | const a =>
      simp [widenSPFormula, SPFormula.polynomial, sigmaPiInterpretationWith]
    | add m c =>
      change (∑ j : Fin m, MvPolynomial.C (c j) * (widenSPFormula h (args j)).polynomial) =
        MvPolynomial.rename (Fin.castLE h)
          (∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.rename_C, ih j]
    | mul m =>
      change (∏ j : Fin m, (widenSPFormula h (args j)).polynomial) =
        MvPolynomial.rename (Fin.castLE h) (∏ j : Fin m, SPFormula.polynomial (args j))
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => ih j

private theorem eval_widenSPFormula {n N : ℕ} (h : n ≤ N) (F : SPFormula ℚ n) (pt : List ℕ) :
    MvPolynomial.eval (fun j : Fin N => (pt.getD j.val 0 : ℚ)) (widenSPFormula h F).polynomial =
      MvPolynomial.eval (fun i : Fin n => (pt.getD i.val 0 : ℚ)) F.polynomial := by
  rw [polynomial_widenSPFormula, MvPolynomial.eval_rename]
  rfl

private theorem widenSPFormula_polynomial_ne_zero {K : Type*} [CommSemiring K] {n N : ℕ}
    (h : n ≤ N) {F : SPFormula K n} (hne : F.polynomial ≠ 0) :
    (widenSPFormula h F).polynomial ≠ 0 := fun h0 =>
  hne (MvPolynomial.rename_injective _ (Fin.castLE_injective h)
    (by rwa [← polynomial_widenSPFormula h, map_zero]))

private theorem eval_spCircuit_eq_eval_polynomial {n : ℕ} (C : SPCircuit ℚ n) (x : Fin n → ℚ) :
    C.eval (sigmaPiInterpretation ℚ) x 0 = MvPolynomial.eval x C.polynomial := by
  rw [← C.eval_toFormula 0 (sigmaPiInterpretation ℚ) x, ← SPFormula.eval_polynomial,
    SPCircuit.polynomial_toFormula]

/-! ### Generic subexponential-time hitting-set decision bridge -/

private theorem poly_two_pow_exp_le {C D N₀ t m : ℕ} (ht1 : 1 ≤ t) :
    let k := Nat.log 2 (2 * m + 1 + N₀) / t
    C * (m + 2 ^ 2 ^ k + 1) ^ D ≤ 2 ^ (C + D * ((t + 1) * 2 ^ k + t + 3)) := by
  intro k
  have hlogm : Nat.log 2 m ≤ t * 2 ^ k + t := by
    have hmono : Nat.log 2 m ≤ Nat.log 2 (2 * m + 1 + N₀) :=
      Nat.log_mono_right (b := 2) (by omega)
    have hdiv : Nat.log 2 (2 * m + 1 + N₀) < t * (k + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hmul : t * k ≤ t * 2 ^ k := Nat.mul_le_mul_left t Nat.lt_two_pow_self.le
    nlinarith
  have hm_pow : m + 1 ≤ 2 ^ (t * 2 ^ k + t + 2) := by
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
    have h1 : 1 ≤ 2 ^ (Nat.log 2 m + 1) := Nat.one_le_two_pow
    have h2 : m + 1 ≤ 2 ^ (Nat.log 2 m + 2) := by rw [pow_succ]; omega
    exact h2.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hsum : m + 2 ^ 2 ^ k + 1 ≤ 2 ^ ((t + 1) * 2 ^ k + t + 3) := by
    have h1 : m + 1 ≤ 2 ^ ((t + 1) * 2 ^ k + t + 2) :=
      hm_pow.trans (Nat.pow_le_pow_right two_pos
        (Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ t)) (t + 2)))
    have h2 : 2 ^ 2 ^ k ≤ 2 ^ ((t + 1) * 2 ^ k + t + 2) :=
      Nat.pow_le_pow_right two_pos
        ((Nat.le_mul_of_pos_left (2 ^ k) (Nat.succ_pos t)).trans
          (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _))
    rw [pow_succ]
    omega
  calc C * (m + 2 ^ 2 ^ k + 1) ^ D
      ≤ 2 ^ C * (2 ^ ((t + 1) * 2 ^ k + t + 3)) ^ D :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hsum D)
    _ = 2 ^ (C + D * ((t + 1) * 2 ^ k + t + 3)) := by rw [← pow_mul, Nat.mul_comm _ D, ← pow_add]

private theorem eventually_poly_two_pow_le_rpow (C D N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t := ⌈(ε / 2)⁻¹⌉₊
    ∀ᶠ m : ℕ in atTop,
      C * (m + 2 ^ 2 ^ (Nat.log 2 (2 * m + 1 + N₀) / t) + 1) ^ D ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := by
  intro t
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨ht1, htδ⟩ := Nat.one_le_ceil_inv_and hδ
  let M : ℕ := C + D * (t + 4) + 1
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop ((M : ℝ) * (3 : ℝ) ^ (ε / 2) + (M : ℝ)),
    eventually_ge_atTop (max (N₀ + 1) 1)] with m hm hmn
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hmn
  have hmN : 2 * m + 1 + N₀ ≤ 3 * m := by
    have : N₀ + 1 ≤ m := (le_max_left _ _).trans hmn
    omega
  set k := Nat.log 2 (2 * m + 1 + N₀) / t
  refine (poly_two_pow_exp_le (C := C) (D := D) (N₀ := N₀) ht1).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have hk_real : ((2 ^ k : ℕ) : ℝ) ≤ (3 * m : ℝ) ^ (ε / 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      Nat.two_pow_log_div_le_rpow_of_le (a := 2 * m + 1 + N₀) (b := 3 * m) (by omega) hmN htδ
  have hexp_le : C + D * ((t + 1) * 2 ^ k + t + 3) ≤ M * 2 ^ k + M := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only [M]
    nlinarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (ε / 2) := Real.one_le_rpow (by exact_mod_cast hm1) hδ.le
  have hreal : ((C + D * ((t + 1) * 2 ^ k + t + 3) : ℕ) : ℝ) ≤ (m : ℝ) ^ ε := by
    calc ((C + D * ((t + 1) * 2 ^ k + t + 3) : ℕ) : ℝ)
        ≤ (M : ℝ) * ((2 ^ k : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hexp_le
      _ ≤ (M : ℝ) * (3 * m : ℝ) ^ (ε / 2) + (M : ℝ) * (m : ℝ) ^ (ε / 2) := by
          nlinarith [hk_real, hm_ge1]
      _ = ((M : ℝ) * (3 : ℝ) ^ (ε / 2) + (M : ℝ)) * (m : ℝ) ^ (ε / 2) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]; ring
      _ ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ ε := by rw [← Real.rpow_add (by exact_mod_cast hm1), add_halves]
  have hceil : ((C + D * ((t + 1) * 2 ^ k + t + 3) : ℕ) : ℝ) ≤ (⌈(m : ℝ) ^ ε⌉₊ : ℝ) :=
    hreal.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem findWith_hittingList_time_le {α : Type} {enc : α ↪ List Bool}
    {ok : α → Bool} {scale : α → ℕ} {eval : α × List ℕ → ℚ} {c t N₀ : ℕ}
    (ht : 1 ≤ t) (hscale_le : ∀ a, scale a ≤ 2 * (enc a).length + 1)
    (hok : ComputableInPolyTime ok enc encBool)
    (hscale : ComputableInPolyTime scale enc encUnary)
    (heval : ComputableInPolyTime eval (encProd enc (encList encNat)) encRat) :
    ∃ (C D : ℕ) (S : α → ℕ),
      ComputableInO
        (fun a =>
          if ok a then
            if ((constantDepthHittingList c t (max (scale a) N₀)).find?
              fun pt => !(eval (a, pt) == 0)).isSome then false else true
          else false)
        enc encBool
        (fun a => C * ((enc a).length +
          2 ^ 2 ^ (Nat.log 2 (2 * (enc a).length + 1 + N₀) / t) + 1) ^ D) S := by
  obtain ⟨Tok, Sok, hTokP, _, hokO⟩ := hok.exists_computableInO
  obtain ⟨cok, dok, hTok⟩ := hTokP.exists_le
  have hmax : ComputableInPolyTime (fun a => max (scale a) N₀) enc encUnary := by polytime
  obtain ⟨Ts, Ss, hTsP, hSsP, hsO⟩ := hmax.exists_computableInO
  obtain ⟨cs, ds, hTs⟩ := hTsP.exists_le
  obtain ⟨css, dss, hSs⟩ := hSsP.exists_le
  have hlist := (computableInO_constantDepthHittingList c t ht).comp hsO
  obtain ⟨cl, hlist_len⟩ := hlist.length_le
  have hpt : ComputableInPolyTime (fun p : α × List ℕ => !(eval p == 0))
      (encProd enc (encList encNat)) encBool := by polytime
  obtain ⟨Te, Se, hTeP, _, hptO⟩ := hpt.exists_computableInO
  obtain ⟨ce, de, hTe⟩ := hTeP.exists_le
  have hisSome := (ComputableInDegree.isSome (encList encNat)).inO_one.comp_linear
    (ComputableInO.findWith (enc := encList encNat) hptO (ComputableInO.of_eq fun _ => rfl) hlist)
  have hdec := hokO.ite (hisSome.ite (ComputableInO.const (encMid := encBool) false)
    (ComputableInO.const (encMid := encBool) true)) (ComputableInO.const (encMid := encBool) false)
  let d₀ := max (max dok (max ds dss)) 1
  let K1 := cl * (css + 2) + 1
  let K2 := 1 + cl * (css + 2) + ce * (2 * cl * (css + 2) + 4) ^ de
  refine ⟨cok + cs + K1 * K2 + 8, d₀ * (de + 1) + d₀, _, hdec.mono_time 1 fun a => ?_⟩
  dsimp only [Function.comp_def, encNatPointList] at hlist_len ⊢
  set m := (enc a).length
  set L := constantDepthHittingList c t (max (scale a) N₀)
  set U := m + 2 ^ 2 ^ (Nat.log 2 (2 * m + 1 + N₀) / t) + 1
  have hU1 : 1 ≤ U := Nat.succ_pos _
  have hU_d0 : U ≤ U ^ d₀ := Nat.le_self_pow (by omega) U
  have hm' : m ≤ U ^ d₀ := ((Nat.le_add_right m _).trans (Nat.le_succ _)).trans hU_d0
  have hpow : ∀ k ≤ d₀, (m + 1) ^ k ≤ U ^ d₀ := fun k hk =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right m _) 1) k).trans
      (Nat.pow_le_pow_right hU1 hk)
  have hH : 2 ^ 2 ^ (Nat.log 2 (max (scale a) N₀) / t) ≤ U ^ d₀ :=
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right
      (Nat.log_mono_right (b := 2) (max_le ((hscale_le a).trans (Nat.le_add_right _ _))
        (Nat.le_add_left _ _)))))).trans (((Nat.le_add_left _ m).trans (Nat.le_succ _)).trans hU_d0)
  have hTok' := (hTok a).trans (Nat.mul_le_mul_left cok (hpow dok (by omega)))
  have hTs' := (hTs a).trans (Nat.mul_le_mul_left cs (hpow ds (by omega)))
  have hSs' := (hSs a).trans (Nat.mul_le_mul_left css (hpow dss (by omega)))
  have hlenE : (encList (encList encNat) L).length ≤ cl * (css + 2) * U ^ d₀ := by
    simpa only [← mul_assoc] using (hlist_len a).trans (Nat.mul_le_mul_left cl
      (show _ ≤ (css + 2) * U ^ d₀ by linarith [hU1.trans hU_d0]))
  have hlenL : L.length + 1 ≤ K1 * U ^ d₀ :=
    (Nat.add_le_add ((length_le_length_encList (encList encNat) L).trans hlenE)
      (hU1.trans hU_d0)).trans_eq (by dsimp only [K1]; ring)
  have hmaxE : listMax (fun pt => Te (a, pt)) L ≤
      ce * (2 * cl * (css + 2) + 4) ^ de * U ^ (d₀ * de) :=
    listMax_le fun pt hpt_mem => (hTe (a, pt)).trans <|
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (show (encProd enc (encList encNat)
        (a, pt)).length + 1 ≤ (2 * cl * (css + 2) + 4) * U ^ d₀ by
        have := (length_le_encList_of_mem (encList encNat) hpt_mem).trans hlenE
        linarith [length_encProd enc (encList encNat) (a, pt)]) de)).trans_eq
        (by rw [mul_pow, ← pow_mul, ← mul_assoc])
  have hle1 := Nat.pow_le_pow_right hU1 (Nat.le_mul_of_pos_right d₀ (Nat.add_one_pos de))
  have hle2 := Nat.pow_le_pow_right hU1 (Nat.mul_le_mul_left d₀ (Nat.le_add_right de 1))
  have hinner : m + (encList (encList encNat) L).length + listMax (fun pt => Te (a, pt)) L ≤
      K2 * U ^ (d₀ * (de + 1)) :=
    (Nat.add_le_add (Nat.add_le_add (hm'.trans hle1) (hlenE.trans (Nat.mul_le_mul_left _ hle1)))
      (hmaxE.trans (Nat.mul_le_mul_left _ hle2))).trans_eq (by dsimp only [K2]; ring)
  have hprod_term := (Nat.mul_le_mul hlenL hinner).trans_eq
    (by rw [mul_mul_mul_comm, ← pow_add, add_comm d₀])
  split_ifs <;> nlinarith [Nat.pow_le_pow_right hU1 (Nat.le_add_left d₀ (d₀ * (de + 1)))]

private theorem mem_SUBEXP_of_hittingList {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {ok : α → Bool} {scale : α → ℕ} {eval : α × List ℕ → ℚ} (c : ℕ)
    (hscale_le : ∀ a, scale a ≤ 2 * (enc a).length + 1)
    (hok : ComputableInPolyTime ok enc encBool)
    (hscale : ComputableInPolyTime scale enc encUnary)
    (heval : ComputableInPolyTime eval (encProd enc (encList encNat)) encRat)
    (hhit : ∀ t : ℕ, 1 ≤ t → ∃ N₀ : ℕ, ∀ a : α,
      a ∈ A ↔ ok a = true ∧
        ∀ pt ∈ constantDepthHittingList c t (max (scale a) N₀), eval (a, pt) = 0) :
    A ∈ SUBEXP enc := by
  rw [mem_SUBEXP_iff]
  intro ε hε
  let t := ⌈(ε / 2)⁻¹⌉₊
  obtain ⟨ht, -⟩ := Nat.one_le_ceil_inv_and (half_pos hε)
  obtain ⟨N₀, hspec⟩ := hhit t ht
  obtain ⟨C, D, S, hcomp⟩ := findWith_hittingList_time_le (c := c) (N₀ := N₀) ht hscale_le hok
    hscale heval
  have hset : A = {a | (if ok a then
      if ((constantDepthHittingList c t (max (scale a) N₀)).find?
        fun pt => !(eval (a, pt) == 0)).isSome then false else true else false) = true} := by
    ext a
    rw [hspec a, Set.mem_ofPred_eq]
    cases ok a
    · simp
    · cases h : (constantDepthHittingList c t (max (scale a) N₀)).find?
        fun pt => !(eval (a, pt) == 0)
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and, iff_true]
        intro pt hpt
        have hnone := List.find?_eq_none.1 h pt hpt
        simpa using hnone
      · simp only [Option.isSome_some, ↓reduceIte, Bool.false_eq_true, true_and, iff_false,
          not_forall]
        exact ⟨_, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  rw [hset]
  refine DTIME_mono_of_eventually_le (eventually_poly_two_pow_le_rpow C D N₀ hε) ?_
  exact setOf_mem_DTIME_of_computableInO hcomp fun _ => le_rfl

/-! ### Deterministic `SUBEXP` PIT for constant-depth formulas and simple circuits -/

/-- **Deterministic subexponential-time PIT for constant-depth rational formulas.**
For every fixed product-depth bound `Δ`, deciding whether an encoded unbounded-fan-in rational
formula of product-depth at most `Δ` computes the formal zero polynomial belongs to
`SUBEXP encRatSPFormula`. -/
theorem constantDepthFormulaPIT_mem_SUBEXP (Δ : ℕ) :
    ConstantDepthFormulaPIT Δ ∈ SUBEXP encRatSPFormula := by
  have _ := computableInPolyTime_spFormula_productDepth
  have _ := computableInPolyTime_spFormula_nodeCount
  have _ : ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.1) encRatSPFormula encUnary :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => (F.1, SPFormula.toRPN F.2))
        encRatSPFormula (encProd encUnary (encList encRatSPToken))).fst'
  refine mem_SUBEXP_of_hittingList (c := 1)
    (ok := fun F : Σ n, SPFormula ℚ n => decide (F.2.productDepth ≤ Δ))
    (scale := fun F : Σ n, SPFormula ℚ n => F.1 + F.2.nodeCount)
    (eval := fun p : (Σ n, SPFormula ℚ n) × List ℕ =>
      p.1.2.eval (sigmaPiInterpretation ℚ) (fun i => (p.2.getD i.val 0 : ℚ)))
    (fun F => by
      have h1 := le_length_encRatSPFormula F
      have h2 := nodeCount_le_length_encRatSPFormula F
      omega)
    (by polytime) (by polytime) computableInPolyTime_evalSPFormula fun t ht => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_hits_constantDepthHittingList_formula ℚ Δ 1 t ht)
  refine ⟨N₀, fun F => ?_⟩
  simp only [ConstantDepthFormulaPIT, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hzero, hΔ⟩
    refine ⟨hΔ, fun pt _ => ?_⟩
    rw [← SPFormula.eval_polynomial, hzero, map_zero]
  · rintro ⟨hΔ, hall⟩
    refine ⟨?_, hΔ⟩
    by_contra hne
    set N := max (F.1 + F.2.nodeCount) N₀
    have hle : F.1 ≤ N := (Nat.le_add_right _ _).trans (le_max_left _ _)
    let F' := widenSPFormula hle F.2
    have hF'Δ : F'.productDepth ≤ Δ := by rwa [productDepth_widenSPFormula]
    have hF'nc : F'.nodeCount ≤ N ^ 1 := by
      rw [nodeCount_widenSPFormula, pow_one]
      exact (Nat.le_add_left _ _).trans (le_max_left _ _)
    obtain ⟨pt, hpt, hptne⟩ :=
      hN₀ N (le_max_right _ _) F' hF'Δ hF'nc (widenSPFormula_polynomial_ne_zero hle hne)
    rw [eval_widenSPFormula, SPFormula.eval_polynomial] at hptne
    exact hptne (hall pt hpt)

/-- **Deterministic subexponential-time PIT for constant-depth simple rational circuits.**
For every fixed product-depth bound `Δ`, deciding whether an encoded single-output simple
unbounded-fan-in rational circuit of product-depth at most `Δ` computes the formal zero polynomial
belongs to `SUBEXP encRatSPCircuit`. -/
theorem constantDepthSimpleCircuitPIT_mem_SUBEXP (Δ : ℕ) :
    ConstantDepthSimpleCircuitPIT Δ ∈ SUBEXP encRatSPCircuit := by
  have hview := Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1
  have _ : ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.1) encRatSPCircuit encUnary :=
    hview.fst'
  have _ : ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.code) encRatSPCircuit
      (Circuit.encCode (SigmaPiOp.encoding encRat)) := hview.snd'
  have _ := computableInPolyTime_spCircuit_isSimple
  have _ := computableInPolyTime_spCircuit_productDepth
  have _ : ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.size)
      encRatSPCircuit encUnary :=
    (show ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.code.1.length)
        encRatSPCircuit encUnary by polytime).of_enc_eq
      fun C => congrArg encUnary (Circuit.length_code_fst C.2).symm
  refine mem_SUBEXP_of_hittingList (c := 2 * Δ + 1)
    (ok := fun C : Σ n, SPCircuit ℚ n => decide C.2.IsSimple && decide (C.2.productDepth ≤ Δ))
    (scale := fun C : Σ n, SPCircuit ℚ n => C.1 + C.2.size + 1)
    (eval := fun p : (Σ n, SPCircuit ℚ n) × List ℕ => evalSPCircuitBounded Δ p.1 p.2)
    (fun C => by
      have h1 : C.1 ≤ (encRatSPCircuit C).length :=
        Circuit.le_length_encCircuit (σ := sigmaPiSignature ℚ) (SigmaPiOp.encoding encRat) C
      have h2 : C.2.size ≤ (encRatSPCircuit C).length :=
        Circuit.size_le_length_encCircuit (σ := sigmaPiSignature ℚ) (SigmaPiOp.encoding encRat) C
      omega)
    (by polytime) (by polytime) (computableInPolyTime_evalSPCircuitBounded Δ) fun t ht => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_hits_constantDepthHittingList_formula ℚ Δ (2 * Δ + 1) t ht)
  refine ⟨N₀, fun C => ?_⟩
  simp only [ConstantDepthSimpleCircuitPIT, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hsimp, hzero, hΔ⟩
    refine ⟨⟨hsimp, hΔ⟩, fun pt _ => ?_⟩
    rw [evalSPCircuitBounded_eq_eval hΔ, eval_spCircuit_eq_eval_polynomial, hzero, map_zero]
  · rintro ⟨⟨hsimp, hΔ⟩, hall⟩
    refine ⟨hsimp, ?_, hΔ⟩
    by_contra hne
    set N := max (C.1 + C.2.size + 1) N₀
    have hle : C.1 ≤ N := (by omega : C.1 ≤ C.1 + C.2.size + 1).trans (le_max_left _ _)
    let F' := widenSPFormula hle C.2.toSPFormula
    have hF'ne : F'.polynomial ≠ 0 :=
      widenSPFormula_polynomial_ne_zero hle (by rwa [SPCircuit.polynomial_toSPFormula])
    have hF'Δ : F'.productDepth ≤ Δ :=
      (productDepth_widenSPFormula hle _).le.trans
        ((SPCircuit.productDepth_toSPFormula_le C.2).trans hΔ)
    have hF'nc : F'.nodeCount ≤ N ^ (2 * Δ + 1) := by
      rw [nodeCount_widenSPFormula]
      exact (SPCircuit.nodeCount_toSPFormula_le hsimp).trans
        ((Nat.pow_le_pow_right (by omega) (by omega)).trans
          (Nat.pow_le_pow_left ((by omega : C.2.size + C.1 + 1 ≤ C.1 + C.2.size + 1).trans
            (le_max_left _ _)) _))
    obtain ⟨pt, hpt, hptne⟩ := hN₀ N (le_max_right _ _) F' hF'Δ hF'nc hF'ne
    rw [eval_widenSPFormula, SPCircuit.polynomial_toSPFormula, ← eval_spCircuit_eq_eval_polynomial,
      ← evalSPCircuitBounded_eq_eval hΔ] at hptne
    exact hptne (hall pt hpt)

/-! ### Checked non-vacuity and boundary examples -/

/-- Positive boundary: `x₀ - x₀` lies in `ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, SPFormula.add ![1, -1] ![.input 0, .input 0]⟩ : Σ n, SPFormula ℚ n) ∈
      ConstantDepthFormulaPIT 0 := by
  refine ⟨?_, ?_⟩
  · simp [SPFormula.add, SPFormula.polynomial, sigmaPiInterpretationWith, Fin.sum_univ_two]
  · simp [SPFormula.add, SPFormula.productDepth]

/-- Nonzero boundary: `x₀` does not lie in `ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, .input 0⟩ : Σ n, SPFormula ℚ n) ∉ ConstantDepthFormulaPIT 0 := by
  rintro ⟨h0, -⟩
  exact MvPolynomial.X_ne_zero (0 : Fin 1) h0

/-- Depth boundary: `0 * 0` has product-depth `1` and does not lie in
`ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, SPFormula.mul ![SPFormula.const 0, SPFormula.const 0]⟩ : Σ n, SPFormula ℚ n) ∉
      ConstantDepthFormulaPIT 0 := by
  rintro ⟨-, hΔ⟩
  simp [SPFormula.mul, SPFormula.productDepth, SPFormula.const] at hΔ

/-- Positive boundary for simple circuits: a 1-gate `x₀ - x₀` circuit lies in
`ConstantDepthSimpleCircuitPIT 0`. -/
private example :
    let prog : Program (sigmaPiSignature ℚ) 1 1 :=
      (Program.empty : Program (sigmaPiSignature ℚ) 1 0).gate
        ⟨SigmaPiOp.add 2 ![1, -1], ![Wire.input 0, Wire.input 0]⟩
    (⟨1, ⟨prog, ![.gate 0]⟩⟩ : Σ n, SPCircuit ℚ n) ∈ ConstantDepthSimpleCircuitPIT 0 := by
  intro prog
  refine ⟨?_, ?_, ?_⟩
  · intro k m h
    fin_cases k
    cases h
  · simp [prog, SPCircuit.polynomial, Circuit.eval, Program.eval, Thunk.get, Program.evalVector,
      Line.eval, sigmaPiInterpretationWith, Fin.sum_univ_two]
  · decide

/-- Simplicity boundary: a circuit whose product gate reads input `0` twice is excluded from
`ConstantDepthSimpleCircuitPIT 1` even when its output is `0`. -/
private example :
    let prog : Program (sigmaPiSignature ℚ) 1 2 :=
      ((Program.empty : Program (sigmaPiSignature ℚ) 1 0).gate
        ⟨SigmaPiOp.mul 2, ![Wire.input 0, Wire.input 0]⟩).gate ⟨SigmaPiOp.const 0, Fin.elim0⟩
    (⟨1, ⟨prog, ![.gate 1]⟩⟩ : Σ n, SPCircuit ℚ n) ∉ ConstantDepthSimpleCircuitPIT 1 := by
  intro prog h
  have hinj := h.1 ⟨0, by decide⟩ 2 rfl
  have h01 : (0 : Fin 2) = 1 := hinj rfl
  exact absurd h01 (by decide)

end Cslib.Circuits.Arithmetic
