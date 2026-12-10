/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Family
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordBridge
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Data.ZMod.ValMinAbs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ML-KEM K-PKE `δ`-Correctness and Failure Bounds

This module proves original analytic decryption-failure bounds for the idealized ML-KEM K-PKE
schemes `toExplicitCoinPKE` and `kpke`:

* Concrete `δ`-correctness bounds (`mlkem_kpke_deltaCorrect_le` and word-level
  `mlkem_word_kpke_deltaCorrect_le`) combining deterministic compression-error bounds
  (`natAbs_valMinAbs_decompress_compress_sub_le`) with Hoeffding concentration
  (`pi_sum_abs_sub_mean_ge`) over the `2 * k * n * η₁` fair bits of centered-binomial noise.
  These are closed-form worst-case-plus-Hoeffding upper bounds (looser than the numerical
  convolution failure probabilities tabulated in `[AvanziEtAl2021]` §1.4, Table 1, pp. 10–11,
  yet non-trivial `< 1` on the FIPS 203 parameter sets).
* Zero-failure regime (`mlkem_perfect_deltaCorrect_zero`, `mlkem_word_perfect_deltaCorrect_zero`)
  when `4 * mlkemDetNoiseBound P + 2 < P.q`.
* Asymptotic negligibility (`mlkem_family_deltaCorrect_negligible`) for polynomial-time parameter
  families whose noise budget grows at least linearly in `κ`.

## Model boundary

Inherited from `CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE` and `Family`: key generation
and encryption use ideal fair-coin centered-binomial expansion and store the full public matrix `A`
in the public key, rather than the SHAKE-derived `SampleNTT`/`PRF` expansion of `kpkePRF` and
`[NISTFIPS203]` §5.

## Main definitions

* `Cslib.Crypto.MLKEM.cbdInnerTail`: Hoeffding tail bound for one coefficient of `innerPoly a b`
  with `b ← CBD_η^k` and `‖a‖_∞ ≤ C`.
* `Cslib.Crypto.MLKEM.mlkemDeltaBound`: explicit decryption-failure bound `δ(P)` for K-PKE at
  thresholds `(B₁, B₂)`.
* `Cslib.Crypto.MLKEM.mlkemDetNoiseBound`: deterministic worst-case integer noise bound for K-PKE.

## Main results

* `Cslib.Crypto.MLKEM.mlkem_kpke_deltaCorrect_le`: original analytic Hoeffding `δ`-correctness
  bound for `toExplicitCoinPKE P`.
* `Cslib.Crypto.MLKEM.mlkem_perfect_deltaCorrect_zero`: zero-failure regime for
  `toExplicitCoinPKE P`.
* `Cslib.Crypto.MLKEM.mlkem_word_kpke_deltaCorrect_le`: original analytic Hoeffding
  `δ`-correctness bound for `(kpke P).finitePKE κ`.
* `Cslib.Crypto.MLKEM.mlkem_word_perfect_deltaCorrect_zero`: zero-failure regime for
  `(kpke P).finitePKE κ`.
* `Cslib.Crypto.MLKEM.mlkem_family_deltaCorrect_negligible`: asymptotic `δ`-correctness
  negligibility.

## References

* `[NISTFIPS203]` §5 (Algorithms 13–15, K-PKE) and §8 (Tables 2–3, parameter sets).
* `[AvanziEtAl2021]` §1.4 (Table 1, pp. 10–11, tabulated Kyber failure probabilities) and §1.5
  (p. 13, zero-vs-negligible decryption-failure rationale).
* `[Hoeffding1963]` §2 Theorem 2, eq. (2.6) (concentration for sums of bounded independent
  variables).
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

namespace Cslib.Crypto.MLKEM

/-- Hoeffding tail bound for one coefficient of `innerPoly a b` with `b ← CBD_η^k` and
`‖a‖_∞ ≤ C`. -/
@[expose] noncomputable def cbdInnerTail (k n η C : ℕ) (ε : ℝ) : ℝ :=
  if k * n * η * C = 0 then (if 0 < ε then 0 else 1)
  else 2 * Real.exp (- ε ^ 2 / ((k : ℝ) * n * η * (C : ℝ) ^ 2))

/-- Explicit decryption-failure bound `δ(P)` for K-PKE at thresholds `(B₁, B₂)`. -/
@[expose] noncomputable def mlkemDeltaBound (P : Params) (B₁ B₂ : ℝ) : ℝ :=
  (P.n : ℝ) * (cbdInnerTail P.k P.n P.η₁ P.η₁ B₁ +
    cbdInnerTail P.k P.n P.η₁ (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) B₂)

private theorem cbdInnerTail_nonneg (k n η C : ℕ) (ε : ℝ) :
    0 ≤ cbdInnerTail k n η C ε := by
  unfold cbdInnerTail
  split_ifs <;> positivity

private theorem mlkemDeltaBound_nonneg (P : Params) (B₁ B₂ : ℝ) :
    0 ≤ mlkemDeltaBound P B₁ B₂ :=
  mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (cbdInnerTail_nonneg ..) (cbdInnerTail_nonneg ..))

/-- Deterministic worst-case integer noise bound for K-PKE. -/
@[expose] def mlkemDetNoiseBound (P : Params) : ℕ :=
  P.k * P.n * P.η₁ * P.η₁ + P.k * P.n * (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) * P.η₁ +
    P.η₂ + roundDiv P.q (2 ^ (P.dv + 1))

private noncomputable def bitTableLaw (k n η : ℕ) :
    PMF ((Fin k × Fin n) × (Bool × Fin η) → Bool) :=
  pi fun _ => ProbComp.eval (ProbComp.uniform Bool)

private def bitsToCBD (η : ℕ) (bits : Bool × Fin η → Bool) : ℤ :=
  (∑ t : Fin η, if bits (true, t) then (1 : ℤ) else 0) -
    ∑ t : Fin η, if bits (false, t) then (1 : ℤ) else 0

private def bitsToCBDVec (k n η : ℕ) (bits : (Fin k × Fin n) × (Bool × Fin η) → Bool) :
    Fin k → Fin n → ℤ :=
  fun j l => bitsToCBD η fun p => bits ((j, l), p)

private def bitsToCBDPoly (n η : ℕ) (bits : Fin n × (Bool × Fin η) → Bool) : Fin n → ℤ :=
  fun l => bitsToCBD η fun p => bits (l, p)

private noncomputable def cbdIntLaw (k n η : ℕ) : PMF (Fin k → Fin n → ℤ) :=
  (bitTableLaw k n η).map (bitsToCBDVec k n η)

private noncomputable def cbdPolyIntLaw (n η : ℕ) : PMF (Fin n → ℤ) :=
  (pi fun _ : Fin n × (Bool × Fin η) => ProbComp.eval (ProbComp.uniform Bool)).map
    (bitsToCBDPoly n η)

private theorem map_bitsToCBD_single (η : ℕ) :
    (pi fun _ : Bool × Fin η => ProbComp.eval (ProbComp.uniform Bool)).map (bitsToCBD η) =
      ProbComp.eval (ProbComp.sampleCenteredBinomial η) := by
  rw [ProbComp.eval_sampleCenteredBinomial]
  change (pi fun _ : Bool × Fin η => ProbComp.eval (ProbComp.uniform Bool)).bind
      (fun bits => _root_.PMF.pure (bitsToCBD η bits)) = _
  let F : (Fin η → Bool) → (Fin η → Bool) → _root_.PMF ℤ := fun pos neg => _root_.PMF.pure
    ((∑ t : Fin η, if pos t then (1 : ℤ) else 0) - ∑ t : Fin η, if neg t then (1 : ℤ) else 0)
  let e : (Fin η ⊕ Fin η) ≃ (Bool × Fin η) :=
    ⟨Sum.elim (true, ·) (false, ·), fun (b, t) => if b then .inl t else .inr t,
      fun x => by cases x <;> rfl, fun (b, _) => by cases b <;> rfl⟩
  have heq : (pi fun _ : Bool × Fin η => ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun bits => _root_.PMF.pure (bitsToCBD η bits)) =
      (pi fun _ : Fin η ⊕ Fin η => ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun f => F (fun t => f (.inl t)) (fun t => f (.inr t))) := by
    rw [← pi_map_comp_equiv (ProbComp.eval (ProbComp.uniform Bool)) e, _root_.PMF.bind_map]; rfl
  rw [heq, bind_pi_sum]; simp only [monad_bind_eq_bind, monad_pure_eq_pure, ProbComp.eval_uniform]
  rw [show BitString.uniformList η = (uniformOfFintype (Fin η → Bool)).map List.ofFn from rfl,
    _root_.PMF.bind_map, ← pi_uniformOfFintype]
  congr 1 with a : 1; simp only [_root_.PMF.bind_map]; congr 1 with b : 1; simp [F]

private theorem abs_bitsToCBD_le (η : ℕ) (bits : Bool × Fin η → Bool) : |bitsToCBD η bits| ≤ η := by
  have hsum (sg : Bool) : ∑ t : Fin η, (if bits (sg, t) then (1 : ℤ) else 0) ≤ η ∧
      0 ≤ ∑ t : Fin η, (if bits (sg, t) then (1 : ℤ) else 0) :=
    ⟨(Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun t _ => by split_ifs <;> omega).trans (by simp),
      Finset.sum_nonneg fun t _ => by split_ifs <;> omega⟩
  have ⟨h1, h10⟩ := hsum true; have ⟨h2, h20⟩ := hsum false
  dsimp only [bitsToCBD]; rw [abs_le]; constructor <;> omega

private theorem mem_support_cbdIntLaw_le {k n η : ℕ} {v : Fin k → Fin n → ℤ}
    (hv : v ∈ (cbdIntLaw k n η).support) (j : Fin k) (l : Fin n) : |v j l| ≤ η := by
  simp only [cbdIntLaw, _root_.PMF.mem_support_map_iff] at hv
  obtain ⟨bits, -, rfl⟩ := hv
  exact abs_bitsToCBD_le η _

private theorem mem_support_cbdPolyIntLaw_le {n η : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ (cbdPolyIntLaw n η).support) (l : Fin n) : |v l| ≤ η := by
  simp only [cbdPolyIntLaw, _root_.PMF.mem_support_map_iff] at hv
  obtain ⟨bits, -, rfl⟩ := hv
  exact abs_bitsToCBD_le η _

private def vecIntCast {k n q : ℕ} (v : Fin k → Fin n → ℤ) : Fin k → Fin n → ZMod q :=
  fun j l => (v j l : ZMod q)

private def polyIntCast {n q : ℕ} (v : Fin n → ℤ) : Fin n → ZMod q :=
  fun l => (v l : ZMod q)

private theorem eval_replicateFin_of_eq_map {ι β : Type} [Fintype ι] (d : ProbComp β)
    (f : (ι → Bool) → β)
    (hd : ProbComp.eval d = (pi fun _ : ι => ProbComp.eval (ProbComp.uniform Bool)).map f)
    (m : ℕ) :
    ProbComp.eval (OracleComp.replicateFin m d) =
      (pi fun _ : Fin m × ι => ProbComp.eval (ProbComp.uniform Bool)).map
        fun bits i => f fun p => bits (i, p) := by
  classical
  have hd' : ProbComp.eval d = ProbComp.eval (f <$> ProbComp.uniform (ι → Bool)) := by
    rw [ProbComp.eval_map, ProbComp.eval_uniform, ← pi_uniformOfFintype, hd]
    simp only [ProbComp.eval_uniform]
  rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_congr (fun _ => hd'),
    ← OracleComp.replicateFin_eq_pi, ProbComp.eval_replicateFin_map_coords,
    ProbComp.eval_replicateFin]
  simp only [ProbComp.eval_uniform, ← pi_uniformOfFintype]
  rw [← pi_map_curry (fun _ : Fin m × ι => uniformOfFintype Bool), _root_.PMF.map_comp]
  rfl

private theorem eval_replicateFin_sampleCBD_eq (n η : ℕ) :
    ProbComp.eval (OracleComp.replicateFin n (ProbComp.sampleCenteredBinomial η)) =
      cbdPolyIntLaw n η :=
  eval_replicateFin_of_eq_map _ (bitsToCBD η) (map_bitsToCBD_single η).symm n

private theorem eval_samplePolyCBD_eq_map_cbdPolyIntLaw (n q η : ℕ) :
    ProbComp.eval (samplePolyCBD n q η) = (cbdPolyIntLaw n η).map polyIntCast := by
  rw [samplePolyCBD, ProbComp.eval_bind]; simp only [ProbComp.eval_pure]
  rw [eval_replicateFin_sampleCBD_eq]; rfl

private theorem eval_replicateFin_samplePolyCBD_eq (k n q η : ℕ) :
    ProbComp.eval (OracleComp.replicateFin k (samplePolyCBD n q η)) =
      (cbdIntLaw k n η).map vecIntCast := by
  have h := eval_replicateFin_of_eq_map (samplePolyCBD n q η) (polyIntCast ∘ bitsToCBDPoly n η)
    (by rw [eval_samplePolyCBD_eq_map_cbdPolyIntLaw, cbdPolyIntLaw, _root_.PMF.map_comp]) k
  rw [h, cbdIntLaw, bitTableLaw, _root_.PMF.map_comp,
    ← pi_map_comp_equiv _ (Equiv.prodAssoc (Fin k) (Fin n) (Bool × Fin η)), _root_.PMF.map_comp]
  rfl

private theorem eval_sampleVecCBD_eq_map_cbdIntLaw (k n q η : ℕ) :
    ProbComp.eval (sampleVecCBD k n q η) = (cbdIntLaw k n η).map vecIntCast :=
  eval_replicateFin_samplePolyCBD_eq k n q η

private theorem innerPoly_eq_sum_rotMatrix {k n : ℕ} (a b : Fin k → Fin n → ℤ) (i : Fin n) :
    innerPoly a b i = ∑ p : Fin k × Fin n, rotMatrix (a p.1) i p.2 * b p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [innerPoly, Finset.sum_apply, negacyclicMul, Matrix.mulVec, dotProduct]

private theorem toOuterMeasure_cbdIntLaw_innerPoly_ge_zero {k n η C : ℕ}
    (hzero : k * n * η * C = 0) (a : Fin k → Fin n → ℤ) (ha : ∀ j l, |a j l| ≤ C) (i : Fin n)
    (ε : ℝ) :
    (cbdIntLaw k n η).toOuterMeasure {b | ε ≤ |((innerPoly a b i : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (if 0 < ε then 0 else 1) := by
  split_ifs with hεpos
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb hge => ?_
    have h0 : |innerPoly a b i| ≤ 0 :=
      calc |innerPoly a b i| ≤ (k : ℤ) * n * C * η :=
            Cslib.abs_innerPoly_le ha (mem_support_cbdIntLaw_le hb) i
        _ = ((k * n * η * C : ℕ) : ℤ) := by push_cast; ring
        _ = 0 := by rw [hzero]; rfl
    have hzero' : innerPoly a b i = 0 := abs_nonpos_iff.mp h0
    simp only [hzero', Int.cast_zero, abs_zero, Set.mem_ofPred_eq] at hge
    linarith
  · rw [ENNReal.ofReal_one]
    exact toOuterMeasure_le_one _ _

private theorem sum_score_sub_mean_eq_innerPoly {k n η : ℕ} (a : Fin k → Fin n → ℤ) (i : Fin n)
    (bits : (Fin k × Fin n) × (Bool × Fin η) → Bool) :
    let w : (Fin k × Fin n) × (Bool × Fin η) → ℝ := fun ⟨jl, sg, _⟩ =>
      if sg then ((rotMatrix (a jl.1) i jl.2 : ℤ) : ℝ)
      else -((rotMatrix (a jl.1) i jl.2 : ℤ) : ℝ)
    let score : (Fin k × Fin n) × (Bool × Fin η) → Bool → ℝ :=
      fun x bit => if bit = decide (0 ≤ w x) then |w x| else 0
    (∑ x, score x (bits x)) - ∑ x, |w x| / 2 =
      ((innerPoly a (bitsToCBDVec k n η bits) i : ℤ) : ℝ) := by
  intro w score
  have hpt (x : (Fin k × Fin n) × (Bool × Fin η)) :
      score x (bits x) - |w x| / 2 = w x * ((if bits x then (1 : ℝ) else 0) - 1 / 2) := by
    dsimp only [score]
    by_cases h0 : 0 ≤ w x
    · rw [abs_of_nonneg h0, decide_eq_true h0]
      cases bits x <;> simp <;> ring
    · rw [abs_of_neg (lt_of_not_ge h0), decide_eq_false h0]
      cases bits x <;> simp <;> ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hpt]
  rw [Fintype.sum_prod_type, innerPoly_eq_sum_rotMatrix]
  push_cast
  refine Finset.sum_congr rfl fun jl _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [w, bitsToCBDVec, bitsToCBD]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private theorem toOuterMeasure_cbdIntLaw_innerPoly_ge_le {k n η C : ℕ}
    (a : Fin k → Fin n → ℤ) (ha : ∀ j l, |a j l| ≤ C) (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (cbdIntLaw k n η).toOuterMeasure {b | ε ≤ |((innerPoly a b i : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (cbdInnerTail k n η C ε) := by
  by_cases hzero : k * n * η * C = 0
  · simp only [cbdInnerTail, hzero, ↓reduceIte]
    exact toOuterMeasure_cbdIntLaw_innerPoly_ge_zero hzero a ha i ε
  · simp only [cbdInnerTail, hzero, ↓reduceIte]
    rw [cbdIntLaw, _root_.PMF.toOuterMeasure_map_apply]
    let w : (Fin k × Fin n) × (Bool × Fin η) → ℝ := fun ⟨jl, sg, _⟩ =>
      if sg then ((rotMatrix (a jl.1) i jl.2 : ℤ) : ℝ)
      else -((rotMatrix (a jl.1) i jl.2 : ℤ) : ℝ)
    let score : (Fin k × Fin n) × (Bool × Fin η) → Bool → ℝ :=
      fun x bit => if bit = decide (0 ≤ w x) then |w x| else 0
    have hw : ∀ x, |w x| ≤ C := by
      rintro ⟨jl, _ | _, t⟩ <;> simp only [w, ite_true, Bool.false_eq_true, ite_false, abs_neg] <;>
        exact_mod_cast Cslib.abs_rotMatrix_le (ha jl.1) i jl.2
    have hscore : ∀ x bit, bit ∈ (ProbComp.eval (ProbComp.uniform Bool)).support →
        score x bit ∈ Set.Icc (0 : ℝ) C := fun x bit _ => by
      dsimp only [score]
      split_ifs
      · exact ⟨abs_nonneg _, hw x⟩
      · exact ⟨le_rfl, Nat.cast_nonneg C⟩
    have hmean : ∑ x : (Fin k × Fin n) × (Bool × Fin η), ∑ bit : Bool,
        ((ProbComp.eval (ProbComp.uniform Bool)) bit).toReal * score x bit =
        ∑ x : (Fin k × Fin n) × (Bool × Fin η), |w x| / 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
      simp only [ProbComp.eval_uniform, uniformOfFintype_apply, Fintype.card_bool,
        ENNReal.toReal_inv, score]
      cases decide (0 ≤ w x) <;> simp <;> ring
    have hevent : bitsToCBDVec k n η ⁻¹' {b | ε ≤ |((innerPoly a b i : ℤ) : ℝ)|} =
        {bits | ε ≤ |(∑ x, score x (bits x)) - ∑ x, ∑ bit : Bool,
            ((ProbComp.eval (ProbComp.uniform Bool)) bit).toReal * score x bit|} := by
      ext bits
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean]
      have hsum := sum_score_sub_mean_eq_innerPoly a i bits
      dsimp only at hsum
      rw [← hsum]
    rw [hevent, bitTableLaw, ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _)
      (by positivity)]
    refine (pi_sum_abs_sub_mean_ge (fun _ => ProbComp.eval (ProbComp.uniform Bool)) score
      (Nat.cast_nonneg C) hscore hε).trans_eq ?_
    have hcard : (Fintype.card ((Fin k × Fin n) × (Bool × Fin η)) : ℝ) =
        (k : ℝ) * n * (2 * η) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hne : (k : ℝ) ≠ 0 ∧ (n : ℝ) ≠ 0 ∧ (η : ℝ) ≠ 0 ∧ (C : ℝ) ≠ 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Nat.cast_ne_zero.mpr (fun h => hzero (by simp [h]))
    rw [hcard]
    congr 2
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

private noncomputable def cuIntOf (P : Params)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (r_int e₁_int : Fin P.k → Fin P.n → ℤ) : Fin P.k → Fin P.n → ℤ :=
  let raw1 := moduleSISMap A.transpose (vecIntCast r_int) + vecIntCast e₁_int
  fun j l => (decompress P.q P.du (compress P.q P.du (raw1 j l)) - raw1 j l).valMinAbs

private theorem abs_cuIntOf_le (P : Params) [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (r_int e₁_int : Fin P.k → Fin P.n → ℤ) (j : Fin P.k) (l : Fin P.n) :
    |cuIntOf P A r_int e₁_int j l| ≤ roundDiv P.q (2 ^ (P.du + 1)) := by
  let raw1 : Fin P.k → Fin P.n → ZMod P.q :=
    moduleSISMap A.transpose (vecIntCast r_int) + vecIntCast e₁_int
  have h : (cuIntOf P A r_int e₁_int j l).natAbs ≤ roundDiv P.q (2 ^ (P.du + 1)) :=
    natAbs_valMinAbs_decompress_compress_sub_le (q := P.q) P.du (raw1 j l)
  rw [abs_le]
  omega

private theorem decrypt_encrypt_cbd_eq_of_bound (P : Params) [NeZero P.q] {B : ℕ}
    (hB : 4 * B + 2 < P.q) (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s_int e_int r_int e₁_int : Fin P.k → Fin P.n → ℤ) (e₂_int : Fin P.n → ℤ)
    (he₂ : ∀ i, |e₂_int i| ≤ P.η₂) (m : Fin P.n → Bool)
    (hbound : ∀ i, |innerPoly e_int r_int i| +
      |innerPoly (e₁_int + cuIntOf P A r_int e₁_int) s_int i| +
      (P.η₂ : ℤ) + roundDiv P.q (2 ^ (P.dv + 1)) ≤ B) :
    decrypt P (vecIntCast s_int) (encrypt P (moduleLWEKeyGen A (vecIntCast s_int)
      (vecIntCast e_int)) m (vecIntCast r_int, vecIntCast e₁_int, polyIntCast e₂_int)) = m := by
  refine decrypt_encrypt_eq_of_noise_le P hB A _ _ _ _ _ m fun i => ?_
  set s := vecIntCast (q := P.q) s_int; set e := vecIntCast (q := P.q) e_int
  set r := vecIntCast (q := P.q) r_int; set e₁ := vecIntCast (q := P.q) e₁_int
  set e₂ := polyIntCast (q := P.q) e₂_int
  set raw := encryptRaw P (moduleLWEKeyGen A s e) r e₁ e₂ m
  set cu := (decompressCiphertext P (compressCiphertext P raw)).1 - raw.1
  set cv := (decompressCiphertext P (compressCiphertext P raw)).2 - raw.2
  let cu_int := cuIntOf P A r_int e₁_int
  let cv_int : Fin P.n → ℤ := fun l => (cv l).valMinAbs
  have hmap (a b : Fin P.k → Fin P.n → ℤ) :
      ((innerPoly a b i : ℤ) : ZMod P.q) = innerPoly (vecIntCast a) (vecIntCast b) i :=
    congrFun (map_innerPoly (Int.castRingHom (ZMod P.q)) a b) i
  let noise_int := innerPoly e_int r_int i - innerPoly (e₁_int + cu_int) s_int i +
    e₂_int i + cv_int i
  have hnoise_cast : ((noise_int : ℤ) : ZMod P.q) = decryptionNoise P A s e r e₁ e₂ m i := by
    have hadd : vecIntCast (q := P.q) (e₁_int + cu_int) = e₁ + cu := by
      funext j l
      exact (Int.cast_add _ _).trans (congrArg₂ (· + ·) rfl (ZMod.coe_valMinAbs (cu j l)))
    dsimp only [noise_int, decryptionNoise]
    simp only [Int.cast_add, Int.cast_sub]
    rw [hmap e_int r_int, hmap (e₁_int + cu_int) s_int, ZMod.coe_valMinAbs (cv i), hadd,
      innerPoly_add_left]
    change innerPoly e r i - (innerPoly e₁ s i + innerPoly cu s i) + e₂ i + cv i =
      innerPoly e r i - innerPoly e₁ s i + e₂ i + cv i - innerPoly cu s i; ring
  have hcv_le : |cv_int i| ≤ roundDiv P.q (2 ^ (P.dv + 1)) := by
    have h := natAbs_valMinAbs_decompress_compress_sub_le (q := P.q) P.dv (raw.2 i)
    dsimp only [cv_int, cv, decompressCiphertext, compressCiphertext, decompressPoly, compressPoly,
      Pi.sub_apply]; rw [abs_le]; omega
  have ha1 := abs_sub (innerPoly e_int r_int i) (innerPoly (e₁_int + cu_int) s_int i)
  have ha2 := abs_add_le (innerPoly e_int r_int i - innerPoly (e₁_int + cu_int) s_int i) (e₂_int i)
  have ha3 := abs_add_le
    (innerPoly e_int r_int i - innerPoly (e₁_int + cu_int) s_int i + e₂_int i) (cv_int i)
  have hdet : |noise_int| ≤ B := by
    dsimp only [noise_int]
    linarith [he₂ i, hbound i]
  rw [← hnoise_cast]
  have hmin := (ZMod.abs_valMinAbs_intCast_le (q := P.q) noise_int).trans hdet
  rw [Int.abs_eq_natAbs] at hmin
  exact_mod_cast hmin

private theorem perfect_cbd_decrypt_eq (P : Params) [NeZero P.q]
    (hB : 4 * mlkemDetNoiseBound P + 2 < P.q) (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    {s_int e_int r_int e₁_int : Fin P.k → Fin P.n → ℤ} {e₂_int : Fin P.n → ℤ}
    (hs : (cbdIntLaw P.k P.n P.η₁) s_int ≠ 0) (he : (cbdIntLaw P.k P.n P.η₁) e_int ≠ 0)
    (hr : (cbdIntLaw P.k P.n P.η₁) r_int ≠ 0) (he₁ : (cbdIntLaw P.k P.n P.η₂) e₁_int ≠ 0)
    (he₂ : (cbdPolyIntLaw P.n P.η₂) e₂_int ≠ 0) (m : Fin P.n → Bool) :
    decrypt P (vecIntCast s_int) (encrypt P (moduleLWEKeyGen A (vecIntCast s_int)
      (vecIntCast e_int)) m (vecIntCast r_int, vecIntCast e₁_int, polyIntCast e₂_int)) = m := by
  refine decrypt_encrypt_cbd_eq_of_bound P hB A s_int e_int r_int e₁_int e₂_int
    (fun i => mem_support_cbdPolyIntLaw_le he₂ i) m fun i => ?_
  have h1 : |innerPoly e_int r_int i| ≤ (P.k * P.n * P.η₁ * P.η₁ : ℤ) := by
    exact_mod_cast abs_innerPoly_le (fun j l => mem_support_cbdIntLaw_le he j l)
      (fun j l => mem_support_cbdIntLaw_le hr j l) i
  have h2 : |innerPoly (e₁_int + cuIntOf P A r_int e₁_int) s_int i| ≤
      (P.k * P.n * (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) * P.η₁ : ℤ) := by
    exact_mod_cast abs_innerPoly_le (α := P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) (β := P.η₁)
      (fun j l => by
        change |e₁_int j l + cuIntOf P A r_int e₁_int j l| ≤ _
        exact_mod_cast (abs_add_le (e₁_int j l) _).trans
          (add_le_add (mem_support_cbdIntLaw_le he₁ j l) (abs_cuIntOf_le P A r_int e₁_int j l)))
      (fun j l => mem_support_cbdIntLaw_le hs j l) i
  dsimp only [mlkemDetNoiseBound]; push_cast; linarith

private noncomputable def sampleCoinsInt (P : Params) :
    PMF ((Fin P.k → Fin P.n → ℤ) × (Fin P.k → Fin P.n → ℤ) × (Fin P.n → ℤ)) :=
  (cbdIntLaw P.k P.n P.η₁).bind fun r =>
    (cbdIntLaw P.k P.n P.η₂).bind fun e₁ =>
      (cbdPolyIntLaw P.n P.η₂).map fun e₂ => (r, e₁, e₂)

private theorem mem_support_sampleCoinsInt {P : Params}
    {r e₁ : Fin P.k → Fin P.n → ℤ} {e₂ : Fin P.n → ℤ}
    (hc : (r, e₁, e₂) ∈ (sampleCoinsInt P).support) :
    r ∈ (cbdIntLaw P.k P.n P.η₁).support ∧
      e₁ ∈ (cbdIntLaw P.k P.n P.η₂).support ∧
      e₂ ∈ (cbdPolyIntLaw P.n P.η₂).support := by
  simpa [sampleCoinsInt, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff,
    and_assoc, and_left_comm, and_comm] using hc

private theorem eval_sampleCoins_eq_map_sampleCoinsInt (P : Params) :
    ProbComp.eval (sampleCoins P) =
      (sampleCoinsInt P).map fun (r, e₁, e₂) =>
        (vecIntCast r, vecIntCast e₁, polyIntCast e₂) := by
  simp only [sampleCoins, sampleCoinsInt, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleVecCBD_eq_map_cbdIntLaw, eval_samplePolyCBD_eq_map_cbdPolyIntLaw,
    _root_.PMF.map_bind, _root_.PMF.bind_map, _root_.PMF.map_comp]
  rfl

private theorem toOuterMeasure_bad_coins_le (P : Params)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (B₁ B₂ : ℝ) (s_int e_int : Fin P.k → Fin P.n → ℤ) :
    (sampleCoinsInt P).toOuterMeasure
        {c | ∃ i : Fin P.n, B₁ ≤ |((innerPoly e_int c.1 i : ℤ) : ℝ)| ∨
          B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|} ≤
      ∑ i : Fin P.n,
        ((cbdIntLaw P.k P.n P.η₁).toOuterMeasure
            {r | B₁ ≤ |((innerPoly e_int r i : ℤ) : ℝ)|} +
          (sampleCoinsInt P).toOuterMeasure
            {c | B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|}) := by
  have hunion : {c : (Fin P.k → Fin P.n → ℤ) × (Fin P.k → Fin P.n → ℤ) × (Fin P.n → ℤ) |
        ∃ i, B₁ ≤ |((innerPoly e_int c.1 i : ℤ) : ℝ)| ∨
          B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|} ⊆
      ⋃ i ∈ Finset.univ, ({c | B₁ ≤ |((innerPoly e_int c.1 i : ℤ) : ℝ)|} ∪
        {c | B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|}) :=
    fun _ ⟨i, hi⟩ => Set.mem_biUnion (Finset.mem_univ i) hi
  have hmarg : (sampleCoinsInt P).map Prod.fst = cbdIntLaw P.k P.n P.η₁ := by
    simp [sampleCoinsInt, _root_.PMF.map, _root_.PMF.bind_const]
  refine (MeasureTheory.measure_mono hunion).trans
    ((MeasureTheory.measure_biUnion_finset_le Finset.univ _).trans (Finset.sum_le_sum fun i _ =>
      (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)))
  rw [← hmarg, _root_.PMF.toOuterMeasure_map_apply]
  exact le_rfl

private theorem tsum_p2_le (P : Params) [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (i : Fin P.n) :
    ∑' s_int, (cbdIntLaw P.k P.n P.η₁) s_int * (sampleCoinsInt P).toOuterMeasure
        {c | B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (cbdInnerTail P.k P.n P.η₁ (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) B₂) := by
  let law := cbdIntLaw P.k P.n P.η₁
  simp_rw [_root_.PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  have hcomm :
      ∑' s_int, law s_int * (∑' c,
        if B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|
        then (sampleCoinsInt P) c else 0) =
      ∑' c, (sampleCoinsInt P) c * law.toOuterMeasure
        {s_int | B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|} := by
    simp_rw [_root_.PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun c => tsum_congr fun s_int => by split_ifs <;> simp [mul_comm]
  refine hcomm.trans_le
    (tsum_mul_le_of_support (sampleCoinsInt P) fun ⟨r_int, e₁_int, e₂_int⟩ hc => ?_)
  have ⟨_, he₁, _⟩ := mem_support_sampleCoinsInt hc
  refine toOuterMeasure_cbdIntLaw_innerPoly_ge_le _ (fun j l => ?_) i hB₂
  exact_mod_cast (abs_add_le (e₁_int j l) _).trans
    (add_le_add (mem_support_cbdIntLaw_le he₁ j l) (abs_cuIntOf_le P A r_int e₁_int j l))

private theorem expect_bad_coins_le (P : Params) [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    (∑' s_int, (cbdIntLaw P.k P.n P.η₁) s_int *
      ∑' e_int, (cbdIntLaw P.k P.n P.η₁) e_int *
        (sampleCoinsInt P).toOuterMeasure
          {c | ∃ i : Fin P.n, B₁ ≤ |((innerPoly e_int c.1 i : ℤ) : ℝ)| ∨
            B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|}) ≤
      ENNReal.ofReal (mlkemDeltaBound P B₁ B₂) := by
  let law := cbdIntLaw P.k P.n P.η₁
  let t₁ := cbdInnerTail P.k P.n P.η₁ P.η₁ B₁
  let t₂ := cbdInnerTail P.k P.n P.η₁ (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) B₂
  let p₁ (e_int : Fin P.k → Fin P.n → ℤ) (i : Fin P.n) : ℝ≥0∞ :=
    law.toOuterMeasure {r | B₁ ≤ |((innerPoly e_int r i : ℤ) : ℝ)|}
  let p₂ (s_int : Fin P.k → Fin P.n → ℤ) (i : Fin P.n) : ℝ≥0∞ :=
    (sampleCoinsInt P).toOuterMeasure
      {c | B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|}
  have hstep1 : ∑' s_int, law s_int * ∑' e_int, law e_int * (sampleCoinsInt P).toOuterMeasure
        {c | ∃ i, B₁ ≤ |((innerPoly e_int c.1 i : ℤ) : ℝ)| ∨
          B₂ ≤ |((innerPoly (c.2.1 + cuIntOf P A c.1 c.2.1) s_int i : ℤ) : ℝ)|} ≤
      ∑' s_int, law s_int * ∑' e_int, law e_int * ∑ i : Fin P.n, (p₁ e_int i + p₂ s_int i) :=
    tsum_le_tsum fun s_int => mul_le_mul_right
      (tsum_le_tsum fun e_int => mul_le_mul_right
        (toOuterMeasure_bad_coins_le P A B₁ B₂ s_int e_int) _) _
  have hstep2 : ∑' s_int, law s_int * ∑' e_int, law e_int *
        ∑ i : Fin P.n, (p₁ e_int i + p₂ s_int i) =
      ∑ i : Fin P.n, ((∑' e_int, law e_int * p₁ e_int i) +
        (∑' s_int, law s_int * p₂ s_int i)) := by
    have hinner (s_int : Fin P.k → Fin P.n → ℤ) :
        ∑' e_int, law e_int * ∑ i : Fin P.n, (p₁ e_int i + p₂ s_int i) =
          ∑ i : Fin P.n, ((∑' e_int, law e_int * p₁ e_int i) + p₂ s_int i) := by
      simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_add]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, tsum_mul_const]
    simp_rw [hinner, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_add]
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, tsum_mul_const]
  have hsum_le : ∑ i : Fin P.n, ((∑' e_int, law e_int * p₁ e_int i) +
        (∑' s_int, law s_int * p₂ s_int i)) ≤
      ∑ _ : Fin P.n, (ENNReal.ofReal t₁ + ENNReal.ofReal t₂) :=
    Finset.sum_le_sum fun i _ => add_le_add
      (tsum_mul_le_of_support law fun e_int he =>
        toOuterMeasure_cbdIntLaw_innerPoly_ge_le e_int
          (fun j l => by exact_mod_cast mem_support_cbdIntLaw_le he j l) i hB₁)
      (tsum_p2_le P A hB₂ i)
  refine (hstep1.trans (hstep2.trans_le hsum_le)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mlkemDeltaBound]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (cbdInnerTail_nonneg ..) (cbdInnerTail_nonneg ..)]

private theorem deltaCorrect_of_matrixLaw (P : Params) [NeZero P.q]
    (matrixLaw : PMF (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)))
    {B : ℕ} {B₁ B₂ : ℝ} (hB : 4 * B + 2 < P.q)
    (hsum : B₁ + B₂ + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (pke : ExplicitCoinPKE (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P) (Ciphertext P))
    (hkeyGen : ProbComp.eval pke.keyGen = matrixLaw.bind fun A => (cbdIntLaw P.k P.n P.η₁).bind
      fun s_int => (cbdIntLaw P.k P.n P.η₁).map fun e_int =>
        (moduleLWEKeyGen A (vecIntCast s_int) (vecIntCast e_int), vecIntCast s_int))
    (hcoins : ProbComp.eval pke.sampleCoins = (sampleCoinsInt P).map fun (r, e₁, e₂) =>
      (vecIntCast r, vecIntCast e₁, polyIntCast e₂))
    (henc : ∀ pk m c, pke.encDet pk m c = encrypt P pk m c)
    (hdec : ∀ sk ct, pke.dec sk ct = some (decrypt P sk ct)) :
    pke.DeltaCorrect (mlkemDeltaBound P B₁ B₂) := by
  rw [ExplicitCoinPKE.DeltaCorrect, ProbComp.expect, hkeyGen, tsum_bind_mul]
  have hbound : (∑' A, matrixLaw A * ∑' p,
      ((cbdIntLaw P.k P.n P.η₁).bind fun s_int => (cbdIntLaw P.k P.n P.η₁).map fun e_int =>
        (moduleLWEKeyGen A (vecIntCast s_int) (vecIntCast e_int), vecIntCast s_int)) p *
        ENNReal.ofReal (pke.keyPairMaxFailProb p.1 p.2)) ≤
      ENNReal.ofReal (mlkemDeltaBound P B₁ B₂) := by
    refine tsum_mul_le_of_forall_le matrixLaw fun A => ?_
    rw [tsum_bind_mul]
    refine (tsum_le_tsum fun s_int => mul_le_mul_right ?_ _).trans
      (expect_bad_coins_le P A hB₁ hB₂)
    rw [tsum_map_mul]
    refine tsum_le_tsum fun e_int => mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_le_iff_le_toReal (toOuterMeasure_ne_top _ _)]
    refine Finset.sup'_le _ _ fun m _ => ?_
    rw [ExplicitCoinPKE.msgFailProb, hcoins, _root_.PMF.toOuterMeasure_map_apply]
    refine toOuterMeasure_toReal_mono_on_support (sampleCoinsInt P) ?_
    rintro ⟨r_int, e₁_int, e₂_int⟩ hsupp hm
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, henc, hdec] at hm
    by_cases hgood : ∀ i, |((innerPoly e_int r_int i : ℤ) : ℝ)| < B₁ ∧
        |((innerPoly (e₁_int + cuIntOf P A r_int e₁_int) s_int i : ℤ) : ℝ)| < B₂
    · have ⟨_, _, he₂⟩ := mem_support_sampleCoinsInt hsupp
      refine False.elim (hm (congrArg some (decrypt_encrypt_cbd_eq_of_bound P hB A s_int e_int
        r_int e₁_int e₂_int (fun i => mem_support_cbdPolyIntLaw_le he₂ i) m fun i => ?_)))
      cast_linarith [(hgood i).1, (hgood i).2, hsum]
    · simp only [not_forall, not_and_or, not_lt] at hgood
      exact hgood
  have hnonneg : 0 ≤ mlkemDeltaBound P B₁ B₂ := mlkemDeltaBound_nonneg P B₁ B₂
  ennreal_to_real at hbound
  exact hbound

/-- **Original analytic Hoeffding `δ`-correctness bound for `toExplicitCoinPKE`**: combines
deterministic rounding errors `roundDiv q (2 ^ (du + 1))` and `roundDiv q (2 ^ (dv + 1))` with
Hoeffding concentration of centered-binomial inner products at thresholds `(B₁, B₂)`. -/
theorem mlkem_kpke_deltaCorrect_le (P : Params) [NeZero P.q]
    {B : ℕ} {B₁ B₂ : ℝ} (hB : 4 * B + 2 < P.q)
    (hsum : B₁ + B₂ + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    (toExplicitCoinPKE P).DeltaCorrect (mlkemDeltaBound P B₁ B₂) := by
  refine deltaCorrect_of_matrixLaw P
    (ProbComp.eval (ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))))
    hB hsum hB₁ hB₂ (toExplicitCoinPKE P) ?_ (eval_sampleCoins_eq_map_sampleCoinsInt P)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  simp only [toExplicitCoinPKE, keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleVecCBD_eq_map_cbdIntLaw, _root_.PMF.bind_map]
  rfl

private theorem perfect_of_matrixLaw (P : Params) [NeZero P.q]
    (matrixLaw : PMF (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)))
    (hB : 4 * mlkemDetNoiseBound P + 2 < P.q)
    (pke : ExplicitCoinPKE (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P) (Ciphertext P))
    (hkeyGen : ProbComp.eval pke.keyGen =
      matrixLaw.bind fun A => (cbdIntLaw P.k P.n P.η₁).bind fun s_int =>
        (cbdIntLaw P.k P.n P.η₁).map fun e_int =>
          (moduleLWEKeyGen A (vecIntCast s_int) (vecIntCast e_int), vecIntCast s_int))
    (hcoins : ProbComp.eval pke.sampleCoins =
      (sampleCoinsInt P).map fun (r, e₁, e₂) => (vecIntCast r, vecIntCast e₁, polyIntCast e₂))
    (henc : ∀ pk m c, pke.encDet pk m c = encrypt P pk m c)
    (hdec : ∀ sk ct, pke.dec sk ct = some (decrypt P sk ct)) :
    pke.DeltaCorrect 0 := by
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect pke fun pk sk hkey m c hc => ?_
  rw [hkeyGen] at hkey
  supp_cases hkey with ⟨A, -, s_int, hs, e_int, he, rfl, rfl⟩
  rw [hcoins, _root_.PMF.mem_support_map_iff] at hc
  obtain ⟨⟨r_int', e₁_int', e₂_int'⟩, hc_int, rfl⟩ := hc
  have ⟨hr, he₁, he₂⟩ := mem_support_sampleCoinsInt hc_int
  rw [henc, hdec]
  exact congrArg some (perfect_cbd_decrypt_eq P hB A hs he hr he₁ he₂ m)

/-- Zero-failure regime: when `4 * mlkemDetNoiseBound P + 2 < P.q`, K-PKE achieves exact
decryption (`δ = 0`). -/
theorem mlkem_perfect_deltaCorrect_zero (P : Params) [NeZero P.q]
    (hB : 4 * mlkemDetNoiseBound P + 2 < P.q) :
    (toExplicitCoinPKE P).DeltaCorrect 0 := by
  refine perfect_of_matrixLaw P
    (ProbComp.eval (ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))))
    hB (toExplicitCoinPKE P) ?_ (eval_sampleCoins_eq_map_sampleCoinsInt P)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  simp only [toExplicitCoinPKE, keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleVecCBD_eq_map_cbdIntLaw, _root_.PMF.bind_map]; rfl

private noncomputable def sampleModMatrix (P : Params) (precision : ℕ) :
    ProbComp (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :=
  OracleComp.replicateFin P.k (OracleComp.replicateFin P.k (OracleComp.replicateFin P.n
    ((Nat.cast : ℕ → ZMod P.q) <$> ProbComp.sampleModNat (P.q.size + precision) P.q)))

private noncomputable def modExplicitCoinPKE (P : Params) (precision : ℕ) :
    ExplicitCoinPKE (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P) (Ciphertext P) where
  keyGen := do
    let A ← sampleModMatrix P precision
    let s ← sampleVecCBD P.k P.n P.q P.η₁
    let e ← sampleVecCBD P.k P.n P.q P.η₁
    return (moduleLWEKeyGen A s e, s)
  sampleCoins := sampleCoins P
  encDet := encrypt P
  dec s ct := some (decrypt P s ct)

private theorem eval_keyGenWord_eq_map_mod (P : Params) [NeZero P.q] (precision : ℕ) :
    ProbComp.eval (keyGenWord P precision) =
      (ProbComp.eval (modExplicitCoinPKE P precision).keyGen).map
        fun (pk, s) => (encodePublicKey (P := P) pk, encodeSecretKey (P := P) s) := by
  let cont : (Fin P.k → Fin P.k → Fin P.n → ZMod P.q) → _root_.PMF (List Bool × List Bool) :=
    fun A => (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun s =>
      (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun e =>
        _root_.PMF.pure (encodePublicKey (P := P) (moduleLWEKeyGen A s e),
          encodeSecretKey (P := P) s)
  have hM : ProbComp.eval (sampleModMatrix P precision) =
      (pi fun _ : Fin P.k => pi fun _ : Fin P.k => pi fun _ : Fin P.n =>
        (ProbComp.eval (ProbComp.sampleModNat (P.q.size + precision) P.q)).map
          (Nat.cast : ℕ → ZMod P.q)) := by
    dsimp only [sampleModMatrix, Matrix]; rw [ProbComp.eval_replicateFin]; congr 1 with j
    rw [ProbComp.eval_replicateFin]; congr 1 with l
    rw [ProbComp.eval_replicateFin, ProbComp.eval_map]
  rw [eval_keyGenWord]
  change (pi fun _ : Fin P.k => pi fun _ : Fin P.k => pi fun _ : Fin P.n =>
    (ProbComp.eval (ProbComp.sampleModNat (P.q.size + precision) P.q)).map
      (Nat.cast : ℕ → ZMod P.q)).bind cont = _
  rw [← hM]; simp [modExplicitCoinPKE, cont, _root_.PMF.map, pmf_norm]; rfl

private theorem eval_encDetWord_eq_map (P : Params) [NeZero P.q]
    (pk : PublicKey P) (m : BitString P.n) :
    (ProbComp.eval (BitString.sampleList (coinLength P))).map
        (encDetWord P (encodePublicKey pk) (List.ofFn m)) =
      (ProbComp.eval (sampleCoins P)).map fun coins =>
        encodeCiphertext (P := P) (encrypt P pk m coins) := by
  have hmap : ProbComp.eval (do
        let bits ← BitString.sampleList (coinLength P)
        return encDetWord P (encodePublicKey pk) (List.ofFn m) bits) =
      (ProbComp.eval (BitString.sampleList (coinLength P))).map
        (encDetWord P (encodePublicKey pk) (List.ofFn m)) := by
    simp [_root_.PMF.map, Function.comp_def]
  rw [← hmap, eval_encDetWord_sampleList P pk (List.ofFn m)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true,
    Option.getD_some]

private theorem decWord_toCiphertext_ne_iff (P : ℕ → Params) (κ : ℕ) [NeZero (P κ).q]
    (pk : PublicKey (P κ)) (s : SecretKey (P κ)) (m : BitString (P κ).n)
    (coins : Coins (P κ)) (hsupp : coins ∈ (ProbComp.eval (sampleCoins (P κ))).support) :
    (((kpke P).finitePKE κ).dec (encodeSecretKey s)
        ((kpke P).toCiphertext κ (encodeCiphertext (encrypt (P κ) pk m coins))) ≠ some m) ↔
      ((modExplicitCoinPKE (P κ) κ).dec s
        ((modExplicitCoinPKE (P κ) κ).encDet pk m coins) ≠ some m) := by
  have hlen : (encodeCiphertext (P := P κ) (encrypt (P κ) pk m coins)).length ≤
      (kpke P).ctLen κ := by
    have hmem : encodeCiphertext (P := P κ) (encrypt (P κ) pk m coins) ∈
        ((ProbComp.eval (BitString.sampleList (coinLength (P κ)))).map
          (encDetWord (P κ) (encodePublicKey pk) (List.ofFn m))).support := by
      rw [eval_encDetWord_eq_map, _root_.PMF.mem_support_map_iff]
      exact ⟨coins, hsupp, rfl⟩
    rw [_root_.PMF.mem_support_map_iff] at hmem
    obtain ⟨bits, -, hbits⟩ := hmem
    rw [← hbits]
    exact length_encDetWord_le (P κ) (encodePublicKey pk) (List.ofFn m) bits
  rw [WordPKE.finitePKE]
  dsimp only
  rw [WordPKE.toCiphertext_val hlen]
  change (decWord (P κ) (encodeSecretKey s) _ |>.bind
      fun w => if w.length = (P κ).n then some (BitString.ofList (P κ).n w) else none) ≠ _ ↔ _
  rw [decWord_encode]
  simp only [Option.bind_some, List.length_ofFn, ↓reduceIte, modExplicitCoinPKE, ne_eq,
    Option.some.injEq, BitString.ofList_ofFn]

private theorem msgFailProb_finitePKE_eq_mod (P : ℕ → Params) (κ : ℕ) [NeZero (P κ).q]
    (pk : PublicKey (P κ)) (s : SecretKey (P κ)) (m : BitString (P κ).n) :
    ((kpke P).finitePKE κ).msgFailProb (encodePublicKey pk) (encodeSecretKey s) m =
      (modExplicitCoinPKE (P κ) κ).msgFailProb pk s m := by
  unfold ExplicitCoinPKE.msgFailProb
  refine congrArg ENNReal.toReal ?_
  let m₀ : BitString ((kpke P).msgLen κ) := m
  have hcoins : ((ProbComp.eval ((kpke P).finitePKE κ).sampleCoins)).map List.ofFn =
      ProbComp.eval (BitString.sampleList (coinLength (P κ))) := by
    simp [WordPKE.finitePKE_sampleCoins, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, kpke]
  have h1 : (ProbComp.eval ((kpke P).finitePKE κ).sampleCoins).toOuterMeasure
        {r | ((kpke P).finitePKE κ).dec (encodeSecretKey s)
          (((kpke P).finitePKE κ).encDet (encodePublicKey pk) m₀ r) ≠ some m₀} =
      ((ProbComp.eval (BitString.sampleList (coinLength (P κ)))).map
          (encDetWord (P κ) (encodePublicKey pk) (List.ofFn m))).toOuterMeasure
        {w | ((kpke P).finitePKE κ).dec (encodeSecretKey s)
          ((kpke P).toCiphertext κ w) ≠ some m₀} := by
    rw [← hcoins, _root_.PMF.toOuterMeasure_map_apply, _root_.PMF.toOuterMeasure_map_apply]
    rfl
  change (ProbComp.eval ((kpke P).finitePKE κ).sampleCoins).toOuterMeasure _ = _
  rw [h1, eval_encDetWord_eq_map, _root_.PMF.toOuterMeasure_map_apply]
  exact toOuterMeasure_congr_on_support (ProbComp.eval (sampleCoins (P κ))) fun coins hsupp =>
    decWord_toCiphertext_ne_iff P κ pk s m coins hsupp

private theorem finitePKE_deltaCorrect_iff (P : ℕ → Params) (κ : ℕ) [NeZero (P κ).q]
    (δ : ℝ) :
    ((kpke P).finitePKE κ).DeltaCorrect δ ↔
      (modExplicitCoinPKE (P κ) κ).DeltaCorrect δ := by
  have hkeyMax (pk : PublicKey (P κ)) (s : SecretKey (P κ)) :
      ((kpke P).finitePKE κ).keyPairMaxFailProb (encodePublicKey pk) (encodeSecretKey s) =
        (modExplicitCoinPKE (P κ) κ).keyPairMaxFailProb pk s := by
    simp only [ExplicitCoinPKE.keyPairMaxFailProb]
    congr 1
    ext m
    exact msgFailProb_finitePKE_eq_mod P κ pk s m
  unfold ExplicitCoinPKE.DeltaCorrect
  rw [WordPKE.finitePKE_keyGen]
  change ((keyGenWord (P κ) κ).expect (fun p =>
        ENNReal.ofReal (((kpke P).finitePKE κ).keyPairMaxFailProb p.1 p.2))).toReal ≤ δ ↔ _
  rw [ProbComp.expect, eval_keyGenWord_eq_map_mod (P κ) κ, tsum_map_mul]
  simp_rw [hkeyMax]
  rfl

/-- **Original analytic Hoeffding `δ`-correctness bound** for `(kpke P).finitePKE κ`. -/
theorem mlkem_word_kpke_deltaCorrect_le (P : ℕ → Params) (κ : ℕ)
    {B : ℕ} {B₁ B₂ : ℝ} (hB : 4 * B + 2 < (P κ).q)
    (hsum : B₁ + B₂ + (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).dv + 1)) ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ((kpke P).finitePKE κ).DeltaCorrect (mlkemDeltaBound (P κ) B₁ B₂) := by
  have : NeZero (P κ).q := ⟨by omega⟩
  rw [finitePKE_deltaCorrect_iff P κ]
  refine deltaCorrect_of_matrixLaw (P κ) (ProbComp.eval (sampleModMatrix (P κ) κ))
    hB hsum hB₁ hB₂ (modExplicitCoinPKE (P κ) κ) ?_
    (eval_sampleCoins_eq_map_sampleCoinsInt (P κ)) (fun _ _ _ => rfl) (fun _ _ => rfl)
  simp only [modExplicitCoinPKE, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleVecCBD_eq_map_cbdIntLaw, _root_.PMF.bind_map]
  rfl

/-- Zero-failure regime for the word-level family `(kpke P).finitePKE κ`. -/
theorem mlkem_word_perfect_deltaCorrect_zero (P : ℕ → Params) (κ : ℕ)
    (hB : 4 * mlkemDetNoiseBound (P κ) + 2 < (P κ).q) :
    ((kpke P).finitePKE κ).DeltaCorrect 0 := by
  have : NeZero (P κ).q := ⟨by omega⟩
  rw [finitePKE_deltaCorrect_iff P κ]
  refine perfect_of_matrixLaw (P κ) (ProbComp.eval (sampleModMatrix (P κ) κ))
    hB (modExplicitCoinPKE (P κ) κ) ?_ (eval_sampleCoins_eq_map_sampleCoinsInt (P κ))
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  simp only [modExplicitCoinPKE, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleVecCBD_eq_map_cbdIntLaw, _root_.PMF.bind_map]
  rfl

private theorem cbdInnerTail_le_exp_neg {k n η C : ℕ} {ε x : ℝ}
    (hpos : 0 < ε)
    (hx : k * n * η * C ≠ 0 → x ≤ ε ^ 2 / ((k : ℝ) * n * η * (C : ℝ) ^ 2)) :
    cbdInnerTail k n η C ε ≤ 2 * Real.exp (-x) := by
  unfold cbdInnerTail
  split_ifs with h0
  · positivity
  · rw [neg_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hx h0))) (by positivity)

/-- **Asymptotic `δ`-correctness negligibility** for a polytime ML-KEM parameter family `P`
whose noise budget grows at least linearly (`(κ : ℝ)` Hoeffding exponent). -/
theorem mlkem_family_deltaCorrect_negligible {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams)
    {B : ℕ → ℕ} {B₁ B₂ : ℕ → ℝ}
    (hB : ∀ κ, 4 * B κ + 2 < (P κ).q)
    (hsum : ∀ κ, B₁ κ + B₂ κ + (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).dv + 1)) ≤ B κ)
    (hB₁ : ∀ κ, 0 < B₁ κ) (hB₂ : ∀ κ, 0 < B₂ κ)
    (htail1 : ∀ κ, (P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ≠ 0 →
      (κ : ℝ) ≤ B₁ κ ^ 2 / ((P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ^ 2))
    (htail2 : ∀ κ,
      (P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ≠ 0 →
      (κ : ℝ) ≤ B₂ κ ^ 2 /
        ((P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ^ 2)) :
    let δ : ℕ → ℝ≥0 := fun κ => (mlkemDeltaBound (P κ) (B₁ κ) (B₂ κ)).toNNReal
    (kpke P).DeltaCorrect δ ∧ Negligible δ := by
  intro δ
  refine ⟨fun κ => ?_, ?_⟩
  · have hwc := mlkem_word_kpke_deltaCorrect_le P κ (hB κ) (hsum κ) (hB₁ κ).le (hB₂ κ).le
    exact hwc.mono (Real.le_coe_toNNReal _)
  · have hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary := by fun_prop
    have hexp (κ : ℕ) : Real.exp (- (κ : ℝ)) ≤ ((2 : ℝ) ^ κ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ zero_le_two h2 κ
    have hδle (κ : ℕ) : (δ κ : ℝ≥0) ≤ 4 * ((P κ).n : ℝ≥0) * ((2 : ℝ≥0) ^ κ)⁻¹ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (mlkemDeltaBound_nonneg ..)]
      have ht1 := cbdInnerTail_le_exp_neg (hB₁ κ) (htail1 κ)
      have ht2 := cbdInnerTail_le_exp_neg (C := (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1)))
        (hB₂ κ) (fun h0 => by exact_mod_cast htail2 κ h0)
      dsimp only [mlkemDeltaBound]
      calc ((P κ).n : ℝ) * (cbdInnerTail (P κ).k (P κ).n (P κ).η₁ (P κ).η₁ (B₁ κ) +
              cbdInnerTail (P κ).k (P κ).n (P κ).η₁
                ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) (B₂ κ))
          ≤ ((P κ).n : ℝ) * (2 * Real.exp (- (κ : ℝ)) + 2 * Real.exp (- (κ : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (Nat.cast_nonneg _)
        _ ≤ 4 * ((P κ).n : ℝ) * ((2 : ℝ) ^ κ)⁻¹ := by
            have := hexp κ
            nlinarith [show (0 : ℝ) ≤ (P κ).n from Nat.cast_nonneg _]
    negligible using hδle

end Cslib.Crypto.MLKEM
