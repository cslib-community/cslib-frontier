/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.NormNum

/-!
# Tests for Classical-Style QROM Game-Playing Interface

Exercises `CslibFrontier/Crypto/Quantum/QROM/GamePlaying.lean` across the module boundary:

1. **Concrete 1-query attack witness (`qromAdvantage = 1`)**: explicit 1-query `QuantumOracleAlg`
   distinguishing the constant-`0` oracle from the constant-`1` oracle over `ZMod 2` with exact
   `qromAdvantage = 1`, exact `Game.advantage G₀.toGame G₁.toGame = 1`, and refutations of
   `≤ 1 / 2` and asymptotic `Game.Indistinguishable`.
2. **Non-vacuity witnesses (`0 < qromSuccProb < 1` and `0 < qromAdvantage < 1`)**: single-target
   O2H, salted shared-RO output hiding (exact `qromAdvantage = 1/32`), compressed-oracle bad-DB
   bound and identical-until-bad sharpness, and Measure-and-Reprogram / single-round Fiat–Shamir
   soundness.
3. **Multi-hop QROM game-playing proof**: chains an exact compressed-oracle lazy-sampling hop, an
   exact uniform-to-PMF hop, a probabilistic standard O2H reprogramming hop, and a probabilistic
   semi-classical O2H hop in both pure `ℝ≥0` (`qromAdvantage_fin_le_sum`) and classical-style
   `≈[ε]` `calc` notation bridged to `Game.advantage`, with exact `0 < 1/128 ≤ 1/2 < 1` and zero
   `ENNReal`.
4. **Negative-witness and boundary coverage**: unit-norm necessity in
   `qromAdvantage_stateQromGame_le_norm_sub`, empty-DB necessity in `qromSuccProb_compBadDBGame_le`,
   `saltedRORealGame`/`saltedROIdealGame` (`|ι₀| = 1`), `mrRealGame`/`mrSimGame` (unsound `pred`),
   `compJointGame` (dropping `hagree`), `stdOracleGame` distinguisher, correlated-advice
   `jointQromGame` support-agreement + falsification, `qromExtractProb`/`qromFindProb` saturation,
   and strictly subnormalized (`‖A.init‖ = 1/2`) O2H bounds.
5. **Additional constructor and hop coverage**: `QromGame.ofGame`, `QromGame.fail`,
   `qromAdvantage_stateQromGame_pushState`, `qromAdvantage_stateQromGame_isometry`,
   `stdOracleGame` exact hops, `qromSqrtDist_o2h_standard`,
   `qromSqrtDist_o2h_semiclassical_standard`, and real-valued semi-classical O2H hops.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.QROMGamePlaying

open Finset Cslib Cslib.Crypto Cslib.Crypto.QROM Cslib.Quantum Cslib.Probability
open scoped BigOperators NNReal

/-! ### 1. Concrete 1-Query Attack Witness (`qromAdvantage = 1`) -/

private noncomputable def distinguishConstAlg : QuantumOracleAlg Unit (ZMod 2) Unit where
  queries := 1
  init := ket ((), (0 : ZMod 2), ())
  unitary _ := LinearIsometry.id

private theorem distinguishConstAlg_run (H : Unit → ZMod 2) :
    distinguishConstAlg.run addStep H = ket ((), H (), ()) := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, distinguishConstAlg,
    LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]

private theorem distinguishConstAlg_measureProb (H : Unit → ZMod 2) :
    measureProb (distinguishConstAlg.run addStep H) {((), (1 : ZMod 2), ())} =
      if H () = 1 then (1 : ℝ) else 0 := by
  rw [distinguishConstAlg_run, measureProb_ket]
  simp only [mem_singleton, Prod.mk.injEq, true_and, and_true]

-- Explicit 1-query distinguisher achieves `qromAdvantage = 1` and `Game.advantage = 1`
-- between the constant-`0` and constant-`1` oracles, refuting both concrete `≤ 1/2` and
-- asymptotic `Game.Indistinguishable`.
example :
    let hinit : ‖distinguishConstAlg.init‖ ≤ 1 := (norm_ket _).le
    let acc : Finset (Unit × ZMod 2 × Unit) := {((), (1 : ZMod 2), ())}
    let G₀ := fixedOracleGame addStep distinguishConstAlg hinit (fun _ => (0 : ZMod 2)) acc
    let G₁ := fixedOracleGame addStep distinguishConstAlg hinit (fun _ => (1 : ZMod 2)) acc
    qromSuccProb G₀ = 0 ∧ qromSuccProb G₁ = 1 ∧
      qromAdvantage G₀ G₁ = 1 ∧ Game.advantage G₀.toGame G₁.toGame = 1 ∧
      ¬ (qromAdvantage G₀ G₁ ≤ (1 / 2 : ℝ≥0)) ∧
      ¬ Game.Indistinguishable (fun (_ : Unit) (_ : ℕ) => G₀.toGame) (fun _ _ => G₁.toGame)
        (fun _ => True) := by
  intro hinit acc G₀ G₁
  have h0 : qromSuccProb G₀ = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, distinguishConstAlg_measureProb]
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, NNReal.coe_zero]
  have h1 : qromSuccProb G₁ = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, distinguishConstAlg_measureProb]
    simp only [↓reduceIte, NNReal.coe_one]
  have hadv : qromAdvantage G₀ G₁ = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, h0, h1]
    norm_num
  have hgame : Game.advantage G₀.toGame G₁.toGame = 1 := by
    rw [advantage_toGame, hadv]
  have hnot_half : ¬ (qromAdvantage G₀ G₁ ≤ (1 / 2 : ℝ≥0)) := by
    rw [hadv, ← NNReal.coe_le_coe]
    norm_num
  have hnot_ind : ¬ Game.Indistinguishable (fun (_ : Unit) (_ : ℕ) => G₀.toGame)
      (fun _ _ => G₁.toGame) (fun _ => True) := by
    intro hind
    have hneg := hind () trivial
    simp_rw [hgame] at hneg
    exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg
  exact ⟨h0, h1, hadv, hgame, hnot_half, hnot_ind⟩

/-! ### 2. Non-Vacuity Witnesses (`0 < qromSuccProb < 1` and `0 < qromAdvantage < 1`) -/

private theorem sqrt_sixteen_real : Real.sqrt (16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_sixtyfour_real : Real.sqrt (64 : ℝ) = 8 := by
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem oneQuery_zmod2_measureProb {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (G : α → ZMod 2) :
    measureProb
      (({ queries := 1
          init := ket (x₀, (0 : ZMod 2), ())
          unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg α (ZMod 2) Unit).run addStep G)
      {(x₀, (1 : ZMod 2), ())} = if G x₀ = 1 then (1 : ℝ) else 0 := by
  have hrun :
      ({ queries := 1
         init := ket (x₀, (0 : ZMod 2), ())
         unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg α (ZMod 2) Unit).run addStep G = ket (x₀, G x₀, ()) := by
    simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, LinearIsometry.id_apply,
      valueOracle_addStep_ket, zero_add]
  rw [hrun, measureProb_ket]
  simp only [mem_singleton, Prod.mk.injEq, true_and, and_true]

-- Single-target O2H non-vacuity witness (`N = 16`, `q = 1`):
-- `0 < 1/16 = qromSuccProb G_reprog = qromAdvantage G_reprog G_base ≤ 1/2 < 1`.
example :
    let A : QuantumOracleAlg (Fin 16) (ZMod 2) Unit :=
      { queries := 1
        init := ket ((0 : Fin 16), (0 : ZMod 2), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let H : Fin 16 → ZMod 2 := fun _ => 0
    let acc : Finset (Fin 16 × ZMod 2 × Unit) := {((0 : Fin 16), (1 : ZMod 2), ())}
    let G_base := fixedOracleGame addStep A hinit H acc
    let G_reprog := randOracleGame addStep A hinit (PMF.uniformOfFintype (Fin 16))
      (fun x => Function.update H x 1) acc
    qromSuccProb G_base = 0 ∧ qromSuccProb G_reprog = 1 / 16 ∧
      0 < qromSuccProb G_reprog ∧ qromSuccProb G_reprog < 1 ∧
      qromAdvantage G_reprog G_base = 1 / 16 ∧
      qromAdvantage G_reprog G_base ≤ 2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card (Fin 16)) ∧
      2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card (Fin 16)) = 1 / 2 ∧
      (1 / 2 : ℝ≥0) < 1 := by
  intro A hinit H acc G_base G_reprog
  have hbase : qromSuccProb G_base = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, oneQuery_zmod2_measureProb (0 : Fin 16) H]
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [H, hne, ↓reduceIte, NNReal.coe_zero]
  have hreprog : qromSuccProb G_reprog = 1 / 16 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_jointQromGame]
    have hsum :
        (∑ x : Fin 16, (PMF.uniformOfFintype (Fin 16) x).toReal *
          measureProb (A.run addStep (Function.update H x 1)) acc) = 1 / 16 := by
      rw [sum_eq_single (0 : Fin 16)
        (fun x _ hx => by
          rw [oneQuery_zmod2_measureProb (0 : Fin 16), Function.update_of_ne (Ne.symm hx)]
          have hne : (0 : ZMod 2) ≠ 1 := by decide
          simp only [H, hne, ↓reduceIte, mul_zero])
        (fun h => absurd (mem_univ (0 : Fin 16)) h)]
      rw [oneQuery_zmod2_measureProb (0 : Fin 16), Function.update_self]
      simp only [↓reduceIte, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
      norm_num
    rw [hsum]
    norm_num
  have hadv : qromAdvantage G_reprog G_base = 1 / 16 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hreprog, hbase]
    norm_num
  have hbound := qromAdvantage_o2h_single_target_hiding addStep A hinit H (fun _ => 1) acc
  have hrhs : 2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card (Fin 16)) = 1 / 2 := by
    apply NNReal.coe_injective
    simp only [A, Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_one, Real.coe_sqrt, Nat.cast_ofNat]
    norm_num [sqrt_sixteen_real]
  refine ⟨hbase, hreprog, hreprog ▸ NNReal.coe_lt_coe.mp (by norm_num),
    hreprog ▸ NNReal.coe_lt_coe.mp (by norm_num), hadv, hbound, hrhs,
    NNReal.coe_lt_coe.mp (by norm_num)⟩

-- Compressed-oracle bad-DB bound and identical-until-bad sharpness (`|Y| = 8`, `q = 1`):
-- `qromSuccProb (compBadDBGame ...) ≤ 3/4 < 1` and sharp identical-until-bad equality.
example :
    let A : QuantumOracleAlg Unit (Cslib.BitString 3) Unit :=
      { queries := 1
        init := ket ((), (0 : Cslib.BitString 3), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let Bad : OracleDB Unit (Cslib.BitString 3) → Prop := fun D => D () = some 0
    let G_bad := compBadDBGame A hinit 1 Bad
    let G_hit := compJointGame A hinit 1 (fun p => Bad p.2)
    let G_false := compJointGame A hinit 1 (fun _ => False)
    qromSuccProb G_bad ≤ 3 / 4 ∧ (3 / 4 : ℝ≥0) < 1 ∧
      qromAdvantage G_hit G_false = qromSuccProb G_bad ∧
      qromAdvantage G_hit G_false ≤ qromSuccProb G_bad := by
  intro A hinit Bad G_bad G_hit G_false
  have hcardY : (Fintype.card (Cslib.BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
  have hle : qromSuccProb G_bad ≤ 3 / 4 := by
    have hb := qromSuccProb_compBadDBGame_le (bitStringQromRange 3) Bad (by simp [Bad])
      (fun _ => 1)
      (fun _ x D _ => ⟨{0}, by simp, Or.inl fun d hd hBad => by
        cases x
        simp only [Bad, Function.update_self] at hBad
        exact hd 0 (mem_singleton_self 0) hBad⟩) A hinit 1
    refine hb.trans (le_of_eq ?_)
    apply NNReal.coe_injective
    simp only [range_one, sum_singleton, NNReal.coe_pow, Real.coe_sqrt, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_natCast, hcardY]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hhit_eq : qromAdvantage G_hit G_false = qromSuccProb G_bad := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, coe_qromSuccProb_compJointGame, coe_qromSuccProb_compJointGame,
      coe_qromSuccProb_compBadDBGame]
    have h0 : measureProb (compJointRun A 1) (univ.filter fun _ => False) = 0 := by
      simp only [filter_false, measureProb, sum_empty]
    rw [h0, sub_zero, abs_of_nonneg (measureProb_nonneg _ _)]
  have hib := qromAdvantage_compJoint_le_compBadDB A hinit 1 (fun p => Bad p.2) (fun _ => False) Bad
    (fun _ D hnot => by simp only [hnot])
  exact ⟨hle, NNReal.coe_lt_coe.mp (by norm_num), hhit_eq, hib⟩

-- Strict positivity non-vacuity (`0 < qromSuccProb (compBadDBGame ...)` for `|Y| = 8`, `q = 1`):
-- verifies the compressed-oracle bad-DB probability is strictly positive on a 1-query algorithm.
example :
    let A : QuantumOracleAlg Unit (Cslib.BitString 3) Unit :=
      { queries := 1
        init := ket ((), (0 : Cslib.BitString 3), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let Bad : OracleDB Unit (Cslib.BitString 3) → Prop := fun D => D () = some 0
    0 < qromSuccProb (compBadDBGame A hinit 1 Bad) := by
  intro A hinit Bad
  have hcardY : (Fintype.card (Cslib.BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, coe_qromSuccProb_compBadDBGame]
  have hentry : (compJointRun A 1).ofLp (((), 0, ()), fun _ => some 0) ≠ 0 := by
    have hdecomp : compJointRun A 1 = decompAll (stdJointRun A 1) := by
      rw [stdJointRun_eq_decompAll_compJointRun, decompAll_involutive]
    have hval : (compJointRun A 1).ofLp (((), 0, ()), fun _ => some 0) =
        (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ((1 - (8 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [hdecomp, decompAll_eq_decompRest_comp_decompSlot (), decompRest_eq_decompList]
      have hrest : (univ : Finset Unit).erase () = ∅ := by decide
      rw [hrest, Finset.toList_empty, decompList_nil, decompSlot_apply]
      have hslice :
          (WithLp.toLp 2 fun d : Option (Cslib.BitString 3) =>
            (stdJointRun A 1).ofLp (((), 0, ()), Function.update (fun _ => some 0) () d)) =
          (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) • ket (some (0 : Cslib.BitString 3)) := by
        ext d
        rw [stdJointRun_apply_eq]
        cases d with
        | none => simp [Function.update_self]
        | some y =>
          have hupd : Function.update (fun _ : Unit => some (0 : Cslib.BitString 3)) () (some y) =
              fun _ => some y := funext fun u => by cases u; simp
          rw [hupd]
          have hrun : (A.runAt addStep (fun _ => y) 1).ofLp ((), 0, ()) =
              if (0 : Cslib.BitString 3) - y = 0 then 1 else 0 := by
            simp [QuantumOracleAlg.runAt, runValue, A, valueOracle_apply, addStep_apply, ket_apply]
          simp [hrun, ket_apply]
      rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp only [localDecomp_ket_some, WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, decompDiff_eq, WithLp.ofLp_sub,
        Pi.sub_apply, reduceCtorEq, uniformSome_apply_some, zero_sub, mul_neg, hcardY]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        ← sub_eq_add_neg, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hval]
    refine mul_ne_zero ?_ ?_
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    · exact Complex.ofReal_ne_zero.mpr (by norm_num)
  have hmem :
      (((), (0 : Cslib.BitString 3), ()), (fun _ : Unit => some (0 : Cslib.BitString 3))) ∈
        univ.filter (fun p : (Unit × Cslib.BitString 3 × Unit) ×
          OracleDB Unit (Cslib.BitString 3) => Bad p.2) :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [measureProb]
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hentry))
    (Finset.single_le_sum (f := fun p => ‖(compJointRun A 1).ofLp p‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem)

-- Measure-and-Reprogram and single-round Fiat–Shamir soundness non-vacuity witness (`q = 1`):
-- `0 < 1/16 = qromSuccProb (mrRealGame ...) ≤ 9/16 < 1`.
example :
    let A : QuantumOracleAlg (Fin 2) (Fin 16) Unit :=
      { queries := 1
        init := ket ((0 : Fin 2), (0 : Fin 16), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let outX : Fin 2 × Fin 16 × Unit → Fin 2 := Prod.fst
    let outZ : Fin 2 × Fin 16 × Unit → Fin 16 := fun ⟨_, v, _⟩ => v
    let pred : Fin 2 → Fin 16 → Fin 16 → Bool := fun _ θ z => decide (z = 0 ∧ θ = 0)
    let G_real := mrRealGame addStep A hinit outX outZ pred
    let G_sim := mrSimGame addStep A hinit outX outZ pred
    qromSuccProb G_real = 1 / 16 ∧ 0 < qromSuccProb G_real ∧ qromSuccProb G_real < 1 ∧
      qromSuccProb G_real ≤ 9 * qromSuccProb G_sim ∧
      qromSuccProb G_real ≤ 9 / 16 ∧ (9 / 16 : ℝ≥0) < 1 := by
  intro A hinit outX outZ pred G_real G_sim
  have hreal : qromSuccProb G_real = 1 / 16 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_uniformROGameAt]
    have hpt (H : Fin 2 → Fin 16) :
        measureProb (A.runAt addStep H A.queries)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      have hrun : A.runAt addStep H A.queries = ket ((0 : Fin 2), H 0, ()) := by
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add]
      rw [hrun, measureProb_ket]
      simp only [outX, outZ, pred, mem_filter, mem_univ, true_and, decide_eq_true_eq, and_self]
    simp_rw [hpt]
    rw [Fin.expect_univ_cons]
    simp only [Fin.cons_zero, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fin, sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
  have hsound : ∀ x₀ : Fin 2,
      (𝔼 Θ : Fin 16, (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤
        ((1 / 16 : ℝ≥0) : ℝ) := by
    intro x₀
    have hsimp (Θ : Fin 16) :
        (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0) =
          if Θ = 0 then (1 : ℝ) else 0 := by
      have hiff : (∃ z : Fin 16, pred x₀ Θ z = true) ↔ Θ = 0 := by
        simp only [pred, decide_eq_true_eq, exists_and_right, exists_eq, true_and]
      simp only [hiff]
    simp_rw [hsimp, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, le_rfl]
  have hmr : qromSuccProb G_real ≤ 9 * qromSuccProb G_sim := by
    have h := qromSuccProb_measure_and_reprogram addStep A hinit outX outZ pred
    refine h.trans_eq ?_
    congr 1
    apply NNReal.coe_injective
    simp only [A, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
    norm_num
  have hfs : qromSuccProb G_real ≤ 9 / 16 := by
    have h := qromSuccProb_fiat_shamir_soundness addStep A hinit outX outZ pred (ε := 1 / 16) hsound
    refine h.trans (le_of_eq ?_)
    apply NNReal.coe_injective
    simp only [A, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  exact ⟨hreal, hreal ▸ NNReal.coe_lt_coe.mp (by norm_num),
    hreal ▸ NNReal.coe_lt_coe.mp (by norm_num), hmr, hfs, NNReal.coe_lt_coe.mp (by norm_num)⟩

private noncomputable def saltedQueryAlg (ι₀ : Type*) [Fintype ι₀] [DecidableEq ι₀] [Zero ι₀] :
    (Fin 2 → ZMod 2) → QuantumOracleAlg (Fin 2 × ι₀) (ZMod 2) Unit := fun _ =>
  { queries := 1
    init := ket (((0 : Fin 2), (0 : ι₀)), (0 : ZMod 2), ())
    unitary := fun _ => LinearIsometry.id }

private theorem saltedQueryAlg_measureProb {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Zero ι₀]
    (H : Fin 2 × ι₀ → ZMod 2) (y : Fin 2 → ZMod 2) :
    measureProb ((saltedQueryAlg ι₀ y).run addStep H)
        {(((0 : Fin 2), (0 : ι₀)), y 0, ())} = if H (0, 0) = y 0 then (1 : ℝ) else 0 := by
  have hrun :
      (saltedQueryAlg ι₀ y).run addStep H = ket (((0 : Fin 2), (0 : ι₀)), H (0, 0), ()) := by
    simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, saltedQueryAlg,
      LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
  rw [hrun, measureProb_ket]
  simp only [mem_singleton, Prod.mk.injEq, true_and, and_true]

private theorem expect_zmod2_eq_const (c : ZMod 2) :
    (𝔼 b : ZMod 2, if c = b then (1 : ℝ) else 0) = 1 / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ZMod.card, sum_ite_eq, mem_univ, ↓reduceIte, Nat.cast_ofNat]

-- Salted shared-RO output-hiding non-vacuity witness (`τ = 2`, `|ι₀| = 16`, `q = 1`):
-- querying `(0, 0)` and checking `H (0, 0) = y 0` gives `qromSuccProb G_ideal = 1/2`,
-- `qromSuccProb G_real = 17/32`, and `0 < qromAdvantage G_real G_ideal = 1/32 ≤ 1/2 < 1`.
example :
    let A := saltedQueryAlg (Fin 16)
    let acc : (Fin 2 → ZMod 2) → Finset ((Fin 2 × Fin 16) × ZMod 2 × Unit) := fun y =>
      {(((0 : Fin 2), (0 : Fin 16)), y 0, ())}
    let hinit : ∀ y : Fin 2 → ZMod 2, ‖(A y).init‖ ≤ 1 := fun _ => (norm_ket _).le
    let G_real := saltedRORealGame (Function.Embedding.refl (Fin 2 × Fin 16)) addStep A acc hinit
    let G_ideal := saltedROIdealGame addStep A acc hinit
    qromSuccProb G_ideal = 1 / 2 ∧ qromSuccProb G_real = 17 / 32 ∧
      qromAdvantage G_real G_ideal = 1 / 32 ∧
      0 < qromAdvantage G_real G_ideal ∧ qromAdvantage G_real G_ideal < 1 ∧
      qromAdvantage G_real G_ideal ≤ 1 / 2 ∧ (1 / 2 : ℝ≥0) < 1 := by
  intro A acc hinit G_real G_ideal
  have hideal : qromSuccProb G_ideal = 1 / 2 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_saltedROIdealGame]
    dsimp only [A, acc]
    simp_rw [saltedQueryAlg_measureProb]
    have hinner (H : Fin 2 × Fin 16 → ZMod 2) :
        (𝔼 y : Fin 2 → ZMod 2, if H (0, 0) = y 0 then (1 : ℝ) else 0) = 1 / 2 := by
      rw [Fin.expect_univ_cons]
      simp only [Fin.cons_zero, Fintype.expect_const, expect_zmod2_eq_const]
    simp_rw [hinner, Fintype.expect_const]
    norm_num
  have hreal : qromSuccProb G_real = 17 / 32 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_saltedRORealGame]
    dsimp only [A, acc]
    simp only [Function.Embedding.refl_apply, saltedQueryAlg_measureProb]
    rw [Finset.expect_comm]
    have hinner (r : Fin 2 → Fin 16) :
        (𝔼 H : Fin 2 × Fin 16 → ZMod 2, if H (0, 0) = H (0, r 0) then (1 : ℝ) else 0) =
          if r 0 = 0 then (1 : ℝ) else 1 / 2 := by
      by_cases hr : r 0 = 0
      · simp only [hr, ↓reduceIte, Fintype.expect_const]
      · have hne : ((0 : Fin 2), (0 : Fin 16)) ≠ (0, r 0) := fun h =>
          hr (Prod.mk.inj h).2.symm
        rw [ite_eq_right hr,
          Fintype.expect_apply_pair (fun a b => if a = b then (1 : ℝ) else 0) hne]
        simp_rw [expect_zmod2_eq_const, Fintype.expect_const]
    simp_rw [hinner]
    rw [Fin.expect_univ_cons]
    simp only [Fin.cons_zero, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card]
    have hsplit : ∑ a : Fin 16, (if a = 0 then (1 : ℝ) else 1 / 2) =
        ∑ a : Fin 16, ((1 / 2 : ℝ) + if a = 0 then (1 / 2 : ℝ) else 0) :=
      sum_congr rfl fun a _ => by split_ifs <;> norm_num
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    norm_num
  have hadv : qromAdvantage G_real G_ideal = 1 / 32 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hreal, hideal]
    norm_num
  have hbound : qromAdvantage G_real G_ideal ≤ 1 / 2 := by
    have h := qromAdvantage_o2h_salted_ro_output_hiding (Function.Embedding.refl (Fin 2 × Fin 16))
      addStep A acc 1 (fun _ => le_rfl) hinit
    refine h.trans (le_of_eq ?_)
    apply NNReal.coe_injective
    simp only [Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one,
      Real.coe_sqrt, Nat.cast_ofNat]
    norm_num [sqrt_sixteen_real]
  exact ⟨hideal, hreal, hadv, hadv ▸ NNReal.coe_lt_coe.mp (by norm_num),
    hadv ▸ NNReal.coe_lt_coe.mp (by norm_num), hbound, NNReal.coe_lt_coe.mp (by norm_num)⟩

/-! ### 3. Multi-Hop QROM Game-Playing Proof -/

private noncomputable def unif64Init : ValueState (Fin 64) (ZMod 2) Unit :=
  WithLp.toLp 2 fun ⟨_, y, _⟩ => if y = 0 then (((1 : ℝ) / 8 : ℝ) : ℂ) else 0

private theorem zmod2_sum (f : ZMod 2 → ℝ) : ∑ y : ZMod 2, f y = f 0 + f 1 := by
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, sum_pair h01]

private theorem norm_unif64Init : ‖unif64Init‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner (i : Fin 64) :
      ∑ vw : ZMod 2 × Unit, ‖unif64Init.ofLp (i, vw)‖ ^ 2 = (1 : ℝ) / 64 := by
    rw [Fintype.sum_prod_type, zmod2_sum]
    simp only [Fintype.sum_unique]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [unif64Init, ↓reduceIte, h10, norm_zero, zero_pow two_ne_zero, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private noncomputable def unif64Alg : QuantumOracleAlg (Fin 64) (ZMod 2) Unit where
  queries := 1
  init := unif64Init
  unitary _ := LinearIsometry.id

private theorem unif64Alg_querySlice_sq (i : Fin 64) :
    ‖querySlice i unif64Init‖ ^ 2 = (1 : ℝ) / 64 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, zmod2_sum]
  simp only [Fintype.sum_unique]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [querySlice_apply, unif64Init, ↓reduceIte, h10, norm_zero, zero_pow two_ne_zero,
    add_zero, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem unif64Alg_extractProb (H : Fin 64 → ZMod 2) (i₀ : Fin 64) :
    extractProb addStep unif64Alg H {i₀} = (1 : ℝ) / 64 := by
  simp only [extractProb, unif64Alg, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul,
    range_one, sum_singleton, QuantumOracleAlg.runAt, runValue, LinearIsometry.id_apply,
    norm_sq_setQueryProj, unif64Alg_querySlice_sq]

private theorem unif64Alg_findProb (H : Fin 64 → ZMod 2) (i₀ : Fin 64) :
    semiClassicalFindProb addStep unif64Alg H {i₀} = (1 : ℝ) / 64 := by
  simp only [semiClassicalFindProb, unif64Alg, range_one, sum_singleton, runPunctured,
    LinearIsometry.id_apply, norm_sq_setQueryProj, unif64Alg_querySlice_sq]

private theorem unif64Alg_measureProb (H : Fin 64 → ZMod 2) :
    measureProb (unif64Alg.run addStep H) {((0 : Fin 64), (1 : ZMod 2), ())} =
      if H 0 = 1 then (1 : ℝ) / 64 else 0 := by
  rw [measureProb, sum_singleton]
  change ‖(valueOracle addStep H unif64Init).ofLp ((0 : Fin 64), (1 : ZMod 2), ())‖ ^ 2 = _
  rw [valueOracle_apply, addStep_apply]
  have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hcases (H 0) with hH | hH
  · rw [hH]
    have h10 : (1 : ZMod 2) - 0 ≠ 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [unif64Init, h10, h01, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  · rw [hH]
    simp only [sub_self, unif64Init, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    norm_num

private theorem unif64Alg_uniformRO_succProb (hinit : ‖unif64Alg.init‖ ≤ 1) :
    qromSuccProb (uniformROGame addStep unif64Alg hinit
      fun _ => {((0 : Fin 64), (1 : ZMod 2), ())}) = 1 / 128 := by
  apply NNReal.coe_injective
  rw [coe_qromSuccProb_uniformROGameAt]
  have hpt (H : Fin 64 → ZMod 2) :
      measureProb (unif64Alg.runAt addStep H unif64Alg.queries)
        {((0 : Fin 64), (1 : ZMod 2), ())} = if H 0 = 1 then (1 : ℝ) / 64 else 0 :=
    unif64Alg_measureProb H
  simp_rw [hpt]
  rw [Fin.expect_univ_cons]
  simp only [Fin.cons_zero, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ZMod.card, sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  norm_num

private theorem unif64Alg_jointExtract_eq {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (H : Ω → Fin 64 → ZMod 2) (i₀ : Fin 64) :
    qromJointExtractProb addStep μ H (fun _ => {i₀}) (fun _ => ()) (fun _ => unif64Alg) =
      1 / 64 := by
  apply NNReal.coe_injective
  simp only [coe_qromJointExtractProb, unif64Alg_extractProb,
    Cslib.Probability.PMF.sum_toReal_mul_const, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

private theorem unif64Alg_jointFind_eq {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (H : Ω → Fin 64 → ZMod 2) (i₀ : Fin 64) :
    qromJointFindProb addStep μ H (fun _ => {i₀}) (fun _ => ()) (fun _ => unif64Alg) = 1 / 64 := by
  apply NNReal.coe_injective
  simp only [coe_qromJointFindProb, unif64Alg_findProb,
    Cslib.Probability.PMF.sum_toReal_mul_const, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

private theorem two_mul_sqrt_inv64 : (2 : ℝ≥0) * NNReal.sqrt (1 / 64) = 1 / 4 := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_one]
  norm_num [sqrt_sixtyfour_real]

private theorem unif64Alg_zero0_succProb {Ω : Type*} [Fintype Ω] (hinit : ‖unif64Alg.init‖ ≤ 1)
    (μ : PMF Ω) (G : Ω → Fin 64 → ZMod 2) (hG0 : ∀ ω, G ω 0 = 0) :
    qromSuccProb (randOracleGame addStep unif64Alg hinit μ G
      {((0 : Fin 64), (1 : ZMod 2), ())}) = 0 := by
  apply NNReal.coe_injective
  rw [coe_qromSuccProb_jointQromGame]
  have hpt (ω : Ω) : measureProb (unif64Alg.run addStep (G ω))
      {((0 : Fin 64), (1 : ZMod 2), ())} = 0 := by
    rw [unif64Alg_measureProb, hG0 ω]
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  simp only [hpt, mul_zero, sum_const_zero, NNReal.coe_zero]

-- **Multi-hop QROM game-playing test proof** (zero `ENNReal`, pure `ℝ≥0` and `≈[ε]`):
-- Chains 4 hops across compressed-oracle lazy sampling (`0`), uniform-to-PMF equivalence (`0`),
-- standard O2H reprogramming on `{0}` (`1/4`), and semi-classical O2H reprogramming on `{1}`
-- (`1/4`), yielding total bound `1/2 < 1` via BOTH `qromAdvantage_fin_le_sum` and a
-- classical-style `≈[ε]` `calc` chain bridged to `Game.advantage`, with exact gap `1/128 > 0`.
example :
    let hinit : ‖unif64Alg.init‖ ≤ 1 := norm_unif64Init.le
    let P : Fin 64 × ZMod 2 × Unit → Prop := (· = ((0 : Fin 64), (1 : ZMod 2), ()))
    let μ : PMF (Fin 64 → ZMod 2) := PMF.uniformOfFintype (Fin 64 → ZMod 2)
    let G₀ := compOracleGame unif64Alg hinit 1 P
    let G₃ := randOracleGame addStep unif64Alg hinit μ
      (fun H => Function.update (Function.update H 0 0) 1 0) (univ.filter P)
    qromAdvantage G₀ G₃ ≤ 1 / 2 ∧ Game.advantage G₀.toGame G₃.toGame ≤ 1 / 2 ∧
      qromAdvantage G₀ G₃ = 1 / 128 ∧ 0 < qromAdvantage G₀ G₃ ∧ (1 / 2 : ℝ≥0) < 1 := by
  intro hinit P μ G₀ G₃
  let G₁ := uniformROGame addStep unif64Alg hinit (fun _ => univ.filter P)
  let G₁' := randOracleGame addStep unif64Alg hinit μ id (univ.filter P)
  let G₂ := randOracleGame addStep unif64Alg hinit μ (fun H => Function.update H 0 0)
    (univ.filter P)
  have hop01 : qromAdvantage G₀ G₁ = 0 :=
    (qromAdvantage_comm _ _).trans (qromAdvantage_uniformRO_compOracle_eq_zero unif64Alg hinit 1 P)
  have hop11' : qromAdvantage G₁ G₁' = 0 :=
    qromAdvantage_uniformRO_randOracle_eq_zero addStep unif64Alg hinit (univ.filter P)
  have hop1'2 : qromAdvantage G₁' G₂ ≤ 1 / 4 := by
    have hstd := qromAdvantage_o2h_standard addStep μ id (fun H => Function.update H 0 0)
      (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg) (fun _ => univ.filter P) 1
      (fun _ _ => le_rfl) (fun _ _ => hinit)
      (fun H _ i hi => (Function.update_of_ne (by simpa only [mem_singleton] using hi) 0 H).symm)
    simpa only [unif64Alg_jointExtract_eq, Nat.cast_one, mul_one, two_mul_sqrt_inv64] using hstd
  have hop23 : qromAdvantage G₂ G₃ ≤ 1 / 4 := by
    have hsc := qromAdvantage_o2h_semiclassical_standard addStep μ
      (fun H => Function.update H 0 0) (fun H => Function.update (Function.update H 0 0) 1 0)
      (fun _ => {1}) (fun _ => ()) (fun _ => unif64Alg) (fun _ => univ.filter P) 1
      (fun _ _ => le_rfl) (fun _ _ => hinit)
      (fun H _ i hi => (Function.update_of_ne (by simpa only [mem_singleton] using hi) 0 _).symm)
    simpa only [unif64Alg_jointFind_eq, Nat.cast_one, one_mul, two_mul_sqrt_inv64] using hsc
  let hybrids : Fin 5 → QromGame
    | 0 => G₀ | 1 => G₁ | 2 => G₁' | 3 => G₂ | 4 => G₃
  have hfin : qromAdvantage G₀ G₃ ≤ 1 / 2 := by
    refine (qromAdvantage_fin_le_sum hybrids).trans ?_
    rw [Fin.sum_univ_four]
    calc qromAdvantage G₀ G₁ + qromAdvantage G₁ G₁' + qromAdvantage G₁' G₂ + qromAdvantage G₂ G₃
        ≤ 0 + 0 + (1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) := by
          rw [hop01, hop11']
          gcongr
      _ = 1 / 2 := NNReal.coe_injective (by norm_num)
  have hcalc : (qromSuccProb G₀ : ℝ) ≈[(0 : ℝ≥0) + (0 : ℝ≥0) + (1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0)]
      (qromSuccProb G₃ : ℝ) :=
    calc (qromSuccProb G₀ : ℝ)
        ≈[(0 : ℝ≥0)] (qromSuccProb G₁ : ℝ) := qromApproxEq_of_advantage_le hop01.le
      _ ≈[(0 : ℝ≥0)] (qromSuccProb G₁' : ℝ) := qromApproxEq_of_advantage_le hop11'.le
      _ ≈[(1 / 4 : ℝ≥0)] (qromSuccProb G₂ : ℝ) := qromApproxEq_of_advantage_le hop1'2
      _ ≈[(1 / 4 : ℝ≥0)] (qromSuccProb G₃ : ℝ) := qromApproxEq_of_advantage_le hop23
  have hgame : Game.advantage G₀.toGame G₃.toGame ≤ 1 / 2 :=
    (advantage_toGame G₀ G₃).trans_le (qromAdvantage_le_of_approxEq hcalc (by norm_num))
  have hfilter : univ.filter P = {((0 : Fin 64), (1 : ZMod 2), ())} :=
    (Finset.filter_eq' univ ((0 : Fin 64), (1 : ZMod 2), ())).trans (ite_eq_left (mem_univ _))
  have hG₀ : qromSuccProb G₀ = 1 / 128 := by
    rw [← qromSuccProb_uniformRO_eq_compOracle unif64Alg hinit 1 P, hfilter]
    exact unif64Alg_uniformRO_succProb hinit
  have hG₃ : qromSuccProb G₃ = 0 := by
    change qromSuccProb (randOracleGame addStep unif64Alg hinit μ
      (fun H => Function.update (Function.update H 0 0) 1 0) (univ.filter P)) = 0
    rw [hfilter]
    exact unif64Alg_zero0_succProb hinit μ _ fun H => by
      rw [Function.update_of_ne (by decide : (0 : Fin 64) ≠ 1), Function.update_self]
  have hexact : qromAdvantage G₀ G₃ = 1 / 128 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hG₀, hG₃]
    norm_num
  exact ⟨hfin, hgame, hexact, hexact ▸ NNReal.coe_lt_coe.mp (by norm_num),
    NNReal.coe_lt_coe.mp (by norm_num)⟩

/-! ### 4. Negative-Witness and Boundary Coverage -/

-- Necessity of unit norms (`‖ψ‖ = 1`, `‖φ‖ = 1`) in `qromAdvantage_stateQromGame_le_norm_sub`:
-- subnormalized `ψ = (1/2) • ket ()` and unit `φ = ket ()` satisfy `3/4 > 1/2 = ‖ψ - φ‖`.
example :
    let ψ : EuclideanSpace ℂ Unit := (((1 : ℝ) / 2 : ℝ) : ℂ) • ket ()
    let φ : EuclideanSpace ℂ Unit := ket ()
    have hψ : ‖ψ‖ ≤ 1 := by
      rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hφ : ‖φ‖ ≤ 1 := (norm_ket ()).le
    ¬ ((qromAdvantage (stateQromGame ψ hψ univ) (stateQromGame φ hφ univ) : ℝ) ≤ ‖ψ - φ‖) := by
  intro ψ φ hψ hφ
  rw [coe_qromAdvantage, coe_qromSuccProb_stateQromGame, coe_qromSuccProb_stateQromGame,
    measureProb_univ, measureProb_univ]
  have hnψ : ‖ψ‖ = 1 / 2 := by
    rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hdiff : ‖ψ - φ‖ = 1 / 2 := by
    have hsub : ψ - φ = (((-1 : ℝ) / 2 : ℝ) : ℂ) • ket () := by
      ext u
      cases u
      simp only [ψ, φ, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, ↓reduceIte, mul_one]
      push_cast
      ring
    rw [hsub, norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hnψ, norm_ket, hdiff]
  norm_num

-- Necessity of `¬ Bad (fun _ => none)` in `qromSuccProb_compBadDBGame_le`:
-- when `Bad := fun _ => True`, `qromSuccProb = 1` at `q = 0` while the empty sum squared is `0`.
example :
    let A : QuantumOracleAlg Unit (Cslib.BitString 1) Unit :=
      { queries := 0
        init := ket ((), (0 : Cslib.BitString 1), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let Bad : OracleDB Unit (Cslib.BitString 1) → Prop := fun _ => True
    qromSuccProb (compBadDBGame A hinit 0 Bad) = 1 ∧
      ¬ (qromSuccProb (compBadDBGame A hinit 0 Bad) ≤
        (∑ _ ∈ range 0,
          NNReal.sqrt (6 * (1 : ℝ≥0) / (Fintype.card (Cslib.BitString 1) : ℝ≥0))) ^ 2) := by
  intro A hinit Bad
  have h1 : qromSuccProb (compBadDBGame A hinit 0 Bad) = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_compBadDBGame]
    simp only [Bad, filter_true, measureProb_univ, norm_compJointRun, A, norm_ket, one_pow,
      NNReal.coe_one]
  refine ⟨h1, ?_⟩
  rw [h1, range_zero, sum_empty, zero_pow two_ne_zero]
  exact not_le_of_gt zero_lt_one

-- Saturation (`= 1`) vs empty-set (`= 0`) boundary witnesses for `qromExtractProb` /
-- `qromFindProb`.
example :
    let H : Unit → ZMod 2 := fun _ => 0
    qromExtractProb addStep distinguishConstAlg H {()} = 1 ∧
      qromExtractProb addStep distinguishConstAlg H ∅ = 0 ∧
      qromFindProb addStep distinguishConstAlg H {()} = 1 ∧
      qromFindProb addStep distinguishConstAlg H ∅ = 0 := by
  intro H
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply NNReal.coe_injective
    simp only [coe_qromExtractProb, extractProb, distinguishConstAlg, one_ne_zero, ↓reduceIte,
      Nat.cast_one, inv_one, one_mul, range_one, sum_singleton, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, norm_sq_setQueryProj_eq_measureProb, measureProb_ket, mem_filter,
      mem_univ, mem_singleton, true_and, NNReal.coe_one]
  · apply NNReal.coe_injective
    simp only [coe_qromExtractProb, extractProb, distinguishConstAlg, one_ne_zero, ↓reduceIte,
      Nat.cast_one, inv_one, one_mul, range_one, sum_singleton, norm_sq_setQueryProj, sum_empty,
      NNReal.coe_zero]
  · apply NNReal.coe_injective
    simp only [coe_qromFindProb, semiClassicalFindProb, distinguishConstAlg, range_one,
      sum_singleton, runPunctured, LinearIsometry.id_apply, norm_sq_setQueryProj_eq_measureProb,
      measureProb_ket, mem_filter, mem_univ, mem_singleton, true_and, ↓reduceIte, NNReal.coe_one]
  · apply NNReal.coe_injective
    simp only [coe_qromFindProb, semiClassicalFindProb, distinguishConstAlg, range_one,
      sum_singleton, norm_sq_setQueryProj, sum_empty, NNReal.coe_zero]

-- Strictly subnormalized initial state (`‖A.init‖ = 1/2 < 1`): verifies that
-- `qromAdvantage_o2h_deterministic`, `qromAdvantage_o2h_semiclassical`, and
-- `coe_qromAdvantage_o2h_semiclassical` apply directly without requiring `‖A.init‖ = 1`.
example :
    let A : QuantumOracleAlg Unit (ZMod 2) Unit :=
      { queries := 1
        init := (((1 : ℝ) / 2 : ℝ) : ℂ) • ket ((), (0 : ZMod 2), ())
        unitary := fun _ => LinearIsometry.id }
    have hnorm : ‖A.init‖ = 1 / 2 := by
      simp only [A, norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    let hinit : ‖A.init‖ ≤ 1 := hnorm.le.trans (by norm_num)
    let H₀ : Unit → ZMod 2 := fun _ => 0
    let H₁ : Unit → ZMod 2 := fun _ => 1
    let acc : Finset (Unit × ZMod 2 × Unit) := {((), (1 : ZMod 2), ())}
    qromAdvantage (fixedOracleGame addStep A hinit H₁ acc)
        (fixedOracleGame addStep A hinit H₀ acc) = 1 / 4 ∧
      qromAdvantage (fixedOracleGame addStep A hinit H₁ acc)
        (fixedOracleGame addStep A hinit H₀ acc) ≤
        2 * (A.queries : ℝ≥0) * NNReal.sqrt (qromExtractProb addStep A H₀ {()}) ∧
      qromAdvantage (fixedOracleGame addStep A hinit H₁ acc)
        (fixedOracleGame addStep A hinit H₀ acc) ≤
        2 * NNReal.sqrt ((A.queries : ℝ≥0) * qromFindProb addStep A H₀ {()}) ∧
      (qromAdvantage (fixedOracleGame addStep A hinit H₁ acc)
        (fixedOracleGame addStep A hinit H₀ acc) : ℝ) ≤
        2 * Real.sqrt ((A.queries : ℝ) * qromFindProb addStep A H₀ {()}) := by
  intro A hnorm hinit H₀ H₁ acc
  have hrun (H : Unit → ZMod 2) :
      A.run addStep H = (((1 : ℝ) / 2 : ℝ) : ℂ) • ket ((), H (), ()) := by
    simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
      map_smul, valueOracle_addStep_ket, zero_add]
  have hG₀ : qromSuccProb (fixedOracleGame addStep A hinit H₀ acc) = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, hrun, measureProb_smul, measureProb_ket]
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [acc, H₀, mem_singleton, Prod.mk.injEq, true_and, and_true, hne, ↓reduceIte,
      mul_zero, NNReal.coe_zero]
  have hG₁ : qromSuccProb (fixedOracleGame addStep A hinit H₁ acc) = 1 / 4 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, hrun, measureProb_smul, measureProb_ket]
    simp only [acc, H₁, mem_singleton, ↓reduceIte, mul_one, Complex.norm_real, Real.norm_eq_abs,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  have hadv : qromAdvantage (fixedOracleGame addStep A hinit H₁ acc)
      (fixedOracleGame addStep A hinit H₀ acc) = 1 / 4 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hG₁, hG₀]
    norm_num
  have hagree : ∀ i ∉ ({()} : Finset Unit), H₁ i = H₀ i := fun i hi => by
    cases i
    exact absurd (mem_singleton_self ()) hi
  exact ⟨hadv,
    qromAdvantage_o2h_deterministic addStep A hinit hagree acc,
    qromAdvantage_o2h_semiclassical addStep A hinit hagree acc,
    coe_qromAdvantage_o2h_semiclassical addStep A hinit hagree acc⟩

-- Negative witness on `saltedRORealGame` / `saltedROIdealGame` (`|ι₀| = 1`):
-- when the salt space collapses to a singleton, the 1-query distinguisher achieves
-- `qromSuccProb G_real = 1`, `qromSuccProb G_ideal = 1/2`, and `qromAdvantage = 1/2`,
-- falsifying `< 1/2` hiding and asymptotic `Game.Indistinguishable`.
example :
    let A := saltedQueryAlg (Fin 1)
    let acc : (Fin 2 → ZMod 2) → Finset ((Fin 2 × Fin 1) × ZMod 2 × Unit) := fun y =>
      {(((0 : Fin 2), (0 : Fin 1)), y 0, ())}
    let hinit : ∀ y : Fin 2 → ZMod 2, ‖(A y).init‖ ≤ 1 := fun _ => (norm_ket _).le
    let G_real := saltedRORealGame (Function.Embedding.refl (Fin 2 × Fin 1)) addStep A acc hinit
    let G_ideal := saltedROIdealGame addStep A acc hinit
    qromSuccProb G_real = 1 ∧ qromSuccProb G_ideal = 1 / 2 ∧
      qromAdvantage G_real G_ideal = 1 / 2 ∧ ¬ (qromAdvantage G_real G_ideal < 1 / 2) ∧
      ¬ Game.Indistinguishable (fun (_ : Unit) (_ : ℕ) => G_real.toGame)
        (fun _ _ => G_ideal.toGame) (fun _ => True) := by
  intro A acc hinit G_real G_ideal
  have hreal : qromSuccProb G_real = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_saltedRORealGame]
    dsimp only [A, acc]
    simp only [Function.Embedding.refl_apply]
    have hpt (H : Fin 2 × Fin 1 → ZMod 2) (r : Fin 2 → Fin 1) :
        measureProb ((saltedQueryAlg (Fin 1) (fun j => H (j, r j))).run addStep H)
            {(((0 : Fin 2), (0 : Fin 1)), H (0, r 0), ())} = 1 := by
      rw [saltedQueryAlg_measureProb, Fin.eq_zero (r 0), ite_eq_left rfl]
    simp_rw [hpt, Fintype.expect_const, NNReal.coe_one]
  have hideal : qromSuccProb G_ideal = 1 / 2 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_saltedROIdealGame]
    dsimp only [A, acc]
    simp_rw [saltedQueryAlg_measureProb]
    have hinner (H : Fin 2 × Fin 1 → ZMod 2) :
        (𝔼 y : Fin 2 → ZMod 2, if H (0, 0) = y 0 then (1 : ℝ) else 0) = 1 / 2 := by
      rw [Fin.expect_univ_cons]
      simp only [Fin.cons_zero, Fintype.expect_const, expect_zmod2_eq_const]
    simp_rw [hinner, Fintype.expect_const]
    norm_num
  have hadv : qromAdvantage G_real G_ideal = 1 / 2 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hreal, hideal]
    norm_num
  have hnot_ind : ¬ Game.Indistinguishable (fun (_ : Unit) (_ : ℕ) => G_real.toGame)
      (fun _ _ => G_ideal.toGame) (fun _ => True) := by
    intro hind
    have hneg := hind () trivial
    simp_rw [advantage_toGame, hadv] at hneg
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hneg
  exact ⟨hreal, hideal, hadv, hadv ▸ lt_irrefl _, hnot_ind⟩

-- Negative witness on `mrRealGame` / `mrSimGame` (unsound predicate falsifies
-- `qromSuccProb_fiat_shamir_soundness` when `hsound` fails):
-- `pred := fun _ _ _ => true` yields `qromSuccProb G_real = 1 = qromSuccProb G_sim > 9/16`.
example :
    let A : QuantumOracleAlg (Fin 2) (Fin 16) Unit :=
      { queries := 1
        init := ket ((0 : Fin 2), (0 : Fin 16), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let outX : Fin 2 × Fin 16 × Unit → Fin 2 := Prod.fst
    let outZ : Fin 2 × Fin 16 × Unit → Fin 16 := fun ⟨_, v, _⟩ => v
    let pred : Fin 2 → Fin 16 → Fin 16 → Bool := fun _ _ _ => true
    let G_real := mrRealGame addStep A hinit outX outZ pred
    let G_sim := mrSimGame addStep A hinit outX outZ pred
    qromSuccProb G_real = 1 ∧ qromSuccProb G_sim = 1 ∧
      ¬ (∀ x₀ : Fin 2,
        (𝔼 Θ : Fin 16, if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0) ≤
          ((1 / 16 : ℝ≥0) : ℝ)) ∧
      ¬ (qromSuccProb G_real ≤ ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 * (1 / 16)) := by
  intro A hinit outX outZ pred G_real G_sim
  have hreal : qromSuccProb G_real = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_uniformROGameAt]
    have hpt (H : Fin 2 → Fin 16) :
        measureProb (A.runAt addStep H A.queries)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) = 1 := by
      simp only [pred, filter_true, measureProb_univ, A.norm_runAt, A, norm_ket, one_pow]
    simp_rw [hpt, Fintype.expect_const, NNReal.coe_one]
  have hsim : qromSuccProb G_sim = 1 := by
    refine le_antisymm (qromSuccProb_le_one G_sim) ?_
    rw [← NNReal.coe_le_coe, coe_qromSuccProb_mrSimGame, NNReal.coe_one]
    have hpt (hΘ : (Fin 2 → Fin 16) × Fin 16) :
        (1 : ℝ) ≤ ∑ x₀ : Fin 2, mrSimProb addStep A outX outZ pred hΘ.1 hΘ.2 x₀ := by
      have h0 : mrSimProb addStep A outX outZ pred hΘ.1 hΘ.2 0 = 1 := by
        have hproj : setQueryProj {(0 : Fin 2)} (A.runAt addStep hΘ.1 0) =
            ket ((0 : Fin 2), (0 : Fin 16), ()) := by
          ext ⟨i, v, u⟩
          simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
            setQueryProj_apply, mem_singleton, ket_apply, Prod.mk.injEq]
          by_cases hi : i = 0 <;> simp [hi]
        have hrun : A.run addStep hΘ.1 = ket ((0 : Fin 2), hΘ.1 0, ()) := by
          simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A,
            LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
        have hbef : mrBranchBefore addStep A hΘ.1 0 hΘ.2 0 = ket ((0 : Fin 2), hΘ.2, ()) := by
          simp only [mrBranchBefore, hproj, A, Nat.sub_self, runFrom, LinearIsometry.id_apply,
            valueOracle_addStep_ket, Function.update_self, zero_add]
        have haft : mrBranchAfter addStep A hΘ.1 0 hΘ.2 0 = ket ((0 : Fin 2), hΘ.1 0, ()) := by
          simp only [mrBranchAfter, hproj, A, Nat.sub_self, runFrom, LinearIsometry.id_apply,
            valueOracle_addStep_ket, zero_add]
        simp only [mrSimProb, A, range_one, sum_singleton, hrun, hbef, haft, measureProb_ket,
          mrAcc, outX, pred, mem_filter, mem_univ, and_self, ↓reduceIte]
        norm_num
      exact h0 ▸ Finset.single_le_sum
        (f := fun x₀ => mrSimProb addStep A outX outZ pred hΘ.1 hΘ.2 x₀)
        (fun _ _ => mrSimProb_nonneg ..) (mem_univ (0 : Fin 2))
    exact (Fintype.expect_const (1 : ℝ)).symm.trans_le (expect_le_expect fun hΘ _ => hpt hΘ)
  have hnot_sound : ¬ (∀ x₀ : Fin 2,
      (𝔼 Θ : Fin 16, if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0) ≤
        ((1 / 16 : ℝ≥0) : ℝ)) := by
    intro h
    have h0 := h 0
    have hex : ∀ Θ : Fin 16, ∃ z : Fin 16, pred 0 Θ z = true := fun _ => ⟨0, rfl⟩
    simp only [hex, ↓reduceIte, Fintype.expect_const, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at h0
    norm_num at h0
  have hnot_le : ¬ (qromSuccProb G_real ≤ ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 * (1 / 16)) := by
    rw [hreal, ← NNReal.coe_le_coe]
    simp only [A, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  exact ⟨hreal, hsim, hnot_sound, hnot_le⟩

-- Negative witness on `compJointGame` (dropping `hagree` on `¬ Bad D` falsifies
-- `qromAdvantage_compJoint_le_compBadDB`): with `Bad := fun _ => False`, `E₁ := True`,
-- `E₂ := False`, `qromAdvantage = 1 > 0 = qromSuccProb (compBadDBGame ...)`.
example :
    let A : QuantumOracleAlg Unit (Cslib.BitString 1) Unit :=
      { queries := 0
        init := ket ((), (0 : Cslib.BitString 1), ())
        unitary := fun _ => LinearIsometry.id }
    let hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
    let Bad : OracleDB Unit (Cslib.BitString 1) → Prop := fun _ => False
    let G₁ := compJointGame A hinit 0 (fun _ => True)
    let G₂ := compJointGame A hinit 0 (fun _ => False)
    let G_bad := compBadDBGame A hinit 0 Bad
    qromSuccProb G_bad = 0 ∧ qromAdvantage G₁ G₂ = 1 ∧
      ¬ (qromAdvantage G₁ G₂ ≤ qromSuccProb G_bad) := by
  intro A hinit Bad G₁ G₂ G_bad
  have hbad : qromSuccProb G_bad = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_compBadDBGame]
    simp only [Bad, filter_false, measureProb, sum_empty, NNReal.coe_zero]
  have h1 : qromSuccProb G₁ = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_compJointGame]
    simp only [filter_true, measureProb_univ, norm_compJointRun, A, norm_ket, one_pow,
      NNReal.coe_one]
  have h2 : qromSuccProb G₂ = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_compJointGame]
    simp only [filter_false, measureProb, sum_empty, NNReal.coe_zero]
  have hadv : qromAdvantage G₁ G₂ = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, h1, h2]
    norm_num
  exact ⟨hbad, hadv, by rw [hadv, hbad]; exact not_le_of_gt zero_lt_one⟩

-- Correlated-advice `jointQromGame` (`Z = Bool`):
-- (1) positive support-agreement hop (`qromAdvantage_jointQrom_eq_zero_of_support`) when oracles
--     disagree outside `μ.support`, and
-- (2) negative falsification when `hagree` fails on `μ.support` (`qromAdvantage = 1 > 0`).
example :
    let A : Bool → QuantumOracleAlg Unit (ZMod 2) Unit := fun _ => distinguishConstAlg
    let acc : Bool → Finset (Unit × ZMod 2 × Unit) := fun b =>
      {((), if b then (1 : ZMod 2) else 0, ())}
    let G : Bool → Unit → ZMod 2 := fun b _ => if b then 1 else 0
    let G' : Bool → Unit → ZMod 2 := fun _ _ => 1
    let H : Bool → Unit → ZMod 2 := fun b _ => if b then 0 else 1
    let μ_pt : PMF Bool := PMF.pure true
    let μ_unif : PMF Bool := PMF.uniformOfFintype Bool
    let hinit_pt : ∀ b ∈ μ_pt.support, ‖(A b).init‖ ≤ 1 := fun _ _ => (norm_ket _).le
    let hinit_unif : ∀ b ∈ μ_unif.support, ‖(A b).init‖ ≤ 1 := fun _ _ => (norm_ket _).le
    let G_pt := jointQromGame addStep μ_pt G id A acc hinit_pt
    let G'_pt := jointQromGame addStep μ_pt G' id A acc hinit_pt
    let G_corr := jointQromGame addStep μ_unif G id A acc hinit_unif
    let G_anti := jointQromGame addStep μ_unif H id A acc hinit_unif
    G false () ≠ G' false () ∧ qromAdvantage G_pt G'_pt = 0 ∧
      qromSuccProb G_corr = 1 ∧ qromSuccProb G_anti = 0 ∧ qromAdvantage G_corr G_anti = 1 ∧
      ¬ (qromAdvantage G_corr G_anti ≤
        2 * (1 : ℝ≥0) * NNReal.sqrt (qromJointExtractProb addStep μ_unif H (fun _ => ∅) id A)) ∧
      ¬ (qromAdvantage G_corr G_anti ≤
        2 * NNReal.sqrt ((1 : ℝ≥0) * qromJointFindProb addStep μ_unif H (fun _ => ∅) id A)) := by
  intro A acc G G' H μ_pt μ_unif hinit_pt hinit_unif G_pt G'_pt G_corr G_anti
  have hne_out : G false () ≠ G' false () := by decide
  have hsupp : qromAdvantage G_pt G'_pt = 0 :=
    qromAdvantage_jointQrom_eq_zero_of_support addStep μ_pt id A acc hinit_pt fun b hb _ => by
      have hbt : b = true := by simpa only [μ_pt, PMF.support_pure, Set.mem_singleton_iff] using hb
      subst hbt
      rfl
  have hcorr : qromSuccProb G_corr = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_jointQromGame]
    have hpt (b : Bool) : measureProb ((A b).run addStep (G b)) (acc b) = 1 := by
      have hrun := distinguishConstAlg_run (G b)
      rw [show (A b).run addStep (G b) = ket ((), G b (), ()) from hrun, measureProb_ket]
      cases b <;> simp [acc, G]
    simp_rw [id_eq, hpt, Cslib.Probability.PMF.sum_toReal_mul_const, NNReal.coe_one]
  have hanti : qromSuccProb G_anti = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_jointQromGame]
    have hpt (b : Bool) : measureProb ((A b).run addStep (H b)) (acc b) = 0 := by
      have hrun := distinguishConstAlg_run (H b)
      rw [show (A b).run addStep (H b) = ket ((), H b (), ()) from hrun, measureProb_ket]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      cases b <;> simp [acc, H, h01, h01.symm]
    simp only [id_eq, hpt, mul_zero, sum_const_zero, NNReal.coe_zero]
  have hadv : qromAdvantage G_corr G_anti = 1 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hcorr, hanti]
    norm_num
  have hex0 : qromJointExtractProb addStep μ_unif H (fun _ => ∅) id A = 0 := by
    apply NNReal.coe_injective
    simp only [coe_qromJointExtractProb, extractProb, A, distinguishConstAlg, one_ne_zero,
      ↓reduceIte, Nat.cast_one, inv_one, range_one, norm_sq_setQueryProj,
      sum_empty, mul_zero, sum_const_zero, NNReal.coe_zero]
  have hfind0 : qromJointFindProb addStep μ_unif H (fun _ => ∅) id A = 0 := by
    apply NNReal.coe_injective
    simp only [coe_qromJointFindProb, semiClassicalFindProb, A, distinguishConstAlg, range_one,
      norm_sq_setQueryProj, sum_empty, mul_zero, sum_const_zero, NNReal.coe_zero]
  refine ⟨hne_out, hsupp, hcorr, hanti, hadv, ?_, ?_⟩
  · rw [hadv, hex0]
    simp only [NNReal.sqrt_zero, mul_zero]
    exact not_le_of_gt zero_lt_one
  · rw [hadv, hfind0]
    simp only [mul_zero, NNReal.sqrt_zero]
    exact not_le_of_gt zero_lt_one

/-! ### 5. Additional Constructor and Hop Coverage -/

-- `QromGame.ofGame` and `QromGame.fail` round-trip and advantage checks.
example :
    let g : Game := Cslib.Probability.PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩
    let G := QromGame.ofGame g
    qromSuccProb G = 1 / 4 ∧ G.toGame = g ∧ QromGame.ofGame G.toGame = G ∧
      qromSuccProb QromGame.fail = 0 ∧ QromGame.fail.toGame = PMF.pure false ∧
      qromAdvantage G QromGame.fail = 1 / 4 ∧ qromAdvantage QromGame.fail G = 1 / 4 ∧
      qromAdvantage G (QromGame.ofGame (PMF.pure true)) = 3 / 4 ∧
      (0 : ℝ≥0) < 1 / 4 ∧ (3 / 4 : ℝ≥0) < 1 := by
  intro g G
  have hG : qromSuccProb G = 1 / 4 := by
    apply NNReal.coe_injective
    simp only [G, qromSuccProb_ofGame, Game.succProbability, g, Cslib.Probability.PMF.coin_apply,
      ↓reduceIte, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    change (ENNReal.ofReal (1 / 4)).toReal = 1 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  have htrue : qromSuccProb (QromGame.ofGame (PMF.pure true)) = 1 := by
    simp only [qromSuccProb_ofGame, Game.succProbability, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]
  have hadv_true : qromAdvantage G (QromGame.ofGame (PMF.pure true)) = 3 / 4 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hG, htrue]
    norm_num
  exact ⟨hG, toGame_ofGame g, ofGame_toGame G, qromSuccProb_fail, toGame_fail,
    (qromAdvantage_fail_right G).trans hG, (qromAdvantage_fail_left G).trans hG,
    hadv_true, NNReal.coe_lt_coe.mp (by norm_num), NNReal.coe_lt_coe.mp (by norm_num)⟩

-- Exact state-pushforward (`qromAdvantage_stateQromGame_pushState`) and nontrivial linear-isometry
-- (`qromAdvantage_stateQromGame_isometry`) hops on subnormalized states (`qromSuccProb = 1/4`).
example :
    let f : Unit → Fin 2 := fun _ => 0
    let ψ : EuclideanSpace ℂ Unit := (((1 : ℝ) / 2 : ℝ) : ℂ) • ket ()
    have hψ : ‖ψ‖ ≤ 1 := by
      rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    let U : EuclideanSpace ℂ (ZMod 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 2) :=
      (addStep (1 : ZMod 2)).toLinearIsometry
    let φ : EuclideanSpace ℂ (ZMod 2) := (((1 : ℝ) / 2 : ℝ) : ℂ) • ket (0 : ZMod 2)
    have hφ : ‖φ‖ ≤ 1 := by
      rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    qromAdvantage
        (stateQromGame (pushState f ψ)
          ((norm_pushState (fun _ _ _ => rfl) ψ).le.trans hψ) (univ.filter (· = (0 : Fin 2))))
        (stateQromGame ψ hψ (univ.filter fun a => f a = (0 : Fin 2))) = 0 ∧
      qromAdvantage
        (stateQromGame (U φ) ((U.norm_map φ).le.trans hφ) (univ.filter (· = (1 : ZMod 2))))
        (stateQromGame φ hφ (univ.filter (· = (0 : ZMod 2)))) = 0 ∧
      qromSuccProb (stateQromGame φ hφ (univ.filter (· = (0 : ZMod 2)))) = 1 / 4 := by
  intro f ψ hψ U φ hφ
  have hpush := qromAdvantage_stateQromGame_pushState (f := f) (fun _ _ _ => rfl) ψ hψ
    (· = (0 : Fin 2))
  have hcomm : projOutcomes (· = (1 : ZMod 2)) (U φ) = U (projOutcomes (· = (0 : ZMod 2)) φ) := by
    ext y
    have hy : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    simp only [U, LinearIsometryEquiv.coe_toLinearIsometry, projOutcomes_apply, addStep_apply]
    rcases hy y with rfl | rfl
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [h01]
    · simp
  have hiso := qromAdvantage_stateQromGame_isometry U φ hφ (· = (0 : ZMod 2)) (· = (1 : ZMod 2))
    hcomm
  have hprob : qromSuccProb (stateQromGame φ hφ (univ.filter (· = (0 : ZMod 2)))) = 1 / 4 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_stateQromGame, show (univ.filter (· = (0 : ZMod 2))) = {0} from by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]]
    rw [measureProb_smul, measureProb_ket]
    simp only [mem_singleton, ↓reduceIte, mul_one, Complex.norm_real, Real.norm_eq_abs,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  exact ⟨hpush, hiso, hprob⟩

-- `stdOracleGame`, `qromSuccProb_uniformRO_eq_stdOracle`,
-- `qromAdvantage_uniformRO_stdOracle_eq_zero`, plus negative distinguisher witness vs fixed oracle.
example :
    let hinit : ‖distinguishConstAlg.init‖ ≤ 1 := (norm_ket _).le
    let E : (Unit × ZMod 2 × Unit) → (Unit → ZMod 2) → Prop := fun p _ => p.2.1 = 1
    let G_unif := uniformROGameAt addStep distinguishConstAlg hinit 1 fun H =>
      univ.filter fun a => E a H
    let G_std := stdOracleGame distinguishConstAlg hinit 1 E
    let G_zero := fixedOracleGame addStep distinguishConstAlg hinit (fun _ => (0 : ZMod 2))
      {((), (1 : ZMod 2), ())}
    qromSuccProb G_unif = qromSuccProb G_std ∧ qromAdvantage G_unif G_std = 0 ∧
      qromSuccProb G_std = 1 / 2 ∧ 0 < qromSuccProb G_std ∧ qromSuccProb G_std < 1 ∧
      qromAdvantage G_std G_zero = 1 / 2 ∧ ¬ (qromAdvantage G_std G_zero = 0) := by
  intro hinit E G_unif G_std G_zero
  have heq := qromSuccProb_uniformRO_eq_stdOracle distinguishConstAlg hinit 1 E
  have hzero_hop := qromAdvantage_uniformRO_stdOracle_eq_zero distinguishConstAlg hinit 1 E
  have hfilter : (univ.filter fun a : Unit × ZMod 2 × Unit => E a (fun _ => 0)) =
      {((), (1 : ZMod 2), ())} := by
    ext ⟨u, y, v⟩
    simp only [E, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, and_true]
  have hstd : qromSuccProb G_std = 1 / 2 := by
    rw [← heq]
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_uniformROGameAt]
    have hpt (H : Unit → ZMod 2) :
        measureProb (distinguishConstAlg.runAt addStep H 1) (univ.filter fun a => E a H) =
          if H () = 1 then (1 : ℝ) else 0 := by
      have hf : (univ.filter fun a : Unit × ZMod 2 × Unit => E a H) =
          {((), (1 : ZMod 2), ())} := hfilter
      rw [hf]
      exact distinguishConstAlg_measureProb H
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    have hsum : (∑ H : Unit → ZMod 2, if H () = 1 then (1 : ℝ) else 0) = 1 := by
      rw [sum_eq_single (fun _ => (1 : ZMod 2))
        (fun H _ hH => by
          have hne : H () ≠ 1 := fun h => hH (funext fun u => by cases u; exact h)
          simp only [hne, ↓reduceIte])
        (fun h => absurd (mem_univ _) h)]
      simp only [↓reduceIte]
    rw [hsum]
    simp only [Fintype.card_fun, Fintype.card_unique, pow_one, ZMod.card, Nat.cast_ofNat,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hG0 : qromSuccProb G_zero = 0 := by
    apply NNReal.coe_injective
    rw [coe_qromSuccProb_fixedOracleGame, distinguishConstAlg_measureProb]
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, NNReal.coe_zero]
  have hadv : qromAdvantage G_std G_zero = 1 / 2 := by
    apply NNReal.coe_injective
    rw [coe_qromAdvantage, hstd, hG0]
    norm_num
  exact ⟨heq, hzero_hop, hstd, hstd ▸ NNReal.coe_lt_coe.mp (by norm_num),
    hstd ▸ NNReal.coe_lt_coe.mp (by norm_num), hadv,
    by rw [hadv]; exact ne_of_gt (NNReal.coe_lt_coe.mp (by norm_num))⟩

-- Outer square-root O2H hops (`qromSqrtDist_o2h_standard`,
-- `qromSqrtDist_o2h_semiclassical_standard`) and real-valued probabilistic semi-classical O2H
-- (`coe_qromAdvantage_o2h_semiclassical_standard`) on `unif64Alg`.
example :
    let hinit : ‖unif64Alg.init‖ ≤ 1 := norm_unif64Init.le
    let acc : Finset (Fin 64 × ZMod 2 × Unit) := {((0 : Fin 64), (1 : ZMod 2), ())}
    let μ : PMF (Fin 64 → ZMod 2) := PMF.uniformOfFintype (Fin 64 → ZMod 2)
    let G₁ := randOracleGame addStep unif64Alg hinit μ id acc
    let G₂ := randOracleGame addStep unif64Alg hinit μ (fun H => Function.update H 0 0) acc
    nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) ≤
        2 * (1 : ℝ≥0) * NNReal.sqrt (qromJointExtractProb addStep μ
          (fun H => Function.update H 0 0) (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg)) ∧
      nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) ≤
        2 * NNReal.sqrt ((1 : ℝ≥0) * qromJointFindProb addStep μ
          (fun H => Function.update H 0 0) (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg)) ∧
      nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) ≤ 1 / 4 ∧
      (qromAdvantage G₁ G₂ : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ≥0) < 1 ∧
      0 < nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) := by
  intro hinit acc μ G₁ G₂
  have hagree : ∀ H ∈ μ.support, ∀ i ∉ ({0} : Finset (Fin 64)),
      id H i = Function.update H 0 0 i := fun H _ i hi =>
    (Function.update_of_ne (by simpa only [mem_singleton] using hi) 0 H).symm
  have hsqrt_std := qromSqrtDist_o2h_standard addStep μ id (fun H => Function.update H 0 0)
    (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg) (fun _ => acc) 1
    (fun _ _ => le_rfl) (fun _ _ => hinit) hagree
  have hsqrt_sc := qromSqrtDist_o2h_semiclassical_standard addStep μ id
    (fun H => Function.update H 0 0) (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg)
    (fun _ => acc) 1 (fun _ _ => le_rfl) (fun _ _ => hinit) hagree
  have hsqrt_qtr :
      nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) ≤ 1 / 4 := by
    simpa only [unif64Alg_jointExtract_eq, Nat.cast_one, mul_one,
      two_mul_sqrt_inv64] using hsqrt_std
  have hcoe_sc : (qromAdvantage G₁ G₂ : ℝ) ≤ 1 / 4 := by
    have h := coe_qromAdvantage_o2h_semiclassical_standard addStep μ id
      (fun H => Function.update H 0 0) (fun _ => {0}) (fun _ => ()) (fun _ => unif64Alg)
      (fun _ => acc) 1 (fun _ _ => le_rfl) (fun _ _ => hinit) hagree
    rw [unif64Alg_jointFind_eq] at h
    refine h.trans (le_of_eq ?_)
    simp only [Nat.cast_one, one_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num [sqrt_sixtyfour_real]
  have hG₁ : qromSuccProb G₁ = 1 / 128 :=
    (qromSuccProb_uniformRO_eq_randOracle addStep unif64Alg hinit acc).symm.trans
      (unif64Alg_uniformRO_succProb hinit)
  have hG₂ : qromSuccProb G₂ = 0 :=
    unif64Alg_zero0_succProb hinit μ _ fun H => Function.update_self (0 : Fin 64) 0 H
  have hpos : 0 < nnDist (NNReal.sqrt (qromSuccProb G₁)) (NNReal.sqrt (qromSuccProb G₂)) := by
    rw [hG₁, hG₂, NNReal.sqrt_zero, ← NNReal.coe_lt_coe, coe_nnDist, NNReal.dist_eq,
      NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_sqrt]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by simpa only [Nat.cast_one] using hsqrt_std,
    by simpa only [Nat.cast_one] using hsqrt_sc, hsqrt_qtr, hcoe_sc,
    NNReal.coe_lt_coe.mp (by norm_num), hpos⟩

end CslibFrontierTests.Crypto.QROMGamePlaying
