/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and boundary witnesses for the LWE decode-then-extract fuzzy extractor

This module lifts the family reductions `LWEFamily.keyReduction` and `LWEFamily.uniformReduction`
from `CslibFrontier/Crypto/Computational/FuzzyExtractor/DecodeThenExtract/Security.lean` into
resource-indexed `Game.IndistinguishableWithin` bounds over `ZMod (2 ^ w κ)`, connects them to
asymptotic `ComputationallySecure`, and provides matching uniform-source and zero-entropy
boundary results for `lweFuzzyExtractor`.

## Main results

* `Cslib.Crypto.FuzzyExtractor.prob_uniform_matrix_mulVec_eq_le`: uniform-matrix linear equation
  collision upper bound `((2 : ℝ≥0∞) ^ m)⁻¹` for any nonzero vector `v ≠ 0`.
* `Cslib.Crypto.FuzzyExtractor.lweFamily_indistinguishableWithin_of_lwe`: conditional `#5285` /
  `#11120` concrete transfer step lifting a `Game.IndistinguishableWithin` decisional-LWE bound
  over `LWE.Distinguisher l m w` into a `2 * εLWE` bound for `lweFuzzyExtractor` at modulus
  `2 ^ w κ`.
* `Cslib.Crypto.FuzzyExtractor.computationallySecure_lweFuzzyExtractor_of_indistinguishableWithin`:
  concrete-to-asymptotic PPT bridge deriving `ComputationallySecure` from polynomial-schedule
  `Game.IndistinguishableWithin` LWE bounds via `LWEFamily.isPPT_keyReduction` and
  `LWEFamily.isPPT_uniformReduction`.
* `Cslib.Crypto.FuzzyExtractor.realDistribution_lweFuzzyExtractor_uniform`,
  `Cslib.Crypto.FuzzyExtractor.lweFuzzyExtractor_indistinguishableWithin_uniform`: exact zero
  advantage of `lweFuzzyExtractor` on the uniform source `PMF.uniformOfFintype (Fin m → ZMod q)`.
* `Cslib.Crypto.FuzzyExtractor.zeroResidualDistinguisher`,
  `Cslib.Crypto.FuzzyExtractor.not_lweFuzzyExtractor_indistinguishableWithin_zeroEntropy`,
  `Cslib.Crypto.FuzzyExtractor.zeroResidualWordDistinguisher`,
  `Cslib.Crypto.FuzzyExtractor.isPPT_zeroResidualWordDistinguisher`,
  `Cslib.Crypto.FuzzyExtractor.not_computationallySecure_lweFuzzyExtractor_zero_leftover`:
  concrete and PPT refutations at the zero-entropy source (`PMF.pure w₀`) and zero leftover
  secret dimension (`l = 0`) boundaries.
-/

@[expose] public section

namespace Cslib.Crypto.FuzzyExtractor

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Shared matrix collision probability bound over uniform matrices -/

section MatrixCollision

private lemma card_row_dotProduct_eq_le {n q : ℕ} [NeZero q]
    {v : Fin n → ZMod q} (hv : v ≠ 0) (c : ZMod q) :
    2 * (Finset.univ.filter fun row : Fin n → ZMod q => row ⬝ᵥ v = c).card ≤
      Fintype.card (Fin n → ZMod q) := by
  have hj₀ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j₀, hj₀⟩ := hj₀
  let s := Finset.univ.filter fun row : Fin n → ZMod q => row ⬝ᵥ v = c
  let flip : (Fin n → ZMod q) → (Fin n → ZMod q) := fun row j =>
    if j = j₀ then row j + 1 else row j
  have hflip_inj : Function.Injective flip := fun r₁ r₂ hr => by
    ext j
    have hj := congrFun hr j
    by_cases h : j = j₀ <;> simpa [flip, h] using hj
  have hflip_dot (row : Fin n → ZMod q) : (flip row) ⬝ᵥ v = row ⬝ᵥ v + v j₀ := by
    have hsep : ∀ j : Fin n, (flip row j) * v j =
        row j * v j + if j = j₀ then v j₀ else 0 := fun j => by
      by_cases h : j = j₀ <;> simp [flip, h, add_mul]
    simp only [dotProduct, hsep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hdisj : Disjoint s (s.image flip) := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_image] at hr₂
    obtain ⟨r', hr', rfl⟩ := hr₂
    rw [Finset.mem_filter] at hr₁ hr'
    have heq : r' ⬝ᵥ v + v j₀ = r' ⬝ᵥ v := by rw [← hflip_dot, hr₁.2, hr'.2]
    exact hj₀ (by simpa using heq)
  have hcard : s.card + (s.image flip).card ≤ Fintype.card (Fin n → ZMod q) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [Finset.card_image_of_injective s hflip_inj, ← two_mul] at hcard
  exact hcard

/-- Over a uniform matrix `A : Matrix (Fin m) (Fin n) (ZMod q)` with a nonzero column-vector
`v ≠ 0`, `A *ᵥ v = b` holds with probability at most `((2 : ℝ≥0∞) ^ m)⁻¹` for any target `b`. -/
theorem prob_uniform_matrix_mulVec_eq_le {m n q : ℕ} [NeZero q]
    {v : Fin n → ZMod q} (hv : v ≠ 0) (b : Fin m → ZMod q) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        PMF.pure (decide (A.mulVec v = b))) true ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  classical
  let sA := Finset.univ.filter fun A : _root_.Matrix (Fin m) (Fin n) (ZMod q) => A.mulVec v = b
  let rowSet (i : Fin m) := Finset.univ.filter fun row : Fin n → ZMod q => row ⬝ᵥ v = b i
  let e : sA ≃ ∀ i : Fin m, rowSet i :=
    { toFun := fun A i => ⟨A.val i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [_root_.Matrix.mulVec] using congrFun (Finset.mem_filter.mp A.property).2 i⟩⟩
      invFun := fun f => ⟨fun i => (f i).val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, funext fun i => (Finset.mem_filter.mp (f i).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hprod : 2 ^ m * sA.card ≤ Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) := by
    have hcard_eq : sA.card = ∏ i : Fin m, (rowSet i).card := by
      rw [← Fintype.card_coe sA, Fintype.card_congr e, Fintype.card_pi]
      simp [Fintype.card_coe]
    have h2 : (2 : ℕ) ^ m = ∏ _i : Fin m, 2 := by simp
    have hrow : ∀ i ∈ Finset.univ, 2 * (rowSet i).card ≤ Fintype.card (Fin n → ZMod q) :=
      fun i _ => card_row_dotProduct_eq_le hv (b i)
    have hmul : 2 ^ m * sA.card = ∏ i : Fin m, (2 * (rowSet i).card) := by
      rw [hcard_eq, h2, ← Finset.prod_mul_distrib]
    have hmat : Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) =
        ∏ _i : Fin m, Fintype.card (Fin n → ZMod q) := by
      change Fintype.card (Fin m → (Fin n → ZMod q)) = _
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    rw [hmul, hmat]
    exact Finset.prod_le_prod fun i hi => hrow i hi
  have hbind : ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      PMF.pure (decide (A.mulVec v = b))) true =
      (sA.card : ℝ≥0∞) * (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    calc ∑ A : _root_.Matrix (Fin m) (Fin n) (ZMod q), (PMF.pure (decide (A.mulVec v = b))) true
        = ∑ _A ∈ sA, (1 : ℝ≥0∞) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases h : A.mulVec v = b <;> simp [h]
      _ = (sA.card : ℝ≥0∞) := by simp
  rw [hbind]
  have hposMat : 0 < Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) := by
    have := NeZero.pos q
    exact Fintype.card_pos
  have hne0 : (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hposMat)
  rw [ENNReal.mul_inv_le_iff hne0 (ENNReal.natCast_ne_top _)]
  have hnat : ((2 ^ m * sA.card : ℕ) : ℝ≥0∞) ≤
      (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞) := Nat.cast_le.mpr hprod
  have hle_div : (sA.card : ℝ≥0∞) ≤
      (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) := by
    have h2ne0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne0) (Or.inl h2top)]
    simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hnat
  simpa [div_eq_mul_inv, mul_comm] using hle_div

end MatrixCollision

/-! ### Conditional concrete reduction step and PPT bridge for `LWEFamily` -/

section ConcreteLWEFamily

/-- Conditional concrete reduction step helper (`#5285` / `#11120` finite-transfer scope): lifts
a caller-supplied concrete `Game.IndistinguishableWithin` bound on `LWE.Distinguisher l m w` at
modulus `2 ^ w κ` into a concrete `2 * εLWE` bound for the `LWEFamily` fuzzy extractor via
`LWEFamily.keyReduction` and `LWEFamily.uniformReduction`.

This helper transfers the per-parameter advantage inequality only and does not certify uniform PPT
bounds (`computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors` and
`computationallySecure_lweFuzzyExtractor_of_indistinguishableWithin`). -/
theorem lweFamily_indistinguishableWithin_of_lwe
    {m k l w : ℕ → ℕ} {Resource : Type*}
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : ∀ κ, PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (Within : ℕ → Resource → LWEFamily.Distinguisher m k l w → Prop)
    {LWEWithin : ℕ → Resource → LWE.Distinguisher l m w → Prop}
    (mapRes : ℕ → Resource → Resource)
    {εLWE : ℕ → Resource → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun A κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (A κ))
      (fun A κ => LWE.randomGame (A κ)) LWEWithin εLWE)
    (hMap : ∀ κ r D, Within κ r D →
      LWEWithin κ (mapRes κ r) (LWEFamily.keyReduction D) ∧
        LWEWithin κ (mapRes κ r) (LWEFamily.uniformReduction D)) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
        (source κ) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
        (source κ) (D κ))
      Within (fun κ r => 2 * εLWE κ (mapRes κ r)) := by
  intro κ r D hW
  obtain ⟨hKey, hUni⟩ := hMap κ r D hW
  have h1 := hLWE κ (mapRes κ r) (LWEFamily.keyReduction D) hKey
  have h2 := hLWE κ (mapRes κ r) (LWEFamily.uniformReduction D) hUni
  have hle := securityAdvantage_lweFuzzyExtractor_le (decode κ) (source κ) (D κ)
  change Game.advantage ((lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
    (source κ) (D κ)) ((lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
    (source κ) (D κ)) ≤ 2 * εLWE κ (mapRes κ r)
  simpa only [FuzzyExtractor.securityAdvantage, two_mul, LWE.advantage, LWEFamily.keyReduction,
    LWEFamily.uniformReduction] using hle.trans (add_le_add h1 h2)

/-- Concrete-to-asymptotic PPT bridge for `lweFuzzyExtractor`: if every source in `sources`
admits a concrete `Game.IndistinguishableWithin` decisional-LWE bound over a resource predicate
`LWEWithin` that captures `LWE.Distinguisher.IsPPT` along `PolyResource` schedules with negligible
error `εLWE`, then `lweFuzzyExtractor` is `ComputationallySecure` against
`LWEFamily.Distinguisher.IsPPT`, via `LWEFamily.isPPT_keyReduction` and
`LWEFamily.isPPT_uniformReduction`. -/
theorem computationallySecure_lweFuzzyExtractor_of_indistinguishableWithin
    {m k l w : ℕ → ℕ} {Resource : Type*}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    {sources : Set (∀ κ, PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    (PolyResource : (ℕ → Resource) → Prop)
    (LWEWithin : ℕ → Resource → LWE.Distinguisher l m w → Prop)
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (A κ))
      (fun A κ => LWE.randomGame (A κ)) LWEWithin εLWE)
    (hsched : ∀ A : LWE.Distinguisher l m w, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, LWEWithin κ (r κ) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => εLWE κ (r κ))) :
    ComputationallySecure
      (fun κ => lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
      sources LWEFamily.Distinguisher.IsPPT :=
  computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors hm hk hl hw decode
    fun source hsource => (hLWE source hsource).indistinguishable PolyResource hsched hneg

end ConcreteLWEFamily

/-! ### Uniform-source boundary (`advantage = 0`) -/

section UniformBoundary

private theorem uniform_bind_offset_fe {m n q : ℕ} [NeZero q] {α : Type}
    (G : _root_.Matrix (Fin m) (Fin n) (ZMod q) → (Fin n → ZMod q) →
      (Fin m → ZMod q) → PMF α) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun w =>
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s => G A s (A.mulVec s + w)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
          (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c => G A s c := by
  rw [PMF.bind_comm]
  congr 1 with A : 1
  rw [PMF.bind_comm]
  congr 1 with s : 1
  exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (A.mulVec s)) (G A s)

/-- On the uniform source `PMF.uniformOfFintype (Fin m → ZMod q)`, `A s + w` masks `w` and leaves
`s` uniform and independent of `(A, A s + w)`, so `realDistribution` equals `idealDistribution`. -/
theorem realDistribution_lweFuzzyExtractor_uniform (m k l q : ℕ) [NeZero q]
    (decode : _root_.Matrix (Fin m) (Fin (k + l)) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin (k + l) → ZMod q))) :
    (lweFuzzyExtractor m k l q decode).realDistribution
        (PMF.uniformOfFintype (Fin m → ZMod q)) =
      (lweFuzzyExtractor m k l q decode).idealDistribution
        (PMF.uniformOfFintype (Fin m → ZMod q)) := by
  simp only [FuzzyExtractor.realDistribution, FuzzyExtractor.idealDistribution, lweFuzzyExtractor,
    decodeThenExtract, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Probability.PMF.uniformOfFintype_unit,
    PMF.pure_bind, PMF.bind_bind]
  rw [uniform_bind_offset_fe fun A s c =>
    PMF.pure (fun i => s (Fin.castAdd l i), DecodeHelper.mk A c ())]
  symm
  rw [uniform_bind_offset_fe fun A _ c =>
    (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun u => PMF.pure (u, DecodeHelper.mk A c ())]
  congr 1 with A : 1
  rw [PMF.bind_const]
  symm
  rw [← Probability.PMF.uniformOfFintype_bind_bind_equiv (Fin.appendEquiv k l)]
  conv_rhs => rw [PMF.bind_comm]
  congr 1 with s₁ : 1
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left]
  rw [PMF.bind_const]

/-- Concrete `0`-error security of `lweFuzzyExtractor` on the uniform source over any resource
class `Within`. -/
theorem lweFuzzyExtractor_indistinguishableWithin_uniform
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → ZMod (q κ)) → DecodeHelper (m κ) (k κ + l κ) (q κ) Unit → Experiment) →
      Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).realGame
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      Within (fun _ _ => 0) := fun κ _ D _ =>
  le_of_eq (securityAdvantage_eq_zero_of_realDistribution_eq
    (realDistribution_lweFuzzyExtractor_uniform (m κ) (k κ) (l κ) (q κ) (decode κ)) (D κ))

end UniformBoundary

/-! ### Zero-entropy and zero-leftover-dimension concrete and PPT refutations -/

section ZeroEntropyBreak

/-- Linear-consistency distinguisher for zero-entropy deterministic sources `w₀`: checks whether
there exists a residual secret `x₂ : Fin (l κ) → ZMod (q κ)` completing `r` to a preimage
`A *ᵥ (Fin.append r x₂) + w₀ κ = c`. -/
noncomputable def zeroResidualDistinguisher (m k l q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ)) :
    ∀ κ, (Fin (k κ) → ZMod (q κ)) → DecodeHelper (m κ) (k κ + l κ) (q κ) Unit → Experiment :=
  fun κ r p =>
    pure (decide (∃ x₂ : Fin (l κ) → ZMod (q κ),
      p.matrix.mulVec (Fin.append r x₂) + w₀ κ = p.cipher))

/-- On the deterministic source `PMF.pure (w₀ κ)`, `zeroResidualDistinguisher` always outputs
`true` in the real game, for every decoder and parameters. -/
theorem realGame_zeroResidualDistinguisher_eq_pure_true
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).realGame (PMF.pure (w₀ κ))
      (zeroResidualDistinguisher m k l q w₀ κ) = PMF.pure true := by
  simp only [FuzzyExtractor.realGame, Game.withSetup, FuzzyExtractor.realExperiment,
    lweFuzzyExtractor, decodeThenExtract, zeroResidualDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, Probability.PMF.uniformOfFintype_unit,
    PMF.pure_bind, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun A _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
    (PMF.bind_const _ _)
  have hex : ∃ x₂ : Fin (l κ) → ZMod (q κ),
      Fin.append (fun i => s (Fin.castAdd (l κ) i)) x₂ = s := by
    refine ⟨fun j => s (Fin.natAdd (k κ) j), ?_⟩
    ext idx
    refine Fin.addCases (fun i => by simp) (fun j => by simp) idx
  obtain ⟨x₂, hx₂⟩ := hex
  have hwit : A.mulVec (Fin.append (fun i => s (Fin.castAdd (l κ) i)) x₂) = A.mulVec s := by
    rw [hx₂]
  exact congrArg PMF.pure (decide_eq_true ⟨x₂, by rw [hwit]⟩)

/-- Union bound for a Boolean predicate `f` implied pointwise by an existential over a finite
index type `β`, summed against a `PMF` over a finite domain `α`. -/
theorem sum_exists_eq_true_bind_le {α β : Type*} [Finite α] [Fintype β]
    (μ : PMF α) (P : α → β → Bool) (f : α → Bool)
    (hf : ∀ a, f a = true → ∃ b, P a b = true) :
    (μ.bind fun a => PMF.pure (f a)) true ≤
      ∑ b : β, (μ.bind fun a => PMF.pure (P a b)) true := by
  let _ := Fintype.ofFinite α
  have hpoint (a : α) :
      μ a * (PMF.pure (f a)) true ≤ ∑ b : β, μ a * (PMF.pure (P a b)) true := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases h : f a = true
    · obtain ⟨b₀, hb₀⟩ := hf a h
      calc (PMF.pure (f a)) true = 1 := by simp [h]
        _ = (PMF.pure (P a b₀)) true := by simp [hb₀]
        _ ≤ ∑ b : β, (PMF.pure (P a b)) true :=
            Finset.single_le_sum (f := fun b => (PMF.pure (P a b)) true)
              (fun _ _ => zero_le) (Finset.mem_univ b₀)
    · simp [h]
  simp only [PMF.bind_apply, tsum_fintype]
  calc ∑ a : α, μ a * (PMF.pure (f a)) true
      ≤ ∑ a : α, ∑ b : β, μ a * (PMF.pure (P a b)) true :=
        Finset.sum_le_sum fun a _ => hpoint a
    _ = ∑ b : β, ∑ a : α, μ a * (PMF.pure (P a b)) true := Finset.sum_comm

private theorem idealGame_zeroResidual_le_sum_sub {m k l q : ℕ} [NeZero q] (w₀ : Fin m → ZMod q)
    (s : Fin (k + l) → ZMod q) (u : Fin k → ZMod q) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
      PMF.pure (decide (∃ x₂ : Fin l → ZMod q,
        A.mulVec (Fin.append u x₂) + w₀ = A.mulVec s + w₀))) true ≤
      ∑ x₂ : Fin l → ZMod q, ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l))
        (ZMod q))).bind fun A => PMF.pure (decide (A.mulVec (Fin.append
        (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true := by
  refine sum_exists_eq_true_bind_le _ _ _ fun A h => ?_
  rw [decide_eq_true_eq] at h
  obtain ⟨x₂, hx₂⟩ := h
  refine ⟨x₂, decide_eq_true ?_⟩
  have hs : s = Fin.append (fun i => s (Fin.castAdd l i)) (fun j => s (Fin.natAdd k j)) := by
    ext idx
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) idx
  have hdiff : Fin.append (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j)) =
      Fin.append u x₂ - Fin.append (fun i => s (Fin.castAdd l i))
        (fun j => s (Fin.natAdd k j)) := by
    ext idx
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) idx
  rw [add_left_inj, hs] at hx₂
  rw [hdiff, _root_.Matrix.mulVec_sub, sub_eq_zero, hx₂]

private theorem idealGame_zeroResidual_fixed_s
    {m k l q : ℕ} [NeZero q] (w₀ : Fin m → ZMod q)
    (s : Fin (k + l) → ZMod q)
    (u : Fin k → ZMod q) (hne : u ≠ fun i => s (Fin.castAdd l i)) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
      PMF.pure (decide (∃ x₂ : Fin l → ZMod q,
        A.mulVec (Fin.append u x₂) + w₀ = A.mulVec s + w₀))) true ≤
      (q : ℝ≥0∞) ^ l * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have hstep (x₂ : Fin l → ZMod q) :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
        PMF.pure (decide (A.mulVec (Fin.append (u - fun i => s (Fin.castAdd l i))
          (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true ≤
        ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    refine prob_uniform_matrix_mulVec_eq_le (q := q) ?_ 0
    intro hzero
    exact hne (funext fun i => by simpa [sub_eq_zero] using congrFun hzero (Fin.castAdd l i))
  have hsum :
      (∑ x₂ : Fin l → ZMod q, ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l))
        (ZMod q))).bind fun A => PMF.pure (decide (A.mulVec (Fin.append
        (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true) ≤
        (q : ℝ≥0∞) ^ l * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    refine (Finset.sum_le_sum fun x₂ _ => hstep x₂).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow]
  exact (idealGame_zeroResidual_le_sum_sub w₀ s u).trans hsum

/-- In the ideal game on `PMF.pure (w₀ κ)`, `zeroResidualDistinguisher` outputs `true` with
probability at most `((q κ : ℝ≥0) ^ k κ)⁻¹ + (q κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹`. -/
theorem idealGame_zeroResidualDistinguisher_le
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    Game.succProbability
      ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame (PMF.pure (w₀ κ))
        (zeroResidualDistinguisher m k l q w₀ κ)) ≤
      ((q κ : ℝ≥0) ^ k κ)⁻¹ + (q κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹ := by
  classical
  have hqpos : (0 : ℝ≥0∞) < q κ := Nat.cast_pos.mpr (NeZero.pos (q κ))
  have hne0 : (q κ : ℝ≥0∞) ^ k κ ≠ 0 := pow_ne_zero _ (ne_of_gt hqpos)
  have hcoe : ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
      (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) true ≤
      ((q κ : ℝ≥0∞) ^ k κ)⁻¹ + (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ := by
    simp only [FuzzyExtractor.idealGame, Game.withSetup, FuzzyExtractor.idealExperiment,
      lweFuzzyExtractor, decodeThenExtract, zeroResidualDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, Probability.PMF.uniformOfFintype_unit,
      PMF.pure_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun s _ => ?_
    rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
    let s₁ : Fin (k κ) → ZMod (q κ) := fun i => s (Fin.castAdd (l κ) i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)]
    refine add_le_add ?_ ?_
    · calc (PMF.uniformOfFintype (Fin (k κ) → ZMod (q κ))) s₁ * _
          ≤ (PMF.uniformOfFintype (Fin (k κ) → ZMod (q κ))) s₁ * 1 :=
            mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = ((q κ : ℝ≥0∞) ^ k κ)⁻¹ := by simp [PMF.uniformOfFintype_apply, ZMod.card]
    · calc ∑ u ∈ Finset.univ.erase s₁,
            (PMF.uniformOfFintype (Fin (k κ) → ZMod (q κ))) u * _
          ≤ ∑ _u ∈ Finset.univ, ((q κ : ℝ≥0∞) ^ k κ)⁻¹ *
              ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) := by
            refine (Finset.sum_le_sum fun u hu => ?_).trans
              (Finset.sum_le_sum_of_subset (Finset.erase_subset s₁ Finset.univ))
            have hne : u ≠ s₁ := (Finset.mem_erase.mp hu).1
            simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
              Nat.cast_pow]
            exact mul_le_mul_of_nonneg_left
              (idealGame_zeroResidual_fixed_s (w₀ κ) s u hne) zero_le
        _ = (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ := by
            have hnetop : (q κ : ℝ≥0∞) ^ k κ ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
            simp [Finset.sum_const, ZMod.card, ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop]
  have htop1 : ((q κ : ℝ≥0∞) ^ k κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne0
  have htop2 : (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
  refine (ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) hcoe).trans_eq ?_
  rw [ENNReal.toNNReal_add htop1 htop2]
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat]

/-- Unconditional concrete refutation at the zero-entropy boundary: for any resource class
`Within` admitting `zeroResidualDistinguisher m k l q w₀` at `(κ, r)`, `lweFuzzyExtractor`
fails `Game.IndistinguishableWithin` on source `PMF.pure (w₀ κ)` whenever
`ε κ r < 1 - (q κ ^ k κ)⁻¹ - q κ ^ l κ / 2 ^ m κ`. -/
theorem not_lweFuzzyExtractor_indistinguishableWithin_zeroEntropy
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → ZMod (q κ)) → DecodeHelper (m κ) (k κ + l κ) (q κ) Unit → Experiment) →
      Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hD : Within κ r (zeroResidualDistinguisher m k l q w₀))
    (hlt : (ε κ r : ℝ) <
      1 - ((q κ : ℝ) ^ k κ)⁻¹ - (q κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun D i => (lweFuzzyExtractor (m i) (k i) (l i) (q i) (decode i)).realGame
        (PMF.pure (w₀ i)) (D i))
      (fun D i => (lweFuzzyExtractor (m i) (k i) (l i) (q i) (decode i)).idealGame
        (PMF.pure (w₀ i)) (D i))
      Within ε := by
  intro h
  have hbound : (Game.advantage
      ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).realGame
        (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ))
      ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
        (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) : ℝ) ≤ ε κ r := by
    exact_mod_cast h κ r (zeroResidualDistinguisher m k l q w₀) hD
  have hreal : Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ)
      (decode κ)).realGame (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) = 1 := by
    rw [realGame_zeroResidualDistinguisher_eq_pure_true]
    simp [Game.succProbability]
  have hideal : (Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ)
      (decode κ)).idealGame (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) : ℝ) ≤
      ((q κ : ℝ) ^ k κ)⁻¹ + (q κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ := by
    exact_mod_cast idealGame_zeroResidualDistinguisher_le w₀ decode κ
  rw [Game.coe_advantage, hreal, NNReal.coe_one] at hbound
  have hge := le_abs_self (1 - (Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ)
    (decode κ)).idealGame (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) : ℝ))
  linarith

/-- Explicit linear-check `LWEFamily.Distinguisher` when leftover secret dimension `l = 0` and
`w₀ = 0`: tests whether `p.cipher = p.matrix.mulVec r`. -/
def zeroResidualWordDistinguisher (m k w : ℕ → ℕ) : LWEFamily.Distinguisher m k (fun _ => 0) w :=
  fun _ r p => pure (decide (p.cipher = p.matrix.mulVec r))

private def zeroResidualWordCheck (m k w : ℕ) (kword hword : List Bool) : Bool :=
  (List.range m).all fun i =>
    decide
      (((List.range k).map fun j =>
          Cslib.Matrix.binaryEntry (k + 1) w hword i (j + 1) *
            Cslib.Matrix.binaryEntry k w kword 0 j).sum % (2 ^ w) =
        Cslib.Matrix.binaryEntry (k + 1) w hword i 0)

private theorem listRange_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  have hmap : (List.range n).map f = List.ofFn fun j : Fin n => f j.val := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [hmap, List.sum_ofFn]

private theorem zeroResidualWordCheck_eq {m k w : ℕ → ℕ}
    (x : LWEFamily.Input m k (fun _ => 0) w) :
    zeroResidualWordCheck (m x.secParam) (k x.secParam) (w x.secParam)
        (LWEFamily.keyWord x.key) (LWEFamily.helperWord x.helper) =
      decide (x.helper.cipher = x.helper.matrix.mulVec x.key) := by
  obtain ⟨κ, r, ⟨A, c, ⟨⟩⟩⟩ := x
  have hc (i : Fin (m κ)) := LWE.binaryEntry_toBinary_augmentedMatrix_zero A c i
  have hA (i : Fin (m κ)) (j : Fin (k κ)) := LWE.binaryEntry_toBinary_augmentedMatrix_succ A c i j
  have hr (j : Fin (k κ)) :
      (Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j.val : ZMod (2 ^ w κ)) =
        r j := by
    simpa [LWEFamily.keyWord] using Cslib.Matrix.binaryEntry_toBinary
      (_root_.Matrix.of fun _ : Fin 1 => r) 0 j
  have hrow (i : Fin (m κ)) :
      (((List.range (k κ)).map fun j =>
          Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val (j + 1) *
            Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j).sum % (2 ^ w κ) =
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0) ↔
        c i = (A.mulVec r) i := by
    have hlt : Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0 < 2 ^ w κ :=
      Cslib.Matrix.binaryEntry_lt _ _ _ _ _
    have hcast : ((((List.range (k κ)).map fun j =>
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val (j + 1) *
          Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j).sum : ℕ) :
          ZMod (2 ^ w κ)) = (A.mulVec r) i := by
      rw [listRange_map_sum]
      simp only [_root_.Matrix.mulVec, dotProduct, LWEFamily.helperWord, Nat.cast_sum,
        Nat.cast_mul, hA, hr]
      rfl
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.natCast_eq_natCast_iff', hcast,
      show ((Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0 : ℕ) : ZMod (2 ^ w κ)) = c i from hc i,
      eq_comm]
  change zeroResidualWordCheck (m κ) (k κ) (w κ)
    (LWEFamily.keyWord r) (LWEFamily.helperWord ⟨A, c, ()⟩) = decide (c = A.mulVec r)
  by_cases hp : c = A.mulVec r
  · simp only [hp, decide_true, zeroResidualWordCheck, List.all_eq_true, decide_eq_true_eq,
      List.mem_range]
    intro i hi
    simpa [hp] using (hrow ⟨i, hi⟩).mpr (congrFun hp ⟨i, hi⟩)
  · simp only [hp, decide_false, Bool.eq_false_iff, ne_eq, zeroResidualWordCheck,
      List.all_eq_true, decide_eq_true_eq, List.mem_range, not_forall]
    have hex : ∃ i : Fin (m κ), c i ≠ (A.mulVec r) i := by
      by_contra h
      push Not at h
      exact hp (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i.val, i.isLt, fun h => hi ((hrow i).mp h)⟩

/-- `zeroResidualWordDistinguisher` is uniform strict PPT (`LWEFamily.Distinguisher.IsPPT`)
whenever `m, k, w` are computable in polynomial time in unary. -/
theorem isPPT_zeroResidualWordDistinguisher {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (zeroResidualWordDistinguisher m k w).IsPPT := by
  let encIn := encProd encUnary (encProd encBits encBits)
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hsum : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1) q.1.2.1 0 j).sum)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp (hk.comp (hκ.comp (ComputableInPolyTime.fst _ _)))) ?_)
    have hAent : ComputableInPolyTime
        (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ =>
          Cslib.Matrix.binaryEntry (k r.1.1.1 + 1) (w r.1.1.1) r.1.1.2.2 r.1.2 (r.2 + 1))
        (encProd (encProd encIn encUnary) encUnary) encNat := by
      refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
    have hrent : ComputableInPolyTime
        (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ =>
          Cslib.Matrix.binaryEntry (k r.1.1.1) (w r.1.1.1) r.1.1.2.1 0 r.2)
        (encProd (encProd encIn encUnary) encUnary) encNat := by
      refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
    exact ComputableInPolyTime.binary_mul' hAent hrent
  have hmod : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1) q.1.2.1 0 j).sum % (2 ^ w q.1.1))
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_mod' hsum
      (ComputableInPolyTime.binary_two_pow.comp (hw.comp (hκ.comp (ComputableInPolyTime.fst _ _))))
  have hcent : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 0)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        zeroResidualWordCheck (m p.1) (k p.1) (w p.1) p.2.1 p.2.2) encIn encBool := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (List.range (m p.1)).all fun i => decide _) encIn encBool
    exact ComputableInPolyTime.allWith (encP := encIn) (encA := encUnary)
      (ComputableInPolyTime.decide_eq' hmod hcent) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hm.comp hκ))
  have hwords : ComputableInPolyTime LWEFamily.Input.words
      (LWEFamily.encInput m k (fun _ => 0) w) encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hword := hdec.comp hwords
  refine hword.isPPTOn.congr fun x => ?_
  simp only [Function.comp_def, LWEFamily.Input.words, zeroResidualWordCheck_eq,
    zeroResidualWordDistinguisher]

/-- Auxiliary numerical bound: when `1 ≤ w`, `1 ≤ k`, and `2 ≤ m`, the zero-leftover ideal-game
collision error `((2 ^ w) ^ k)⁻¹ + (2 ^ m)⁻¹` is at most `3 / 4`. -/
theorem inv_two_pow_pow_add_inv_two_pow_le_three_fourths {w k m : ℕ}
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (((2 ^ w : ℕ) : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ m)⁻¹ ≤ 3 / 4 := by
  have h1 : (((2 ^ w : ℕ) : ℝ) ^ k)⁻¹ ≤ (1 / 2 : ℝ) := by
    have hpow : 2 ≤ (2 ^ w) ^ k :=
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) hw).trans
        (Nat.le_self_pow (Nat.ne_of_gt hk) _)
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact_mod_cast hpow)
  have h2 : ((2 : ℝ) ^ m)⁻¹ ≤ (1 / 4 : ℝ) := by
    have hm' : 4 ≤ 2 ^ m :=
      (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hm
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact_mod_cast hm')
  linarith

/-- Unconditional asymptotic PPT refutation at the zero-entropy, zero-leftover-dimension boundary:
for `l = fun _ => 0` and deterministic source `PMF.pure 0`, if `1 ≤ w κ`, `1 ≤ k κ`, and `2 ≤ m κ`
for every `κ`, `lweFuzzyExtractor` fails `ComputationallySecure` against
`LWEFamily.Distinguisher.IsPPT`. -/
theorem not_computationallySecure_lweFuzzyExtractor_zero_leftover
    {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hwpos : ∀ κ, 1 ≤ w κ) (hkpos : ∀ κ, 1 ≤ k κ) (hm2 : ∀ κ, 2 ≤ m κ)
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + 0) → ZMod (2 ^ w κ)))) :
    ¬ ComputationallySecure
      (fun κ => lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
      {fun _ => PMF.pure 0} LWEFamily.Distinguisher.IsPPT := by
  intro hsec
  have hneg := hsec (fun _ => PMF.pure 0) rfl (zeroResidualWordDistinguisher m k w)
    (isPPT_zeroResidualWordDistinguisher hm hk hw)
  have hmatch (κ : ℕ) :
      zeroResidualWordDistinguisher m k w κ =
        zeroResidualDistinguisher m k (fun _ => 0) (fun κ => 2 ^ w κ) (fun _ => 0) κ := by
    funext r p
    have heq : (p.cipher = p.matrix.mulVec r) ↔
        (∃ x₂ : Fin 0 → ZMod (2 ^ w κ), p.matrix.mulVec (Fin.append r x₂) + 0 = p.cipher) := by
      have h0 (x₂ : Fin 0 → ZMod (2 ^ w κ)) : Fin.append r x₂ = r := by
        ext idx
        exact Fin.addCases (fun i => Fin.append_left r x₂ i)
          (fun i => absurd i.isLt (Nat.not_lt_zero _)) idx
      simp only [add_zero]
      exact ⟨fun h => ⟨Fin.elim0, by rw [h0, h]⟩, fun ⟨x₂, h⟩ => by rw [← h0 x₂]; exact h.symm⟩
    simp only [zeroResidualWordDistinguisher, zeroResidualDistinguisher]
    exact congrArg pure (decide_eq_decide.mpr heq)
  have hge (κ : ℕ) : (1 / 4 : ℝ≥0) ≤
      (lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ)).securityAdvantage (PMF.pure 0)
        (zeroResidualWordDistinguisher m k w κ) := by
    have hreal : Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ)
        (decode κ)).realGame (PMF.pure 0) (zeroResidualWordDistinguisher m k w κ)) = 1 := by
      rw [hmatch κ, @realGame_zeroResidualDistinguisher_eq_pure_true
        m k (fun _ => 0) (fun κ => 2 ^ w κ) inferInstance (fun _ => 0) decode κ]
      simp [Game.succProbability]
    have hideal : (Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ)
        (decode κ)).idealGame (PMF.pure 0) (zeroResidualWordDistinguisher m k w κ)) : ℝ) ≤
        3 / 4 := by
      have hid := @idealGame_zeroResidualDistinguisher_le
        m k (fun _ => 0) (fun κ => 2 ^ w κ) inferInstance (fun _ => 0) decode κ
      rw [← hmatch κ] at hid
      have hidr : (Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ)
          (decode κ)).idealGame (PMF.pure 0) (zeroResidualWordDistinguisher m k w κ)) : ℝ) ≤
          (((2 ^ w κ : ℕ) : ℝ) ^ k κ)⁻¹ + ((2 : ℝ) ^ m κ)⁻¹ := by
        simpa using NNReal.coe_le_coe.mpr hid
      exact hidr.trans (inv_two_pow_pow_add_inv_two_pow_le_three_fourths
        (hwpos κ) (hkpos κ) (hm2 κ))
    rw [← NNReal.coe_le_coe, FuzzyExtractor.securityAdvantage, Game.coe_advantage, hreal,
      NNReal.coe_one]
    have hpos := le_abs_self (1 - (Game.succProbability ((lweFuzzyExtractor (m κ) (k κ) 0
      (2 ^ w κ) (decode κ)).idealGame (PMF.pure 0)
      (zeroResidualWordDistinguisher m k w κ)) : ℝ))
    norm_num at *
    linarith
  exact absurd (negligible_of_le hneg fun κ => hge κ)
    (not_negligible_const (by positivity : (1 / 4 : ℝ≥0) ≠ 0))

end ZeroEntropyBreak

end Cslib.Crypto.FuzzyExtractor
