/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
public import CslibFrontier.Crypto.Computational.SIS.Ell2.Concrete
public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork.Concrete
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.Card

/-!
# Concrete Instantiations and Boundary Refutations for Ajtai, `ℓ₂`-SIS, and `SelfTargetMSIS`

These tests exercise positive finite-width instances, halting `ComputesInTimeOn` / `IsPPTOn`
certificates, conditional step helpers over non-broken parameters, and unconditional boundary
refutations across `Ajtai.Concrete`, `Ell2.Concrete`, and `SelfTargetFork.Concrete`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteSisLatticeFalcon

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal

/-! ### Non-degenerate toy parameters and halting `Ajtai` certificates -/

/-- Positive non-compressing `SISParams` (`q = 5, n = 2, m = 4, β = 2`): `2^m = 16 < 25 = q^n`,
`β < q`, `√m = 2 ≤ β`, and `β < √m · q^{n/m} = 2√5`. -/
@[expose] def sisToyParams : SISParams where
  n _ := 2
  m _ := 4
  q _ := 5
  β _ := 2
  hq _ := inferInstance

private theorem const_withinFixedWordTime {q n m : ℕ} [NeZero q] (w : List Bool × List Bool) :
    ∃ t, WithinFixedWordTime q n m 0 t fun _ => pure w := by
  obtain ⟨t, _, _, _, hTS⟩ := (ComputableInPolyTime.const w :
    ComputableInPolyTime (fun _ : Matrix (Fin n) (Fin m) (ZMod q) => w)
      (sisEncMatrix q n m) (encProd encBits encBits))
  exact ⟨Finset.univ.sup fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      t ((sisEncMatrix q n m A).length),
    _, fun A => Finset.le_sup (f := fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      t ((sisEncMatrix q n m A).length)) (Finset.mem_univ A),
    hTS.computesInTimeOn⟩

/-- Constant `MultiTapeTM` finder outputs satisfy `WithinFixedWordTime` and lift via
`withinFixedSISTime_ajtaiFixedWordToSIS` into an explicit halting `WithinFixedSISTime` certificate.
-/
theorem constWordFinder_withinFixedSISTime :
    ∃ t, WithinFixedWordTime 5 2 4 0 t (fun _ => pure ([false, false, false, false], [])) ∧
      WithinFixedSISTime 5 2 4 0 (ajtaiFixedStepBound 4 t)
        (ajtaiFixedWordToSIS 4 fun _ => pure ([false, false, false, false], [])) := by
  obtain ⟨t, hw⟩ := const_withinFixedWordTime (q := 5) (n := 2) (m := 4)
    ([false, false, false, false], [])
  exact ⟨t, hw, withinFixedSISTime_ajtaiFixedWordToSIS 0 t hw⟩

/-- Parametric concrete Ajtai security derived from `WithinFixedSISTime` SIS hardness at
`q = 5, n = 2, m = 4, β = 2`. -/
theorem ajtaiToy_of_sisFixedTime {ε : ℕ → ℕ → ℝ≥0}
    (hSIS : Game.SuccWithin (sisFixedGame 5 2 4 2) (WithinFixedSISTime 5 2 4) ε) :
    Game.SuccWithin (ajtaiFixedWordGame 5 2 4) (WithinFixedWordTime 5 2 4)
      (fun κ t => ε κ (ajtaiFixedStepBound 4 t)) :=
  ajtaiFixedWord_succWithin_of_sisFixedTime (by decide : 1 ≤ 2) hSIS

/-- Parametric fixed-dimension step helper specialization via
`ajtaiFixedWord_succWithin_of_reduction_le`. -/
theorem ajtaiToy_of_reduction {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF →
      (Matrix (Fin 2) (Fin 4) (ZMod 5) → ProbComp (List Bool × List Bool)) → Prop}
    {WithinS : ℕ → ResourceS → (Matrix (Fin 2) (Fin 4) (ZMod 5) → ProbComp (Fin 4 → ℤ)) → Prop}
    (mapRes : ℕ → ResourceF → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F → WithinS κ (mapRes κ r) (ajtaiFixedWordToSIS 4 F))
    (hSIS : Game.SuccWithin (sisFixedGame 5 2 4 2) WithinS ε) :
    Game.SuccWithin (ajtaiFixedWordGame 5 2 4) WithinF (fun κ r => ε κ (mapRes κ r)) :=
  ajtaiFixedWord_succWithin_of_reduction_le (by decide : 1 ≤ 2) mapRes hred hSIS

/-- Uniform strict PPT family finders induce explicit `WithinSISTime` bounds on
`ajtaiWordCollisionToSIS` for `sisToyParams`. -/
theorem sisToy_collisionToSIS_withinSISTime :
    ∃ t, WithinSISTime sisToyParams 0 t
      (ajtaiWordCollisionToSIS sisToyParams fun _ _ => pure ([], [])) := by
  let F : CollisionFinderFor sisToyParams.Input := fun _ _ => pure ([], [])
  have hm : ComputableInPolyTime sisToyParams.m encUnary encUnary := .const 4
  obtain ⟨t, _, ht, _, hTS⟩ := (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool)) :
    ComputableInPolyTime (fun _ : ℕ × sisToyParams.Input => ([], []))
      (encProd encUnary sisToyParams.encInput) (encProd encBits encBits))
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  have hppt : IsPPTOn (encProd encUnary sisToyParams.encInput) (encProd encBits encBits)
      fun p => F p.1 p.2 :=
    hTS.computesInTimeOn.isPPTOn (PolyBounded.of_forall_le c d fun _ => hcd _)
  exact withinSISTime_ajtaiWordCollisionToSIS_of_isPPTOn sisToyParams hm hppt 0

/-- Parametric parameter-family Ajtai step helper on `sisToyParams`. -/
theorem ajtaiWordToy_of_sis {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF → CollisionFinderFor sisToyParams.Input → Prop}
    {WithinS : ℕ → ResourceS → sisToyParams.Solver → Prop}
    (mapRes : ℕ → ResourceF → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F →
      WithinS κ (mapRes κ r) (ajtaiWordCollisionToSIS sisToyParams F))
    (hSIS : Game.SuccWithin (sisConcreteGame sisToyParams) WithinS ε) :
    Game.SuccWithin (ajtaiWordCollisionGame sisToyParams) WithinF
      (fun κ r => ε κ (mapRes κ r)) :=
  ajtaiWordHash_succWithin_of_sis_reduction_le sisToyParams
    (fun _ => show 1 ≤ 2 from by decide) mapRes hred hSIS

/-! ### Unconditional `Ajtai` / `SIS` boundary & degenerate-row checks -/

/-- Compressing `q = 2, n = 1, m = 2` (`2 ^ 1 < 2 ^ 2`) breaks `ajtaiFixedWordGame` with
probability `1` against unbounded finders (`1 / 2 < 1`). -/
example : ¬ Game.SuccWithin (ajtaiFixedWordGame 2 1 2) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_ajtaiFixedWord_succWithin_unbounded_of_compressing (by decide) (by norm_num)

/-- Fixed `q = 3 ≤ β = 3` (`n = 1, m = 2`) breaks `sisFixedGame` with an explicit halting TM
budget (`WithinFixedSISTime`). -/
example : ¬ Game.SuccWithin (sisFixedGame 3 1 2 3) (WithinFixedSISTime 3 1 2)
    (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_sisFixed_succWithin_of_q_le_beta (by decide) (by decide) (by norm_num)

/-- Family `q = 3 ≤ β = 3` breaks `sisConcreteGame` at `κ = 0`. -/
example : ¬ Game.SuccWithin
    (sisConcreteGame ⟨fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 3,
      fun _ => inferInstance⟩)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_sisConcreteGame_succWithin_of_q_le_beta _ (by decide) (by decide) (by norm_num)

/-- Finite zero-row (`n = 0, m = 2, q = 3`) sanity check: constant pair `([false, false],
[true, false])` witnesses a `WithinFixedWordTime` break at `succProbability = 1`. -/
example : ¬ Game.SuccWithin (ajtaiFixedWordGame 3 0 2) (WithinFixedWordTime 3 0 2)
    (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  let w : List Bool × List Bool := ([false, false], [true, false])
  obtain ⟨bound, hw⟩ := const_withinFixedWordTime (q := 3) (n := 0) (m := 2) w
  have h1 : Game.succProbability (ajtaiFixedWordGame 3 0 2 (fun _ => pure w) 0) = 1 := by
    rw [ajtaiFixedWordGame, Game.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hev : (ProbComp.eval (ProbComp.uniform (Matrix (Fin 0) (Fin 2) (ZMod 3)))).bind
        (fun A => PMF.pure (decide (w.1.length = 2 ∧ w.2.length = 2 ∧ w.1 ≠ w.2 ∧
          ajtaiHash A (binaryVec 2 w.1) = ajtaiHash A (binaryVec 2 w.2)))) = PMF.pure true := by
      trans ((ProbComp.eval (ProbComp.uniform (Matrix (Fin 0) (Fin 2) (ZMod 3)))).bind
        fun _ => PMF.pure true)
      · congr 1
      · exact PMF.bind_const _ (PMF.pure true)
    rw [hev, PMF.pure_apply]
    simp
  have hle := h 0 bound (fun _ => pure w) hw
  rw [h1] at hle
  exact not_lt_of_ge hle (by norm_num)

/-- Finite zero-row (`n = 0`) family sanity check on `ajtaiWordCollisionGame`. -/
example : ¬ Game.SuccWithin
    (ajtaiWordCollisionGame ⟨fun _ => 0, fun _ => 2, fun _ => 3, fun _ => 1,
      fun _ => inferInstance⟩)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  classical
  let P0 : SISParams := ⟨fun _ => 0, fun _ => 2, fun _ => 3, fun _ => 1,
    fun _ => inferInstance⟩
  let w : List Bool × List Bool := ([false, false], [true, false])
  let F : CollisionFinderFor P0.Input := fun _ _ => pure w
  have h1 : Game.succProbability (ajtaiWordCollisionGame P0 F 0) = 1 := by
    rw [ajtaiWordCollisionGame, collisionGameFor, Game.withSetup, ajtaiSetup, Game.succProbability]
    simp only [collisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_map, Function.comp_def, P0, F]
    have hev : (ProbComp.eval (ProbComp.uniform (Matrix (Fin 0) (Fin 2) (ZMod 3)))).bind
        (fun A => PMF.pure (isCollisionFor (ajtaiWordHash P0)
          (fun _ d s => s.length == P0.m d.secParam) 0 ⟨0, A⟩ w.1 w.2)) = PMF.pure true := by
      trans ((ProbComp.eval (ProbComp.uniform (Matrix (Fin 0) (Fin 2) (ZMod 3)))).bind
        fun _ => PMF.pure true)
      · congr 1
      · exact PMF.bind_const _ (PMF.pure true)
    rw [hev, PMF.pure_apply]
    simp
  have hle := h 0 () F trivial
  rw [h1] at hle
  exact not_lt_of_ge hle (by norm_num)

/-! ### `ℓ₂`-SIS monotonicity, transfers, MR07 pigeonhole threshold, and `![1, 1]` gap -/

/-- Unconditional `ε = 0` bound for negative Euclidean norm parameter `β = -1`. -/
private theorem sisEll2Fixed_succWithin_neg (q n m : ℕ) [NeZero q] {β : ℝ} (hβ : β < 0)
    {Resource : Type*} (Within : ℕ → Resource →
      (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) → Prop) :
    Game.SuccWithin (sisEll2FixedGame q n m β) Within (fun _ _ => 0) := by
  intro κ r S _
  rw [sisEll2FixedGame, sisEll2Experiment, Game.succProbability]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hev : (ProbComp.eval (ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q)))).bind
      (fun A => (ProbComp.eval (S A)).bind fun z =>
        PMF.pure (@decide (SIS.IsEll2Solution A β z) (Classical.propDecidable _))) =
      PMF.pure false := by
    have hno : ∀ (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ),
        ¬ SIS.IsEll2Solution A β z := fun A z ⟨_, hnorm, _⟩ =>
      not_lt_of_ge ((norm_nonneg (WithLp.toLp 2 (fun i => (z i : ℝ)))).trans hnorm) hβ
    have hinner : ∀ A : Matrix (Fin n) (Fin m) (ZMod q),
        (ProbComp.eval (S A)).bind (fun z =>
          PMF.pure (@decide (SIS.IsEll2Solution A β z) (Classical.propDecidable _))) =
          PMF.pure false := fun A => by
      trans ((ProbComp.eval (S A)).bind fun _ => PMF.pure false)
      · congr 1
        funext z
        simp [hno A z]
      · exact PMF.bind_const _ (PMF.pure false)
    simp [hinner]
  rw [hev, PMF.pure_apply]
  simp

example : Game.SuccWithin (sisEll2FixedGame 5 2 4 (-1))
    (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  sisEll2Fixed_succWithin_neg 5 2 4 (by norm_num) _

/-- Monotonicity and `ℓ_∞`/`ℓ₂` transfer checks on `sisToyParams` (`√4 = 2 ≤ β`). -/
theorem sisToy_ell2_transfers {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF → CollisionFinderFor sisToyParams.Input → Prop}
    {WithinS : ℕ → ResourceS → sisToyParams.Solver → Prop}
    (mapRes : ℕ → ResourceF → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F →
      WithinS κ (mapRes κ r) (ajtaiWordCollisionToSIS sisToyParams F))
    (hInf : Game.SuccWithin (sisConcreteGame sisToyParams) WithinS ε) :
    Game.SuccWithin (sisEll2ConcreteGame sisToyParams) WithinS ε ∧
      Game.SuccWithin (ajtaiWordCollisionGame sisToyParams) WithinF
        (fun κ r => ε κ (mapRes κ r)) := by
  have hEll2 := sisEll2Concrete_succWithin_of_sis sisToyParams hInf
  have hSqrt : ∀ κ, Real.sqrt (sisToyParams.m κ) ≤ (sisToyParams.β κ : ℝ) := fun _ => by
    change Real.sqrt (4 : ℝ) ≤ 2
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hEll2,
    ajtaiWordHash_succWithin_of_sisEll2_reduction_le sisToyParams hSqrt mapRes hred hEll2⟩

/-- Also exercise `sisEll2Fixed_succWithin_mono`, `sisEll2Concrete_succWithin_mono`, and
`sisConcrete_succWithin_of_sisEll2` directly. -/
theorem sisToy_ell2_to_sis_mono {Resource : Type*}
    {Within : ℕ → Resource → sisToyParams.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hEll2 : Game.SuccWithin (sisEll2ConcreteGame { sisToyParams with β := fun _ => 3 })
      Within ε) :
    Game.SuccWithin (sisConcreteGame { sisToyParams with β := fun _ => 1 }) Within ε := by
  have hMono := sisEll2Concrete_succWithin_mono sisToyParams
    (fun _ => show 2 ≤ 3 from by decide) hEll2
  exact sisConcrete_succWithin_of_sisEll2 sisToyParams
    (fun _ => by
      change Real.sqrt 4 * ((1 : ℕ) : ℝ) ≤ 2
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num) hMono

/-- Monotonicity check at fixed `β ≤ β'`. -/
theorem sisFixed_ell2_mono_check {Resource : Type*}
    {Within : ℕ → Resource → (Matrix (Fin 2) (Fin 4) (ZMod 5) → ProbComp (Fin 4 → ℤ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (sisEll2FixedGame 5 2 4 3) Within ε) :
    Game.SuccWithin (sisEll2FixedGame 5 2 4 2) Within ε :=
  sisEll2Fixed_succWithin_mono (by norm_num) h

/-- Unconditional MR07 Lemma 5.2 pigeonhole refutation at `q = 3, n = 1, m = 2, β = 3`
(`√2 · 3^{1/2} = √6 ≤ 3`). -/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 3)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hmr : Real.sqrt (2 : ℕ) * ((3 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / (2 : ℕ)) ≤ 3 := by
    norm_num only
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (2 * 3) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact not_sisEll2Fixed_succWithin_of_pigeonhole (q := 3) (n := 1) (m := 2) (by decide) hmr
    (by norm_num)

/-- Concrete `ℓ_∞`/`ℓ₂` gap refutation on `n = 1, m = 2, q = 3, β = √2` against `ε = 1 / 4 < 1 / 3`:
`![1, 1]` solves `A` whenever `A 0 0 + A 0 1 = 0` (`3` of `9` matrices), while failing at `β = 1`.
-/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 (Real.sqrt 2))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro h
  classical
  have hle := h 0 () (fun _ => pure ![1, 1]) trivial
  have hsol : ∀ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
      SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] ↔ A 0 0 + A 0 1 = 0 := by
    intro A
    constructor
    · intro ⟨_, _, hker⟩
      have h0 := congrFun hker 0
      simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · intro hsum
      have hinf : SIS.IsSolution A 1 ![1, 1] := by
        refine ⟨by decide, fun i => by fin_cases i <;> decide, ?_⟩
        ext i
        fin_cases i
        simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
      simpa using hinf.isEll2Solution
  have hprob : Game.succProbability (sisEll2FixedGame 3 1 2 (Real.sqrt 2)
      (fun _ => pure ![1, 1]) 0) = (3 : ℝ≥0)⁻¹ := by
    rw [sisEll2FixedGame, sisEll2Experiment, Game.succProbability]
    have heq : (ProbComp.eval do
        let A ← ProbComp.uniform (Matrix (Fin 1) (Fin 2) (ZMod 3))
        let z ← (pure (![1, 1] : Fin 2 → ℤ))
        return @decide (SIS.IsEll2Solution A (Real.sqrt 2) z) (Classical.propDecidable _)) true =
        ((3 : ℝ≥0∞)⁻¹) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ProbComp.eval_uniform]
      rw [PMF.bind_apply]
      have hcond : (∑' A : Matrix (Fin 1) (Fin 2) (ZMod 3),
          PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 3)) A *
            PMF.pure (@decide (SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1])
              (Classical.propDecidable _)) true) =
          ∑ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
            if A 0 0 + A 0 1 = 0 then (9 : ℝ≥0∞)⁻¹ else 0 := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hcard : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 3)) = 9 := by decide
        by_cases ha : A 0 0 + A 0 1 = 0
        · have hs : SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := (hsol A).mpr ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
        · have hs : ¬ SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := mt (hsol A).mp ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
      rw [hcond]
      have hcnt : (Finset.univ.filter fun A : Matrix (Fin 1) (Fin 2) (ZMod 3) =>
          A 0 0 + A 0 1 = 0).card = 3 := by decide
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt,
        Nat.cast_ofNat]
      have h9 : (9 : ℝ≥0∞) = 3 * 3 := by norm_num
      rw [h9, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [heq]
    change (((((3 : ℝ≥0) : ℝ≥0∞)⁻¹)).toNNReal) = _
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_coe]
  rw [hprob] at hle
  exact not_lt_of_ge hle (by norm_num)

/-! ### `SelfTargetMSIS` ROM forking bounds and query/forgery refutations -/

/-- Injective challenge encoding `ZMod 5 ↪ (Fin 1 → ZMod 5)`. -/
@[expose] def toyChallengeEncode : ZMod 5 ↪ (Fin 1 → ZMod 5) :=
  ⟨fun c _ => c, fun _ _ h => congrFun h 0⟩

/-- Parametric `SelfTargetMSIS` ROM forking check for arbitrary partial digest maps and
injective challenge encodings. -/
theorem selfTarget_toy_fork_checks (expand : ZMod 5 → Option (Fin 1 → ZMod 5))
    (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) (εMSIS : ℕ → ℝ≥0)
    (h1 : ∀ (Q : ℕ) (adv : ModuleSIS.SelfTarget.Adversary 1 1 1 5 (ZMod 5) Unit),
      (∀ A s, (adv A s).IsQueryBounded Q) →
      Game.succProbability (matrices.bind fun A =>
        (ModuleSIS.SelfTarget.reductionLaw (0 : ZMod 5) expand 1 Q (PMF.pure ()) adv A).map
          fun w => decide (ModuleSIS.IsSolution A 2 w)) ≤ εMSIS Q)
    (h2 : ∀ (Q : ℕ) (adv : ModuleSIS.SelfTarget.Adversary 1 1 1 5 (ZMod 5) Unit),
      (∀ A s, (adv A s).IsQueryBounded Q) →
      Game.succProbability (matrices.bind fun A =>
        (ModuleSIS.SelfTarget.reductionLaw (0 : ZMod 5) (some ∘ toyChallengeEncode) 1 Q
          (PMF.pure ()) adv A).map fun w => decide (ModuleSIS.IsSolution A 2 w)) ≤ εMSIS Q) :
    Game.SuccWithin (ModuleSIS.SelfTarget.selfTargetGame expand 1 matrices (PMF.pure ()))
        ModuleSIS.SelfTarget.SelfTargetWithinQueries
        (fun _ Q => Real.toNNReal ((Q + 1 : ℕ) / 5 + Real.sqrt ((Q + 1 : ℕ) *
          ((εMSIS Q : ℝ) + (ModuleSIS.SelfTarget.collisionMass expand).toReal)))) ∧
      Game.SuccWithin
        (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 1 matrices (PMF.pure ()))
        ModuleSIS.SelfTarget.SelfTargetWithinQueries
        (fun _ Q => Real.toNNReal ((Q + 1 : ℕ) / 5 +
          Real.sqrt ((Q + 1 : ℕ) * (εMSIS Q : ℝ)))) := by
  have ha := ModuleSIS.SelfTarget.selfTargetDigest_succWithin_of_reduction_le expand 1 matrices
    (PMF.pure ()) (0 : ZMod 5) εMSIS h1
  have hb := ModuleSIS.SelfTarget.selfTarget_succWithin_of_reduction_le toyChallengeEncode 1
    matrices (PMF.pure ()) (0 : ZMod 5) εMSIS h2
  simpa only [ZMod.card] using ⟨ha, hb⟩

/-- Unconditional `0`-query guessing lower bound (`1 / 5 > 1 / 6`) for `toyChallengeEncode`. -/
example (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) :
    ¬ Game.SuccWithin
        (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 1 matrices (PMF.pure ()))
        (fun κ Q adv => Q = 0 ∧ ModuleSIS.SelfTarget.SelfTargetWithinQueries κ Q adv)
        (fun _ _ => (1 / 6 : ℝ≥0)) :=
  ModuleSIS.SelfTarget.not_selfTarget_zeroQuery_succWithin (some ∘ toyChallengeEncode) 1 matrices
    (PMF.pure ()) 0 (congrArg some (funext fun _ => rfl)) (by norm_num)

open ModuleSIS.SelfTarget in
private theorem not_selfTarget_oneQuery_succWithin_zeroMat {d k n q : ℕ} [NeZero q]
    {C Coins : Type} [Fintype C] [Nonempty C]
    (encode : C → Fin n → ZMod q) (radius : ℕ) (hradius : q / 2 ≤ radius)
    (coins : PMF Coins) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin
        (selfTargetGame (some ∘ encode) radius
          (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins)
        SelfTargetWithinQueries (fun _ _ => ε) := by
  intro h
  classical
  let pt0 : Point d n q := ([], 0)
  let y : C → Fin (k + 1) → Fin n → ℤ := fun c i j =>
    if i = Fin.last k then (encode c j).valMinAbs else 0
  let adv : Adversary d k n q C Coins := fun _ _ => do
    let c ← OracleComp.query (spec := fun _ : Point d n q => C) pt0
    return ([], y c)
  have hQ : SelfTargetWithinQueries 0 1 adv := fun _ _ =>
    .liftBind pt0 _ 0 (fun _ => .pure _ 0)
  have hzero_prod (v : Fin (k + 1) → Fin n → ℤ) :
      product (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) v = 0 := by
    ext i j
    simp [product, moduleSISMap, negacyclicMul]
  have hbd (c : C) (i : Fin (k + 1)) (j : Fin n) : |y c i j| ≤ (radius : ℤ) := by
    dsimp only [y]
    split_ifs
    · have hlt := (encode c j).val_lt
      rw [ZMod.valMinAbs_def_pos, abs_le]
      split_ifs <;> constructor <;> omega
    · simp
  have hfresh : Protocols.ROMSignature.oracle C pt0 [] =
      (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt0, c)]) :=
    Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hconst (c : C) :
      (Protocols.ROMSignature.oracle C ([], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y c)) [(pt0, c)]).bind
          (fun r => PMF.pure (accepts (some ∘ encode) radius (y c) r.1)) = PMF.pure true := by
    rw [hzero_prod]
    have hrun_some : Protocols.ROMSignature.oracle C pt0 [(pt0, c)] =
        PMF.pure (c, [(pt0, c)]) :=
      Protocols.ROMSignature.run_oracle_of_lookup_eq_some (by simp)
    change (Protocols.ROMSignature.oracle C pt0 [(pt0, c)]).bind _ = _
    rw [hrun_some, PMF.pure_bind]
    simp [accepts, hbd, y, ZMod.coe_valMinAbs]
  have hgame : game (some ∘ encode) radius coins adv 0 = PMF.pure true := by
    simp only [game, adv, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, PMF.bind_bind, PMF.pure_bind]
    change (coins.bind fun _ => (Protocols.ROMSignature.oracle C pt0 []).bind fun p =>
      (Protocols.ROMSignature.oracle C ([], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y p.1)) p.2).bind
        fun r => PMF.pure (accepts (some ∘ encode) radius (y p.1) r.1)) = PMF.pure true
    rw [hfresh]
    simp only [PMF.bind_bind, PMF.pure_bind, hconst, PMF.bind_const]
  have h1 : Game.succProbability
      (selfTargetGame (some ∘ encode) radius
        (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins adv 0) = 1 := by
    simp [selfTargetGame, Game.succProbability, PMF.pure_bind, hgame, PMF.pure_apply]
  exact not_lt_of_ge (h1 ▸ h 0 1 adv hQ) hε

/-- Unconditional `1`-query adaptive forgery break on `PMF.pure 0` at `q = 5, radius = 2 ≥ 5 / 2`.
-/
example : ¬ Game.SuccWithin
    (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 2
      (PMF.pure (0 : Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) (PMF.pure ()))
    ModuleSIS.SelfTarget.SelfTargetWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_selfTarget_oneQuery_succWithin_zeroMat toyChallengeEncode 2
    (by decide) (PMF.pure ()) (by norm_num)

/-- Constant digest map `(fun _ : ZMod 5 => some 0)` incurs `collisionMass ≥ 1 / 5`. -/
example : (5 : ℝ≥0∞)⁻¹ ≤
    ModuleSIS.SelfTarget.collisionMass (fun _ : ZMod 5 => (some (0 : Fin 1 → ZMod 5))) := by
  simpa using ModuleSIS.SelfTarget.not_selfTarget_collisionMass_lt
    (fun _ : ZMod 5 => (some (0 : Fin 1 → ZMod 5))) (c₀ := (0 : ZMod 5)) (c₁ := 1)
    (by decide) rfl rfl

end CslibFrontierTests.Crypto.ConcreteSisLatticeFalcon
