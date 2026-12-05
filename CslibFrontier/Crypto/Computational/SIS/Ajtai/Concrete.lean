/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Concrete Runtime Reductions and Boundary Refutations for Ajtai Hashing and SIS

This module lifts the concrete SIS-to-Ajtai reductions of
`CslibFrontier/Crypto/Computational/SIS/Ajtai.lean` to explicit finite-step halting machine
budgets (`ComputesInTimeOn`, `Game.SuccWithin`) and pairs them with assumption-free boundary
refutations (`¬ Game.SuccWithin`).

## Model and scope (`#5285`, `#11120`)

* `WithinFixedSISTime` and `WithinFixedWordTime` require a single finite-control fair-coin
  machine (`ComputesInTimeOn`) halting within `t` steps on every encoded matrix input. Because
  `ComputesInTimeOn` bounds runtime without bounding machine state/description size across
  parameter families, `ajtaiFixedWord_succWithin_of_reduction_le` and
  `ajtaiWordHash_succWithin_of_sis_reduction_le` are **conditional finite-parameter reduction step
  helpers** (`#5285`, `#11120`).
* The lower-bound refutations `not_ajtaiFixedWord_succWithin_unbounded_of_compressing`,
  `not_sisFixed_succWithin_of_q_le_beta`, and `not_sisConcreteGame_succWithin_of_q_le_beta` are
  **unconditional**, witnessing why time bounds (when compressing `q ^ n < 2 ^ m`) and `β < q` are
  mathematically necessary.

## Main definitions

* `Cslib.Crypto.sisFixedGame`, `Cslib.Crypto.sisConcreteGame`: fixed-dimension and
  family-indexed SIS `Game` experiments.
* `Cslib.Crypto.ajtaiFixedWordGame`, `Cslib.Crypto.ajtaiWordCollisionGame`: fixed-dimension
  `{0, 1}^m` and parameter-family Ajtai collision-finding `Game` experiments.
* `Cslib.Crypto.WithinFixedSISTime`, `Cslib.Crypto.WithinFixedWordTime`,
  `Cslib.Crypto.WithinSISTime`: explicit halting `ComputesInTimeOn` step-budget predicates.
* `Cslib.Crypto.ajtaiSubTime`, `Cslib.Crypto.ajtaiFixedStepBound`: explicit polynomial runtime
  overhead map for binary-vector subtraction and `SIS.encodeVec` output encoding.

## Main results

* `Cslib.Crypto.withinFixedSISTime_ajtaiFixedWordToSIS`: machine-verified halting step-budget
  preservation (`t ↦ ajtaiFixedStepBound m t`) via `ComputesInTimeOn.map`.
* `Cslib.Crypto.ajtaiFixedWord_succWithin_of_sisFixedTime`,
  `Cslib.Crypto.ajtaiFixedWord_succWithin_of_reduction_le`,
  `Cslib.Crypto.ajtaiWordHash_succWithin_of_sis_reduction_le`: concrete `Game.SuccWithin`
  Ajtai-from-SIS reduction theorems and conditional step helpers.
* `Cslib.Crypto.withinSISTime_ajtaiWordCollisionToSIS_of_isPPTOn`: explicit halting runtime bound
  for `ajtaiWordCollisionToSIS` on uniform strict PPT collision finders.
* `Cslib.Crypto.not_ajtaiFixedWord_succWithin_unbounded_of_compressing`,
  `Cslib.Crypto.not_sisFixed_succWithin_of_q_le_beta`,
  `Cslib.Crypto.not_sisConcreteGame_succWithin_of_q_le_beta`: concrete boundary refutations.

## References

* [M. Ajtai, *Generating Hard Instances of Lattice Problems*][Ajtai1996]
* [O. Goldreich, S. Goldwasser, S. Halevi, *Collision-Free Hashing from Lattice
  Problems*][GoldreichGoldwasserHalevi1996]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

/-! ### Fixed-dimension games, encodings, and halting step budgets -/

section EncodingsAndGames

/-- Framing embedding for `n × m` matrices over `ZMod q` via `SIS.encodeMatrix`. -/
@[expose] def sisEncMatrix (q n m : ℕ) [NeZero q] :
    Matrix (Fin n) (Fin m) (ZMod q) ↪ List Bool :=
  ⟨SIS.encodeMatrix, SIS.encodeMatrix_injective⟩

/-- Framing embedding for `m`-dimensional integer vectors via `SIS.encodeVec`. -/
@[expose] def sisEncVec (m : ℕ) : (Fin m → ℤ) ↪ List Bool :=
  ⟨SIS.encodeVec, SIS.encodeVec_injective⟩

/-- Fixed-dimension SIS experiment packaged as a `Game`. -/
@[expose] noncomputable def sisFixedGame (q n m β : ℕ) [NeZero q]
    (S : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) (_ : ℕ) : Game :=
  ProbComp.eval (sisExperiment q β S)

/-- Family-indexed SIS experiment packaged as a `Game` at security parameter `κ`. -/
@[expose] noncomputable def sisConcreteGame (P : SISParams) (S : P.Solver) (κ : ℕ) : Game :=
  ProbComp.eval (sisExperiment (P.q κ) (P.β κ) (S κ))

/-- Fixed-dimension `{0, 1}^m` Ajtai word collision-finding experiment packaged as a `Game`: a
finder succeeds when it outputs two distinct length-`m` words with equal `ajtaiHash`. -/
@[expose] noncomputable def ajtaiFixedWordGame (q n m : ℕ) [NeZero q]
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool)) (_ : ℕ) : Game :=
  ProbComp.eval do
    let A ← ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q))
    let (s₁, s₂) ← F A
    return decide (s₁.length = m ∧ s₂.length = m ∧ s₁ ≠ s₂ ∧
      ajtaiHash A (binaryVec m s₁) = ajtaiHash A (binaryVec m s₂))

/-- Parameter-family Ajtai word collision experiment `collisionGameFor` at security parameter
`κ`. -/
@[expose] noncomputable def ajtaiWordCollisionGame (P : SISParams)
    (F : CollisionFinderFor P.Input) (κ : ℕ) : Game :=
  collisionGameFor (ajtaiSetup P) (ajtaiWordHash P)
    (fun _ d s => s.length == P.m d.secParam) F κ

/-- Typed fixed-dimension word-pair difference solver `s₁ - s₂ ∈ {-1, 0, 1}^m`. -/
@[expose] def ajtaiFixedWordToSIS {q n : ℕ} (m : ℕ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool))
    (A : Matrix (Fin n) (Fin m) (ZMod q)) : ProbComp (Fin m → ℤ) := do
  let p ← F A
  return binaryVec m p.1 - binaryVec m p.2

/-- Halting step-budget predicate for fixed-dimension SIS solvers over `sisEncMatrix`. -/
@[expose] def WithinFixedSISTime (q n m : ℕ) [NeZero q] (_ t : ℕ)
    (S : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) : Prop :=
  ∃ T : Matrix (Fin n) (Fin m) (ZMod q) → ℕ, (∀ A, T A ≤ t) ∧
    ComputesInTimeOn (sisEncMatrix q n m) (sisEncVec m) T S

/-- Halting step-budget predicate for fixed-dimension word collision finders. -/
@[expose] def WithinFixedWordTime (q n m : ℕ) [NeZero q] (_ t : ℕ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool)) : Prop :=
  ∃ T : Matrix (Fin n) (Fin m) (ZMod q) → ℕ, (∀ A, T A ≤ t) ∧
    ComputesInTimeOn (sisEncMatrix q n m) (encProd encBits encBits) T F

/-- Halting step-budget predicate for `SISParams.Solver` across all matrices at security parameter
`κ`. -/
@[expose] def WithinSISTime (P : SISParams) (κ t : ℕ) (S : P.Solver) : Prop :=
  ∃ T : P.Input → ℕ, (∀ A, T ⟨κ, A⟩ ≤ t) ∧
    ComputesInTimeOn P.encInput encBits T fun x => SIS.encodeVec <$> S x.secParam x.matrix

end EncodingsAndGames

/-! ### Explicit halting step-budget transformation and reductions -/

section ConcreteReductions

private def binaryVecSub (m : ℕ) (p : List Bool × List Bool) : Fin m → ℤ :=
  binaryVec m p.1 - binaryVec m p.2

private theorem computableInPolyTime_encodeBinaryVecSub (m : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => SIS.encodeVec (binaryVecSub m p))
      (encProd encBits encBits) encBits := by
  have hbit : ComputableInPolyTime (fun b : Bool => (b.toNat : ℤ)) encBool encIntBin :=
    .of_finite _
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encProd encBits encBits) encUnary)
  have hleft := hp.fst'.fst'.bitsGetDWithInput hp.snd' false
  have hright := hp.fst'.snd'.bitsGetDWithInput hp.snd' false
  have hm : ComputableInPolyTime (fun _ : List Bool × List Bool => m)
      (encProd encBits encBits) encUnary := .const m
  have h : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (List.range m).map fun i =>
        ((p.1.getD i false).toNat : ℤ) - ((p.2.getD i false).toNat : ℤ))
      (encProd encBits encBits) (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput
      (f := fun p i => ((p.1.getD i false).toNat : ℤ) - ((p.2.getD i false).toNat : ℤ))
      (ComputableInPolyTime.range.comp hm)
      (ComputableInPolyTime.intBin_sub' (hbit.comp hleft) (hbit.comp hright))
  convert h.encoding_comp using 1
  funext ⟨s₁, s₂⟩
  refine congrArg (encList encIntBin) (List.ext_getElem (by simp) fun _ _ _ => ?_)
  simp [binaryVecSub, binaryVec, BitString.ofList]

private theorem exists_ajtaiSubTime (m : ℕ) :
    ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpace
        (fun p : List Bool × List Bool => SIS.encodeVec (binaryVecSub m p))
        (encProd encBits encBits) encBits
        (fun p => t ((encProd encBits encBits p).length))
        (fun p => s ((encProd encBits encBits p).length)) :=
  let ⟨t, s, ht, hs, h⟩ := computableInPolyTime_encodeBinaryVecSub m
  ⟨t, s, ht, hs, h⟩

/-- Halting clock overhead function (indexed by encoded pair length) for subtracting binary vectors
and encoding the result via `SIS.encodeVec` at dimension `m`. -/
noncomputable def ajtaiSubTime (m : ℕ) : ℕ → ℕ :=
  Classical.choose (exists_ajtaiSubTime m)

private theorem ajtaiSubTime_spec (m : ℕ) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded (ajtaiSubTime m) ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpace
        (fun p : List Bool × List Bool => SIS.encodeVec (binaryVecSub m p))
        (encProd encBits encBits) encBits
        (fun p => ajtaiSubTime m ((encProd encBits encBits p).length))
        (fun p => s ((encProd encBits encBits p).length)) :=
  Classical.choose_spec (exists_ajtaiSubTime m)

/-- `ajtaiSubTime m` is polynomially bounded in the encoded pair bit-length. -/
theorem ajtaiSubTime_polynomiallyBounded (m : ℕ) : PolynomiallyBounded (ajtaiSubTime m) :=
  (ajtaiSubTime_spec m).choose_spec.1

/-- Explicit halting step budget for `ajtaiFixedWordToSIS m F` given finder step budget `t`. -/
@[expose] noncomputable def ajtaiFixedStepBound (m t : ℕ) : ℕ :=
  2 * t + (Finset.range (t + 1)).sup (ajtaiSubTime m) + 4

/-- Lifting a word collision finder halted in `t` steps (`WithinFixedWordTime`) yields a fixed
SIS solver halted in `ajtaiFixedStepBound m t` steps (`WithinFixedSISTime`). -/
theorem withinFixedSISTime_ajtaiFixedWordToSIS {q n m : ℕ} [NeZero q] (κ t : ℕ)
    {F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool)}
    (hF : WithinFixedWordTime q n m κ t F) :
    WithinFixedSISTime q n m κ (ajtaiFixedStepBound m t) (ajtaiFixedWordToSIS m F) := by
  obtain ⟨TF, hTF_le, hTF⟩ := hF
  obtain ⟨sSub, _, _, hTS⟩ := ajtaiSubTime_spec m
  have hbd : ∀ A b, b ∈ (ProbComp.eval (F A)).support →
      ajtaiSubTime m ((encProd encBits encBits) b).length ≤
        (Finset.range (t + 1)).sup (ajtaiSubTime m) := fun A b hb => by
    refine Finset.le_sup (Finset.mem_range.mpr ?_)
    exact Nat.lt_succ_of_le ((hTF.length_le A hb).trans (hTF_le A))
  have hmap := hTF.map hTS hbd
  have heval : ∀ A, ProbComp.eval ((fun p => SIS.encodeVec (binaryVecSub m p)) <$> F A) =
      ProbComp.eval (sisEncVec m <$> ajtaiFixedWordToSIS m F A) := fun A => by
    simp only [ajtaiFixedWordToSIS, binaryVecSub, sisEncVec, Function.Embedding.coeFn_mk,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
  have hcomp : ComputesInTimeOn (sisEncMatrix q n m) (sisEncVec m)
      (fun A => 2 * TF A + (Finset.range (t + 1)).sup (ajtaiSubTime m) + 4)
      (ajtaiFixedWordToSIS m F) :=
    computesInTimeOn_iff_encoded.mpr (hmap.congr heval)
  refine ⟨fun _ => ajtaiFixedStepBound m t, fun _ => le_rfl, hcomp.mono fun A => ?_⟩
  simp only [ajtaiFixedStepBound]
  have h2 : 2 * TF A ≤ 2 * t := Nat.mul_le_mul_left 2 (hTF_le A)
  omega

private theorem ajtaiFixedWordGame_succProbability_le {q n m β : ℕ} [NeZero q]
    (hβ : 1 ≤ β) (κ : ℕ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool)) :
    Game.succProbability (ajtaiFixedWordGame q n m F κ) ≤
      Game.succProbability (sisFixedGame q n m β (ajtaiFixedWordToSIS m F) κ) := by
  rw [Game.succProbability, Game.succProbability, ajtaiFixedWordGame, sisFixedGame,
    sisExperiment]
  unfold ajtaiFixedWordToSIS
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun A => ?_
  gcongr
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun p => ?_
  gcongr
  rcases p with ⟨s₁, s₂⟩
  by_cases h1 : s₁.length = m ∧ s₂.length = m ∧ s₁ ≠ s₂ ∧
      ajtaiHash A (binaryVec m s₁) = ajtaiHash A (binaryVec m s₂)
  · have h2 : SIS.IsSolution A β (binaryVec m s₁ - binaryVec m s₂) := by
      rcases h1 with ⟨hm1, hm2, hne, hhash⟩
      have hnz : binaryVec m s₁ - binaryVec m s₂ ≠ 0 := sub_ne_zero.mpr fun heq =>
        hne ((binaryVec_injOn hm1 hm2) heq)
      have hinf : ∀ i, |binaryVec m s₁ i - binaryVec m s₂ i| ≤ (β : ℤ) := fun i => by
        have hsub : |binaryVec m s₁ i - binaryVec m s₂ i| ≤ 1 := by
          simp only [binaryVec, BitString.ofList]
          cases s₁.getD i false <;> cases s₂.getD i false <;> decide
        exact hsub.trans (by exact_mod_cast hβ)
      refine ⟨hnz, hinf, ?_⟩
      change ajtaiHash A (binaryVec m s₁ - binaryVec m s₂) = 0
      rw [ajtaiHash_sub, hhash, sub_self]
    simp [h1, h2]
  · simp only [PMF.pure_apply, h1, decide_false]
    simp

/-- Fixed-dimension concrete Ajtai collision resistance derived directly from `WithinFixedSISTime`
SIS hardness, inflating step budgets via `ajtaiFixedStepBound m t`. -/
theorem ajtaiFixedWord_succWithin_of_sisFixedTime {q n m β : ℕ} [NeZero q] (hβ : 1 ≤ β)
    {ε : ℕ → ℕ → ℝ≥0} (hSIS : Game.SuccWithin (sisFixedGame q n m β) (WithinFixedSISTime q n m) ε) :
    Game.SuccWithin (ajtaiFixedWordGame q n m) (WithinFixedWordTime q n m)
      (fun κ t => ε κ (ajtaiFixedStepBound m t)) :=
  fun κ t F hF => (ajtaiFixedWordGame_succProbability_le hβ κ F).trans
    (hSIS κ (ajtaiFixedStepBound m t) (ajtaiFixedWordToSIS m F)
      (withinFixedSISTime_ajtaiFixedWordToSIS κ t hF))

/-- Conditional fixed-dimension concrete step helper from `sisFixedGame` to `ajtaiFixedWordGame`
across arbitrary resource predicates `WithinF`, `WithinS`, and `mapRes`. Makes no PPT or
description-size claim on arbitrary predicates (`#5285`, `#11120`). -/
theorem ajtaiFixedWord_succWithin_of_reduction_le {q n m β : ℕ} [NeZero q] (hβ : 1 ≤ β)
    {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF → (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (List Bool × List Bool))
      → Prop}
    {WithinS : ℕ → ResourceS → (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) → Prop}
    (mapRes : ℕ → ResourceF → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F → WithinS κ (mapRes κ r) (ajtaiFixedWordToSIS m F))
    (hSIS : Game.SuccWithin (sisFixedGame q n m β) WithinS ε) :
    Game.SuccWithin (ajtaiFixedWordGame q n m) WithinF (fun κ r => ε κ (mapRes κ r)) :=
  fun κ r F hF => (ajtaiFixedWordGame_succProbability_le hβ κ F).trans
    (hSIS κ (mapRes κ r) (ajtaiFixedWordToSIS m F) (hred κ r F hF))

/-- Conditional parameter-family concrete step helper transferring `SIS` security
(`1 ≤ P.β κ`) to Ajtai word-hash collision resistance under matching `Within` predicates and
`mapRes`. Makes no PPT or description-size claim on arbitrary `Within` (`#5285`, `#11120`). -/
theorem ajtaiWordHash_succWithin_of_sis_reduction_le (P : SISParams) (hβ : ∀ κ, 1 ≤ P.β κ)
    {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF → CollisionFinderFor P.Input → Prop}
    {WithinS : ℕ → ResourceS → P.Solver → Prop}
    (mapRes : ℕ → ResourceF → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F → WithinS κ (mapRes κ r) (ajtaiWordCollisionToSIS P F))
    (hSIS : Game.SuccWithin (sisConcreteGame P) WithinS ε) :
    Game.SuccWithin (ajtaiWordCollisionGame P) WithinF (fun κ r => ε κ (mapRes κ r)) :=
  fun κ r F hw => (succProbability_collisionGameFor_ajtaiWordHash_le F (hβ κ)).trans
    (hSIS κ (mapRes κ r) (ajtaiWordCollisionToSIS P F) (hred κ r F hw))

/-- Every uniform strict PPT collision finder yields an explicit halting `WithinSISTime P κ t`
certificate for `ajtaiWordCollisionToSIS P F` at any security parameter `κ`. -/
theorem withinSISTime_ajtaiWordCollisionToSIS_of_isPPTOn (P : SISParams)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    {F : CollisionFinderFor P.Input}
    (hF : IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits) fun p => F p.1 p.2)
    (κ : ℕ) :
    ∃ t, WithinSISTime P κ t (ajtaiWordCollisionToSIS P F) := by
  have hppt := isPPT_ajtaiWordCollisionToSIS hm hF
  obtain ⟨T, -, hT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  refine ⟨Finset.univ.sup fun A : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) => T ⟨κ, A⟩,
    T, fun A => Finset.le_sup (f := fun A => T ⟨κ, A⟩) (Finset.mem_univ A), ?_⟩
  simpa only [SIS.encodeVec] using hT

end ConcreteReductions

/-! ### Unconditional compressing and norm-bound refutations -/

section BoundaryRefutations

private theorem pmf_bind_pure_eq_true {α : Type*} (u : PMF α) (p : α → Bool)
    (hp : ∀ a, p a = true) : (u.bind fun a => PMF.pure (p a)) = PMF.pure true := by
  trans (u.bind fun _ => PMF.pure true)
  · congr 1
    funext a
    simp [hp a]
  · exact PMF.bind_const u (PMF.pure true)

/-- **Compressing pigeonhole refutation:** whenever `q ^ n < 2 ^ m`, every matrix `A` admits a
binary collision of length `m`, so an unbounded finder wins `ajtaiFixedWordGame` with
probability `1` and refutes any bound `ε < 1`. -/
theorem not_ajtaiFixedWord_succWithin_unbounded_of_compressing {q n m : ℕ} [NeZero q]
    (hqn : q ^ n < 2 ^ m) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (ajtaiFixedWordGame q n m) (fun _ (_ : Unit) _ => True)
        (fun _ _ => ε) := by
  intro h
  classical
  have hcol : ∀ A : Matrix (Fin n) (Fin m) (ZMod q),
      ∃ s₁ s₂ : List Bool, s₁.length = m ∧ s₂.length = m ∧ s₁ ≠ s₂ ∧
        ajtaiHash A (binaryVec m s₁) = ajtaiHash A (binaryVec m s₂) := by
    intro A
    have hcard : Fintype.card (Fin n → ZMod q) < Fintype.card (Fin m → Bool) := by
      simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool] using hqn
    obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun v : Fin m → Bool => ajtaiHash A fun i => if v i then 1 else 0) hcard
    refine ⟨List.ofFn v₁, List.ofFn v₂, by simp, by simp, ?_, ?_⟩
    · intro hlist
      apply hne
      ext i
      simpa using congrArg (fun l => l.getD i.val false) hlist
    · have hbin : ∀ v : Fin m → Bool,
          binaryVec m (List.ofFn v) = fun i => if v i then 1 else 0 := fun v => funext fun i => by
        simp only [binaryVec, BitString.ofList, List.getD, List.getElem?_ofFn, i.isLt, dite_true,
          Option.getD_some]
        cases v i <;> rfl
      rw [hbin v₁, hbin v₂]
      exact heq
  let witness : Matrix (Fin n) (Fin m) (ZMod q) → List Bool × List Bool := fun A =>
    (Classical.choose (hcol A), Classical.choose (Classical.choose_spec (hcol A)))
  have hwit : ∀ A, (witness A).1.length = m ∧ (witness A).2.length = m ∧
      (witness A).1 ≠ (witness A).2 ∧
      ajtaiHash A (binaryVec m (witness A).1) = ajtaiHash A (binaryVec m (witness A).2) :=
    fun A => Classical.choose_spec (Classical.choose_spec (hcol A))
  have h1 : Game.succProbability (ajtaiFixedWordGame q n m (fun A => pure (witness A)) 0) = 1 := by
    rw [ajtaiFixedWordGame, Game.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [pmf_bind_pure_eq_true _ _ fun A => by simp [hwit A], PMF.pure_apply]
    simp
  have hle := h 0 () (fun A => pure (witness A)) trivial
  rw [h1] at hle
  exact not_lt_of_ge hle hε

/-- **Constant-TM `q ≤ β` refutation for `sisFixedGame`:** when `0 < m` and `q ≤ β`, the
constant `q · e₀` solver witnesses an explicit halting `MultiTapePTM` budget `WithinFixedSISTime`
achieving `succProbability = 1`. -/
theorem not_sisFixed_succWithin_of_q_le_beta {q n m β : ℕ} [NeZero q]
    (hm : 0 < m) (hqβ : q ≤ β) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (sisFixedGame q n m β) (WithinFixedSISTime q n m) (fun _ _ => ε) := by
  intro h
  let z0 : Fin m → ℤ := fun i => if i.val = 0 then (q : ℤ) else 0
  have hz0_sol : ∀ A : Matrix (Fin n) (Fin m) (ZMod q), SIS.IsSolution A β z0 := by
    intro A
    refine ⟨?_, ?_, ?_⟩
    · intro hzero
      have h0 := congrFun hzero ⟨0, hm⟩
      exact NeZero.ne q (by simpa [z0] using Int.natCast_eq_zero.mp h0)
    · intro i
      dsimp only [z0]
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hqβ
      · simp
    · change ajtaiHash A z0 = 0
      ext i
      simp [ajtaiHash, Matrix.mulVec, dotProduct, z0]
  have hconst : ComputableInPolyTime (fun _ : Matrix (Fin n) (Fin m) (ZMod q) => z0)
      (sisEncMatrix q n m) (sisEncVec m) := .const z0
  obtain ⟨tc, _, _, _, hTS⟩ := hconst
  let bound := Finset.univ.sup fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
    tc ((sisEncMatrix q n m A).length)
  have hw : WithinFixedSISTime q n m 0 bound (fun _ => pure z0) :=
    ⟨_, fun A => Finset.le_sup (Finset.mem_univ A), hTS.computesInTimeOn⟩
  have h1 : Game.succProbability (sisFixedGame q n m β (fun _ => pure z0) 0) = 1 := by
    rw [sisFixedGame, sisExperiment, Game.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [pmf_bind_pure_eq_true _ _ fun A => by simp [hz0_sol A], PMF.pure_apply]
    simp
  have hle := h 0 bound (fun _ => pure z0) hw
  rw [h1] at hle
  exact not_lt_of_ge hle hε

/-- **`q ≤ β` family refutation:** whenever `0 < P.m 0` and `P.q 0 ≤ P.β 0`, the constant `q · e₀`
family solver achieves `succProbability = 1` at `κ = 0` and refutes any bound `ε < 1`. -/
theorem not_sisConcreteGame_succWithin_of_q_le_beta (P : SISParams) (hm : 0 < P.m 0)
    (hqβ : P.q 0 ≤ P.β 0) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (sisConcreteGame P) (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  let z0 : Fin (P.m 0) → ℤ := fun i => if i.val = 0 then (P.q 0 : ℤ) else 0
  let solver : P.Solver := fun κ _ => pure fun i => if i.val = 0 then (P.q κ : ℤ) else 0
  have hsol : ∀ A : Matrix (Fin (P.n 0)) (Fin (P.m 0)) (ZMod (P.q 0)),
      SIS.IsSolution A (P.β 0) z0 := by
    intro A
    refine ⟨?_, ?_, ?_⟩
    · intro hzero
      have h0 := congrFun hzero ⟨0, hm⟩
      exact NeZero.ne (P.q 0) (by simpa [z0] using Int.natCast_eq_zero.mp h0)
    · intro i
      dsimp only [z0]
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hqβ
      · simp
    · ext i
      simp [Matrix.mulVec, dotProduct, z0]
  have h1 : Game.succProbability (sisConcreteGame P solver 0) = 1 := by
    rw [sisConcreteGame, sisExperiment, Game.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, solver]
    rw [pmf_bind_pure_eq_true _ _ fun A => by simp [z0, hsol A], PMF.pure_apply]
    simp
  have hle := h 0 () solver trivial
  rw [h1] at hle
  exact not_lt_of_ge hle hε

end BoundaryRefutations

end Cslib.Crypto
