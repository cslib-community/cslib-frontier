/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.NonMalleableCode
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Non-Malleable Code Security Games, Composition, and Separations

Packages the semantic non-malleable code tampering/simulation definitions and theorems of
`CslibFrontier/Crypto/Primitives/NonMalleableCode.lean` into resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` security games, together with structural
transfers and sharpness separations:

* **Simulation-based non-malleability games (`TamperAdversary`, `nmcRealGame`, `nmcIdealGame`):**
  an adversary chooses a tampering map `adv.tamper n`, a challenge message distribution
  `adv.chooseMsg n`, and a randomized Boolean distinguisher `adv.distinguish n s out`.
  `indistinguishableWithin_of_forall_dist_le` and
  `exists_sim_indistinguishableWithin_of_isNonMalleableCode` lift pointwise statistical-distance
  bounds and `IsNonMalleableCode` into `Game.IndistinguishableWithin`, and
  `isNonMalleableCode_iff_exists_indistinguishableWithin` characterizes `IsNonMalleableCode` over
  `WithinTamperFamily`.
* **Family union, codeword transport, and scheme composition:** `indistinguishableWithin_union`
  combines two tampering families via `unionSim` with error `max (ε₁ n r) (ε₂ n r)`,
  `indistinguishableWithin_mapCodeword` transports concrete non-malleability across codeword
  equivalences `e : ∀ n, C n ≃ C' n`, and `indistinguishableWithin_comp` /
  `isNonMalleableCode_comp` lift inner non-malleability through sequential coding composition
  `CodingScheme.comp`.
* **Identity, constant, and AMD-to-NMC games (`amdNonBotGame`, `amdAdditiveSim`):**
  `indistinguishableWithin_singleton_id` and `indistinguishableWithin_const` give `0`-error
  concrete security for `{id}` and constant tampering;
  `succWithin_amdNonBotGame_of_isStrongAMDNonBot` packages `IsStrongAMDNonBot` in `Game.SuccWithin`;
  `indistinguishableWithin_amdCode_additive`, `indistinguishableWithin_cdfpwAMD_additive`,
  `indistinguishableWithin_cdfpwCubicAMD_additive`, and
  `indistinguishableWithin_cdfpwVecAMD_additive` give explicit additive non-malleability bounds
  without `Classical.choose`.
* **Sharpness separations:** `not_indistinguishableWithin_allFunctions` (`1 / 2` barrier under
  unrestricted tampering `Set.univ`), `not_indistinguishableWithin_det_additive` (`1 / 2` barrier
  for deterministic codes under finite-group additive tampering),
  `not_indistinguishableWithin_idCodingScheme_additive` (`1 - |G n₀|⁻¹` advantage break on
  `idCodingScheme`), `not_indistinguishableWithin_sameSim_const` (advantage `= 1` against the
  `same*`-only simulator under constant tampering), and
  `not_succWithin_amdNonBotGame_of_pointAttacker` /
  `not_succWithin_amdNonBotGame_of_deterministic` (`succProbability = 1` error-detection breaks).

## Main definitions

* `Cslib.Crypto.Primitives.NonMalleableCode.TamperAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.nmcRealGame`,
  `Cslib.Crypto.Primitives.NonMalleableCode.nmcIdealGame`,
  `Cslib.Crypto.Primitives.NonMalleableCode.WithinTamperFamily`: concrete tampering/simulation
  games and tampering-family admissibility.
* `Cslib.Crypto.Primitives.NonMalleableCode.unionSim`,
  `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.mapCodeword`,
  `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.comp`,
  `Cslib.Crypto.Primitives.NonMalleableCode.compSim`: union simulator, codeword equivalence
  transport, and sequential scheme composition.
* `Cslib.Crypto.Primitives.NonMalleableCode.constSim`,
  `Cslib.Crypto.Primitives.NonMalleableCode.amdNonBotGame`,
  `Cslib.Crypto.Primitives.NonMalleableCode.amdAdditiveSim`,
  `Cslib.Crypto.Primitives.NonMalleableCode.idCodingScheme`: explicit constant/AMD simulators,
  strict non-`⊥` AMD tampering game, and identity coding scheme.
* `Cslib.Crypto.Primitives.NonMalleableCode.twoMsgSwapAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.additiveShiftAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.sameSimConstAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.amdPointAttacker`: explicit sharpness attackers.

## Main results

* `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_of_forall_dist_le`,
  `exists_sim_indistinguishableWithin_of_isNonMalleableCode`, and
  `isNonMalleableCode_iff_exists_indistinguishableWithin`:
  bridges and exact equivalence with `IsNonMalleableCode`.
* `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_union`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_mapCodeword`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_comp`,
  `Cslib.Crypto.Primitives.NonMalleableCode.isNonMalleableCode_comp`: structural transfers.
* `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_singleton_id`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_const`,
  `Cslib.Crypto.Primitives.NonMalleableCode.succWithin_amdNonBotGame_of_isStrongAMDNonBot`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_amdCode_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_cdfpwAMD_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_cdfpwCubicAMD_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_cdfpwVecAMD_additive`:
  concrete non-malleability and AMD bounds.
* `Cslib.Crypto.Primitives.NonMalleableCode.half_le_advantage_twoMsgSwapAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_allFunctions`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_det_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.one_sub_card_inv_le_advantage_additiveShiftAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_idCodingScheme_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.advantage_sameSimConstAdversary_eq_one`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_sameSim_const`,
  `Cslib.Crypto.Primitives.NonMalleableCode.succProbability_amdNonBotGame_pointAttacker_eq_one`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_succWithin_amdNonBotGame_of_pointAttacker`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_succWithin_amdNonBotGame_of_deterministic`:
  sharpness refutations and probability-`1` attacks.

## References

* [S. Dziembowski, K. Pietrzak, and D. Wichs, *Non-Malleable Codes*][DziembowskiPietrzakWichs2018].
* [R. Cramer, Y. Dodis, S. Fehr, C. Padró, and D. Wichs, *Detection of Algebraic Manipulation with
  Applications to Robust Secret Sharing and Fuzzy Extractors*][CramerDodisFehrPadroWichs2008],
  Section 2.1, Theorem 2, pp. 476–477.
-/

public section

namespace Cslib.Crypto.Primitives.NonMalleableCode

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Simulation-Based Non-Malleability Games and Characterization -/

/-- Concrete adversary against a family of coding schemes `cs : ∀ n, CodingScheme (S n) (C n)`:
selects a tampering function `tamper n`, a challenge message distribution `chooseMsg n`, and a
randomized Boolean distinguisher `distinguish n s out` given the chosen message `s` and the
decoded or simulated outcome `out : Option (S n)`. -/
structure TamperAdversary (S C : ℕ → Type*) where
  /-- Tampering function applied to the codeword at security parameter `n`. -/
  tamper : ∀ n, C n → C n
  /-- Distribution over challenge messages at security parameter `n`. -/
  chooseMsg : ∀ n, PMF (S n)
  /-- Randomized Boolean distinguisher receiving the challenge message and outcome. -/
  distinguish : ∀ n, S n → Option (S n) → PMF Bool

/-- Concrete real non-malleability experiment: sample `s ← adv.chooseMsg n`, execute
`tamperExp (cs n) (adv.tamper n) s`, and run `adv.distinguish n s`. -/
@[expose] noncomputable def nmcRealGame {S C : ℕ → Type*}
    (cs : ∀ n, CodingScheme (S n) (C n)) (adv : TamperAdversary S C) (n : ℕ) : Game :=
  (adv.chooseMsg n).bind fun s =>
    (tamperExp (cs n) (adv.tamper n) s).bind (adv.distinguish n s)

/-- Concrete ideal non-malleability experiment for simulator `sim` depending only on `n` and
`adv.tamper n` (strictly independent of the challenge message `s`): sample `s ← adv.chooseMsg n`,
evaluate `evalSim (sim n (adv.tamper n)) s`, and run `adv.distinguish n s`. -/
@[expose] noncomputable def nmcIdealGame {S C : ℕ → Type*}
    (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    (adv : TamperAdversary S C) (n : ℕ) : Game :=
  (adv.chooseMsg n).bind fun s =>
    (evalSim (sim n (adv.tamper n)) s).bind (adv.distinguish n s)

/-- Canonical admissibility predicate restricting `adv.tamper n` to `ℱ n`. -/
@[expose] def WithinTamperFamily {S C : ℕ → Type*} (ℱ : ∀ n, Set (C n → C n))
    (n : ℕ) (_ : Unit) (adv : TamperAdversary S C) : Prop :=
  adv.tamper n ∈ ℱ n

/-- Lift a pointwise statistical-distance bound for an explicit simulator `sim` into concrete
`Game.IndistinguishableWithin` over any `Within` whose admitted adversaries tamper inside `ℱ n`.
-/
theorem indistinguishableWithin_of_forall_dist_le {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Fintype (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (ℱ : ∀ n, Set (C n → C n)) (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε : ℕ → ℝ≥0)
    (hℱ : ∀ n r adv, Within n r adv → adv.tamper n ∈ ℱ n)
    (hdist : ∀ n, ∀ f ∈ ℱ n, ∀ s : S n,
      dist (tamperExp (cs n) f s) (evalSim (sim n f) s) ≤ ε n) :
    Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within
      (fun n _ => ε n) := by
  intro n r adv hadv
  refine Game.advantage_bind_le_nnreal (adv.chooseMsg n) _ _ fun s => ?_
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact (Cslib.Probability.PMF.abs_bind_apply_toReal_sub_le_dist _ _ _ true).trans
    (hdist n (adv.tamper n) (hℱ n r adv hadv) s)

/-- Lift `∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n)` into an existential simulator witnessing
concrete `Game.IndistinguishableWithin` over any `Within` whose adversaries tamper inside `ℱ n`. -/
theorem exists_sim_indistinguishableWithin_of_isNonMalleableCode {S C : ℕ → Type*}
    {Resource : Type*} [∀ n, Fintype (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (ℱ : ∀ n, Set (C n → C n)) (Within : ℕ → Resource → TamperAdversary S C → Prop)
    (ε : ℕ → ℝ≥0) (hNMC : ∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n))
    (hℱ : ∀ n r adv, Within n r adv → adv.tamper n ∈ ℱ n) :
    ∃ sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))),
      Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within
        (fun n _ => ε n) := by
  classical
  let sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))) := fun n f =>
    if hf : f ∈ ℱ n then Classical.choose (hNMC n f hf) else PMF.pure none
  refine ⟨sim, indistinguishableWithin_of_forall_dist_le cs ℱ sim Within ε hℱ fun n f hf s => ?_⟩
  simp only [sim, hf, ↓reduceDIte]
  exact Classical.choose_spec (hNMC n f hf) s

/-- Exact characterization of `IsNonMalleableCode` as `Game.IndistinguishableWithin` over
`WithinTamperFamily`. -/
theorem isNonMalleableCode_iff_exists_indistinguishableWithin {S C : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (cs : ∀ n, CodingScheme (S n) (C n)) (ℱ : ∀ n, Set (C n → C n)) (ε : ℕ → ℝ≥0) :
    (∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n)) ↔
      ∃ sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))),
        Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim)
          (WithinTamperFamily ℱ) (fun n _ => ε n) := by
  classical
  refine ⟨fun h => exists_sim_indistinguishableWithin_of_isNonMalleableCode cs ℱ
      (WithinTamperFamily ℱ) ε h fun _ _ _ hmem => hmem, ?_⟩
  rintro ⟨sim, hsim⟩ n f hf
  refine ⟨sim n f, fun s => ?_⟩
  let adv : TamperAdversary S C :=
    { tamper := fun m => if hm : m = n then hm ▸ f else id
      chooseMsg := fun m =>
        if hm : m = n then hm ▸ PMF.pure s else PMF.pure (Classical.arbitrary (S m))
      distinguish := fun m =>
        if hm : m = n then
          hm ▸ fun _ y => PMF.pure (decide (evalSim (sim n f) s y < tamperExp (cs n) f s y))
        else fun _ _ => PMF.pure false }
  have hwithin : WithinTamperFamily ℱ n () adv := by simpa [WithinTamperFamily, adv] using hf
  have hreal : nmcRealGame cs adv n =
      (tamperExp (cs n) f s).map
        fun y => decide (evalSim (sim n f) s y < tamperExp (cs n) f s y) := by
    simp only [nmcRealGame, adv, dite_true, PMF.pure_bind]
    rfl
  have hideal : nmcIdealGame sim adv n =
      (evalSim (sim n f) s).map
        fun y => decide (evalSim (sim n f) s y < tamperExp (cs n) f s y) := by
    simp only [nmcIdealGame, adv, dite_true, PMF.pure_bind]
    rfl
  have hadv := hsim n () adv hwithin
  rw [hreal, hideal] at hadv
  have hevt := (Game.closeTo_iff_advantage_le.mpr hadv) {true}
  simp only [PMF.toOuterMeasure_map_apply] at hevt
  have hset : (fun y => decide (evalSim (sim n f) s y < tamperExp (cs n) f s y)) ⁻¹' {true} =
      {y | evalSim (sim n f) s y < tamperExp (cs n) f s y} := by
    ext y
    simp
  rw [hset] at hevt
  have htsub := Cslib.Probability.PMF.toOuterMeasure_eq_add_tsum_tsub
    (tamperExp (cs n) f s) (evalSim (sim n f) s)
    (s := {y | evalSim (sim n f) s y < tamperExp (cs n) f s y})
    (fun _ hy => le_of_lt hy) fun _ hy => not_lt.1 hy
  rw [htsub] at hevt
  have hle : ∑' y, (tamperExp (cs n) f s y - evalSim (sim n f) s y) ≤ (ε n : ℝ≥0∞) :=
    (ENNReal.add_le_add_iff_left (PMF.toOuterMeasure_ne_top _ _)).mp hevt
  exact Cslib.Probability.closeTo_coe_iff_dist_le.mp
    (Cslib.Probability.closeTo_iff_tsum_tsub_le.mpr hle)

/-! ### 2. Family Union, Codeword Equivalence Transport, and Scheme Composition -/

/-- Simulator combining `sim₁` on `ℱ₁` and `sim₂` elsewhere. -/
@[expose] noncomputable def unionSim {S C : ℕ → Type*} (ℱ₁ : ∀ n, Set (C n → C n))
    (sim₁ sim₂ : ∀ n, (C n → C n) → PMF (Option (Option (S n)))) :
    ∀ n, (C n → C n) → PMF (Option (Option (S n))) := fun n f =>
  letI := Classical.propDecidable
  if f ∈ ℱ₁ n then sim₁ n f else sim₂ n f

/-- Union transfer: if `(cs, sim₁)` is `ε₁`-indistinguishable on `Within ∧ (tamper ∈ ℱ₁)` and
`(cs, sim₂)` is `ε₂`-indistinguishable on `Within ∧ (tamper ∈ ℱ₂)`, then `unionSim ℱ₁ sim₁ sim₂`
achieves error `max (ε₁ n r) (ε₂ n r)` against `ℱ₁ n ∪ ℱ₂ n`. -/
theorem indistinguishableWithin_union {S C : ℕ → Type*} {Resource : Type*}
    (cs : ∀ n, CodingScheme (S n) (C n)) (ℱ₁ ℱ₂ : ∀ n, Set (C n → C n))
    (sim₁ sim₂ : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε₁ ε₂ : ℕ → Resource → ℝ≥0)
    (h₁ : Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim₁)
      (fun n r adv => Within n r adv ∧ adv.tamper n ∈ ℱ₁ n) ε₁)
    (h₂ : Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim₂)
      (fun n r adv => Within n r adv ∧ adv.tamper n ∈ ℱ₂ n) ε₂)
    (hUnion : ∀ n r adv, Within n r adv → adv.tamper n ∈ ℱ₁ n ∪ ℱ₂ n) :
    Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame (unionSim ℱ₁ sim₁ sim₂)) Within
      (fun n r => max (ε₁ n r) (ε₂ n r)) := by
  classical
  intro n r adv hadv
  rcases hUnion n r adv hadv with hf1 | hf2
  · have hideal : nmcIdealGame (unionSim ℱ₁ sim₁ sim₂) adv n = nmcIdealGame sim₁ adv n := by
      simp [nmcIdealGame, unionSim, hf1]
    rw [hideal]
    exact (h₁ n r adv ⟨hadv, hf1⟩).trans (le_max_left _ _)
  · by_cases hf1 : adv.tamper n ∈ ℱ₁ n
    · have hideal : nmcIdealGame (unionSim ℱ₁ sim₁ sim₂) adv n = nmcIdealGame sim₁ adv n := by
        simp [nmcIdealGame, unionSim, hf1]
      rw [hideal]
      exact (h₁ n r adv ⟨hadv, hf1⟩).trans (le_max_left _ _)
    · have hideal : nmcIdealGame (unionSim ℱ₁ sim₁ sim₂) adv n = nmcIdealGame sim₂ adv n := by
        simp [nmcIdealGame, unionSim, hf1]
      rw [hideal]
      exact (h₂ n r adv ⟨hadv, hf2⟩).trans (le_max_right _ _)

/-- Transport a `CodingScheme` along a codeword equivalence `e : C ≃ C'`. -/
@[expose] noncomputable def CodingScheme.mapCodeword {S C C' : Type*}
    (cs : CodingScheme S C) (e : C ≃ C') : CodingScheme S C' where
  encode s := (cs.encode s).map e
  decode c' := cs.decode (e.symm c')
  correct s c' hc' := by
    rcases (PMF.mem_support_map_iff _ _ _).mp hc' with ⟨c, hc, rfl⟩
    simpa only [Equiv.symm_apply_apply] using cs.correct s c hc

/-- Conjugation law for `tamperExp` under `CodingScheme.mapCodeword`. -/
@[simp] theorem tamperExp_mapCodeword {S C C' : Type*} (cs : CodingScheme S C)
    (e : C ≃ C') (f' : C' → C') (s : S) :
    tamperExp (cs.mapCodeword e) f' s = tamperExp cs (fun c => e.symm (f' (e c))) s := by
  simp [tamperExp, CodingScheme.mapCodeword, PMF.map_comp, Function.comp_def]

/-- Concrete codeword-transport transfer: `Game.IndistinguishableWithin` transfers from `cs` to
`fun n => (cs n).mapCodeword (e n)` under conjugation `c ↦ (e n).symm (f' (e n c))`. -/
theorem indistinguishableWithin_mapCodeword {S C C' : ℕ → Type*}
    {SourceResource TargetResource : Type*}
    (cs : ∀ n, CodingScheme (S n) (C n)) (e : ∀ n, C n ≃ C' n)
    (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    {SourceWithin : ℕ → SourceResource → TamperAdversary S C → Prop}
    {TargetWithin : ℕ → TargetResource → TamperAdversary S C' → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r (adv' : TamperAdversary S C'), TargetWithin n r adv' →
      SourceWithin n (mapRes n r)
        ⟨fun k c => (e k).symm (adv'.tamper k (e k c)), adv'.chooseMsg, adv'.distinguish⟩) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (cs n).mapCodeword (e n))
      (nmcIdealGame fun n f' => sim n (fun c => (e n).symm (f' (e n c))))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r adv' hadv'
  have hreal : nmcRealGame (fun n => (cs n).mapCodeword (e n)) adv' n =
      nmcRealGame cs
        ⟨fun k c => (e k).symm (adv'.tamper k (e k c)), adv'.chooseMsg, adv'.distinguish⟩ n := by
    simp only [nmcRealGame, tamperExp_mapCodeword]
  rw [hreal]
  exact hsec n (mapRes n r) _ (hWithin n r adv' hadv')

/-- Sequential composition of an outer scheme `cs₁ : CodingScheme S M` with an inner scheme
`cs₂ : CodingScheme M C`: encode `s` via `(cs₁.encode s).bind cs₂.encode` and decode `c` via
`(cs₂.decode c).bind cs₁.decode`. -/
@[expose] noncomputable def CodingScheme.comp {S M C : Type*}
    (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C) : CodingScheme S C where
  encode s := (cs₁.encode s).bind cs₂.encode
  decode c := (cs₂.decode c).bind cs₁.decode
  correct s c hc := by
    rcases (PMF.mem_support_bind_iff _ _ _).mp hc with ⟨m, hm, hc'⟩
    rw [cs₂.correct m c hc', Option.bind_some, cs₁.correct s m hm]

/-- Lift an inner simulator `sim₂ : PMF (Option (Option M))` across an outer decoder `cs₁.decode`,
preserving `none` (`same*`) and mapping `some d` to `some (d.bind cs₁.decode)`. -/
@[expose] noncomputable def compSim {S M : Type*} (cs₁ : CodingScheme S M)
    (sim₂ : PMF (Option (Option M))) : PMF (Option (Option S)) :=
  sim₂.map (Option.map (Option.bind · cs₁.decode))

private theorem evalSim_compSim {S M : Type*} (cs₁ : CodingScheme S M)
    (sim₂ : PMF (Option (Option M))) {s : S} {m : M} (hm : m ∈ (cs₁.encode s).support) :
    (evalSim sim₂ m).map (Option.bind · cs₁.decode) = evalSim (compSim cs₁ sim₂) s := by
  simp only [evalSim, compSim, PMF.map_comp]
  congr 1
  funext o
  cases o with
  | none => simpa using cs₁.correct s m hm
  | some d => rfl

private theorem tamperExp_comp {S M C : Type*} (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C)
    (f : C → C) (s : S) :
    tamperExp (cs₁.comp cs₂) f s =
      (cs₁.encode s).bind fun m => (tamperExp cs₂ f m).map (Option.bind · cs₁.decode) := by
  simp [tamperExp, CodingScheme.comp, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Concrete composition transfer: if an inner scheme family `cs₂` is concretely indistinguishable
from `sim₂`, then `fun n => (cs₁ n).comp (cs₂ n)` is concretely indistinguishable from `compSim`
with no error amplification. -/
theorem indistinguishableWithin_comp {S M C : ℕ → Type*} {SourceResource TargetResource : Type*}
    (cs₁ : ∀ n, CodingScheme (S n) (M n)) (cs₂ : ∀ n, CodingScheme (M n) (C n))
    (sim₂ : ∀ n, (C n → C n) → PMF (Option (Option (M n))))
    {SourceWithin : ℕ → SourceResource → TamperAdversary M C → Prop}
    {TargetWithin : ℕ → TargetResource → TamperAdversary S C → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h₂ : Game.IndistinguishableWithin (nmcRealGame cs₂) (nmcIdealGame sim₂) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r (adv : TamperAdversary S C), TargetWithin n r adv →
      SourceWithin n (mapRes n r)
        ⟨adv.tamper, fun k => (adv.chooseMsg k).bind (cs₁ k).encode,
          fun k m outM => match (cs₁ k).decode m with
            | some s => adv.distinguish k s (outM.bind (cs₁ k).decode)
            | none => PMF.pure false⟩) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (cs₁ n).comp (cs₂ n))
      (nmcIdealGame fun n f => compSim (cs₁ n) (sim₂ n f))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r adv hadv
  let adv₂ : TamperAdversary M C :=
    ⟨adv.tamper, fun k => (adv.chooseMsg k).bind (cs₁ k).encode,
      fun k m outM => match (cs₁ k).decode m with
        | some s => adv.distinguish k s (outM.bind (cs₁ k).decode)
        | none => PMF.pure false⟩
  have hreal : nmcRealGame (fun k => (cs₁ k).comp (cs₂ k)) adv n = nmcRealGame cs₂ adv₂ n := by
    simp only [nmcRealGame, adv₂, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [tamperExp_comp, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
    simp [(cs₁ n).correct s m hm, PMF.bind_map, Function.comp_def]
  have hideal : nmcIdealGame (fun k f => compSim (cs₁ k) (sim₂ k f)) adv n =
      nmcIdealGame sim₂ adv₂ n := by
    simp only [nmcIdealGame, adv₂, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [← PMF.bind_const ((cs₁ n).encode s)
      ((evalSim (compSim (cs₁ n) (sim₂ n (adv.tamper n))) s).bind (adv.distinguish n s))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
    rw [← evalSim_compSim (cs₁ n) (sim₂ n (adv.tamper n)) hm, PMF.bind_map]
    simp [(cs₁ n).correct s m hm, Function.comp_def]
  rw [hreal, hideal]
  exact h₂ n (mapRes n r) adv₂ (hWithin n r adv hadv)

/-- `IsNonMalleableCode` composition: any outer scheme `cs₁ : CodingScheme S M` composed with an
inner `ε`-non-malleable scheme `cs₂ : CodingScheme M C` yields an `ε`-non-malleable scheme
`cs₁.comp cs₂` against the same tampering family `ℱ`. -/
theorem isNonMalleableCode_comp {S M C : Type*} [Fintype S] [Fintype M]
    (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C) {ℱ : Set (C → C)} {ε : ℝ}
    (h₂ : IsNonMalleableCode cs₂ ℱ ε) :
    IsNonMalleableCode (cs₁.comp cs₂) ℱ ε := by
  intro f hf
  obtain ⟨sim₂, hsim₂⟩ := h₂ f hf
  refine ⟨compSim cs₁ sim₂, fun s => ?_⟩
  obtain ⟨m₀, _⟩ := (cs₁.encode s).support_nonempty
  have hε : 0 ≤ ε := dist_nonneg.trans (hsim₂ m₀)
  rw [tamperExp_comp]
  refine (Cslib.Probability.closeTo_ofReal_iff_dist_le hε).mp ?_
  rw [← PMF.bind_const (cs₁.encode s) (evalSim (compSim cs₁ sim₂) s)]
  refine Cslib.Probability.CloseTo.bind_right (cs₁.encode s) fun m hm => ?_
  rw [← evalSim_compSim cs₁ sim₂ hm]
  exact (Cslib.Probability.closeTo_of_dist_le_ofReal (hsim₂ m)).map _

/-! ### 3. Identity, Constant, and Additive AMD Security Games -/

/-- Every coding scheme family is concretely `0`-indistinguishable from the `same*`-only
simulator against identity tampering. -/
theorem indistinguishableWithin_singleton_id {S C : ℕ → Type*} {Resource : Type*}
    (cs : ∀ n, CodingScheme (S n) (C n))
    (Within : ℕ → Resource → TamperAdversary S C → Prop)
    (hId : ∀ n r adv, Within n r adv → adv.tamper n = id) :
    Game.IndistinguishableWithin (nmcRealGame cs)
      (nmcIdealGame fun _ _ => PMF.pure none) Within (fun _ _ => 0) := by
  intro n r adv hadv
  have heq : nmcRealGame cs adv n = nmcIdealGame (fun _ _ => PMF.pure none) adv n := by
    simp only [nmcRealGame, nmcIdealGame, hId n r adv hadv, tamperExp_id, evalSim_pure_none]
  rw [heq, Game.advantage_self]

/-- Fixed-output simulator for constant tampering functions: decodes the constant output image
(or defaults to `same*` on an empty codeword type). -/
@[expose] noncomputable def constSim {S C : ℕ → Type*} (cs : ∀ n, CodingScheme (S n) (C n)) :
    ∀ n, (C n → C n) → PMF (Option (Option (S n))) := fun n f =>
  letI := Classical.propDecidable
  if h : Nonempty (C n) then PMF.pure (some ((cs n).decode (f h.some))) else PMF.pure none

/-- Every coding scheme family is concretely `0`-indistinguishable from `constSim cs` against
constant tampering functions. -/
theorem indistinguishableWithin_const {S C : ℕ → Type*} {Resource : Type*}
    (cs : ∀ n, CodingScheme (S n) (C n))
    (Within : ℕ → Resource → TamperAdversary S C → Prop)
    (hConst : ∀ n r adv, Within n r adv → ∃ c₀ : C n, adv.tamper n = Function.const (C n) c₀) :
    Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame (constSim cs)) Within
      (fun _ _ => 0) := by
  intro n r adv hadv
  obtain ⟨c₀, htamper⟩ := hConst n r adv hadv
  have heq : nmcRealGame cs adv n = nmcIdealGame (constSim cs) adv n := by
    simp only [nmcRealGame, nmcIdealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    obtain ⟨c, _⟩ := ((cs n).encode s).support_nonempty
    have hne : Nonempty (C n) := ⟨c⟩
    have htamperExp : tamperExp (cs n) (adv.tamper n) s = PMF.pure ((cs n).decode c₀) := by
      rw [tamperExp, htamper]
      exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ ((cs n).decode c₀))
        fun _ _ => rfl).trans (PMF.map_const _ _)
    have hsim : evalSim (constSim cs n (adv.tamper n)) s = PMF.pure ((cs n).decode c₀) := by
      simp [constSim, hne, htamper]
    rw [htamperExp, hsim]
  rw [heq, Game.advantage_self]

/-- Concrete strict non-`⊥` algebraic manipulation detection tampering game for an `AMDCode`
family `C`: sample `(s, Δ) ← adv n` and `c ← (C n).encode s`, and win iff `Δ ≠ 0` and
`(C n).decode (c + Δ) ≠ none`. -/
@[expose] noncomputable def amdNonBotGame {S G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (C : ∀ n, AMDCode (S n) (G n)) (adv : ∀ n, PMF (S n × G n)) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (adv n).bind fun p =>
    ((C n).encode p.1).map fun c => decide (p.2 ≠ 0 ∧ (C n).decode (c + p.2) ≠ none)

/-- Strict non-`⊥` AMD security `IsStrongAMDNonBot` yields `Game.SuccWithin` over arbitrary
`{Within}`. -/
theorem succWithin_amdNonBotGame_of_isStrongAMDNonBot {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] (C : ∀ n, AMDCode (S n) (G n)) (ε : ℕ → ℝ≥0)
    (hC : ∀ n, (C n).IsStrongAMDNonBot (ε n))
    (Within : ℕ → Resource → (∀ n, PMF (S n × G n)) → Prop) :
    Game.SuccWithin (amdNonBotGame C) Within (fun n _ => ε n) := by
  intro n _ adv _
  have hle : (amdNonBotGame C adv n) true ≤ (ε n : ℝ≥0∞) := by
    rw [amdNonBotGame]
    refine Cslib.Probability.PMF.bind_apply_le_on_support (adv n) fun ⟨s, Δ⟩ _ => ?_
    rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    by_cases hΔ : Δ = 0
    · simp [hΔ]
    · refine (MeasureTheory.measure_mono (μ := ((C n).encode s).toOuterMeasure) ?_).trans
        (hC n s Δ hΔ)
      exact fun _ hc => hc.2
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Explicit additive-tampering simulator for `AMDCode`s: returns `same*` (`none`) when `f 0 = 0`
(i.e. zero offset) and `some none` (`⊥`) otherwise. -/
@[expose] noncomputable def amdAdditiveSim {S G : Type*} [AddCommGroup G] :
    (G → G) → PMF (Option (Option S)) := fun f =>
  letI := Classical.propDecidable
  if f 0 = 0 then PMF.pure none else PMF.pure (some none)

/-- Explicit AMD-to-NMC transfer: any strict non-`⊥` `(ε n)`-strong AMD code family `C` is
concretely `Game.IndistinguishableWithin` from `amdAdditiveSim` against additive offsets
`c ↦ c + Δ`. -/
theorem indistinguishableWithin_amdCode_additive {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] (C : ∀ n, AMDCode (S n) (G n))
    (Within : ℕ → Resource → TamperAdversary S G → Prop) (ε : ℕ → ℝ≥0)
    (hC : ∀ n, (C n).IsStrongAMDNonBot (ε n))
    (hAdd : ∀ n r adv, Within n r adv → ∃ Δ : G n, adv.tamper n = (· + Δ)) :
    Game.IndistinguishableWithin (nmcRealGame fun n => (C n).toCodingScheme)
      (nmcIdealGame fun _ => amdAdditiveSim) Within (fun n _ => ε n) := by
  intro n r adv hadv
  obtain ⟨Δ, htamper⟩ := hAdd n r adv hadv
  refine Game.advantage_bind_le_nnreal (adv.chooseMsg n) _ _ fun s => ?_
  by_cases hΔ : Δ = 0
  · have hsame : tamperExp (C n).toCodingScheme (adv.tamper n) s =
        evalSim (amdAdditiveSim (adv.tamper n)) s := by
      have htamperExp : tamperExp (C n).toCodingScheme (adv.tamper n) s = PMF.pure (some s) := by
        rw [tamperExp, htamper, hΔ]
        exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ (some s))
          fun c hc => by
            simpa only [AMDCode.toCodingScheme, add_zero, Function.const_apply] using
              (C n).correct s c hc).trans (PMF.map_const _ _)
      have hsim : evalSim (amdAdditiveSim (adv.tamper n)) s = PMF.pure (some s) := by
        simp [amdAdditiveSim, htamper, hΔ]
      rw [htamperExp, hsim]
    rw [hsame, Game.advantage_self]
    exact zero_le
  · have hclose : CloseTo (tamperExp (C n).toCodingScheme (adv.tamper n) s) (PMF.pure none)
        (ε n) := by
      refine Cslib.Probability.closeTo_pure_iff.mpr ?_
      rw [tamperExp, htamper, PMF.toOuterMeasure_map_apply]
      exact hC n s Δ hΔ
    have hsim : evalSim (amdAdditiveSim (adv.tamper n)) s = PMF.pure none := by
      simp [amdAdditiveSim, htamper, hΔ]
    rw [hsim]
    exact Game.closeTo_iff_advantage_le.mp (hclose.bind_left (adv.distinguish n s))

/-- Concrete `Game.IndistinguishableWithin` additive non-malleability for the CDFPW generalized
polynomial AMD code family `cdfpwAMD (F n) (d n)`. -/
theorem indistinguishableWithin_cdfpwAMD_additive {F : ℕ → Type*} {Resource : Type*}
    [∀ n, CommRing (F n)] [∀ n, IsDomain (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (d : ℕ → ℕ) (hchar : ∀ n, ((d n + 2 : ℕ) : F n) ≠ 0)
    (Within : ℕ → Resource → TamperAdversary (fun n => Fin (d n) → F n)
      (fun n => (Fin (d n) → F n) × F n × F n) → Prop)
    (hAdd : ∀ n r adv, Within n r adv →
      ∃ Δ : (Fin (d n) → F n) × F n × F n, adv.tamper n = (· + Δ)) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (AMDCode.cdfpwAMD (F n) (d n)).toAMDCode.toCodingScheme)
      (nmcIdealGame fun _ => amdAdditiveSim) Within
      (fun n _ => ((d n + 1 : ℕ) : ℝ≥0) / Fintype.card (F n)) := by
  refine indistinguishableWithin_amdCode_additive
    (fun n => (AMDCode.cdfpwAMD (F n) (d n)).toAMDCode) Within _ (fun n => ?_) hAdd
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  exact AMDCode.cdfpwAMD_isStrongAMDNonBot (d n) (hchar n)

/-- Concrete `Game.IndistinguishableWithin` additive non-malleability for the scalar cubic CDFPW
AMD code family `cdfpwCubicAMD (F n)` (`char ≠ 3`, including `GF(2 ^ k)`). -/
theorem indistinguishableWithin_cdfpwCubicAMD_additive {F : ℕ → Type*} {Resource : Type*}
    [∀ n, CommRing (F n)] [∀ n, IsDomain (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hchar : ∀ n, (3 : F n) ≠ 0)
    (Within : ℕ → Resource → TamperAdversary F (fun n => F n × F n × F n) → Prop)
    (hAdd : ∀ n r adv, Within n r adv → ∃ Δ : F n × F n × F n, adv.tamper n = (· + Δ)) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (AMDCode.cdfpwCubicAMD (F n)).toAMDCode.toCodingScheme)
      (nmcIdealGame fun _ => amdAdditiveSim) Within
      (fun n _ => (2 : ℝ≥0) / Fintype.card (F n)) := by
  refine indistinguishableWithin_amdCode_additive
    (fun n => (AMDCode.cdfpwCubicAMD (F n)).toAMDCode) Within _ (fun n => ?_) hAdd
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
    ENNReal.coe_natCast]
  exact AMDCode.cdfpwCubicAMD_isStrongAMDNonBot (hchar n)

/-- Concrete `Game.IndistinguishableWithin` additive non-malleability for the vector-packed CDFPW
AMD code family `cdfpwVecAMD (F n) (d n)`. -/
theorem indistinguishableWithin_cdfpwVecAMD_additive {F : ℕ → Type*} {Resource : Type*}
    [∀ n, CommRing (F n)] [∀ n, IsDomain (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (d : ℕ → ℕ) (hchar : ∀ n, ((d n + 2 : ℕ) : F n) ≠ 0)
    (Within : ℕ → Resource → TamperAdversary (fun n => Fin (d n) → F n)
      (fun n => (Fin (d n) ⊕ Unit ⊕ Unit) → F n) → Prop)
    (hAdd : ∀ n r adv, Within n r adv →
      ∃ Δ : (Fin (d n) ⊕ Unit ⊕ Unit) → F n, adv.tamper n = (· + Δ)) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (AMDCode.cdfpwVecAMD (F n) (d n)).toCodingScheme)
      (nmcIdealGame fun _ => amdAdditiveSim) Within
      (fun n _ => ((d n + 1 : ℕ) : ℝ≥0) / Fintype.card (F n)) := by
  refine indistinguishableWithin_amdCode_additive
    (fun n => AMDCode.cdfpwVecAMD (F n) (d n)) Within _ (fun n => ?_) hAdd
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  exact AMDCode.cdfpwVecAMD_isStrongAMDNonBot (d n) (hchar n)

/-! ### 4. Identity Codes and Sharpness Separations -/

/-- The trivial identity coding scheme (`encode s = PMF.pure s`, `decode c = some c`). -/
@[expose] noncomputable def idCodingScheme (S : Type*) : CodingScheme S S where
  encode := PMF.pure
  decode := some
  correct _ _ hc := by
    rw [PMF.support_pure] at hc
    rw [Set.mem_singleton_iff.mp hc]

/-- Deterministic two-message swap distinguisher at parameter `n₀`: tampers with `f`, chooses
`s₀` or `s₁` uniformly at random, and accepts iff `s₀` tampers to `some s₁` and `s₁` tampers to
`d₁`. -/
@[expose] noncomputable def twoMsgSwapAdversary {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (n₀ : ℕ) (s₀ s₁ : S n₀) (f : C n₀ → C n₀) (d₁ : Option (S n₀)) : TamperAdversary S C :=
  letI := Classical.propDecidable
  { tamper := fun m => if hm : m = n₀ then hm ▸ f else id
    chooseMsg := fun m =>
      if hm : m = n₀ then hm ▸ (PMF.uniformOfFintype Bool).map (fun b => if b then s₁ else s₀)
      else PMF.pure (Classical.arbitrary (S m))
    distinguish := fun m =>
      if hm : m = n₀ then
        hm ▸ fun s out => PMF.pure (decide (if s = s₀ then out = some s₁ else out = d₁))
      else fun _ _ => PMF.pure false }

private theorem evalSim_apply_of_ne {S : Type*} (sim : PMF (Option (Option S)))
    {s : S} {d : Option S} (hsd : d ≠ some s) :
    evalSim sim s d = sim (some d) := by
  rw [evalSim, PMF.map_apply, tsum_eq_single (some d)]
  · simp
  · intro o ho
    cases o with
    | none => simp [hsd]
    | some d' =>
      have hne : d ≠ d' := fun h => ho (by rw [h])
      simp [hne]

/-- Direct `1 / 2` advantage lower bound for `twoMsgSwapAdversary` whenever tampering maps `s₀` to
`some s₁` and `s₁` to `d₁ ≠ some s₁`. -/
theorem half_le_advantage_twoMsgSwapAdversary {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (cs : ∀ n, CodingScheme (S n) (C n)) (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    {n₀ : ℕ} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) (f : C n₀ → C n₀) {d₁ : Option (S n₀)}
    (hd₁ : d₁ ≠ some s₁) (h0 : tamperExp (cs n₀) f s₀ = PMF.pure (some s₁))
    (h1 : tamperExp (cs n₀) f s₁ = PMF.pure d₁) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (nmcRealGame cs (twoMsgSwapAdversary n₀ s₀ s₁ f d₁) n₀)
        (nmcIdealGame sim (twoMsgSwapAdversary n₀ s₀ s₁ f d₁) n₀) := by
  classical
  let adv := twoMsgSwapAdversary (C := C) n₀ s₀ s₁ f d₁
  have hreal : nmcRealGame cs adv n₀ = PMF.pure true := by
    simp only [nmcRealGame, adv, twoMsgSwapAdversary, dite_true, PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun b _ => ?_).trans (PMF.bind_const _ _)
    cases b
    · simp [h0]
    · simp [h1, hne.symm]
  have hideal : (nmcIdealGame sim adv n₀) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hfalse : ((evalSim (sim n₀ f) s₀).bind
        fun out => PMF.pure (decide (out = some s₁))) true = sim n₀ f (some (some s₁)) := by
      rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true',
        evalSim_apply_of_ne _ (fun h => hne (Option.some.inj h).symm)]
    have htrue : ((evalSim (sim n₀ f) s₁).bind
        fun out => PMF.pure (decide (out = d₁))) true = sim n₀ f (some d₁) := by
      rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', evalSim_apply_of_ne _ hd₁]
    simp only [nmcIdealGame, adv, twoMsgSwapAdversary, dite_true, PMF.bind_map]
    rw [PMF.bind_apply, tsum_bool]
    simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Bool.false_eq_true, ↓reduceIte, hne.symm]
    rw [hfalse, htrue, ← mul_add]
    have hsum : sim n₀ f (some (some s₁)) + sim n₀ f (some d₁) ≤ 1 := by
      have hne' : (some (some s₁) : Option (Option (S n₀))) ≠ some d₁ :=
        fun h => hd₁ (Option.some.inj h).symm
      calc sim n₀ f (some (some s₁)) + sim n₀ f (some d₁)
          = ∑ o ∈ ({some (some s₁), some d₁} : Finset (Option (Option (S n₀)))), sim n₀ f o := by
              rw [Finset.sum_pair hne']
        _ ≤ ∑' o, sim n₀ f o := sum_le_tsum _
        _ = 1 := (sim n₀ f).tsum_coe
    calc (2 : ℝ≥0∞)⁻¹ * (sim n₀ f (some (some s₁)) + sim n₀ f (some d₁))
        ≤ (2 : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum zero_le
      _ = (2 : ℝ≥0∞)⁻¹ := mul_one _
  have hsucc : (nmcIdealGame sim adv n₀).succProbability ≤ 2⁻¹ := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]
    exact hideal
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact le_tsub_of_add_le_left ((add_le_add_left hsucc (1 / 2)).trans (by norm_num))

/-- `1 / 2` barrier under unrestricted tampering (`Set.univ` or any `Within` admitting all
adversaries at `(n₀, r₀)`): when `|S n₀| ≥ 2`, no simulator achieves `ε n₀ r₀ < 1 / 2`. -/
theorem not_indistinguishableWithin_allFunctions {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hcard : 2 ≤ Fintype.card (S n₀)) (hε : ε n₀ r₀ < 1 / 2)
    (hWithin : ∀ adv : TamperAdversary S C, Within n₀ r₀ adv) :
    ¬ ∃ sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))),
      Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within ε := by
  classical
  rintro ⟨sim, hsim⟩
  obtain ⟨s₀, s₁, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  obtain ⟨c₀, hc₀⟩ := ((cs n₀).encode s₀).support_nonempty
  obtain ⟨c₁, hc₁⟩ := ((cs n₀).encode s₁).support_nonempty
  let f : C n₀ → C n₀ := fun c => if (cs n₀).decode c = some s₀ then c₁ else c₀
  have h0 : tamperExp (cs n₀) f s₀ = PMF.pure (some s₁) := by
    rw [tamperExp]
    exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ (some s₁))
      fun c hc => by
        have hdec : (cs n₀).decode c = some s₀ := (cs n₀).correct s₀ c hc
        simpa only [f, hdec, ↓reduceIte, Function.const_apply] using
          (cs n₀).correct s₁ c₁ hc₁).trans (PMF.map_const _ _)
  have h1 : tamperExp (cs n₀) f s₁ = PMF.pure (some s₀) := by
    rw [tamperExp]
    exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ (some s₀))
      fun c hc => by
        have hdec : (cs n₀).decode c = some s₁ := (cs n₀).correct s₁ c hc
        have hne' : (cs n₀).decode c ≠ some s₀ := by
          rw [hdec]
          exact fun h => hne (Option.some.inj h).symm
        simpa only [f, hne', ↓reduceIte, Function.const_apply] using
          (cs n₀).correct s₀ c₀ hc₀).trans (PMF.map_const _ _)
  have hd₁ : (some s₀ : Option (S n₀)) ≠ some s₁ := fun h => hne (Option.some.inj h)
  have hhalf := half_le_advantage_twoMsgSwapAdversary cs sim hne f hd₁ h0 h1
  have hadv := hsim n₀ r₀ (twoMsgSwapAdversary n₀ s₀ s₁ f (some s₀))
    (hWithin (twoMsgSwapAdversary n₀ s₀ s₁ f (some s₀)))
  exact not_lt_of_ge (hhalf.trans hadv) hε

/-- `1 / 2` additive barrier for deterministic codes over a finite group `G n₀`: when `encode` is
a point mass on two distinct messages `s₀ ≠ s₁`, no simulator achieves `ε n₀ r₀ < 1 / 2` even
against pure additive offsets `(· + Δ)`. -/
theorem not_indistinguishableWithin_det_additive {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Nonempty (S n)] (cs : ∀ n, CodingScheme (S n) (G n))
    {n₀ : ℕ} [Finite (G n₀)] {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₀ c₁ : G n₀}
    (hc₀ : (cs n₀).encode s₀ = PMF.pure c₀) (hc₁ : (cs n₀).encode s₁ = PMF.pure c₁)
    (Within : ℕ → Resource → TamperAdversary S G → Prop) (ε : ℕ → Resource → ℝ≥0)
    {r₀ : Resource} (hε : ε n₀ r₀ < 1 / 2)
    (hWithin : ∀ (Δ : G n₀) (adv : TamperAdversary S G),
      adv.tamper n₀ = (· + Δ) → Within n₀ r₀ adv) :
    ¬ ∃ sim : ∀ n, (G n → G n) → PMF (Option (Option (S n))),
      Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within ε := by
  classical
  have : Fintype (G n₀) := Fintype.ofFinite (G n₀)
  rintro ⟨sim, hsim⟩
  let Δ : G n₀ := c₁ - c₀
  have hdec0 : (cs n₀).decode c₀ = some s₀ :=
    (cs n₀).correct s₀ c₀ (by rw [hc₀, PMF.support_pure]; rfl)
  have hdec1 : (cs n₀).decode c₁ = some s₁ :=
    (cs n₀).correct s₁ c₁ (by rw [hc₁, PMF.support_pure]; rfl)
  obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := Δ)
  have hN : (Fintype.card (G n₀) : ℕ) • Δ = 0 := by
    rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hex : ∃ k : ℕ, (cs n₀).decode (c₀ + (k + 1) • Δ) ≠ some s₁ := by
    refine ⟨Fintype.card (G n₀) - 1, ?_⟩
    rw [Nat.sub_add_cancel Fintype.card_pos, hN, add_zero, hdec0]
    exact fun h => hne (Option.some.inj h)
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : (cs n₀).decode (c₀ + (k₀ + 1) • Δ) ≠ some s₁ := Nat.find_spec hex
  have hbase : c₀ + Δ = c₁ := by rw [add_comm, sub_add_cancel]
  have hk₀_pos : 0 < k₀ := by
    refine Nat.pos_of_ne_zero fun h0 => hk₀_spec ?_
    rw [h0, zero_add, one_nsmul, hbase]
    exact hdec1
  have hshift0 : (cs n₀).decode (c₀ + k₀ • Δ) = some s₁ := by
    have hnot := Nat.find_min hex (Nat.sub_lt hk₀_pos Nat.one_pos)
    rw [not_not, Nat.sub_add_cancel hk₀_pos] at hnot
    exact hnot
  have hc1_shift : c₁ + k₀ • Δ = c₀ + (k₀ + 1) • Δ := by
    calc c₁ + k₀ • Δ = (c₀ + Δ) + k₀ • Δ := by rw [hbase]
      _ = c₀ + (1 • Δ + k₀ • Δ) := by rw [add_assoc, one_nsmul]
      _ = c₀ + (k₀ + 1) • Δ := by rw [← add_nsmul, add_comm 1 k₀]
  have h0 : tamperExp (cs n₀) (· + k₀ • Δ) s₀ = PMF.pure (some s₁) := by
    simp [tamperExp, hc₀, hshift0]
  have h1 : tamperExp (cs n₀) (· + k₀ • Δ) s₁ = PMF.pure ((cs n₀).decode (c₁ + k₀ • Δ)) := by
    simp [tamperExp, hc₁]
  have hd₁ : (cs n₀).decode (c₁ + k₀ • Δ) ≠ some s₁ := hc1_shift ▸ hk₀_spec
  have hhalf := half_le_advantage_twoMsgSwapAdversary cs sim hne (· + k₀ • Δ) hd₁ h0 h1
  let adv := twoMsgSwapAdversary n₀ s₀ s₁ (· + k₀ • Δ) ((cs n₀).decode (c₁ + k₀ • Δ))
  have hadv := hsim n₀ r₀ adv (hWithin (k₀ • Δ) adv (by simp [adv, twoMsgSwapAdversary]))
  exact not_lt_of_ge (hhalf.trans hadv) hε

/-- Uniform-message additive shift distinguisher against `idCodingScheme (G n₀)` at offset `Δ₀`.
-/
@[expose] noncomputable def additiveShiftAdversary (G : ℕ → Type*) [∀ n, AddGroup (G n)]
    [∀ n, Fintype (G n)] (n₀ : ℕ) (Δ₀ : G n₀) : TamperAdversary G G :=
  letI := Classical.propDecidable
  { tamper := fun m => if hm : m = n₀ then hm ▸ (· + Δ₀) else id
    chooseMsg := fun m => if hm : m = n₀ then hm ▸ PMF.uniformOfFintype (G n₀) else PMF.pure 0
    distinguish := fun m =>
      if hm : m = n₀ then hm ▸ fun s out => PMF.pure (decide (out = some (s + Δ₀)))
      else fun _ _ => PMF.pure false }

/-- Direct `1 - |G n₀|⁻¹` advantage lower bound for `additiveShiftAdversary` against
`idCodingScheme` whenever `Δ₀ ≠ 0`. -/
theorem one_sub_card_inv_le_advantage_additiveShiftAdversary {G : ℕ → Type*} [∀ n, AddGroup (G n)]
    [∀ n, Fintype (G n)] (sim : ∀ n, (G n → G n) → PMF (Option (Option (G n))))
    {n₀ : ℕ} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0) :
    1 - (Fintype.card (G n₀) : ℝ≥0)⁻¹ ≤
      Game.advantage (nmcRealGame (fun n => idCodingScheme (G n))
          (additiveShiftAdversary G n₀ Δ₀) n₀)
        (nmcIdealGame sim (additiveShiftAdversary G n₀ Δ₀) n₀) := by
  classical
  let adv := additiveShiftAdversary G n₀ Δ₀
  have hreal : nmcRealGame (fun n => idCodingScheme (G n)) adv n₀ = PMF.pure true := by
    simp only [nmcRealGame, adv, additiveShiftAdversary, dite_true]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s _ => ?_).trans (PMF.bind_const _ _)
    simp [tamperExp, idCodingScheme]
  have hideal : (nmcIdealGame sim adv n₀) true ≤ (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ := by
    have hpt : ∀ s : G n₀, ((evalSim (sim n₀ (· + Δ₀)) s).bind
        fun out => PMF.pure (decide (out = some (s + Δ₀)))) true =
        sim n₀ (· + Δ₀) (some (some (s + Δ₀))) := by
      intro s
      have hne : (some (s + Δ₀) : Option (G n₀)) ≠ some s := fun h =>
        hΔ (add_eq_left.mp (Option.some.inj h))
      rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', evalSim_apply_of_ne _ hne]
    have hideal_eq : (nmcIdealGame sim adv n₀) true =
        (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ *
          ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀))) := by
      simp only [nmcIdealGame, adv, additiveShiftAdversary, dite_true]
      rw [PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      convert hpt s
    have hinj : Function.Injective
        (fun s : G n₀ => (some (some (s + Δ₀)) : Option (Option (G n₀)))) :=
      fun _ _ h => add_right_cancel (Option.some.inj (Option.some.inj h))
    have hsum : ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀))) ≤ 1 := by
      calc ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀)))
          = ∑ o ∈ Finset.univ.image (fun s : G n₀ => some (some (s + Δ₀))),
              sim n₀ (· + Δ₀) o := (Finset.sum_image fun a _ b _ hab => hinj hab).symm
        _ ≤ ∑' o, sim n₀ (· + Δ₀) o := sum_le_tsum _
        _ = 1 := (sim n₀ (· + Δ₀)).tsum_coe
    rw [hideal_eq]
    calc (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ * ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀)))
        ≤ (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum zero_le
      _ = (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ := mul_one _
  have hsucc : (nmcIdealGame sim adv n₀).succProbability ≤ (Fintype.card (G n₀) : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
    exact hideal
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hsucc 1

/-- Sharp `1 - |G n₀|⁻¹` advantage break against `idCodingScheme` under nonzero additive tampering:
beats the `1 / 2` generic deterministic barrier whenever `|G n₀| ≥ 3`. -/
theorem not_indistinguishableWithin_idCodingScheme_additive {G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddGroup (G n)] [∀ n, Fintype (G n)] (Within : ℕ → Resource → TamperAdversary G G → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0)
    (hWithin : ∀ adv : TamperAdversary G G, adv.tamper n₀ = (· + Δ₀) → Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < 1 - (Fintype.card (G n₀) : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n, (G n → G n) → PMF (Option (Option (G n))),
      Game.IndistinguishableWithin (nmcRealGame fun n => idCodingScheme (G n))
        (nmcIdealGame sim) Within ε := by
  rintro ⟨sim, hsim⟩
  have hlow := one_sub_card_inv_le_advantage_additiveShiftAdversary sim hΔ
  have hadv := hsim n₀ r₀ (additiveShiftAdversary G n₀ Δ₀)
    (hWithin (additiveShiftAdversary G n₀ Δ₀) (by simp [additiveShiftAdversary]))
  exact not_lt_of_ge (hlow.trans hadv) hε

/-- Constant-tampering distinguisher separating the `same*`-only simulator from `constSim`. -/
@[expose] noncomputable def sameSimConstAdversary {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (n₀ : ℕ) (s₀ s₁ : S n₀) (c₁ : C n₀) : TamperAdversary S C :=
  letI := Classical.propDecidable
  { tamper := fun m => if hm : m = n₀ then hm ▸ Function.const (C n₀) c₁ else id
    chooseMsg := fun m =>
      if hm : m = n₀ then hm ▸ PMF.pure s₀ else PMF.pure (Classical.arbitrary (S m))
    distinguish := fun m =>
      if hm : m = n₀ then hm ▸ fun _ out => PMF.pure (decide (out = some s₁))
      else fun _ _ => PMF.pure false }

/-- Exact advantage `= 1` for `sameSimConstAdversary` against the `same*`-only simulator
`fun _ _ => PMF.pure none`. -/
theorem advantage_sameSimConstAdversary_eq_one {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (cs : ∀ n, CodingScheme (S n) (C n)) {n₀ : ℕ} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₁ : C n₀}
    (hc₁ : c₁ ∈ ((cs n₀).encode s₁).support) :
    Game.advantage (nmcRealGame cs (sameSimConstAdversary n₀ s₀ s₁ c₁) n₀)
        (nmcIdealGame (fun _ _ => PMF.pure none) (sameSimConstAdversary n₀ s₀ s₁ c₁) n₀) = 1 := by
  classical
  let adv := sameSimConstAdversary n₀ s₀ s₁ c₁
  have hreal : nmcRealGame cs adv n₀ = PMF.pure true := by
    simp only [nmcRealGame, adv, sameSimConstAdversary, dite_true, PMF.pure_bind]
    have htamper : tamperExp (cs n₀) (Function.const (C n₀) c₁) s₀ = PMF.pure (some s₁) := by
      rw [tamperExp]
      exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ (some s₁))
        fun _ _ => (cs n₀).correct s₁ c₁ hc₁).trans (PMF.map_const _ _)
    simp [htamper]
  have hideal : nmcIdealGame (fun _ _ => PMF.pure none) adv n₀ = PMF.pure false := by
    simp [nmcIdealGame, adv, sameSimConstAdversary, evalSim_pure_none, hne]
  rw [hreal, hideal, Game.advantage_pure_of_ne (fun h => Bool.noConfusion h)]

/-- Exact advantage `= 1` separation: no coding scheme is `< 1`-indistinguishable from the
`same*`-only simulator `fun _ _ => PMF.pure none` under constant tampering whenever `|S n₀| ≥ 2`.
-/
theorem not_indistinguishableWithin_sameSim_const {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Nonempty (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₁ : C n₀}
    (hc₁ : c₁ ∈ ((cs n₀).encode s₁).support)
    (hWithin : ∀ adv : TamperAdversary S C,
      adv.tamper n₀ = Function.const (C n₀) c₁ → Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (nmcRealGame cs)
        (nmcIdealGame fun _ _ => PMF.pure none) Within ε := by
  intro hsec
  have hadv := hsec n₀ r₀ (sameSimConstAdversary n₀ s₀ s₁ c₁)
    (hWithin _ (by simp [sameSimConstAdversary]))
  rw [advantage_sameSimConstAdversary_eq_one cs hne hc₁] at hadv
  exact not_lt_of_ge hadv hε

/-- Fixed-point attacker `(s₀, Δ₀)` against `amdNonBotGame`. -/
@[expose] noncomputable def amdPointAttacker {S G : ℕ → Type*} [∀ n, Nonempty (S n)]
    [∀ n, Zero (G n)] (n₀ : ℕ) (s₀ : S n₀) (Δ₀ : G n₀) : ∀ n, PMF (S n × G n) := fun m =>
  letI := Classical.propDecidable
  if hm : m = n₀ then hm ▸ PMF.pure (s₀, Δ₀) else PMF.pure (Classical.arbitrary (S m), 0)

/-- Exact success probability `1` for `amdPointAttacker` whenever `Δ₀ ≠ 0` and `(C n₀).decode
(c + Δ₀) ≠ none` on the support of `(C n₀).encode s₀`. -/
theorem succProbability_amdNonBotGame_pointAttacker_eq_one {S G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Nonempty (S n)] (C : ∀ n, AMDCode (S n) (G n))
    {n₀ : ℕ} {s₀ : S n₀} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0)
    (hdec : ∀ c ∈ ((C n₀).encode s₀).support, (C n₀).decode (c + Δ₀) ≠ none) :
    (amdNonBotGame C (amdPointAttacker n₀ s₀ Δ₀) n₀).succProbability = 1 := by
  have hgame : amdNonBotGame C (amdPointAttacker n₀ s₀ Δ₀) n₀ = PMF.pure true := by
    simp only [amdNonBotGame, amdPointAttacker, dite_true, PMF.pure_bind]
    exact (Cslib.Probability.PMF.map_congr_on_support _ _ (Function.const _ true) fun c hc => by
      simp [hΔ, hdec c hc]).trans (PMF.map_const _ _)
  rw [hgame, Game.succProbability_pure_true]

/-- Sharp `succProbability = 1` break against `amdNonBotGame` via `amdPointAttacker`. -/
theorem not_succWithin_amdNonBotGame_of_pointAttacker {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Nonempty (S n)] (C : ∀ n, AMDCode (S n) (G n))
    (Within : ℕ → Resource → (∀ n, PMF (S n × G n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} {s₀ : S n₀} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0)
    (hdec : ∀ c ∈ ((C n₀).encode s₀).support, (C n₀).decode (c + Δ₀) ≠ none)
    (hWithin : Within n₀ r₀ (amdPointAttacker n₀ s₀ Δ₀)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (amdNonBotGame C) Within ε := by
  intro hsucc
  have hadv := hsucc n₀ r₀ (amdPointAttacker n₀ s₀ Δ₀) hWithin
  rw [succProbability_amdNonBotGame_pointAttacker_eq_one C hΔ hdec] at hadv
  exact not_lt_of_ge hadv hε

/-- Any deterministic AMD code separating two messages (`c₀ ≠ c₁`) breaks `amdNonBotGame` with
`succProbability = 1` under the difference shift `Δ₀ = c₁ - c₀`. -/
theorem not_succWithin_amdNonBotGame_of_deterministic {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Nonempty (S n)] (C : ∀ n, AMDCode (S n) (G n))
    (Within : ℕ → Resource → (∀ n, PMF (S n × G n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₀ c₁ : G n₀}
    (hc₀ : (C n₀).encode s₀ = PMF.pure c₀) (hc₁ : (C n₀).encode s₁ = PMF.pure c₁)
    (hWithin : Within n₀ r₀ (amdPointAttacker n₀ s₀ (c₁ - c₀))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (amdNonBotGame C) Within ε := by
  have hdec0 : (C n₀).decode c₀ = some s₀ :=
    (C n₀).correct s₀ c₀ (by rw [hc₀, PMF.support_pure]; rfl)
  have hdec1 : (C n₀).decode c₁ = some s₁ :=
    (C n₀).correct s₁ c₁ (by rw [hc₁, PMF.support_pure]; rfl)
  have hΔ : c₁ - c₀ ≠ 0 := by
    intro h0
    have heq : c₁ = c₀ := sub_eq_zero.mp h0
    rw [heq, hdec0] at hdec1
    exact hne (Option.some.inj hdec1)
  refine not_succWithin_amdNonBotGame_of_pointAttacker C Within ε hΔ (fun c hc => ?_) hWithin hε
  have hceq : c = c₀ := by
    rw [hc₀, PMF.support_pure, Set.mem_singleton_iff] at hc
    exact hc
  rw [hceq, add_sub_cancel, hdec1]
  exact Option.some_ne_none s₁

end Cslib.Crypto.Primitives.NonMalleableCode
