/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.NonMalleableCode
import CslibFrontier.Crypto.Primitives.NonMalleableCode.Concrete
import CslibFrontier.Crypto.Primitives.NonMalleableCode.Existence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Checked Witnesses for Non-Malleable Codes

Non-vacuity witnesses for `CslibFrontier.Crypto.Primitives.NonMalleableCode` and
`CslibFrontier.Crypto.Primitives.NonMalleableCode.Existence`:
* additive non-malleability of the CDFPW polynomial and cubic AMD codes over `ZMod 7`,
* impossibility against all functions `Set.univ` for `Bool` messages at `ε = 1 / 3`,
* explicit 3-coloring and concentrated-decoder witnesses,
* DPW probabilistic existence strictly below the `1 / 2` impossibility barrier.
-/

namespace CslibFrontierTests.Crypto.NonMalleableCode

open scoped Cslib.Probability.PMF NNReal
open Cslib.Crypto
open Cslib.Crypto.Primitives
open Cslib.Crypto.Primitives.NonMalleableCode

/-- Non-vacuity: the CDFPW polynomial AMD code over `ZMod 7` with `d = 1` gives an explicit
`(2 / 7)`-non-malleable code against all additive tampering offsets. -/
example :
    IsNonMalleableCode (AMDCode.cdfpwAMD (ZMod 7) 1).toAMDCode.toCodingScheme
      {f | ∃ Δ : (Fin 1 → ZMod 7) × ZMod 7 × ZMod 7, f = (· + Δ)}
      ((2 : ℝ) / 7) := by
  have h3 : ((1 + 2 : ℕ) : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwAMD_isNonMalleableCode_additive (F := ZMod 7) 1 h3

/-- Non-vacuity: the cubic CDFPW AMD code over `ZMod 7` gives an explicit `(2 / 7)`-non-malleable
code against all additive offsets on `ZMod 7 × ZMod 7 × ZMod 7`. -/
example :
    IsNonMalleableCode (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme
      {f | ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7, f = (· + Δ)}
      ((2 : ℝ) / 7) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwCubicAMD_isNonMalleableCode_additive (F := ZMod 7) h3

/-- Non-vacuity: no coding scheme for `Bool` messages is `(1 / 3)`-non-malleable against all
functions `Set.univ`, whereas every coding scheme is `0`-non-malleable against `{id}` and all
constant functions. -/
example {C : Type*} (cs : CodingScheme Bool C) :
    ¬ IsNonMalleableCode cs Set.univ (1 / 3) ∧
      IsNonMalleableCode cs {id} 0 ∧
      IsNonMalleableCode cs {f : C → C | ∃ c₀ : C, f = Function.const C c₀} 0 :=
  ⟨not_isNonMalleableCode_allFunctions cs (by decide) (by norm_num),
    isNonMalleableCode_singleton_id cs, isNonMalleableCode_const cs⟩

/-- Non-vacuity: 3-coloring of a 5-cycle functional graph and the fiber coding scheme + canonical
simulator APIs on a concrete surjective decoder `Fin 4 → Bool`. -/
example :
    (∃ col : Fin 5 → Fin 3, ∀ c : Fin 5, c + 1 ≠ c → col (c + 1) ≠ col c) ∧
    (∀ s : Bool, dist (tamperExp (CodingScheme.ofTotalDecoder (fun c : Fin 4 => decide (c.val < 2))
        (fun s => by cases s <;> decide)) id s)
      (evalSim (dpwCanonicalSim (fun c : Fin 4 => decide (c.val < 2)) id) s) = 0) := by
  refine ⟨exists_three_coloring_functional_graph (fun c : Fin 5 => c + 1), fun s => ?_⟩
  have hsim : evalSim (dpwCanonicalSim (fun c : Fin 4 => decide (c.val < 2)) id) s =
      PMF.pure (some s) := by
    rw [evalSim_dpwCanonicalSim]
    simp only [id_eq, ite_true]
    exact PMF.map_const (Cslib.Probability.PMF.uniformOfFintype (Fin 4)) (some s)
  rw [tamperExp_id, hsim, dist_self]

/-- Non-vacuity of `dpw_probabilistic_existence` strictly below the `1 / 2` impossibility barrier:
for `Bool` messages, `C = Fin 7000`, and `{id, (· + 1)}`, there exists a `(1 / 3)`-non-malleable
code. -/
example :
    ∃ cs : CodingScheme Bool (Fin 7000),
      IsNonMalleableCode cs
        (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)) :
          Set (Fin 7000 → Fin 7000)) (1 / 3) := by
  let ℱ : Finset (Fin 7000 → Fin 7000) := {id, fun x : Fin 7000 => x + 1}
  refine dpw_probabilistic_existence ℱ (by norm_num) (by norm_num) ?_
  rw [dpwThreshold]
  simp only [Fintype.card_bool, Fintype.card_fin]
  have hcard_le : (ℱ.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have harg_pos : (0 : ℝ) < (2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2) := by positivity
  have harg_le : (2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2) ≤ 66 := by linarith
  have hlog_lt : Real.log 66 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog_le : Real.log ((2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2)) < 5 :=
    (Real.log_le_log harg_pos harg_le).trans_lt hlog_lt
  have hcoef : (75 * (2 : ℝ) / ((1 : ℝ) / 3) ^ 2) = 1350 := by norm_num
  push_cast
  rw [hcoef]
  linarith

/-- Non-vacuity: concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` additive bounds
for `cdfpwCubicAMD (ZMod 7)` (`2 / 7`) and `cdfpwVecAMD (ZMod 7) 2` (`3 / 7`). -/
example :
    (∃ _sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme)
      (nmcIdealGame _sim)
      (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7, f = (· + Δ)})
      (fun _ _ => (2 : ℝ≥0) / 7)) ∧
    Game.SuccWithin (amdNonBotGame fun _ : ℕ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0) / 7) ∧
    (∃ _sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ => (AMDCode.cdfpwVecAMD (ZMod 7) 2).toCodingScheme)
      (nmcIdealGame _sim)
      (WithinTamperFamily fun _ =>
        {f | ∃ Δ : (Fin 2 ⊕ Unit ⊕ Unit) → ZMod 7, f = (· + Δ)})
      (fun _ _ => (3 : ℝ≥0) / 7)) := by
  have hchar3 : (3 : ZMod 7) ≠ 0 := by decide
  have hchar4 : ((2 + 2 : ℕ) : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => amdAdditiveSim, ?_⟩
    simpa [ZMod.card] using indistinguishableWithin_cdfpwCubicAMD_additive (F := fun _ => ZMod 7)
      (fun _ => hchar3)
      (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7, f = (· + Δ)})
      fun _ _ _ h => h
  · simpa [ZMod.card] using succWithin_amdNonBotGame_of_isStrongAMDNonBot
      (fun _ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode) (fun _ => (2 : ℝ≥0) / 7)
      (fun _ => by
        simpa [ZMod.card] using AMDCode.cdfpwCubicAMD_isStrongAMDNonBot (F := ZMod 7) hchar3)
      (fun _ (_ : Unit) _ => True)
  · refine ⟨fun _ => amdAdditiveSim, ?_⟩
    simpa [ZMod.card] using indistinguishableWithin_cdfpwVecAMD_additive (F := fun _ => ZMod 7)
      (fun _ => 2) (fun _ => hchar4)
      (WithinTamperFamily fun _ =>
        {f | ∃ Δ : (Fin 2 ⊕ Unit ⊕ Unit) → ZMod 7, f = (· + Δ)})
      fun _ _ _ h => h

/-- Sharpness over `ZMod 7`: `idCodingScheme (ZMod 7)` fails concrete additive non-malleability
for any error `< 6 / 7` (`not_indistinguishableWithin_idCodingScheme_additive`, beating the `2 / 7`
bound of `cdfpwCubicAMD (ZMod 7)`), and breaks `amdNonBotGame` with probability `1`. -/
example :
    (¬ ∃ sim, Game.IndistinguishableWithin (nmcRealGame fun _ : ℕ => idCodingScheme (ZMod 7))
      (nmcIdealGame sim) (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 7, f = (· + Δ)})
      (fun _ _ => (5 : ℝ≥0) / 7)) ∧
    ¬ Game.SuccWithin
      (amdNonBotGame fun _ : ℕ =>
        ({ encode := PMF.pure, decode := some,
           correct := fun _ _ hc => by
             rw [PMF.support_pure] at hc
             rw [Set.mem_singleton_iff.mp hc] } : AMDCode (ZMod 7) (ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100) := by
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · refine not_indistinguishableWithin_idCodingScheme_additive
      (G := fun _ => ZMod 7) (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 7, f = (· + Δ)})
      (fun _ _ => (5 : ℝ≥0) / 7) (n₀ := 0) (r₀ := ()) (Δ₀ := (1 : ZMod 7))
      h10 (fun _ hadv => ⟨(1 : ZMod 7), hadv⟩) ?_
    rw [ZMod.card]
    have hsub : (1 : ℝ≥0) - ((7 : ℕ) : ℝ≥0)⁻¹ = 6 / 7 := tsub_eq_of_eq_add (by norm_num)
    rw [hsub]
    norm_num
  · exact not_succWithin_amdNonBotGame_of_deterministic _
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100)
      (n₀ := 0) (r₀ := ()) (s₀ := (0 : ZMod 7)) (s₁ := (1 : ZMod 7)) h01 rfl rfl trivial
      (by norm_num)

/-- Non-vacuity of `indistinguishableWithin_union`, `indistinguishableWithin_mapCodeword`, and
`indistinguishableWithin_comp`: `{const} ∪ {· + Δ}`, codeword permutation, and outer identity
composition all preserve `cdfpwCubicAMD (ZMod 7)`'s `(2 / 7)` concrete security. -/
example :
    (∃ sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme)
      (nmcIdealGame sim)
      (WithinTamperFamily fun _ =>
        {f | ∃ c₀, f = Function.const _ c₀} ∪ {f | ∃ Δ, f = (· + Δ)})
      (fun _ _ => (2 : ℝ≥0) / 7)) ∧
    (∃ sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ =>
        (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme.mapCodeword
          (Equiv.swap ((0 : ZMod 7), 0, 0) ((1 : ZMod 7), 0, 0)))
      (nmcIdealGame sim)
      (fun n (_ : Unit) adv => ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7,
        (fun c => (Equiv.swap ((0 : ZMod 7), 0, 0) (1, 0, 0)).symm
          (adv.tamper n ((Equiv.swap ((0 : ZMod 7), 0, 0) (1, 0, 0)) c))) = (· + Δ))
      (fun _ _ => (2 : ℝ≥0) / 7)) ∧
    (∃ sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ =>
        (idCodingScheme (ZMod 7)).comp (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme)
      (nmcIdealGame sim)
      (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7, f = (· + Δ)})
      (fun _ _ => (2 : ℝ≥0) / 7)) := by
  have hchar3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let cs : ℕ → CodingScheme (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) :=
    fun _ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme
  let e : ∀ _ : ℕ, (ZMod 7 × ZMod 7 × ZMod 7) ≃ (ZMod 7 × ZMod 7 × ZMod 7) :=
    fun _ => Equiv.swap (0, 0, 0) (1, 0, 0)
  have hadd : Game.IndistinguishableWithin (nmcRealGame cs)
      (nmcIdealGame fun _ => amdAdditiveSim)
      (WithinTamperFamily fun _ => {f | ∃ Δ, f = (· + Δ)}) (fun _ _ => (2 : ℝ≥0) / 7) := by
    simpa [ZMod.card] using indistinguishableWithin_cdfpwCubicAMD_additive (F := fun _ => ZMod 7)
      (fun _ => hchar3) (WithinTamperFamily fun _ => {f | ∃ Δ, f = (· + Δ)}) fun _ _ _ h => h
  have hconst := indistinguishableWithin_const cs
    (fun n r adv => WithinTamperFamily (fun _ => {f | ∃ c₀, f = Function.const _ c₀}) n r adv)
    fun _ _ _ h => h
  refine ⟨?_, ?_, ?_⟩
  · have hu := indistinguishableWithin_union cs
      (fun _ => {f | ∃ c₀, f = Function.const _ c₀}) (fun _ => {f | ∃ Δ, f = (· + Δ)})
      (constSim cs) (fun _ => amdAdditiveSim)
      (WithinTamperFamily fun _ =>
        {f | ∃ c₀, f = Function.const _ c₀} ∪ {f | ∃ Δ, f = (· + Δ)})
      (fun _ _ => 0) (fun _ _ => (2 : ℝ≥0) / 7)
      (fun n r adv h => hconst n r adv h.2) (fun n r adv h => hadd n r adv h.2)
      fun _ _ _ h => h
    exact ⟨_, by simpa [zero_le] using hu⟩
  · refine ⟨_, indistinguishableWithin_mapCodeword cs e (fun _ => amdAdditiveSim) hadd
        (fun _ => id) fun n _ adv' h => ?_⟩
    simpa [WithinTamperFamily, e] using h
  · exact ⟨_, indistinguishableWithin_comp (fun _ => idCodingScheme (ZMod 7)) cs
      (fun _ => amdAdditiveSim) hadd (fun _ => id) fun _ _ _ h => h⟩

/-- Exact advantage `= 1` separation between `constSim` (`0`) and the `same*`-only simulator
`fun _ _ => PMF.pure none` under constant tampering, plus sharpness breaks for characteristic `3`
(`cdfpwCubicAMD (ZMod 3)`) and deterministic `weakQuadraticAMD` (`ZMod 5` and `ZMod 2`). -/
example :
    ¬ Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme)
      (nmcIdealGame fun _ _ => PMF.pure none)
      (WithinTamperFamily fun _ => {f | ∃ c₀, f = Function.const _ c₀})
      (fun _ _ => (99 : ℝ≥0) / 100) ∧
    ¬ Game.SuccWithin (amdNonBotGame fun _ : ℕ => (AMDCode.cdfpwCubicAMD (ZMod 3)).toAMDCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100) ∧
    ¬ Game.SuccWithin (amdNonBotGame fun _ : ℕ => (AMDCode.weakQuadraticAMD (ZMod 5)).toAMDCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100) ∧
    (¬ ∃ sim, Game.IndistinguishableWithin
      (nmcRealGame fun _ : ℕ => (AMDCode.weakQuadraticAMD (ZMod 2)).toAMDCode.toCodingScheme)
      (nmcIdealGame sim)
      (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 2 × Unit × ZMod 2, f = (· + Δ)})
      (fun _ _ => (1 : ℝ≥0) / 3)) := by
  have h01_7 : (0 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmem1 : ((1 : ZMod 7), 0, 0) ∈
      ((AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme.encode 1).support := by
    dsimp only [AMDCode.toCodingScheme]
    rw [AMDCode.SystematicAMDCode.toAMDCode_encode, PMF.mem_support_map_iff]
    refine ⟨(0 : ZMod 7), ?_, by simp [AMDCode.cdfpwCubicAMD]⟩
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
    simp
  have hw5 : ∀ s : ZMod 5, (AMDCode.weakQuadraticAMD (ZMod 5)).toAMDCode.encode s =
      PMF.pure (s, (), s ^ 2) := fun s => by
    have hu : Cslib.Probability.PMF.uniformOfFintype Unit = PMF.pure () := by
      ext u
      cases u
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp [AMDCode.SystematicAMDCode.toAMDCode_encode, AMDCode.weakQuadraticAMD, hu]
  have hw2 : ∀ s : ZMod 2, (AMDCode.weakQuadraticAMD (ZMod 2)).toAMDCode.encode s =
      PMF.pure (s, (), s ^ 2) := fun s => by
    have hu : Cslib.Probability.PMF.uniformOfFintype Unit = PMF.pure () := by
      ext u
      cases u
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp [AMDCode.SystematicAMDCode.toAMDCode_encode, AMDCode.weakQuadraticAMD, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_sameSim_const
      (fun _ => (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme)
      (WithinTamperFamily fun _ => {f | ∃ c₀, f = Function.const _ c₀})
      (fun _ _ => (99 : ℝ≥0) / 100) (n₀ := 0) (r₀ := ()) (s₀ := (0 : ZMod 7)) (s₁ := 1)
      h01_7 hmem1 (fun _ hadv => ⟨(1, 0, 0), hadv⟩) (by norm_num)
  · refine not_succWithin_amdNonBotGame_of_pointAttacker
      (fun _ => (AMDCode.cdfpwCubicAMD (ZMod 3)).toAMDCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100)
      (n₀ := 0) (r₀ := ()) (s₀ := (0 : ZMod 3)) (Δ₀ := (0, 1, 1)) (by decide) ?_ trivial
      (by norm_num)
    intro c hc
    rw [AMDCode.SystematicAMDCode.toAMDCode_encode, PMF.mem_support_map_iff] at hc
    rcases hc with ⟨x, _, rfl⟩
    have hpow : ∀ y : ZMod 3, (y + 1) ^ 3 = y ^ 3 + 1 := by decide
    simp only [AMDCode.SystematicAMDCode.toAMDCode_decode, AMDCode.SystematicAMDCode.decode,
      AMDCode.cdfpwCubicAMD, Prod.mk_add_mk, add_zero, zero_mul, hpow x, ↓reduceIte, ne_eq,
      reduceCtorEq, not_false_eq_true]
  · exact not_succWithin_amdNonBotGame_of_deterministic
      (fun _ => (AMDCode.weakQuadraticAMD (ZMod 5)).toAMDCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (99 : ℝ≥0) / 100)
      (n₀ := 0) (r₀ := ()) (s₀ := (0 : ZMod 5)) (s₁ := 1) (by decide) (hw5 0) (hw5 1) trivial
      (by norm_num)
  · exact not_indistinguishableWithin_det_additive
      (fun _ => (AMDCode.weakQuadraticAMD (ZMod 2)).toAMDCode.toCodingScheme)
      (n₀ := 0) (s₀ := (0 : ZMod 2)) (s₁ := 1) (by decide) (hw2 0) (hw2 1)
      (WithinTamperFamily fun _ => {f | ∃ Δ : ZMod 2 × Unit × ZMod 2, f = (· + Δ)})
      (fun _ _ => (1 : ℝ≥0) / 3) (r₀ := ()) (by norm_num)
      fun Δ _ hadv => ⟨Δ, hadv⟩

/-- Concrete game bridge `isNonMalleableCode_iff_exists_indistinguishableWithin` and the `1 / 2`
`Set.univ` impossibility barrier (`not_indistinguishableWithin_allFunctions`) on `Bool`. -/
example (cs : CodingScheme Bool (Fin 7000))
    (h : IsNonMalleableCode cs
      (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)) :
        Set (Fin 7000 → Fin 7000)) ((1 / 3 : ℝ≥0) : ℝ)) :
    (∃ sim, Game.IndistinguishableWithin (nmcRealGame fun _ : ℕ => cs) (nmcIdealGame sim)
      (WithinTamperFamily fun _ =>
        (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)) :
          Set (Fin 7000 → Fin 7000)))
      (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ ∃ sim, Game.IndistinguishableWithin (nmcRealGame fun _ : ℕ => cs) (nmcIdealGame sim)
      (WithinTamperFamily fun _ => Set.univ) (fun _ _ => (1 / 3 : ℝ≥0))) := by
  refine ⟨(isNonMalleableCode_iff_exists_indistinguishableWithin (fun _ => cs) _ _).mp
      (fun _ => h), ?_⟩
  exact not_indistinguishableWithin_allFunctions (fun _ => cs)
    (WithinTamperFamily fun _ => Set.univ) (fun _ _ => (1 / 3 : ℝ≥0))
    (n₀ := 0) (r₀ := ()) (by decide) (by norm_num) fun _ => Set.mem_univ _

end CslibFrontierTests.Crypto.NonMalleableCode
