/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling
import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling.Native
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for Module-Matrix Sampling, Prime-Modulus Bias, and Joint Key Generation

Concrete support, bias, and edge-dimension witnesses for:
1. Rectangular negacyclic block expansion and exact power-of-two matrix sampling (including
   exclusion of a non-rotation matrix supported under scalar-uniform sampling).
2. Prime-modulus `sampleModNat` bias (`9/64 ≠ 1/9` at width 4, mod 3) and degenerate edges.
3. Native randomized joint `(sk, pk)` generation bias (`5/256 ≠ 1/48` vs ideal uniform `A`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ModuleMatrixSampling

open Cslib Cslib.Crypto Probability ProbComp Turing.MultiTapeTM
open scoped Matrix ENNReal

/-! ### 1. Structured expansion and exact power-of-two module matrix sampling -/

example : ∃ expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool,
    ComputableInPolyTime expand
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
        (encList (encList (encList encNat)))) encBits ∧
    expand ((((2, 1), 2), 6), [[[1, 2]], [[3, 4]]]) =
      encList (encList encNat) [[1, 4], [2, 1], [3, 2], [4, 3]] ∧
    expand ((((2, 3), 0), 6), [[[], [], []], [[], [], []]]) = encList (encList encNat) [] ∧
    expand ((((1, 1), 2), 2 ^ 128 + 1), [[[1, 2 ^ 128]]]) =
      encList (encList encNat) [[1, 1], [2 ^ 128, 1]] := by
  obtain ⟨expand, hnative, hexpand⟩ := exists_computableInPolyTime_encodeModuleMatrix
  refine ⟨expand, hnative, ?_, ?_, ?_⟩
  · convert hexpand 2 1 2 6 (by decide) (!![![1, 2]; ![3, 4]] :
      Matrix (Fin 2) (Fin 1) (Fin 2 → ZMod 6)) using 1 <;> congr 1
  · convert hexpand 2 3 0 6 (by decide) (0 : Matrix (Fin 2) (Fin 3) (Fin 0 → ZMod 6)) using 1 <;>
      congr 1
  · convert hexpand 1 1 2 (2 ^ 128 + 1) (by decide)
      (!![![1, -1]] : Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod (2 ^ 128 + 1))) using 1 <;> congr 1

private def nonrotation : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 0; 0, 1]

private theorem nonrotation_not_encoded (A : Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod 4)) :
    ModuleSIS.encodeMatrix A ≠ SIS.encodeMatrix nonrotation := by
  intro h
  have hrows := (encList (encList encNat)).injective h
  have h00 := congrArg (fun rows : List (List ℕ) => (rows.getD 0 []).getD 0 0) hrows
  have h11 := congrArg (fun rows : List (List ℕ) => (rows.getD 1 []).getD 1 0) hrows
  change (expandModuleMatrix A 0 0).val = 0 at h00
  change (expandModuleMatrix A 1 1).val = 1 at h11
  have hd : (expandModuleMatrix A 0 0).val = (expandModuleMatrix A 1 1).val := rfl
  omega

-- Structured sampler puts mass 0 on `nonrotation` (which has positive mass under scalar-uniform).
example : ∃ sample : (((ℕ × ℕ) × ℕ) × ℕ) → ProbComp (List Bool),
    IsPPTOn (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encBits sample ∧
    SIS.encodeMatrix (!![1, 3; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈
      (eval (sample (((1, 1), 2), 2))).support ∧
    (eval (sample (((1, 1), 2), 2))) (SIS.encodeMatrix nonrotation) = 0 ∧
    SIS.encodeMatrix nonrotation ∈
      ((PMF.uniformOfFintype (Matrix (Fin 2) (Fin 2) (ZMod 4))).map
        SIS.encodeMatrix).support := by
  obtain ⟨sample, hppt, hlaw⟩ := exists_isPPTOn_sampleEncodedModuleMatrix
  refine ⟨sample, hppt, ?_, ?_, ?_⟩
  · rw [hlaw, PMF.mem_support_map_iff]
    refine ⟨!![![1, 1]], PMF.mem_support_uniformOfFintype _, by decide⟩
  · rw [hlaw, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨A, _, h⟩; exact nonrotation_not_encoded A h
  · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨nonrotation, PMF.mem_support_uniformOfFintype _, rfl⟩

/-! ### 2. Prime-modulus bias (`9/64 ≠ 1/9`) and joint key-generation bias (`5/256 ≠ 1/48`) -/

private abbrev Matrix3 := Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod 3)
private abbrev Matrix3_1 := Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 3)

private theorem zero_encoded_iff (A : Matrix3) :
    ModuleSIS.encodeMatrix (0 : Matrix3) = ModuleSIS.encodeMatrix A ↔ A = 0 := by
  constructor
  · intro h
    have hrows := (encList (encList encNat)).injective h
    have h0 := congrArg (fun rows : List (List ℕ) => (rows.getD 0 []).getD 0 0) hrows
    have h1 := congrArg (fun rows : List (List ℕ) => (rows.getD 1 []).getD 0 0) hrows
    change 0 = (A 0 0 0).val at h0; change 0 = (A 0 0 1).val at h1
    ext i j l; fin_cases i; fin_cases j; fin_cases l
    · exact ZMod.val_injective 3 h0.symm
    · exact ZMod.val_injective 3 h1.symm
  · rintro rfl; rfl

private theorem modNat4_3_zero :
    ((eval (sampleModNat 4 3)).map (Nat.cast : ℕ → ZMod 3)) 0 = 3 / 8 := by
  rw [eval_sampleModNat, PMF.map_comp]
  change ((PMF.uniformOfFintype (Fin 16)).map (fun i => ((i.val % 3 : ℕ) : ZMod 3))) 0 = _
  have hz (i : Fin 16) : (0 : ZMod 3) = ((i.val % 3 : ℕ) : ZMod 3) ↔ i.val % 3 = 0 := by
    rw [← (ZMod.val_injective 3).eq_iff]; simp [ZMod.val_natCast, eq_comm]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, hz]
  norm_num [Fin.sum_univ_succ, ENNReal.toReal_add]

private theorem modNat4_3_one :
    ((eval (sampleModNat 4 3)).map (Nat.cast : ℕ → ZMod 3)) 1 = 5 / 16 := by
  rw [eval_sampleModNat, PMF.map_comp]
  change ((PMF.uniformOfFintype (Fin 16)).map (fun i => ((i.val % 3 : ℕ) : ZMod 3))) 1 = _
  have heq (i : Fin 16) : (1 : ZMod 3) = ((i.val % 3 : ℕ) : ZMod 3) ↔ i.val % 3 = 1 := by
    rw [← (ZMod.val_injective 3).eq_iff, ZMod.val_natCast, Nat.mod_mod]
    change (1 = i.val % 3 ↔ i.val % 3 = 1); exact eq_comm
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, heq]
  norm_num [Fin.sum_univ_succ, ENNReal.toReal_add]

example : ∃ sample : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) → ProbComp (List Bool),
    IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) encUnary) (encProd encUnary encNat))
      encBits sample ∧
    eval (sample (((1, 1), 2), 4, 3)) (ModuleSIS.encodeMatrix (0 : Matrix3)) = 9 / 64 ∧
    eval (sample (((1, 1), 2), 4, 3)) ≠
      (PMF.uniformOfFintype Matrix3).map ModuleSIS.encodeMatrix := by
  obtain ⟨sample, hppt, hlaw⟩ := exists_isPPTOn_approximateEncodedModuleMatrix
  obtain ⟨heq, _⟩ := hlaw 1 1 2 4 3 (by decide)
  have hact :
      eval (sample (((1, 1), 2), 4, 3)) (ModuleSIS.encodeMatrix (0 : Matrix3)) = 9 / 64 := by
    rw [heq]
    let μ : PMF Matrix3 := PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 2 =>
      (eval (sampleModNat 4 3)).map (Nat.cast : ℕ → ZMod 3)
    have hz : μ.map ModuleSIS.encodeMatrix (ModuleSIS.encodeMatrix (0 : Matrix3)) = μ 0 := by
      simp only [PMF.map_apply, zero_encoded_iff, tsum_ite_eq]
    refine hz.trans ?_
    change (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 2 =>
      (eval (sampleModNat 4 3)).map (Nat.cast : ℕ → ZMod 3)) (fun _ _ _ => 0) = _
    simp only [PMF.pi_apply, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, modNat4_3_zero]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  refine ⟨sample, hppt, hact, fun h => ?_⟩
  have hm := congrArg (fun p : PMF (List Bool) => p (ModuleSIS.encodeMatrix (0 : Matrix3))) h
  rw [hact] at hm
  simp only [PMF.map_apply, zero_encoded_iff, tsum_ite_eq, PMF.uniformOfFintype_apply,
    show Fintype.card Matrix3 = 9 by decide] at hm
  have hr := congrArg ENNReal.toReal hm
  norm_num at hr

private def jointOutput (z : ℤ) (a e : ZMod 3) : List Bool × List Bool :=
  (ModuleSIS.encodeVec (![![z]]), ModuleLWE.encodeSample
    (moduleLWEKeyGen (!![![a]]) (![![(z : ZMod 3)]]) (![![e]])))

private theorem jointOutput_eq_iff (z : ℤ) (a e : ZMod 3) :
    jointOutput (-1) 1 1 = jointOutput z a e ↔ z = -1 ∧ a = 1 ∧ e = 1 := by
  constructor
  · intro h
    have hs := (encList encIntBin).injective (congrArg Prod.fst h)
    have hz : z = -1 := (List.cons.inj hs).1.symm; subst z
    have hp := (encProd encBits (encList encNat)).injective (congrArg Prod.snd h)
    have ha := (encList (encList encNat)).injective (congrArg Prod.fst hp)
    have hae : a = 1 := ZMod.val_injective 3 (List.cons.inj (List.cons.inj ha).1).1.symm; subst a
    have hb := congrArg Prod.snd hp
    have hbe : (1 : ZMod 3) * (-1) + e = 0 := ZMod.val_injective 3 (List.cons.inj hb).1.symm
    exact ⟨rfl, rfl, by linear_combination hbe⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

-- Native randomized joint key generation has actual event mass `5/256 ≠ 1/48`.
example : ∃ generate : (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) → ProbComp (List Bool × List Bool),
    IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encNat)) (encProd encBits encBits) generate ∧
    eval (generate (((1, 1), 1, 1), 2, 3)) (jointOutput (-1) 1 1) = 5 / 256 := by
  obtain ⟨generate, hppt, hlaw⟩ := exists_isPPTOn_moduleLWEKeyGenJoint
  refine ⟨generate, hppt, ?_⟩
  have hactual := (hlaw 1 1 1 1 2 3 (by decide)).1
  have hcbd : eval (sampleCenteredBinomial 1) (-1) = 1 / 4 := by
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
    rw [eval_sampleCenteredBinomial]
    norm_num [BitString.uniformList_succ, BitString.uniformList_zero, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply]
  have hcbd1 : ((eval (sampleCenteredBinomial 1)).map (Int.cast : ℤ → ZMod 3)) 1 = 1 / 4 := by
    have hneq : (1 : ZMod 3) ≠ -1 := by decide
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
    rw [eval_sampleCenteredBinomial]
    norm_num [BitString.uniformList_succ, BitString.uniformList_zero, PMF.map_bind,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, hneq]
  have hsing : eval (OracleComp.replicateFin 1 (OracleComp.replicateFin 1
      (sampleCenteredBinomial 1))) =
      (eval (sampleCenteredBinomial 1)).map (fun z => (![![z]] : Fin 1 → Fin 1 → ℤ)) := by
    simp only [OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, eval_bind, eval_map,
      eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    congr 1
  have hpi {α : Type} [Finite α] (μ : PMF α) :
      (PMF.pi fun _ : Fin 1 => μ) = μ.map (fun x => (![x] : Fin 1 → α)) := by
    rw [← PMF.iid_eq_pi]
    simp only [PMF.iid, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    congr 1
  have hcast (z : ℤ) :
      (fun j i => ((![![z]] : Fin 1 → Fin 1 → ℤ) j i : ZMod 3)) = ![![(z : ZMod 3)]] := by
    ext j i
    fin_cases j
    fin_cases i
    rfl
  have hsource (μ : PMF (ZMod 3)) :
      (do
        let z ← eval (OracleComp.replicateFin 1 (OracleComp.replicateFin 1
          (sampleCenteredBinomial 1)))
        let A ← PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => μ
        let e ← eval (OracleComp.replicateFin 1 (OracleComp.replicateFin 1
          (sampleCenteredBinomial 1)))
        return (ModuleSIS.encodeVec z, ModuleLWE.encodeSample
          (moduleLWEKeyGen A (fun j i => (z j i : ZMod 3)) (fun j i => (e j i : ZMod 3))))) =
      (do
        let z ← eval (sampleCenteredBinomial 1)
        let a ← μ
        let e ← (eval (sampleCenteredBinomial 1)).map (Int.cast : ℤ → ZMod 3)
        return jointOutput z a e) := by
    have hmat : (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => μ) =
        μ.map (fun a => (!![![a]] : Matrix3_1)) := by
      simp only [hpi, PMF.map_comp, Function.comp_def]
      congr 1
    simp only [hsing, hmat, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      Function.comp_def, hcast, jointOutput]
    congr 1 with z : 1
    change ((μ.map (fun a => (!![![a]] : Matrix3_1))).bind
      (fun A : Matrix3_1 => (eval (sampleCenteredBinomial 1)).bind fun e =>
        PMF.pure (ModuleSIS.encodeVec (![![z]]), ModuleLWE.encodeSample
          (moduleLWEKeyGen A (![![(z : ZMod 3)]]) (![![(e : ZMod 3)]]))))) = _
    rw [PMF.bind_map]
    rfl
  rw [hactual, hsource]
  classical
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply,
    PMF.pure_apply, jointOutput_eq_iff, ite_and, mul_ite, mul_zero]
  rw [tsum_eq_single (-1) (fun z hz => by simp [hz]),
      tsum_eq_single (1 : ZMod 3) (fun a ha => by simp [ha])]
  simp only [ite_true, mul_one, tsum_ite_eq, hcbd, hcbd1, show Nat.size 3 + 2 = 4 by decide,
    modNat4_3_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

end CslibFrontierTests.Crypto.ModuleMatrixSampling
