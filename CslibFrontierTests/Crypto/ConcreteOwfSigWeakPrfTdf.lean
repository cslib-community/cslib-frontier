/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

public import CslibFrontier.Crypto.Computational.TrapdoorFunction.Concrete
public import CslibFrontier.Crypto.Computational.WeakPRF.Concrete
public import CslibFrontier.Crypto.Computational.OneWayToSignature.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete tests for trapdoor functions, weak PRFs, and OWF-to-signature bounds

Exercises finite-parameter concrete bounds, certified PPT/query-count witnesses, and concrete
adversary-class refutations for:

* `CslibFrontier/Crypto/Computational/TrapdoorFunction/Concrete.lean`
* `CslibFrontier/Crypto/Computational/WeakPRF/Concrete.lean`
* `CslibFrontier/Crypto/Computational/OneWayToSignature/Concrete.lean`
-/

public section

namespace Cslib.Tests.ConcreteOwfSigWeakPrfTdf

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Trapdoor functions and RSA -/

/-- The explicit identity trapdoor family is invertible with exact probability `1` and refutes any
concrete class admitting `TrapdoorFunction.idInverter` below `1`. -/
theorem tdf_idTrapdoorFamily_break :
    (∀ n, (TrapdoorFunction.idTrapdoorFamily n).Correct) ∧
    TrapdoorFunction.idInverter.IsPPT encUnary TrapdoorFunction.encBitStringFixed
      TrapdoorFunction.encBitStringFixed ∧
    Game.succProbability
      ((TrapdoorFunction.idTrapdoorFamily 3).owGame (TrapdoorFunction.idInverter 3)) = 1 ∧
    ¬ Game.SuccWithin
        (fun adv k => (TrapdoorFunction.idTrapdoorFamily k).owGame (adv k))
        (fun _ (_ : Unit) adv => TrapdoorFunction.Inverter.IsPPT encUnary
          TrapdoorFunction.encBitStringFixed TrapdoorFunction.encBitStringFixed adv)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (fun adv k => (TrapdoorFunction.keyExchange TrapdoorFunction.idTrapdoorFamily).anonKEGame
          adv k)
        (fun _ (_ : Unit) adv => adv.IsPPT
          (TrapdoorFunction.encTranscript encUnary TrapdoorFunction.encBitStringFixed)
          (fun t => TrapdoorFunction.encBitStringFixed t.publicKey))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨TrapdoorFunction.idTrapdoorFamily_correct, TrapdoorFunction.isPPT_idInverter,
    TrapdoorFunction.succProbability_owGame_idTrapdoorFamily_eq_one 3, ?_, ?_⟩
  · exact TrapdoorFunction.not_owGame_succWithin_idTrapdoorFamily (n := 2) (r := ())
      TrapdoorFunction.isPPT_idInverter (by norm_num)
  · exact TrapdoorFunction.not_anonKEGame_succWithin_idTrapdoorFamily (n := 2) (r := ())
      TrapdoorFunction.isPPT_inverterToKEGuesser_idInverter (by norm_num)

/-- An RSA generator whose supported keys at `n = 2` satisfy `e = 1` fails concrete `SuccWithin`
below `1` for `rsaIdentityInverter` in both `rsaInversionGame` and `rsaKeyExchange`. -/
theorem rsa_e_eq_one_refutations (gen : RSAGen) (he : ∀ desc ∈ (gen 2).support, desc.e = 1) :
    rsaIdentityInverter.IsPPT ∧
    ¬ Game.SuccWithin (rsaInversionGame gen)
        (fun _ (_ : Unit) (inv : RSAInverter) => inv.IsPPT) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (fun adv k => (rsaKeyExchange gen).anonKEGame adv k)
        (fun _ (_ : Unit) adv => adv.IsPPT
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => RSAPublicKey.encResidue t.publicKey))
        (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine ⟨isPPT_rsaIdentityInverter, ?_, ?_⟩
  · exact not_rsaInversionGame_succWithin_of_e_eq_one (n := 2) (r := ()) he
      isPPT_rsaIdentityInverter (by norm_num)
  · exact not_rsaKeyExchange_succWithin_of_e_eq_one (n := 2) (r := ()) he
      (TrapdoorFunction.isPPT_inverterToKEGuesser
        ((isPPT_rsaTrapdoor_inverter_iff _).mpr isPPT_rsaIdentityInverter))
      (by norm_num)

/-! ### 2. Weak PRFs and zero-patched PRFs -/

/-- `zeroPatchPrfDistinguisher` makes at most `1` query, is uniformly strict oracle-PPT, achieves
exact advantage `7 / 8` against `zeroPatch (fun _ x => x)` at `n = 3`, and refutes `IsOraclePPT`
indistinguishability below `7 / 8`. -/
theorem weakPrf_zeroPatch_separation :
    (zeroPatchPrfDistinguisher 4 []).IsQueryBounded 1 ∧
    (zeroForger 4 []).IsQueryBounded 0 ∧
    IsOraclePPT encBool zeroPatchPrfDistinguisher ∧
    Game.advantage (ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x))
        zeroPatchPrfDistinguisher 3))
      (ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher 3)) = (7 / 8 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x)) adv k))
        (fun adv k => ProbComp.eval (prfIdealGame id id adv k))
        (fun _ (_ : Unit) adv => IsOraclePPT encBool adv)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isQueryBounded_zeroPatchPrfDistinguisher 4 [], isQueryBounded_zeroForger 4 [],
    isOraclePPT_zeroPatchPrfDistinguisher, ?_, ?_⟩
  · rw [advantage_prf_zeroPatch_eq, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  · refine not_prf_zeroPatch_indistinguishableWithin (fun _ x => x) (n := 3) (r := ())
      isOraclePPT_zeroPatchPrfDistinguisher ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num

/-! ### 3. One-way functions and Lamport signatures -/

/-- `seededKeyOWF` over constant keys and `n + 1` schedule is computable in polynomial time. -/
theorem seededKeyOWF_const_polyTime :
    ComputableInPolyTime (seededKeyOWF (fun _ _ => ([], [])) (fun n => n + 1))
      encBits encBits :=
  computableInPolyTime_seededKeyOWF (by fun_prop) (by fun_prop)

/-- At `n = 3`, `lamportInversionForger id` issues `0` queries, is `IsOraclePPT`, and breaks
`lamportScheme id` in both `eufOneTimeGame` and `eufCmaGame`; at `n = 2`, `lamportReuseForger`
issues `2` queries and breaks `(lamportScheme id _).eufCmaGame` with probability `1`. -/
theorem lamport_zero_query_and_reuse_attacks :
    (lamportInversionForger id 3 []).IsQueryBounded 0 ∧
    IsOraclePPT (encProd encBits encBits) (lamportInversionForger id) ∧
    ProbComp.eval ((lamportScheme id ComputableInPolyTime.id').eufOneTimeGame
      (lamportInversionForger id) 3) = PMF.pure true ∧
    ¬ Game.SuccWithin
        (fun adv k => ProbComp.eval ((lamportScheme id ComputableInPolyTime.id').eufOneTimeGame
          adv k))
        (fun _ (_ : Unit) adv => IsOraclePPT (encProd encBits encBits) adv)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    (lamportReuseForger 2 []).IsQueryBounded 2 ∧
    IsOraclePPT (encProd encBits encBits) lamportReuseForger ∧
    ProbComp.eval ((lamportScheme id ComputableInPolyTime.id').eufCmaGame
      lamportReuseForger 2) = PMF.pure true ∧
    ¬ Game.SuccWithin
        (fun adv k => ProbComp.eval ((lamportScheme id ComputableInPolyTime.id').eufCmaGame
          adv k))
        (fun _ (_ : Unit) adv => IsOraclePPT (encProd encBits encBits) adv)
        (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hpre : ∀ w : List Bool, w.length = 3 → (id (id w)).length = 3 ∧ id (id w) = id w :=
    fun _ hw => ⟨hw, rfl⟩
  have hinv_ppt : IsOraclePPT (encProd encBits encBits) (lamportInversionForger id) :=
    isOraclePPT_lamportInversionForger ComputableInPolyTime.id'
  refine ⟨isQueryBounded_lamportInversionForger id 3 [], hinv_ppt,
    eval_eufOneTimeGame_lamport_inversionForger ComputableInPolyTime.id' hpre, ?_,
    isQueryBounded_lamportReuseForger 2 [], isOraclePPT_lamportReuseForger,
    eval_eufCmaGame_lamport_reuseForger ComputableInPolyTime.id' (by omega), ?_⟩
  · exact not_eufOneTime_lamport_succWithin_of_inverse ComputableInPolyTime.id' (n := 3) (r := ())
      hpre hinv_ppt (by norm_num)
  · exact not_eufCma_lamport_succWithin ComputableInPolyTime.id' (n := 2) (r := ()) (by omega)
      isOraclePPT_lamportReuseForger (by norm_num)

end Cslib.Tests.ConcreteOwfSigWeakPrfTdf
