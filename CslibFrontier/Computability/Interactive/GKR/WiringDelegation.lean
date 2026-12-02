/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.WiringEvaluation
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.IP.Reduction
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Delegating a uniform circuit's wiring extension

The verifier receives the circuit-family index, layer, gate kind, evaluation point, modulus
and a claimed canonical residue. An actual uniform Boolean wiring transducer suffices to verify
this claim interactively. The proof computes the extension in polynomial space in the query
length and reduces its value graph to quantified Boolean formulas, using the perfectly complete
[Shamir verifier][Shamir1992]. The machine runs in polynomial time in the encoded query and reply.

This realizes the separate wiring-value check in §4.2 of
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015] on the Boolean grid.
GKR's Theorem 4.4 uses a more efficient prover and tighter verifier workspace.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-- Valid wiring claims consist of a proper layer, a nonzero modulus and the canonical residue
of the wiring extension at the specified point. Coordinate lists use the verifier's zero padding. -/
@[expose]
def wiringValueLanguage {I : Type} (C : I → LayeredCircuit) : Set (WiringMLEQuery I × ℕ) :=
  {u | u.1.layer < (C u.1.index).depth ∧ 0 < u.1.modulus ∧
    u.2 = (eval (Sum.elim (vecOfList u.1.modulus ((C u.1.index).width (u.1.layer + 1)) u.1.z)
            (Sum.elim (vecOfList u.1.modulus ((C u.1.index).width u.1.layer) u.1.y)
              (vecOfList u.1.modulus ((C u.1.index).width u.1.layer) u.1.w)))
          (multilinearExtension ((C u.1.index).wiringPred (R := ZMod u.1.modulus)
            u.1.gate u.1.layer))).val}

variable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}

/-- The wiring enumerator uses polynomial work space for each log-space wiring program. -/
theorem computableInPolySpace_evalWiringByEnumeration (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    {wiring : WiringQuery I → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery I encI encUnary) encBool) :
    ComputableInPolySpace (evalWiringByEnumeration C wiring)
      (encWiringMLEQuery I encI encUnary) encNat := by
  obtain ⟨P, hp, c, hM, hl⟩ := computableInO_evalWiringByEnumeration hu hw
  exact ComputableInPolySpace.of_inSpace (.of_polynomiallyBounded _ hp) ⟨_, c, hM, hl⟩

/-- Uniformity alone puts the value graph in polynomial space in the encoded claim. -/
theorem wiringValueLanguage_mem_PSPACE (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    wiringValueLanguage C ∈ PSPACE (encProd (encWiringMLEQuery I encI encUnary) encNat) := by
  obtain ⟨wiring, hw, hc⟩ := hu.wiring
  have hs := computableInPolySpace_evalWiringByEnumeration hu hw
  let encQ := encWiringMLEQuery I encI encUnary
  have hq := ComputableInPolyTime.fst encQ encNat
  have hval := ComputableInPolyTime.snd encQ encNat
  have hi := encWiringMLEQuery_layer_polyTime I encI encUnary hq
  have hdepth := hu.depth_polyTime.comp (encWiringMLEQuery_index_polyTime I encI encUnary hq)
  have hp0 := encWiringMLEQuery_modulus_polyTime I encI encUnary hq
  have hvalid := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_lt.comp (hi.prod hdepth)).prod
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hp0))
  have heq := (ComputableInPolySpace.of_polyTime
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat))).comp
      ((ComputableInPolySpace.of_polyTime hval).prod (hs.comp (.of_polyTime hq)))
  refine ⟨_, (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bool_and).comp
    ((ComputableInPolySpace.of_polyTime hvalid).prod heq), ?_⟩
  rintro ⟨q, v⟩
  change (q.layer < (C q.index).depth ∧ 0 < q.modulus ∧ _) ↔
    (decide (q.layer < (C q.index).depth) && decide (0 < q.modulus) &&
    decide (v = evalWiringByEnumeration C wiring q)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  by_cases hi : q.layer < (C q.index).depth
  · by_cases hp : 0 < q.modulus
    · let : NeZero q.modulus := ⟨hp.ne'⟩
      have hv := congrArg ZMod.val
        (natCast_evalWiringByEnumeration C wiring q (hc q.index q.gate q.layer hi))
      rw [ZMod.val_natCast_of_lt (evalWiringByEnumeration_lt C wiring q hp)] at hv
      simp only [hi, hp, true_and, hv]
    · simp [hp]
  · simp [hi]

/-- A strict polynomial-time word verifier checks a claimed wiring value with perfect
completeness and soundness error at most one third, against every stateful word prover.
Its input consists only of the encoded claim. -/
theorem exists_wiringValue_verifier (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ V : WiringMLEQuery I × ℕ → WordOracleComp Unit Bool,
      IsOraclePPTOn (encProd (encWiringMLEQuery I encI encUnary) encNat) encBool V ∧
        IsInteractiveProof V (wiringValueLanguage C) 1 (1 / 3) := by
  obtain ⟨f, hf, hfC⟩ := TQBF_pspaceHard _ _ (wiringValueLanguage_mem_PSPACE hu)
  exact ⟨_, QBFProtocol.isOraclePPTOn_verifier.preprocess hf,
    QBFProtocol.isInteractiveProof_verifier.comp hfC⟩

end Cslib.Interactive.GKR
