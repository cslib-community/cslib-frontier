/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityCheck
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.GetD

/-!
# Typed agreement for the binary affine verifier

Interpret the binary field requests through the power basis of the supplied irreducible
modulus. The constraint uses the decoded affine slots in order and the evaluation point
last, as in the semantic affine proximity check.

## Main results

* `Cslib.PCP.eval_run_binaryAffineRandomCheck_of_subcheck_agreement`: the executable program
  has the typed semantic outcome law when the two subchecks agree on their tape prefixes.
-/

public section

namespace Cslib.PCP

open BinaryField OracleComp Probability

private theorem fieldBits_fieldOfBits_of_length {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F]
    {n : ℕ} (B : Module.Basis (Fin n) (ZMod 2) F) {w : List Bool} (hw : w.length = n) :
    fieldBits B (fieldOfBits B w) = w :=
  (fieldOfBits_eq_iff_of_length B (length_fieldBits B _) hw).mp (fieldOfBits_fieldBits B _)

private theorem getD_map_append_point {F S : Type*} [Zero F] (slots : List S) (f : S → F)
    (x : F) (i : Fin (slots.length + 1)) :
    ((slots.map f) ++ [x]).getD i 0 =
      Fin.snoc (α := fun _ => F) (fun j : Fin slots.length => f slots[j.val]) x i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · have h : j.val < (slots.map f).length := by simpa only [List.length_map] using j.isLt
    rw [Fin.snoc_castSucc, Fin.val_castSucc, List.getD_append _ _ _ _ h,
      List.getD_eq_getElem _ _ h, List.getElem_map]

section

variable {Op α : Type} (labelChannel comparisonChannel quotientChannel : Op)
  (prepare : α → BinaryAffineVerifierInput)
  (checkLabeling checkQuotient : α × List Bool → WordOracleComp Op Bool)
  (a : α)
  [Fact (Irreducible (polyOfBits ((prepare a).modulusTail ++ [true])))]

local notation "P" => prepare a
local notation "g" => polyOfBits (BinaryAffineVerifierInput.modulusTail P ++ [true])
local notation "B" => modulusBasis (BinaryAffineVerifierInput.modulusTail P)
local notation "F" => AdjoinRoot g

/-- With fixed word replies, the binary verifier has the semantic affine proximity law
when its labeling and quotient subchecks have the specified Boolean outcomes on their
respective prefixes. The supplied term polynomial represents the typed constraint after
renaming variables by their indices. Each field function reads the word reply at the
canonical address and decodes it using the supplied basis. -/
theorem eval_run_binaryAffineRandomCheck_of_subcheck_agreement
    (constraint : MvPolynomial (Fin ((P).slots.length + 1)) F)
    (hconstraint : polynomialOfTerms B (P).terms = MvPolynomial.rename Fin.val constraint)
    (hroots : ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (reply : Op × List Bool → List Bool) (labelAccept quotientAccept : List Bool → Bool)
    (hlabel : ∀ seed, seed.length = (P).labelingWidth →
      ProbComp.eval ((checkLabeling (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (labelAccept seed))
    (hquotient : ∀ seed, seed.length = (P).quotientWidth →
      ProbComp.eval ((checkQuotient (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (quotientAccept seed)) :
    let word (op : Op) (x : F) := fieldOfBits B (reply (op, fieldBits B x))
    let scale (i : Fin (P).slots.length) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].scale)
    let offset (i : Fin (P).slots.length) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].offset)
    let H := ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    ProbComp.eval ((binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel
      prepare checkLabeling checkQuotient a).run (fun q => pure (reply q))) =
      (BitString.uniformList (max (P).labelingWidth (max (P).quotientWidth (P).pointWidth))).map
        (affineProximityCheck constraint scale offset H
          (fun tape => (decodeBinaryEvaluationPoint g (P).pointWidth tape : F))
          (fun _ (_ : Unit) tape => labelAccept (tape.take (P).labelingWidth))
          (fun _ (_ : Unit) tape => quotientAccept (tape.take (P).quotientWidth))
          (word labelChannel) (word comparisonChannel) (word quotientChannel) () ()) := by
  rw [run_binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
    checkLabeling checkQuotient a reply hroots]
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hlength := BitString.length_of_mem_support_uniformList htape
  have hlabelLength : (tape.take (P).labelingWidth).length = (P).labelingWidth := by
    rw [List.length_take, hlength, min_eq_left (le_max_left ..)]
  have hquotientLength : (tape.take (P).quotientWidth).length = (P).quotientWidth := by
    rw [List.length_take, hlength, min_eq_left ((le_max_left ..).trans (le_max_right ..))]
  simp only [hlabel _ hlabelLength, PMF.pure_bind]
  dsimp only [Function.comp_apply]
  unfold affineProximityCheck vanishingReedSolomonCheck
  dsimp only
  cases labelAccept (tape.take (P).labelingWidth)
  · simp
  simp only [ite_true, ProbComp.eval_bind, hquotient _ hquotientLength, PMF.pure_bind,
    ProbComp.eval_pure, Bool.true_and, id_eq]
  let e : BinaryEvaluationInput := ⟨(P).modulusTail, (P).pointWidth, (P).roots, tape⟩
  let point : F := decodeBinaryEvaluationPoint g (P).pointWidth tape
  have hpoint : fieldOfBits B e.address = point := e.fieldOfBits_address
  have haddress : fieldBits B point = e.address :=
    hpoint ▸ fieldBits_fieldOfBits_of_length B e.length_address
  have hslot (slot : AffineLabelSlot) :
      fieldBits B (AdjoinRoot.mk g (polyOfBits slot.scale) * point +
        AdjoinRoot.mk g (polyOfBits slot.offset)) = slot.address (P).modulusTail e.address := by
    rw [← hpoint, fieldOfBits_modulusBasis_of_length_le _ _ e.length_address.le,
      ← slot.mk_polyOfBits_address,
      ← fieldOfBits_modulusBasis_of_length_le _ _ (slot.length_address _ _).le]
    exact fieldBits_fieldOfBits_of_length B (slot.length_address _ _)
  simp only [Bool.and_assoc, hconstraint, MvPolynomial.eval_rename]
  simp only [e, point] at haddress
  simp only [haddress]
  apply congrArg PMF.pure
  congr 2
  apply congrArg (fun rhs : F =>
    decide (fieldOfBits B (reply (comparisonChannel, e.address)) = rhs))
  unfold affineConstraintEval
  apply congrArg (fun values => MvPolynomial.eval values constraint)
  funext i
  rw [Function.comp_apply, getD_map_append_point]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    rw [hslot]

end

end Cslib.PCP
