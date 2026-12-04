/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonRandomOracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Mathlib.Data.List.GetD

/-!
# Word oracle interface for the additive Reed–Solomon verifier

An ambient binary basis gives fixed-width field words for replies and address coordinates.
Input coordinates and proof addresses use separate channels. A proof address records the
route through the tree with a two-bit tag per node and ends with the two coordinates of a
proof cell. The word program preserves the query bound and the outcome distribution of
the typed verifier. Machine running time is tracked in #10719.
-/

public section

namespace Cslib.PCP

open Module Probability

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
  {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}

private noncomputable def fieldBits (B : Basis (Fin n) (ZMod 2) F) (x : F) : List Bool :=
  List.ofFn fun i => BitString.bitEquiv (B.repr x i)

private theorem fieldOfBits_fieldBits (B : Basis (Fin n) (ZMod 2) F) (x : F) :
    BinaryField.fieldOfBits B (fieldBits B x) = x := by
  apply B.repr.injective
  ext i
  rw [BinaryField.repr_fieldOfBits, List.getD_eq_getElem _ _ (by simp [fieldBits])]
  simp [fieldBits]

private noncomputable def proofAddressBits (B : Basis (Fin n) (ZMod 2) F) :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofAddress bases L → List Bool
  | _, .value _ a => false :: false :: (fieldBits B a.val.1 ++ fieldBits B a.val.2)
  | _, .row _ label a => false :: true :: (fieldBits B label ++ proofAddressBits B a)
  | _, .column _ x a => true :: false :: (fieldBits B x ++ proofAddressBits B a)

private theorem proofAddressBits_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (proofAddressBits (bases := bases) (L := L) B) := by
  have hfield := Function.LeftInverse.injective (fieldOfBits_fieldBits B)
  intro a b hab
  induction a
  case value _ a =>
    cases b <;> simp only [proofAddressBits, List.cons.injEq, reduceCtorEq,
      true_and, false_and] at hab
    obtain ⟨hx, hy⟩ := List.append_inj hab (by simp [fieldBits])
    have : a = _ := Subtype.ext (Prod.ext (hfield hx) (hfield hy))
    subst a
    rfl
  case row _ label _ ih | column _ label _ ih =>
    cases b <;> simp only [proofAddressBits, List.cons.injEq, reduceCtorEq,
      true_and, false_and] at hab
    obtain ⟨hlabel, htail⟩ := List.append_inj hab (by simp [fieldBits])
    have : label = _ := Subtype.ext (hfield hlabel)
    subst label
    congr 1
    exact ih htail

private noncomputable def encodeRequest (B : Basis (Fin n) (ZMod 2) F) :
    L ⊕ AdditiveReedSolomonProofAddress bases L → Bool × List Bool
  | .inl x => (false, fieldBits B x)
  | .inr a => (true, proofAddressBits B a)

private theorem encodeRequest_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (encodeRequest (bases := bases) (L := L) B) := by
  intro q q' h
  cases q <;> cases q' <;> simp only [encodeRequest, Prod.mk.injEq, reduceCtorEq,
    true_and, false_and, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
  · exact Subtype.ext ((Function.LeftInverse.injective (fieldOfBits_fieldBits B)) h)
  · exact proofAddressBits_injective B h

/-- Use the `false` channel for an input coordinate and `true` for a proof address.
Each field coordinate or reply uses the basis order. Tags `00`, `01`, and `10` precede,
respectively, a pair of cell coordinates, a row label and its child address, and a column
label and its child address. -/
noncomputable def reedSolomonOracleCodec (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleCodec Bool (L ⊕ AdditiveReedSolomonProofAddress bases L) fun _ => F where
  encodeQuery := encodeRequest B
  decodeQuery := Function.partialInv (encodeRequest B)
  decodeQuery_eq_some_iff _ _ := (encodeRequest_injective B).isPartialInv _ _
  encodeReply _ := ⟨fieldBits B, Function.LeftInverse.injective (fieldOfBits_fieldBits B)⟩

variable [FiniteDimensional (ZMod 2) F]

/-- Run the randomized check with word requests and at most `n` reply bits per query.
Private coin draws are forwarded by the oracle codec. -/
noncomputable def reedSolomonWordOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) : WordOracleComp Bool Bool :=
  (reedSolomonOracleCodec B bases L).toWord (fun _ => n) (fun _ => BinaryField.fieldOfBits B)
    (reedSolomonRandomOracleCheck bases L)

/-- The word verifier makes at most 64 external queries. -/
theorem isQueryBounded_reedSolomonWordOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    (reedSolomonWordOracleCheck B bases L).IsQueryBounded 64 :=
  (reedSolomonOracleCodec B bases L).isQueryBounded_toWord _ _
    (isQueryBounded_reedSolomonRandomOracleCheck bases L)

/-- With the encoded input word and proof tree as oracles, the word verifier has the same
outcome distribution as the recursive randomized check. -/
theorem eval_run_reedSolomonWordOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    ProbComp.eval ((reedSolomonWordOracleCheck B bases L).run
      ((reedSolomonOracleCodec B bases L).wordOracle
        (fun q => pure (Sum.elim word tree.read q)))) = tree.randomCheck word := by
  unfold reedSolomonWordOracleCheck
  rw [OracleCodec.run_wordOracle_toWord, ProbOracleComp.eval_run_eq_evalWith]
  · simpa only [ProbComp.eval_pure] using evalWith_reedSolomonRandomOracleCheck tree word
  · intro q r _
    change (fieldBits B r).length ≤ n
    simp [fieldBits]
  · exact fun _ => fieldOfBits_fieldBits B

end Cslib.PCP
