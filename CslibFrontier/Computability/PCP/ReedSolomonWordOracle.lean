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

/-!
# Word oracle interface for the additive Reed–Solomon verifier

Private sampling uses only fair bits, with a bound in the input dimension.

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

private noncomputable def fieldBits (B : Basis (Fin n) (ZMod 2) F) : F ↪ List Bool :=
  (BinaryField.basisEquivBits B).toEquiv.toEmbedding.trans ⟨List.ofFn, List.ofFn_injective⟩

private noncomputable def proofAddressBits (B : Basis (Fin n) (ZMod 2) F) :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofAddress bases L → List Bool
  | _, .value _ a => false :: false :: (fieldBits B a.val.1 ++ fieldBits B a.val.2)
  | _, .row _ label a => false :: true :: (fieldBits B label ++ proofAddressBits B a)
  | _, .column _ x a => true :: false :: (fieldBits B x ++ proofAddressBits B a)

private theorem proofAddressBits_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (proofAddressBits (bases := bases) (L := L) B) := by
  have hfield := (fieldBits B).injective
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
  · exact Subtype.ext ((fieldBits B).injective h)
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
  encodeReply _ := fieldBits B

variable [FiniteDimensional (ZMod 2) F]

/-- Run the randomized check with word requests. The program uses only the first `n` bits of an
arbitrary reply, with missing bits interpreted as zero. The codec-backed oracle sends exactly `n`
bits per reply. Private coin draws are forwarded by the oracle codec. -/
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
  · intro _ r
    change BinaryField.fieldOfBits B (List.ofFn (BinaryField.basisEquivBits B r)) = r
    rw [BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm, AddEquiv.symm_apply_apply]

/-- The word verifier's private sampling requests are binary. Each draws one fair bit. -/
theorem queriesSatisfy_reedSolomonWordOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True))
      (reedSolomonWordOracleCheck B bases L) :=
  (reedSolomonOracleCodec B bases L).queriesSatisfy_toWord _ _ (fun _ _ => trivial)
    (queriesSatisfy_reedSolomonRandomOracleCheck bases L)

/-- At input dimension `k`, the word verifier draws at most `k + 4 * clog₂(k - 5)` private
bits, for every choice of coins and every oracle reply sequence. -/
theorem isCostBounded_reedSolomonWordOracleCheck_randomBits (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (reedSolomonWordOracleCheck B bases L)
      (finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) := by
  apply (reedSolomonOracleCodec B bases L).isCostBounded_toWord _ _ (fun _ => le_rfl)
  simpa only [Nat.mul_one] using
    isCostBounded_reedSolomonRandomOracleCheck_coins (fun _ => 1) bases L

end Cslib.PCP
