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
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Word oracle interface for the additive Reed–Solomon verifier

An ambient binary basis gives fixed-width field words for replies and address coordinates.
Input coordinates and proof addresses use separate channels. A proof address records the
route through the tree with a two-bit tag per node and ends with the two coordinates of a
proof cell. The word program preserves the query bound and the outcome distribution of
the typed verifier. The payload budget charges every request bit and the full
fixed-width reply cap. Machine running time is tracked in #10719.
-/

public section

namespace Cslib.PCP

open Module Probability

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
  {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}

private noncomputable def fieldBits (B : Basis (Fin n) (ZMod 2) F) : F ↪ List Bool :=
  (BinaryField.basisEquivBits B).toEquiv.toEmbedding.trans ⟨List.ofFn, List.ofFn_injective⟩

private theorem length_fieldBits (B : Basis (Fin n) (ZMod 2) F) (x : F) :
    (fieldBits B x).length = n := List.length_ofFn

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
    obtain ⟨hx, hy⟩ := List.append_inj hab (by simp only [length_fieldBits])
    have : a = _ := Subtype.ext (Prod.ext (hfield hx) (hfield hy))
    subst a
    rfl
  case row _ label _ ih | column _ label _ ih =>
    cases b <;> simp only [proofAddressBits, List.cons.injEq, reduceCtorEq,
      true_and, false_and] at hab
    obtain ⟨hlabel, htail⟩ := List.append_inj hab (by simp only [length_fieldBits])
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

private theorem proofAddressBits_length_le (B : Basis (Fin n) (ZMod 2) F)
    (a : AdditiveReedSolomonProofAddress bases L) :
    (proofAddressBits B a).length ≤ (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + n := by
  have step {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
      (n + 2) * Nat.clog 2 (d - 5) + n + (n + 2) ≤ (n + 2) * Nat.clog 2 (k - 5) + n := by
    have hm := Nat.mul_le_mul_left (n + 2) (AdditiveReedSolomonPath.child_clog_lt hk hd)
    rw [Nat.mul_succ] at hm
    omega
  induction a <;>
    simp only [proofAddressBits, List.length_cons, List.length_append, length_fieldBits]
  case value L h a =>
    have hb := step h (Nat.zero_le _)
    omega
  case row L h label a ih =>
    obtain ⟨_, _, _, _, hrows, _⟩ := reedSolomon_row_column_domains_of_submodule bases L h
    have hb := step h (hrows label).le
    omega
  case column L h x a ih =>
    obtain ⟨_, _, _, _, _, hcolumns⟩ := reedSolomon_row_column_domains_of_submodule bases L h
    have hdim : finrank (ZMod 2) (reedSolomonSplitOfSubmodule bases L h).columnSpace ≤
        finrank (ZMod 2) L / 2 + 3 := by
      rw [hcolumns]
      omega
    have hb := step h hdim
    omega

/-- At input dimension `k`, a request payload uses at most `(n + 2) * clog₂(k - 5) + n` bits.
The last proof tag uses two field coordinates, and every earlier tag uses one. -/
theorem length_reedSolomonOracleCodec_encodeQuery_le (B : Basis (Fin n) (ZMod 2) F)
    (q : L ⊕ AdditiveReedSolomonProofAddress bases L) :
    ((reedSolomonOracleCodec B bases L).encodeQuery q).2.length ≤
      (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + n := by
  cases q with
  | inl x =>
    change (fieldBits B x).length ≤ _
    rw [length_fieldBits]
    exact Nat.le_add_left _ _
  | inr a => exact proofAddressBits_length_le B a

/-- Across all external calls, charge the request payload and the full `n`-bit reply cap
on each call. The operation selector and private coins are outside this payload budget. -/
theorem isCostBounded_reedSolomonWordOracleCheck_payload (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => q.2.length + n))
      (reedSolomonWordOracleCheck B bases L)
      (64 * ((n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + 2 * n)) := by
  unfold reedSolomonWordOracleCheck
  apply (reedSolomonOracleCodec B bases L).isCostBounded_toWord
    (cost := fun _ => (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + 2 * n)
  · intro q
    have h := length_reedSolomonOracleCodec_encodeQuery_le B q
    omega
  · exact (isQueryBounded_reedSolomonRandomOracleCheck bases L :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (reedSolomonRandomOracleCheck bases L) 64).mul_of_le
      (fun q => by cases q <;> simp)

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
    rw [length_fieldBits]
  · intro _ r
    change BinaryField.fieldOfBits B (List.ofFn (BinaryField.basisEquivBits B r)) = r
    rw [BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm, AddEquiv.symm_apply_apply]

end Cslib.PCP
