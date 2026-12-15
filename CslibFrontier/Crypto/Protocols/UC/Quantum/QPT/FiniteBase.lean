/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.BitString

/-!
# Finite dispatch and exact dyadic sampling

## Main definitions

* `fixedFiniteDecoder` reads fixed finite types encoded as unary ranks.
* `AreDyadicDraws` requires every private draw to have a power-of-two sample space.

## Main results

* `computable_fixedDecode` changes a normalized finite code to any fixed output encoding.
* `isPPTOn_fixedDyadic` samples a fixed dyadic program exactly using fair bits.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- A private query with index `n` draws from `Fin (n + 1)`. Its size must be a power of two. -/
@[expose] def IsDyadicDraw (n : ℕ) : Prop := ∃ b : ℕ, n + 1 = 2 ^ b

/-- Every private draw is dyadic. External calls are unrestricted by this predicate. -/
@[expose] def AreDyadicDraws {ι : Type} {S : ι → Type} {α : Type}
    (program : ProbOracleComp S α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim IsDyadicDraw (fun _ => True)) program

section Decode

variable {A T K : Type} {input : A ↪ List Bool} {keys : K ↪ List Bool} {output : T ↪ List Bool}

/-- Decode using a certified normalizer and a finite change of encoding. -/
theorem computable_fixedDecode [Finite T] {canonical : T → K}
    {decode : A → T} {normalize : A → K} (hc : Function.Injective canonical)
    (hn : ComputableInPolyTime normalize input keys)
    (hround : ∀ x, canonical (decode x) = normalize x) :
    ComputableInPolyTime decode input output := by
  let enc := (⟨canonical, hc⟩ : T ↪ K).trans keys
  have hd : ComputableInPolyTime decode input enc :=
    hn.of_enc_eq fun x => congrArg keys (hround x)
  exact (ComputableInPolyTime.of_finite (encIn := enc) (encOut := output) id).comp hd

/-- For fixed finite request types, an interface's request normalization certifies its total
decoder. -/
theorem computable_fixedDecodeQuery {ι : Type} {S : ι → Type} [Finite ι]
    (W : WordInterface S) :
    ComputableInPolyTime (fun x : W.Channel × List Bool => W.decodeQuery x.1 x.2)
      (encProd (encFinite W.Channel) encBits) (encFinite ι) := by
  refine computable_fixedDecode (canonical := fun q => (W.channel q, W.request q)) ?_
    ((ComputableInPolyTime.fst _ _).prod W.computable_requestNormalize) ?_
  · intro q q' h
    have hh := congrArg (fun p : W.Channel × List Bool => W.decodeQuery p.1 p.2) h
    simpa only [W.decodeQuery_request] using hh
  · intro x
    exact Prod.ext (W.request_decodeQuery x.1 x.2).1 (W.request_decodeQuery x.1 x.2).2

/-- For a fixed finite reply type, an interface's reply normalization certifies its total
decoder. -/
theorem computable_fixedDecodeReply {ι : Type} {S : ι → Type}
    (W : WordInterface S) (q : ι) [Finite (S q)] :
    ComputableInPolyTime (W.decodeReply q) encBits (encFinite (S q)) :=
  computable_fixedDecode (canonical := W.reply q) (W.reply q).injective
    (W.computable_replyNormalize.comp
      ((ComputableInPolyTime.const (W.channel q)).prod ComputableInPolyTime.id'))
    (W.reply_decodeReply q)

/-- Decode a unary rank by the length of its word. Out-of-range lengths select the last rank.
This decoder supplies both fixed state codecs and fixed word ports. -/
def fixedFiniteDecoder (T : Type) [Finite T] [Nonempty T] : Decoder (encFinite T) :=
  letI := Fintype.ofFinite T
  have rank (t : T) : encFinite T t = encUnary (Fintype.equivFin T t).val := rfl
  let last := Fintype.card T - 1
  have hlast : last < Fintype.card T := Nat.sub_lt Fintype.card_pos (by decide)
  { decode := fun w => (Fintype.equivFin T).symm
      ⟨min w.length last, lt_of_le_of_lt (Nat.min_le_right _ _) hlast⟩
    decode_enc := by
      intro t
      apply (Fintype.equivFin T).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simpa only [rank, encUnary_apply, List.length_replicate] using
        Nat.min_eq_left (Nat.le_sub_one_of_lt (Fintype.equivFin T t).isLt)
    computable := by
      have h := ComputableInPolyTime.unary_min.comp
        (Decoder.unary.computableInPolyTime.prod (ComputableInPolyTime.const last))
      apply ComputableInPolyTime.exists_degree
      exact h.of_enc_eq fun w => by
        rw [rank, Equiv.apply_symm_apply]
        rfl }

end Decode

section Sampling

open ComputableInPolyTime

/-- A fixed uniform draw of dyadic size has a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadicDraw {A : Type} (input : A ↪ List Bool)
    (n : ℕ) (hn : IsDyadicDraw n) :
    IsPPTOn input (encFinite (Fin (n + 1))) (fun _ => ProbComp.unifFin n) := by
  obtain ⟨b, hb⟩ := hn
  have hbits : IsPPTOn input (encBitString b) (fun _ => ProbComp.uniform (BitString b)) :=
    isPPTOn_iff_encoded.mpr (const (encIn := input) b).uniformBitString
  let e : BitString b ≃ Fin (n + 1) :=
    Fintype.equivFinOfCardEq (by simp [BitString, hb])
  apply (hbits.map (of_finite e)).congr
  intro x
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_unifFin,
    PMF.uniformOfFintype_map_equiv]

-- A singleton draw requires zero fair bits. A three-way draw is outside the hypothesis.
private example : IsDyadicDraw 0 ∧ ¬ IsDyadicDraw 2 := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨_ | _ | b, h⟩
  · contradiction
  · contradiction
  · have h4 : 2 ^ 2 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- A fixed program assembled from dyadic draws admits a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadic {A B : Type} (input : A ↪ List Bool) (output : B ↪ List Bool)
    (prog : ProbComp B) (h : OracleComp.QueriesSatisfy IsDyadicDraw prog) :
    IsPPTOn input output (fun _ => prog) := by
  induction prog using OracleComp.induction generalizing A with
  | pure x => exact (const x).isPPTOn
  | query_bind n ks ih =>
    obtain ⟨hn, hs⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    have hnext := IsPPTOn.finite_cases
      (branch := fun b (_ : Fin (n + 1)) => ks b)
      (id' (encIn := encFinite (Fin (n + 1)))) (fun b => ih b _ (hs b))
    simpa only [ProbComp.unifFin, PFunctor.FreeM.bind_eq_bind] using
      (isPPTOn_fixedDyadicDraw input n hn).bind (second := ks) hnext

end Sampling

end Cslib.Crypto.Protocols.UC.Quantum
