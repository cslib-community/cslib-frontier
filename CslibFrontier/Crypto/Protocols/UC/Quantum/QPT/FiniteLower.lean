/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteBase
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteTypes
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators

/-!
# Strict oracle PPT lowering of fixed finite activations

## Main results

`isOraclePPTOn_fixedLower` compiles a fixed typed activation with finite imported replies,
dyadic draws and elementary gates. The imported reply limit can be computed at run time.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Probability Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime

section Lower

variable {A B V ι : Type} {LI I : ι → Type} [∀ i, Finite (I i)]
  {input : A ↪ List Bool} {output : B ↪ List Bool}
  (iI : WordInterface I) {card : ι → ℕ} (lend : ∀ i, LI i ≃ Fin (card i))
  (pos : WirePos V) {limit : A → ℕ}

private theorem isOraclePPTOn_fixedQuery (hlimit : ComputableInPolyTime limit input encUnary)
    (q : QOp V ⊕ (Σ i : ι, LI i ↪ V)) (hq : IsElementaryReq (Sum.inr q)) :
    IsOraclePPTOn input (encFinite (QPorts V LI I q))
      (fun a => qLowerQuery iI lend pos (limit a) q) := by
  rcases q with ⟨k, wires, gate⟩ | ⟨i, e⟩
  · cases gate with
    | unitary U =>
      have h := isOraclePPTOn_lowerOp_unitary (Ch := iI.Channel) (input := input)
        (pos := fun _ => pos) wires (U := U) hq (fun _ => const _)
      exact (h.map (of_finite (encIn := encUnit) (encOut := encFinite Unit) id)).of_eq fun _ => by
        simp only [id_map]
        rfl
    | measure =>
      exact isOraclePPTOn_lowerOp_measure (Ch := iI.Channel) (pos := fun _ => pos) wires
        (fun _ => const _)
  · exact (IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ iI.Channel)
      (.inr (iI.channel i)) (const (encProd encBits (encList encUnary)
        (iI.request i, lentPositions pos (lend i) e))) hlimit).map
      (computable_fixedDecodeReply iI i)

/-- A fixed typed activation tree with finite imported replies, dyadic draws and elementary gates
has a native strict oracle-PPT certificate. The imported reply bound may be computed at run time.
Finite dispatch charges the largest finite branch at each node of the fixed tree. -/
theorem isOraclePPTOn_fixedLower (hlimit : ComputableInPolyTime limit input encUnary)
    (prog : ProbOracleComp (QPorts V LI I) B) (hd : AreDyadicDraws prog)
    (he : OracleComp.QueriesSatisfy IsElementaryReq prog) :
    IsOraclePPTOn input output (fun a => qLowerWith iI lend pos (limit a) prog) := by
  induction prog using OracleComp.induction with
  | pure b => exact (const b).isOraclePPTOn
  | query_bind q ks ih =>
    obtain ⟨hdq, hds⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hd
    obtain ⟨heq, hes⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp he
    cases q with
    | inl j =>
      let eJ := encFinite (Fin (j + 1))
      have hcoin := (isPPTOn_fixedDyadicDraw input j hdq).isOraclePPTOn
        (Operation := DeviceOperation ⊕ iI.Channel)
      have hnext := IsOraclePPTOn.finite_cases (snd input eJ) fun b =>
        (ih b (hds b) (hes b)).preprocess (fst input eJ)
      refine (hcoin.bind_with
        (second := fun a b => qLowerWith iI lend pos (limit a) (ks b)) hnext).of_eq fun a => ?_
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl j)) ks =
          ProbOracleComp.sample (ProbComp.unifFin j) >>= ks by
            rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
        qLowerWith_bind, qLowerWith_sample]
    | inr op =>
      let eR := encFinite (QPorts V LI I op)
      have hquery := isOraclePPTOn_fixedQuery iI lend pos hlimit op heq
      have hnext := IsOraclePPTOn.finite_cases (snd input eR) fun b =>
        (ih b (hds b) (hes b)).preprocess (fst input eR)
      refine (hquery.bind_with
        (second := fun a b => qLowerWith iI lend pos (limit a) (ks b)) hnext).of_eq fun a => ?_
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr op)) ks =
          ProbOracleComp.query op >>= ks by rw [PFunctor.FreeM.bind_eq_bind]; rfl,
        qLowerWith_bind]
      rw [qLowerWith, ProbOracleComp.simulate_query]

end Lower
end Cslib.Crypto.Protocols.UC.Quantum
