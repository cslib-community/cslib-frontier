/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteBase
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteLower
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dispatch
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteTypes
import CslibFrontier.Tactic.PolyTime

/-!
# Strict quantum PPT certificates for fixed finite controllers

## Main definitions

`fixedFiniteQPTCertificate` uses finite dispatch for a controller that varies only with the
corruption set. Its uniform program takes the imported reply limit as a run-time input.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Probability Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime

section Certificate

variable {n : ℕ} {O ιI ιE : Type} {LI I : ιI → Type} {LE E : ιE → Type}
  [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)]
  (M : Finset (Fin n) → QMachine O LI I LE E) [∀ C, Finite (M C).State]
  (iI : WordInterface I) (iE : WordInterface E)
  {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
  {cardE : ιE → ℕ} (lendE : ∀ q, LE q ≃ Fin (cardE q)) (own : WirePos O)

omit [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)] [∀ C, Finite (M C).State] in
private theorem stateNonempty (C : Finset (Fin n)) : Nonempty (M C).State :=
  let ⟨s, _⟩ := (M C).init.eval.support_nonempty
  ⟨s⟩

private def controllerCodec (C : Finset (Fin n)) : WordCodec (M C).State :=
  let _ := stateNonempty M C
  let dec := fixedFiniteDecoder (M C).State
  ⟨encFinite _, dec.decode, dec.decode_enc⟩

omit [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)] in
private theorem controllerDecode (C : Finset (Fin n)) :
    ComputableInPolyTime (controllerCodec M C).decode encBits (encFinite (M C).State) :=
  let _ := stateNonempty M C
  (fixedFiniteDecoder (M C).State).computableInPolyTime

private abbrev HandlerData (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool

private abbrev HandlerInput (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private def controllerBranch (C : Finset (Fin n)) (x : PPTParam n ×
    (iE.Channel × List Bool) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  let q := iE.decodeQuery x.2.1.1 x.2.1.2
  (fun result => (iE.reply q result.1, (controllerCodec M C).enc result.2)) <$>
    qLowerWith iI lendI (WirePos.frame own (cardE q) (lendE q)) x.1.replyBound
      (((M C).handle q).run ((controllerCodec M C).decode x.2.2))

private theorem controllerBranch_isOraclePPTOn
    (hD : ∀ C q s, AreDyadicDraws (((M C).handle q).run s))
    (hE : ∀ C q s, OracleComp.QueriesSatisfy IsElementaryReq (((M C).handle q).run s))
    (C : Finset (Fin n)) :
    IsOraclePPTOn (HandlerInput n iE.Channel) (encProd encBits encBits)
      (controllerBranch M iI iE lendI lendE own C) := by
  let input := HandlerInput n iE.Channel
  have htag : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (iE.decodeQuery x.2.1.1 x.2.1.2, (controllerCodec M C).decode x.2.2))
      input (encProd (encFinite ιE) (encFinite (M C).State)) := by
    have hq := computable_fixedDecodeQuery iE
    have hs := controllerDecode M C
    dsimp only [input, HandlerInput, encHandlerCall]
    polytime
  have hlimit : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.replyBound)
      input encUnary := by
    dsimp only [input, HandlerInput, encHandlerCall]
    fun_prop
  unfold controllerBranch
  refine IsOraclePPTOn.finite_cases (tag := fun x : HandlerData n iE.Channel =>
    (iE.decodeQuery x.2.1.1 x.2.1.2,
      (controllerCodec M C).decode x.2.2))
    (branch := fun (r : ιE × (M C).State) (x : HandlerData n iE.Channel) =>
      (fun out => (iE.reply r.1 out.1, (controllerCodec M C).enc out.2)) <$>
        qLowerWith iI lendI (WirePos.frame own (cardE r.1) (lendE r.1)) x.1.replyBound
          (((M C).handle r.1).run r.2)) htag ?_
  rintro ⟨q, s⟩
  have hact := isOraclePPTOn_fixedLower (output := encFinite (E q × (M C).State))
    iI lendI (WirePos.frame own (cardE q) (lendE q)) hlimit (((M C).handle q).run s)
    (hD C q s) (hE C q s)
  exact hact.map (of_finite fun out : E q × (M C).State =>
    (iE.reply q out.1, (controllerCodec M C).enc out.2))

private def branchCertificate
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw (M C).init)
    (hD : ∀ C q s, AreDyadicDraws (((M C).handle q).run s))
    (hE : ∀ C q s, OracleComp.QueriesSatisfy IsElementaryReq (((M C).handle q).run s))
    (C : Finset (Fin n)) :
    QPTCertificate (fun (_ : ℕ) (_ : Finset (Fin n)) => M C) iI iE
      (fun _ => lendI) (fun _ => lendE) where
  codec := fun _ _ => controllerCodec M C
  own := fun _ => own
  init := isPPTOn_iff_encoded.mp
    (isPPTOn_fixedDyadic (encPPTParam n) (encFinite (M C).State) (M C).init (hinit C))
  handle := controllerBranch_isOraclePPTOn M iI iE lendI lendE own hD hE C
  normalize := ((controllerDecode M C).comp (snd _ _)).encoding_comp
  lendCard := (of_finite cardE).comp ((computable_fixedDecodeQuery iE).comp (snd _ _))
  growth := fun _ _ => Nat.card (M C).State
  growth_poly := .const _
  preserve := by
    intro p request s result hr
    rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hr
    obtain ⟨out, _, rfl⟩ := hr
    exact (length_encFinite_lt out.2).le.trans (Nat.le_add_left _ _)
  elementary := fun _ _ => hE C

/-- The controller for each corruption set is fixed independently of the security parameter.
The imported reply length cap is part of the runtime input. Private draws must have dyadic
size and each unitary must be elementary. Each activation is a fixed tree with finite response
types. The strict clock can depend on these trees and the sizes of the finite types. -/
def fixedFiniteQPTCertificate
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw (M C).init)
    (hD : ∀ C q s, AreDyadicDraws (((M C).handle q).run s))
    (hE : ∀ C q s, OracleComp.QueriesSatisfy IsElementaryReq (((M C).handle q).run s)) :
    QPTCertificate (fun (_ : ℕ) C => M C) iI iE (fun _ => lendI) (fun _ => lendE) :=
  DepQPTCertificate.dispatch (fun C _ => M C)
    (branchCertificate M iI iE lendI lendE own hinit hD hE) (fun _ => own) (fun _ => rfl)

end Certificate

-- Two corruption branches share one qubit. Start with a fair bit. On each activation
-- measure the wire, then combine the readout with the bit and the corruption flag.
private def readout (C : Finset (Fin 1)) :
    QMachine (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty
      (fun _ : Unit => Fin 0) (netSpec Unit Bool) where
  State := Fin 2
  init := ProbComp.unifFin 1
  handle _ s :=
    (fun x : Fin 1 → Bool => (x 0 ^^ decide (s = 1) ^^ decide (0 ∈ C), s)) <$>
      ProbOracleComp.query
        (spec := QPorts (Fin 1 ⊕ Fin 0) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨1, Function.Embedding.inl, .measure⟩)

private example :
    QMachine.IsQPTFamily (fun (_ : ℕ) C => readout C) WordInterface.empty
      (WordInterface.net (fixedFiniteWordPort Unit Bool)) (cardI := fun _ _ => 0)
      (fun _ i => i.elim) (fun _ _ => Equiv.refl (Fin 0)) := by
  let _ : ∀ i, Finite (OracleSpec.empty i) := fun i => i.elim
  let _ : ∀ C, Finite (readout C).State := fun _ => inferInstanceAs (Finite (Fin 2))
  refine ⟨fixedFiniteQPTCertificate readout WordInterface.empty
    (WordInterface.net (fixedFiniteWordPort Unit Bool)) (cardI := fun _ => 0)
    (fun i => i.elim) (fun _ => Equiv.refl (Fin 0)) ⟨Fin.val, Fin.val_injective⟩ ?_ ?_ ?_⟩
  · intro C
    exact OracleComp.QueriesSatisfy.query (q := 1) ⟨1, rfl⟩
  all_goals
    intro C q s
    apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    exact OracleComp.QueriesSatisfy.query trivial

end Cslib.Crypto.Protocols.UC.Quantum
