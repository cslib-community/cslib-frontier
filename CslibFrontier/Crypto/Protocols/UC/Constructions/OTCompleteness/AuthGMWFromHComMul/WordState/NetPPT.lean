/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Party/Network Word Codecs and Oracle-PPT Helpers for `authGMW2HybridWord`

Defines the total `Decoder` codecs (`encAGMWPartyWordState`, `agmwPartyWordStateDecoder`,
`encAGMW2HybridWordState`, `agmw2HybridWordStateDecoder`) and polynomial-time / strict
oracle-PPT step lemmas (`computable_agmwPartyStepInput`, `oppt_agmwNetHandleWord`) for
`AuthGMWFromHComMul.WordState` (#1212).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### `AuthGMWInput` and state word codecs -/

@[local fun_prop] private theorem computable_authGMWInputEquiv :
    ComputableInPolyTime (authGMWInputEquiv 2) (authGMWInputPort 2).query
      (encSum (encProd encNat (encProd (encFinEnum (Fin 2)) encBool))
        (encSum (encProd encNat encAuthGMWGateOp)
          (encSum (encProd encNat (encFinEnum (Fin 2))) (encSum encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => (authGMWInputPort_query_apply 2 _).symm

private theorem authGMWInput_elim_poly {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    (f0 : γ → ℕ × Fin 2 × Bool → δ) (f1 : γ → ℕ × AuthGMWGateOp → δ)
    (f2 : γ → ℕ × Fin 2 → δ) (f3 : γ → ℕ → δ) (f4 : γ → ℕ → δ)
    (h0 : ComputableInPolyTime (fun p : γ × (ℕ × Fin 2 × Bool) => f0 p.1 p.2)
      (encProd eg (encProd encNat (encProd (encFinEnum (Fin 2)) encBool))) ed)
    (h1 : ComputableInPolyTime (fun p : γ × (ℕ × AuthGMWGateOp) => f1 p.1 p.2)
      (encProd eg (encProd encNat encAuthGMWGateOp)) ed)
    (h2 : ComputableInPolyTime (fun p : γ × (ℕ × Fin 2) => f2 p.1 p.2)
      (encProd eg (encProd encNat (encFinEnum (Fin 2)))) ed)
    (h3 : ComputableInPolyTime (fun p : γ × ℕ => f3 p.1 p.2) (encProd eg encNat) ed)
    (h4 : ComputableInPolyTime (fun p : γ × ℕ => f4 p.1 p.2) (encProd eg encNat) ed) :
    ComputableInPolyTime
      (fun p : γ × AuthGMWInput 2 =>
        match p.2 with
        | .commitInput w o b => f0 p.1 (w, o, b)
        | .gate w g => f1 p.1 (w, g)
        | .openTo w r => f2 p.1 (w, r)
        | .queryWire w => f3 p.1 w
        | .queryOpen w => f4 p.1 w)
      (encProd eg (authGMWInputPort 2).query) ed := by
  have s34 := ComputableInPolyTime.sumElimSnd (left := f3) (right := f4) h3 h4
  have s234 := ComputableInPolyTime.sumElimSnd (left := f2)
    (right := fun g => Sum.elim (f3 g) (f4 g)) h2 s34
  have s1234 := ComputableInPolyTime.sumElimSnd (left := f1)
    (right := fun g => Sum.elim (f2 g) (Sum.elim (f3 g) (f4 g))) h1 s234
  have s01234 := ComputableInPolyTime.sumElimSnd (left := f0)
    (right := fun g => Sum.elim (f1 g) (Sum.elim (f2 g) (Sum.elim (f3 g) (f4 g)))) h0 s1234
  have harg : ComputableInPolyTime (fun p : γ × AuthGMWInput 2 => (p.1, authGMWInputEquiv 2 p.2))
      (encProd eg (authGMWInputPort 2).query) _ :=
    (ComputableInPolyTime.fst _ _).prod (computable_authGMWInputEquiv.comp (.snd _ _))
  exact (s01234.comp harg).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl

/-- Total framed binary encoding and decoder for `AGMWPartyWordState`. -/
dec_structure encAGMWPartyWordState agmwPartyWordStateDecoder : AGMWPartyWordState where
  wireCmd : (Decoder.list (Decoder.nat.pair (authGMWWireOpDecoder 2))),
  inputVal : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  openVote : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  zeroCommitted : Decoder.bool,
  started : (Decoder.list Decoder.nat),
  shareCommitted : (Decoder.list Decoder.nat),
  share : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  ready : (Decoder.list Decoder.nat),
  openStarted : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  openSent : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  opened : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : Decoder.bool

/-- Total framed binary encoding and decoder for `AGMW2HybridWordState`. -/
dec_structure encAGMW2HybridWordState agmw2HybridWordStateDecoder : AGMW2HybridWordState where
  party0 : agmwPartyWordStateDecoder, party1 : agmwPartyWordStateDecoder

/-! ### Polynomial-time helpers for party steps and wire operations -/

@[local fun_prop] private theorem computable_authGMWWireOp_input :
    ComputableInPolyTime (fun o : Fin 2 => (AuthGMWWireOp.input o : AuthGMWWireOp 2))
      (encFinEnum (Fin 2)) (encAuthGMWWireOp 2) :=
  (ComputableInPolyTime.of_eq (encIn := encSum (encFinEnum (Fin 2)) encAuthGMWGateOp)
    (encOut := encAuthGMWWireOp 2) (f := (authGMWWireOpEquiv 2).symm) fun x => by
    simp [encAuthGMWWireOp]).comp (ComputableInPolyTime.sumInl _ _)

@[local fun_prop] private theorem computable_authGMWWireOp_gate :
    ComputableInPolyTime (fun g : AuthGMWGateOp => (AuthGMWWireOp.gate g : AuthGMWWireOp 2))
      encAuthGMWGateOp (encAuthGMWWireOp 2) :=
  (ComputableInPolyTime.of_eq (encIn := encSum (encFinEnum (Fin 2)) encAuthGMWGateOp)
    (encOut := encAuthGMWWireOp 2) (f := (authGMWWireOpEquiv 2).symm) fun x => by
    simp [encAuthGMWWireOp]).comp (ComputableInPolyTime.sumInr _ _)

private theorem computable_authGMWWireOpEquiv :
    ComputableInPolyTime (authGMWWireOpEquiv 2) (encAuthGMWWireOp 2)
      (encSum (encFinEnum (Fin 2)) encAuthGMWGateOp) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_authGMWGateOpEquiv :
    ComputableInPolyTime authGMWGateOpEquiv encAuthGMWGateOp
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem authGMWWireOp_elim_poly {π ε : Type} {eP : π ↪ List Bool} {eE : ε ↪ List Bool}
    {g0 : π × Fin 2 → ε} {g1 : π × Bool → ε} {g2 : π × ℕ → ε}
    {g3 g4 : π × (ℕ × ℕ) → ε}
    (h0 : ComputableInPolyTime g0 (encProd eP (encFinEnum (Fin 2))) eE)
    (h1 : ComputableInPolyTime g1 (encProd eP encBool) eE)
    (h2 : ComputableInPolyTime g2 (encProd eP encNat) eE)
    (h3 : ComputableInPolyTime g3 (encProd eP (encProd encNat encNat)) eE)
    (h4 : ComputableInPolyTime g4 (encProd eP (encProd encNat encNat)) eE) :
    ComputableInPolyTime
      (fun p : π × AuthGMWWireOp 2 =>
        match p.2 with
        | .input owner => g0 (p.1, owner)
        | .gate (.const b) => g1 (p.1, b)
        | .gate (.not w₁) => g2 (p.1, w₁)
        | .gate (.xor w₁ w₂) => g3 (p.1, w₁, w₂)
        | .gate (.and w₁ w₂) => g4 (p.1, w₁, w₂))
      (encProd eP (encAuthGMWWireOp 2)) eE := by
  have hg1 := ComputableInPolyTime.sumElimSnd (left := fun x q => g3 (x, q))
    (right := fun x q => g4 (x, q)) h3 h4
  have hg2 := ComputableInPolyTime.sumElimSnd (left := fun x w₁ => g2 (x, w₁))
    (right := fun x => Sum.elim (fun q => g3 (x, q)) (fun q => g4 (x, q))) h2 hg1
  have hg3 := ComputableInPolyTime.sumElimSnd (left := fun x b => g1 (x, b))
    (right := fun x => Sum.elim (fun w₁ => g2 (x, w₁))
      (Sum.elim (fun q => g3 (x, q)) (fun q => g4 (x, q)))) h1 hg2
  have hgArg : ComputableInPolyTime
      (fun p : π × AuthGMWGateOp => (p.1, authGMWGateOpEquiv p.2))
      (encProd eP encAuthGMWGateOp) _ :=
    (ComputableInPolyTime.fst _ _).prod (computable_authGMWGateOpEquiv.comp (.snd _ _))
  have hGate : ComputableInPolyTime
      (fun p : π × AuthGMWGateOp =>
        match p.2 with
        | .const b => g1 (p.1, b)
        | .not w₁ => g2 (p.1, w₁)
        | .xor w₁ w₂ => g3 (p.1, w₁, w₂)
        | .and w₁ w₂ => g4 (p.1, w₁, w₂))
      (encProd eP encAuthGMWGateOp) eE :=
    (hg3.comp hgArg).of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl
  have hw := ComputableInPolyTime.sumElimSnd
    (left := fun x o => g0 (x, o))
    (right := fun x (g : AuthGMWGateOp) =>
      match g with
      | .const b => g1 (x, b)
      | .not w₁ => g2 (x, w₁)
      | .xor w₁ w₂ => g3 (x, w₁, w₂)
      | .and w₁ w₂ => g4 (x, w₁, w₂)) h0 hGate
  have hwArg : ComputableInPolyTime
      (fun p : π × AuthGMWWireOp 2 => (p.1, authGMWWireOpEquiv 2 p.2))
      (encProd eP (encAuthGMWWireOp 2)) _ :=
    (ComputableInPolyTime.fst _ _).prod (computable_authGMWWireOpEquiv.comp (.snd _ _))
  exact (hw.comp hwArg).of_enc_eq fun ⟨_, op⟩ => by
    cases op with
    | input _ => rfl
    | gate g => cases g <;> rfl

@[local fun_prop] private theorem computable_agmwWireOp_inBounds :
    ComputableInPolyTime (fun p : ℕ × AuthGMWWireOp 2 => p.2.inBounds p.1)
      (encProd encNat (encAuthGMWWireOp 2)) encBool := by
  have h := authGMWWireOp_elim_poly (π := ℕ) (ε := Bool) (eP := encNat) (eE := encBool)
    (g0 := fun _ : ℕ × Fin 2 => true)
    (g1 := fun _ : ℕ × Bool => true)
    (g2 := fun p : ℕ × ℕ => decide (p.2 < p.1))
    (g3 := fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1) && decide (p.2.2 < p.1))
    (g4 := fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1) && decide (p.2.2 < p.1))
    (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt))
    (by
      have h1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1))
          (encProd encNat (encProd encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
      have h2 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 < p.1))
          (encProd encNat (encProd encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
      realize_ppt)
    (by
      have h1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1))
          (encProd encNat (encProd encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
      have h2 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 < p.1))
          (encProd encNat (encProd encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
      realize_ppt)
  exact h.of_enc_eq fun ⟨c, op⟩ => by
    dsimp only
    cases op with
    | input _ => rfl
    | gate g => cases g <;> simp [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]

@[local fun_prop] private theorem computable_agmwGateOp_inBounds :
    ComputableInPolyTime (fun p : ℕ × AuthGMWGateOp => p.2.inBounds p.1)
      (encProd encNat encAuthGMWGateOp) encBool := by
  have hwrap : ComputableInPolyTime
      (fun p : ℕ × AuthGMWGateOp => (p.1, AuthGMWWireOp.gate (n := 2) p.2))
      (encProd encNat encAuthGMWGateOp) (encProd encNat (encAuthGMWWireOp 2)) := by
    have hgate : ComputableInPolyTime (AuthGMWWireOp.gate (n := 2))
        encAuthGMWGateOp (encAuthGMWWireOp 2) :=
      (ComputableInPolyTime.sumInr (encFinEnum (Fin 2)) encAuthGMWGateOp).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).prod (hgate.comp (.snd _ _))
  exact (computable_agmwWireOp_inBounds.comp hwrap).of_enc_eq fun ⟨_, _⟩ => rfl

@[local fun_prop] private theorem computable_agmwDepsReady :
    ComputableInPolyTime (fun p : List ℕ × AuthGMWWireOp 2 => agmwDepsReady p.1 p.2)
      (encProd (encList encNat) (encAuthGMWWireOp 2)) encBool := by
  have h := authGMWWireOp_elim_poly (π := List ℕ) (ε := Bool)
    (eP := encList encNat) (eE := encBool)
    (g0 := fun _ : List ℕ × Fin 2 => true)
    (g1 := fun _ : List ℕ × Bool => true)
    (g2 := fun p : List ℕ × ℕ => p.1.contains p.2)
    (g3 := fun p : List ℕ × (ℕ × ℕ) => p.1.contains p.2.1 && p.1.contains p.2.2)
    (g4 := fun p : List ℕ × (ℕ × ℕ) => p.1.contains p.2.1 && p.1.contains p.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨r, op⟩ => by
    dsimp only
    cases op with
    | input _ => rfl
    | gate g => cases g <;> simp [agmwDepsReady]

@[local fun_prop] private theorem computable_agmwAsAnd :
    ComputableInPolyTime agmwAsAnd (encAuthGMWWireOp 2)
      (encSilentOption (encProd encNat encNat)) := by
  have h := authGMWWireOp_elim_poly
    (eP := encUnit) (eE := encSilentOption (encProd encNat encNat))
    (g0 := fun _ : Unit × Fin 2 => (none : Option (ℕ × ℕ)))
    (g1 := fun _ : Unit × Bool => (none : Option (ℕ × ℕ)))
    (g2 := fun _ : Unit × ℕ => (none : Option (ℕ × ℕ)))
    (g3 := fun _ : Unit × (ℕ × ℕ) => (none : Option (ℕ × ℕ)))
    (g4 := fun p : Unit × (ℕ × ℕ) => some p.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun op => by
    cases op with
    | input _ => rfl
    | gate g => cases g <;> rfl

@[local fun_prop] private theorem computable_agmwSlotShare :
    ComputableInPolyTime agmwSlotShare encNat encNat := by realize_ppt [agmwSlotShare]

@[local fun_prop] private theorem computable_agmwSlotLocAnd :
    ComputableInPolyTime agmwSlotLocAnd encNat encNat := by realize_ppt [agmwSlotLocAnd]

@[local fun_prop] private theorem computable_agmwSlotMulAB :
    ComputableInPolyTime agmwSlotMulAB encNat encNat := by realize_ppt [agmwSlotMulAB]

@[local fun_prop] private theorem computable_agmwSlotMulBA :
    ComputableInPolyTime agmwSlotMulBA encNat encNat := by realize_ppt [agmwSlotMulBA]

@[local fun_prop] private theorem computable_agmwSlotPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwSlotPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encNat := by
  realize_ppt [agmwSlotPad]

@[local fun_prop] private theorem computable_agmwMulAB :
    ComputableInPolyTime agmwMulAB encNat encNat := by realize_ppt [agmwMulAB]

@[local fun_prop] private theorem computable_agmwMulBA :
    ComputableInPolyTime agmwMulBA encNat encNat := by realize_ppt [agmwMulBA]

@[local fun_prop] private theorem computable_agmwMulPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwMulPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encNat := by
  realize_ppt [agmwMulPad]

@[local fun_prop] private theorem computable_agmwSpecAB :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => agmwSpecAB p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encMulSpec := by
  realize_ppt [agmwSpecAB]

@[local fun_prop] private theorem computable_agmwSpecBA :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => agmwSpecBA p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encMulSpec := by
  realize_ppt [agmwSpecBA]

@[local fun_prop] private theorem computable_agmwSpecPad :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwSpecPad p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) encMulSpec := by
  realize_ppt [agmwSpecPad, agmwSlotZero]

@[local fun_prop] private theorem computable_agmwLinAnd :
    ComputableInPolyTime agmwLinAnd encNat (encList encNat) := by realize_ppt [agmwLinAnd]

@[local fun_prop] private theorem computable_agmwLinOpen :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => agmwLinOpen p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) (encList encNat) := by
  realize_ppt [agmwLinOpen]

@[local fun_prop] private theorem computable_agmwGateOpen :
    ComputableInPolyTime
      (fun p : (Fin 2 × ℕ) × AuthGMWWireOp 2 => agmwGateOpen p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) encNat) (encAuthGMWWireOp 2))
      (encSilentOption (encProd (encList encNat) encBool)) := by
  let P := encProd (encFinEnum (Fin 2)) encNat
  let E := encSilentOption (encProd (encList encNat) encBool)
  have hfeq : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hconst : ComputableInPolyTime
      (fun q : (Fin 2 × ℕ) × Bool => if q.1.1 = 0 then q.2 else false)
      (encProd P encBool) encBool :=
    (ComputableInPolyTime.of_finite (fun x : Fin 2 × Bool => if x.1 = 0 then x.2 else false)).comp
      (by realize_ppt : ComputableInPolyTime (fun q : (Fin 2 × ℕ) × Bool => (q.1.1, q.2))
        (encProd P encBool) (encProd (encFinEnum (Fin 2)) encBool))
  have h := authGMWWireOp_elim_poly (π := Fin 2 × ℕ) (ε := Option (List ℕ × Bool))
    (eP := P) (eE := E)
    (g0 := fun q : (Fin 2 × ℕ) × Fin 2 =>
      if q.1.1 = q.2 then none else some ([agmwSlotShare q.1.2], false))
    (g1 := fun q : (Fin 2 × ℕ) × Bool =>
      some ([agmwSlotShare q.1.2], if q.1.1 = 0 then q.2 else false))
    (g2 := fun q : (Fin 2 × ℕ) × ℕ =>
      some ([agmwSlotShare q.1.2, agmwSlotShare q.2], decide (q.1.1 = 0)))
    (g3 := fun q : (Fin 2 × ℕ) × (ℕ × ℕ) =>
      some ([agmwSlotShare q.1.2, agmwSlotShare q.2.1, agmwSlotShare q.2.2], false))
    (g4 := fun _ : (Fin 2 × ℕ) × (ℕ × ℕ) => (none : Option (List ℕ × Bool)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨⟨i, w⟩, op⟩ => by
    dsimp only [E]
    cases op with
    | input owner => by_cases hi : i = owner <;> simp [agmwGateOpen, hi]
    | gate g => cases g <;> simp [agmwGateOpen]

@[local fun_prop] private theorem computable_agmwLocalShareWord :
    ComputableInPolyTime
      (fun p : (Fin 2 × AGMWPartyWordState × ℕ) × AuthGMWWireOp 2 =>
        agmwLocalShareWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) (encProd encAGMWPartyWordState encNat))
        (encAuthGMWWireOp 2)) encBool := by
  let P := encProd (encFinEnum (Fin 2)) (encProd encAGMWPartyWordState encNat)
  have h := authGMWWireOp_elim_poly (π := Fin 2 × AGMWPartyWordState × ℕ) (ε := Bool)
    (eP := P) (eE := encBool)
    (g0 := fun q : (Fin 2 × AGMWPartyWordState × ℕ) × Fin 2 =>
      if q.1.1 = q.2 then (q.1.2.1.inputVal.lookup q.1.2.2).getD false else false)
    (g1 := fun q : (Fin 2 × AGMWPartyWordState × ℕ) × Bool =>
      if q.1.1 = 0 then q.2 else false)
    (g2 := fun q : (Fin 2 × AGMWPartyWordState × ℕ) × ℕ =>
      if q.1.1 = 0 then !((q.1.2.1.share.lookup q.2).getD false)
      else (q.1.2.1.share.lookup q.2).getD false)
    (g3 := fun q : (Fin 2 × AGMWPartyWordState × ℕ) × (ℕ × ℕ) =>
      (q.1.2.1.share.lookup q.2.1).getD false ^^ (q.1.2.1.share.lookup q.2.2).getD false)
    (g4 := fun _ : (Fin 2 × AGMWPartyWordState × ℕ) × (ℕ × ℕ) => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.of_enc_eq fun ⟨⟨i, st, w⟩, op⟩ => by
    dsimp only
    cases op with
    | input owner => by_cases hi : i = owner <;> simp [agmwLocalShareWord, hi]
    | gate g => cases g <;> simp [agmwLocalShareWord]

@[local fun_prop] private theorem computable_authGMWWireOp_eq :
    ComputableInPolyTime (fun p : AuthGMWWireOp 2 × AuthGMWWireOp 2 => decide (p.1 = p.2))
      (encProd (encAuthGMWWireOp 2) (encAuthGMWWireOp 2)) encBool := by
  let toSum : AuthGMWWireOp 2 → Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) :=
    fun op => Sum.map id authGMWGateOpEquiv (authGMWWireOpEquiv 2 op)
  let E := encSum (encFinEnum (Fin 2))
    (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
  have h1 : ComputableInPolyTime toSum (encAuthGMWWireOp 2) E :=
    ComputableInPolyTime.of_eq fun op => by
      cases op with
      | input _ => rfl
      | gate g => cases g <;> rfl
  have h2 : ComputableInPolyTime
      (fun p : (Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))) ×
          (Fin 2 ⊕ (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))) => decide (p.1 = p.2))
      (encProd E E) encBool := by
    realize_ppt
  have hiff : ∀ a b : AuthGMWWireOp 2, toSum a = toSum b ↔ a = b := by
    intro a b; constructor
    · intro h
      dsimp only [toSum, authGMWWireOpEquiv, authGMWGateOpEquiv] at h
      cases a with
      | input _ =>
        cases b with
        | input _ => simpa using h
        | gate g => cases g <;> simp at h
      | gate ga =>
        cases b with
        | input _ => cases ga <;> simp at h
        | gate gb => cases ga <;> cases gb <;> simp at h <;> simp_all
    · rintro rfl; rfl
  exact (h2.comp ((h1.comp (.fst _ _)).prod (h1.comp (.snd _ _)))).of_enc_eq
    fun p : AuthGMWWireOp 2 × AuthGMWWireOp 2 =>
      congrArg encBool (by simp [hiff])

@[local fun_prop] private theorem computable_agmwExtractMulShare :
    ComputableInPolyTime agmwExtractMulShare (encSilentOption encHComMulOutput)
      (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encUnit) (encE := encSilentOption encBool)
    (g0 := fun _ : Unit × ℕ => (none : Option Bool))
    (g1 := fun _ : Unit × (List ℕ × Bool) => (none : Option Bool))
    (g2 := fun _ : Unit × (Fin 2 × ℕ × ℕ × ℕ) => (none : Option Bool))
    (g3 := fun x : Unit × (ℕ × Bool) => some x.2.2)
    (g4 := fun _ : Unit × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : Option HComMulOutput × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => none) (fun _ => none) (fun _ => none)
          (fun y => some y.2) (fun _ => none))
      (encProd (encSilentOption encHComMulOutput) encHComMulOutput) (encSilentOption encBool) :=
    helim.comp ((ComputableInPolyTime.const ()).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := id) (fallback := fun _ => (none : Option Bool))
    (body := fun (_ : Option HComMulOutput) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => none) (fun _ => none) (fun _ => none)
        (fun y => some y.2) (fun _ => none))
    (.id' (encIn := encSilentOption encHComMulOutput))
    (ComputableInPolyTime.const (none : Option Bool)) hsub).of_enc_eq fun o => by
      cases o with | none => rfl | some x => cases x <;> rfl

@[local fun_prop] private theorem computable_agmwExtractOpened :
    ComputableInPolyTime agmwExtractOpened (encSilentOption encHComMulOutput)
      (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encUnit) (encE := encSilentOption encBool)
    (g0 := fun _ : Unit × ℕ => (none : Option Bool))
    (g1 := fun x : Unit × (List ℕ × Bool) => some x.2.2)
    (g2 := fun _ : Unit × (Fin 2 × ℕ × ℕ × ℕ) => (none : Option Bool))
    (g3 := fun _ : Unit × (ℕ × Bool) => (none : Option Bool))
    (g4 := fun _ : Unit × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : Option HComMulOutput × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => none) (fun y => some y.2) (fun _ => none)
          (fun _ => none) (fun _ => none))
      (encProd (encSilentOption encHComMulOutput) encHComMulOutput) (encSilentOption encBool) :=
    helim.comp ((ComputableInPolyTime.const ()).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := id) (fallback := fun _ => (none : Option Bool))
    (body := fun (_ : Option HComMulOutput) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => none) (fun y => some y.2) (fun _ => none)
        (fun _ => none) (fun _ => none))
    (.id' (encIn := encSilentOption encHComMulOutput))
    (ComputableInPolyTime.const (none : Option Bool)) hsub).of_enc_eq fun o => by
      cases o with | none => rfl | some x => cases x <;> rfl

private def hcomMulCheckAnd (o : Option HComMulOutput) (s : Fin 2) (w₁ w₂ d : ℕ) : Bool :=
  match o with
  | some (.andVerified s' w₁' w₂' d') =>
    decide (s' = s ∧ w₁' = w₁ ∧ w₂' = w₂ ∧ d' = d)
  | _ => false

private def hcomMulCheckOpen (o : Option HComMulOutput) (ids : List ℕ) (exp : Bool) : Bool :=
  match o with
  | some (.openedLin ids' b') => decide (ids' = ids ∧ b' = exp)
  | _ => false

private def hcomMulCheckCommit (o : Option HComMulOutput) (id : ℕ) : Bool :=
  match o with
  | some (.committed id') => decide (id' = id)
  | _ => false

@[local fun_prop] private theorem computable_hcomMulCheckAnd :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ) =>
        match p.2 with
        | (s, w₁, w₂, d) => hcomMulCheckAnd p.1 s w₁ w₂ d)
      (encProd (encSilentOption encHComMulOutput)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))) encBool := by
  let Q := encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))
  have helim := encHComMulOutput_elim_polyTime
    (encP := Q) (encE := encBool)
    (g0 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × ℕ => false)
    (g1 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × (List ℕ × Bool) => false)
    (g2 := fun q : (Fin 2 × ℕ × ℕ × ℕ) × (Fin 2 × ℕ × ℕ × ℕ) => decide (q.2 = q.1))
    (g3 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × (ℕ × Bool) => false)
    (g4 := fun _ : (Fin 2 × ℕ × ℕ × ℕ) × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ)) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => false) (fun _ => false)
          (fun y => decide (y = p.1.2)) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) Q) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × (Fin 2 × ℕ × ℕ × ℕ)) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => false) (fun _ => false)
        (fun y => decide (y = p.2)) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) Q)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, a, b, c, d⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

@[local fun_prop] private theorem computable_hcomMulCheckOpen :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × (List ℕ × Bool) => hcomMulCheckOpen p.1 p.2.1 p.2.2)
      (encProd (encSilentOption encHComMulOutput) (encProd (encList encNat) encBool)) encBool := by
  let Q := encProd (encList encNat) encBool
  have helim := encHComMulOutput_elim_polyTime
    (encP := Q) (encE := encBool)
    (g0 := fun _ : (List ℕ × Bool) × ℕ => false)
    (g1 := fun q : (List ℕ × Bool) × (List ℕ × Bool) => decide (q.2 = q.1))
    (g2 := fun _ : (List ℕ × Bool) × (Fin 2 × ℕ × ℕ × ℕ) => false)
    (g3 := fun _ : (List ℕ × Bool) × (ℕ × Bool) => false)
    (g4 := fun _ : (List ℕ × Bool) × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × (List ℕ × Bool)) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun _ => false) (fun y => decide (y = p.1.2))
          (fun _ => false) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) Q) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × (List ℕ × Bool)) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun _ => false) (fun y => decide (y = p.2))
        (fun _ => false) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) Q)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, ids, exp⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

@[local fun_prop] private theorem computable_hcomMulCheckCommit :
    ComputableInPolyTime
      (fun p : Option HComMulOutput × ℕ => hcomMulCheckCommit p.1 p.2)
      (encProd (encSilentOption encHComMulOutput) encNat) encBool := by
  have helim := encHComMulOutput_elim_polyTime
    (encP := encNat) (encE := encBool)
    (g0 := fun q : ℕ × ℕ => decide (q.2 = q.1))
    (g1 := fun _ : ℕ × (List ℕ × Bool) => false)
    (g2 := fun _ : ℕ × (Fin 2 × ℕ × ℕ × ℕ) => false)
    (g3 := fun _ : ℕ × (ℕ × Bool) => false)
    (g4 := fun _ : ℕ × Unit => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun p : (Option HComMulOutput × ℕ) × HComMulOutput =>
        encHComMulOutput_elim p.2 (fun y => decide (y = p.1.2)) (fun _ => false)
          (fun _ => false) (fun _ => false) (fun _ => false))
      (encProd (encProd (encSilentOption encHComMulOutput) encNat) encHComMulOutput) encBool :=
    helim.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput
    (value := Prod.fst) (fallback := fun _ => false)
    (body := fun (p : Option HComMulOutput × ℕ) (x : HComMulOutput) =>
      encHComMulOutput_elim x (fun y => decide (y = p.2)) (fun _ => false)
        (fun _ => false) (fun _ => false) (fun _ => false))
    (.fst (encSilentOption encHComMulOutput) encNat)
    (ComputableInPolyTime.const false) hsub).of_enc_eq fun ⟨o, id⟩ =>
      congrArg encBool (by cases o with | none => rfl | some x => cases x <;> rfl)

private abbrev AGMWStepOutKey := Option (Unit ⊕ Option Bool)

private def agmwStepOutToOption : AGMWStepOutKey → Option AuthGMWOutput
  | none => none
  | some (.inl ()) => some .aborted
  | some (.inr none) => some .wireReady
  | some (.inr (some b)) => some (.opened b)

private theorem computable_agmwPartyStepInputKey {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × AuthGMWInput 2 =>
        match p.2 with
        | .commitInput w o b =>
          (none,
            if (decide (w < cap p.1.1.1.secParam) && (p.1.1.2.wireCmd.lookup w).isNone) = true then
              { p.1.1.2 with
                wireCmd := (w, .input o) :: p.1.1.2.wireCmd
                inputVal := if p.1.2 = o then (w, b) :: p.1.1.2.inputVal else p.1.1.2.inputVal }
            else p.1.1.2)
        | .gate w g =>
          (none,
            if (decide (w < cap p.1.1.1.secParam) && g.inBounds (cap p.1.1.1.secParam) &&
                (p.1.1.2.wireCmd.lookup w).isNone) = true then
              { p.1.1.2 with wireCmd := (w, .gate g) :: p.1.1.2.wireCmd }
            else p.1.1.2)
        | .openTo w r =>
          (none, if decide (w < cap p.1.1.1.secParam) = true then
            { p.1.1.2 with openVote := (w, r) :: p.1.1.2.openVote } else p.1.1.2)
        | .queryWire w =>
          (if (decide (w < cap p.1.1.1.secParam) && p.1.1.2.ready.contains w) = true then
              some (.inr none)
            else if p.1.1.2.aborted = true then some (.inl ()) else none, p.1.1.2)
        | .queryOpen w =>
          (if (decide (w < cap p.1.1.1.secParam) && (p.1.1.2.opened.lookup w).isSome) = true then
              (p.1.1.2.opened.lookup w).elim none fun b => some (.inr (some b))
            else if p.1.1.2.aborted = true then some (.inl ()) else none, p.1.1.2) :
        ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × AuthGMWInput 2 →
          AGMWStepOutKey × AGMWPartyWordState)
      (encProd (encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2)))
        (authGMWInputPort 2).query)
      (encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
        encAGMWPartyWordState) := by
  let G := encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2))
  have hlt : ComputableInPolyTime (fun p : PPTParam 2 × ℕ => decide (p.2 < cap p.1.secParam))
      (encProd (encPPTParam 2) encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (hcap.comp (by realize_ppt))
  refine authGMWInput_elim_poly
    (δ := AGMWStepOutKey × AGMWPartyWordState) (eg := G)
    (ed := encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
      encAGMWPartyWordState)
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × Fin 2 × Bool) =>
      ((none : AGMWStepOutKey),
      if (decide (x.1 < cap q.1.1.secParam) && (q.1.2.wireCmd.lookup x.1).isNone) = true then
        { q.1.2 with
          wireCmd := (x.1, .input x.2.1) :: q.1.2.wireCmd
          inputVal := if q.2 = x.2.1 then (x.1, x.2.2) :: q.1.2.inputVal else q.1.2.inputVal }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × AuthGMWGateOp) =>
      ((none : AGMWStepOutKey),
      if (decide (x.1 < cap q.1.1.secParam) && x.2.inBounds (cap q.1.1.secParam) &&
          (q.1.2.wireCmd.lookup x.1).isNone) = true then
        { q.1.2 with wireCmd := (x.1, .gate x.2) :: q.1.2.wireCmd }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (x : ℕ × Fin 2) =>
      ((none : AGMWStepOutKey),
      if decide (x.1 < cap q.1.1.secParam) = true then
        { q.1.2 with openVote := (x.1, x.2) :: q.1.2.openVote }
      else q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (w : ℕ) =>
      (if (decide (w < cap q.1.1.secParam) && q.1.2.ready.contains w) = true then
          (some (.inr none) : AGMWStepOutKey)
        else if q.1.2.aborted = true then (some (.inl ()) : AGMWStepOutKey)
        else (none : AGMWStepOutKey), q.1.2))
    (fun (q : (PPTParam 2 × AGMWPartyWordState) × Fin 2) (w : ℕ) =>
      (if (decide (w < cap q.1.1.secParam) && (q.1.2.opened.lookup w).isSome) = true then
          (q.1.2.opened.lookup w).elim (none : AGMWStepOutKey) fun b => some (.inr (some b))
        else if q.1.2.aborted = true then (some (.inl ()) : AGMWStepOutKey)
        else (none : AGMWStepOutKey), q.1.2))
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × Fin 2 × Bool) =>
          (p.1.1.1, p.2.1))
        (encProd G (encProd encNat (encProd (encFinEnum (Fin 2)) encBool)))
        (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × AuthGMWGateOp) =>
          (p.1.1.1, p.2.1))
        (encProd G (encProd encNat encAuthGMWGateOp)) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × (ℕ × Fin 2) => (p.1.1.1, p.2.1))
        (encProd G (encProd encNat (encFinEnum (Fin 2)))) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × ℕ => (p.1.1.1, p.2))
        (encProd G encNat) (encProd (encPPTParam 2) encNat))
        realize_ppt)
    (by have _ := hlt.comp ((by realize_ppt) : ComputableInPolyTime
        (fun p : ((PPTParam 2 × AGMWPartyWordState) × Fin 2) × ℕ => (p.1.1.1, p.2))
        (encProd G encNat) (encProd (encPPTParam 2) encNat))
        realize_ppt)

@[local fun_prop] private theorem computable_agmwPartyList :
    ComputableInPolyTime (fun p : AGMW2HybridWordState × Fin 2 => p.1.partyList p.2)
      (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) encAGMWPartyWordState := by
  realize_ppt [AGMW2HybridWordState.partyList]

@[local fun_prop] private theorem computable_agmwSetParty :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2) × AGMWPartyWordState => p.1.1.setParty p.1.2 p.2)
      (encProd (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) encAGMWPartyWordState)
      encAGMW2HybridWordState := by
  realize_ppt [AGMW2HybridWordState.setParty]

@[local fun_prop] private theorem computable_agmwSetReadyWord :
    ComputableInPolyTime (fun p : (Finset (Fin 2) × ℕ) × AGMW2HybridWordState =>
        agmwSetReadyWord p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinite (Finset (Fin 2))) encNat) encAGMW2HybridWordState)
      encAGMW2HybridWordState := by
  realize_ppt [agmwSetReadyWord]

@[local fun_prop] private theorem computable_agmwSetAbortWord :
    ComputableInPolyTime (fun p : Finset (Fin 2) × AGMW2HybridWordState =>
        agmwSetAbortWord p.1 p.2)
      (encProd (encFinite (Finset (Fin 2))) encAGMW2HybridWordState)
      encAGMW2HybridWordState := by
  realize_ppt [agmwSetAbortWord]

@[local fun_prop] private theorem computable_agmwStartWireGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) =>
        agmwStartWireGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2)))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) => decide (p.2.1 < p.1.1))
      E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwStartWireGuardWord]

@[local fun_prop] private theorem computable_agmwFinishAndGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × ℕ => agmwFinishAndGuardWord p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encAGMWPartyWordState) encNat) encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) encNat
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × ℕ => decide (p.2 < p.1.1)) E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwFinishAndGuardWord]

@[local fun_prop] private theorem computable_agmwFinalizeGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) =>
        agmwFinalizeGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2)))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encAuthGMWWireOp 2))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × AuthGMWWireOp 2) => decide (p.2.1 < p.1.1))
      E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwFinalizeGuardWord]

@[local fun_prop] private theorem computable_agmwStartOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwStartOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2))))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2)))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) => decide (p.2.1 < p.1.1)) E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwStartOpenGuardWord]

@[local fun_prop] private theorem computable_agmwSendOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwSendOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2))))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2)))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) => decide (p.2.1 < p.1.1)) E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwSendOpenGuardWord]

@[local fun_prop] private theorem computable_agmwFinalizeOpenGuardWord :
    ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) =>
        agmwFinalizeOpenGuardWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2))))
      encBool := by
  let E := encProd (encProd encNat encAGMWPartyWordState) (encProd encNat (encFinEnum (Fin 2)))
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × AGMWPartyWordState) × (ℕ × Fin 2) => decide (p.2.1 < p.1.1)) E encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwFinalizeOpenGuardWord]

/-- `AGMWPartyWordState.stepInput` is computable in polynomial time over word ports. -/
theorem computable_agmwPartyStepInput {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun x : (Fin 2 × AuthGMWInput 2) × (PPTParam 2 × AGMWPartyWordState) =>
        let (i, inp) := x.1
        let (p, st) := x.2
        st.stepInput (cap p.secParam) i inp)
      (encProd (authGMWPartyPort 2).query (encProd (encPPTParam 2) encAGMWPartyWordState))
      (encProd (authGMWPartyPort 2).reply encAGMWPartyWordState) := by
  have hToOut : ComputableInPolyTime agmwStepOutToOption
      (encSilentOption (encSum encUnit (encSilentOption encBool)))
      (authGMWPartyPort 2).reply := ComputableInPolyTime.of_finite agmwStepOutToOption
  have hstep := computable_agmwPartyStepInputKey hcap
  have hwrap : ComputableInPolyTime
      (fun p : (Fin 2 × AuthGMWInput 2) × (PPTParam 2 × AGMWPartyWordState) =>
        ((p.2, p.1.1), p.1.2))
      (encProd (authGMWPartyPort 2).query (encProd (encPPTParam 2) encAGMWPartyWordState))
      (encProd (encProd (encProd (encPPTParam 2) encAGMWPartyWordState) (encFinEnum (Fin 2)))
        (authGMWInputPort 2).query) := by
    realize_ppt
  have hmap : ComputableInPolyTime
      (fun r : AGMWStepOutKey × AGMWPartyWordState => (agmwStepOutToOption r.1, r.2))
      (encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
        encAGMWPartyWordState)
      (encProd (authGMWPartyPort 2).reply encAGMWPartyWordState) :=
    (hToOut.comp (.fst _ _)).prod (.snd _ _)
  refine (hmap.comp (hstep.comp hwrap)).of_enc_eq fun ⟨⟨i, x⟩, ⟨p, st⟩⟩ => congrArg _ ?_
  cases x <;> dsimp only [Function.comp_def, AGMWPartyWordState.stepInput, agmwStepOutToOption]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs
    · cases st.opened.lookup _ <;> rfl
    · rfl
    · rfl

/-! ### Oracle-PPT network handlers via structured call contexts -/

private theorem oppt_qsub {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qi : α → Fin 2} {qx : α → HComMulInput}
    {k : α → Option HComMulOutput → ProbOracleComp AGMWSubSpec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin 2)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn (encProd ea hcomMulPartyPort.reply) ec fun p =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) (lim a)
        (qAGMWSub (qi a) (qx a) >>= k a) :=
  hcomMulPartyPort.lowerWith_bind (hcomMulPartyPort.isOraclePPTOn_netCall (hqi.prod hqx) hlim) hk

private structure AGMWCheckPeerAndCtx where
  party : Fin 2
  wire : ℕ
  w1 : ℕ
  w2 : ℕ

private dec_structure encAGMWCheckPeerAndCtx agmwCheckPeerAndCtxDecoder :
    AGMWCheckPeerAndCtx where
  party : (WordPort.finDecoder 2), wire : Decoder.nat, w1 : Decoder.nat, w2 : Decoder.nat

private structure AGMWCheckOpenCtx where
  party : Fin 2
  ids : List ℕ
  exp : Bool

private dec_structure encAGMWCheckOpenCtx agmwCheckOpenCtxDecoder : AGMWCheckOpenCtx where
  party : (WordPort.finDecoder 2), ids : (Decoder.list Decoder.nat), exp : Decoder.bool

private structure AGMWNetAndCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  w1 : ℕ
  w2 : ℕ

private dec_structure encAGMWNetAndCtx agmwNetAndCtxDecoder : AGMWNetAndCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  w1 : Decoder.nat, w2 : Decoder.nat

private structure AGMWNetOtherCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  op : AuthGMWWireOp 2
  ids : List ℕ

private dec_structure encAGMWNetOtherCtx agmwNetOtherCtxDecoder : AGMWNetOtherCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  op : (authGMWWireOpDecoder 2), ids : (Decoder.list Decoder.nat)

private structure AGMWNetOpenCtx where
  state : AGMW2HybridWordState
  party : Fin 2
  wire : ℕ
  role : Fin 2

private dec_structure encAGMWNetOpenCtx agmwNetOpenCtxDecoder : AGMWNetOpenCtx where
  state : agmw2HybridWordStateDecoder, party : (WordPort.finDecoder 2), wire : Decoder.nat,
  role : (WordPort.finDecoder 2)

private abbrev HybridNetCtx := PPTParam 2 × AGMW2HybridWordState

private def agmwStartAndShareVal (st : AGMW2HybridWordState) (i : Fin 2) (w₁ w₂ : ℕ) : Bool :=
  let p := st.partyList i
  (p.share.lookup w₁).getD false && (p.share.lookup w₂).getD false

@[local fun_prop] private theorem computable_agmwStartAndShareVal :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2) × (ℕ × ℕ) =>
        agmwStartAndShareVal p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encFinEnum (Fin 2))) (encProd encNat encNat))
      encBool := by
  realize_ppt [agmwStartAndShareVal]

private def agmwFinishAndShareVal (st : AGMW2HybridWordState) (i : Fin 2) (w : ℕ)
    (r1 r2 : Option HComMulOutput) : Bool :=
  let p := st.partyList i
  let w12 := (agmwAsAnd ((p.wireCmd.lookup w).getD (.input 0))).getD (0, 0)
  (p.share.lookup w12.1).getD false && (p.share.lookup w12.2).getD false ^^
    (agmwExtractMulShare r1).getD false ^^ (agmwExtractMulShare r2).getD false

@[local fun_prop] private theorem computable_agmwFinishAndShareVal :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2 × ℕ) ×
          (Option HComMulOutput × Option HComMulOutput) =>
        agmwFinishAndShareVal p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd (encSilentOption encHComMulOutput) (encSilentOption encHComMulOutput)))
      encBool := by
  realize_ppt [agmwFinishAndShareVal]

private def agmwNetUpdateShareState (st : AGMW2HybridWordState) (i : Fin 2) (w : ℕ)
    (sh : Bool) (addStarted : Bool) : AGMW2HybridWordState :=
  let p := st.partyList i
  st.setParty i
    { p with
      started := if addStarted then w :: p.started else p.started
      shareCommitted := w :: p.shareCommitted
      share := (w, sh) :: p.share }

@[local fun_prop] private theorem computable_agmwNetUpdateShareState :
    ComputableInPolyTime
      (fun p : (AGMW2HybridWordState × Fin 2 × ℕ) × (Bool × Bool) =>
        agmwNetUpdateShareState p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encAGMW2HybridWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd encBool encBool)) encAGMW2HybridWordState := by
  realize_ppt [agmwNetUpdateShareState]

private theorem oppt_agmwCheckPeer_and :
    IsOraclePPTOn (encProd encUnary encAGMWCheckPeerAndCtx) encBool
      fun x : ℕ × AGMWCheckPeerAndCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
          let ra ← qAGMWSub x.2.party (.queryAnd (agmwSlotShare x.2.w1) (agmwSlotShare x.2.w2)
            (agmwSlotLocAnd x.2.wire))
          let ro ← qAGMWSub x.2.party (.queryOpen (agmwLinAnd x.2.wire))
          pure (hcomMulCheckAnd ra (1 - x.2.party) (agmwSlotShare x.2.w1)
            (agmwSlotShare x.2.w2) (agmwSlotLocAnd x.2.wire) &&
            hcomMulCheckOpen ro (agmwLinAnd x.2.wire) false)) := by
  refine oppt_qsub ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)

private theorem oppt_agmwCheckPeer :
    IsOraclePPTOn
      (encProd encUnary (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2))))
      encBool
      fun x : ℕ × (Fin 2 × ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1
          (agmwCheckPeer x.2.1 x.2.2.1 x.2.2.2) := by
  let A := ℕ × (Fin 2 × ℕ × AuthGMWWireOp 2)
  let E := encProd encUnary (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
  let hAnd : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let p := (agmwAsAnd x.2.2.2).getD (0, 0)
        let ra ← qAGMWSub x.2.1 (.queryAnd (agmwSlotShare p.1) (agmwSlotShare p.2)
          (agmwSlotLocAnd x.2.2.1))
        let ro ← qAGMWSub x.2.1 (.queryOpen (agmwLinAnd x.2.2.1))
        pure (hcomMulCheckAnd ra (1 - x.2.1) (agmwSlotShare p.1) (agmwSlotShare p.2)
          (agmwSlotLocAnd x.2.2.1) && hcomMulCheckOpen ro (agmwLinAnd x.2.2.1) false)) :=
    (oppt_agmwCheckPeer_and.preprocess ((by realize_ppt) : ComputableInPolyTime (fun x : A =>
        let p := (agmwAsAnd x.2.2.2).getD (0, 0)
        (x.1, ⟨x.2.1, x.2.2.1, p.1, p.2⟩)) E (encProd encUnary encAGMWCheckPeerAndCtx))).congr
      fun _ _ _ _ => rfl
  let hOpenRaw : IsOraclePPTOn (encProd encUnary encAGMWCheckOpenCtx) encBool
      fun x : ℕ × AGMWCheckOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
          let ro ← qAGMWSub x.2.party (.queryOpen x.2.ids)
          pure (hcomMulCheckOpen ro x.2.ids x.2.exp)) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  let hOpen : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let g := (agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2).getD ([], false)
        let ro ← qAGMWSub x.2.1 (.queryOpen g.1)
        pure (hcomMulCheckOpen ro g.1 g.2)) :=
    (hOpenRaw.preprocess ((by realize_ppt) : ComputableInPolyTime (fun x : A =>
        let g := (agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2).getD ([], false)
        (x.1, ⟨x.2.1, g.1, g.2⟩)) E (encProd encUnary encAGMWCheckOpenCtx))).congr
      fun _ _ _ _ => rfl
  let hCom : IsOraclePPTOn E encBool fun x : A =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1 (do
        let rc ← qAGMWSub x.2.1 (.queryCommit (agmwSlotShare x.2.2.1))
        pure (hcomMulCheckCommit rc (agmwSlotShare x.2.2.1))) :=
    oppt_qsub (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt))
  have hCheckAnd (ra : Option HComMulOutput) (s : Fin 2) (w₁ w₂ d : ℕ) :
      hcomMulCheckAnd ra s w₁ w₂ d = decide (ra = some (.andVerified s w₁ w₂ d)) := by
    (rcases ra with _ | v <;> (try cases v)) <;> dsimp only [hcomMulCheckAnd] <;>
      first | exact (decide_eq_false (by simp)).symm | simp
  have hCheckOpen (ro : Option HComMulOutput) (ids : List ℕ) (exp : Bool) :
      hcomMulCheckOpen ro ids exp = decide (ro = some (.openedLin ids exp)) := by
    (rcases ro with _ | v <;> (try cases v)) <;> dsimp only [hcomMulCheckOpen] <;>
      first | exact (decide_eq_false (by simp)).symm | simp
  have hCheckCom (rc : Option HComMulOutput) (k : ℕ) :
      hcomMulCheckCommit rc k = decide (rc = some (.committed k)) := by
    (rcases rc with _ | v <;> (try cases v)) <;> dsimp only [hcomMulCheckCommit] <;>
      first | exact (decide_eq_false (by simp)).symm | simp
  refine (IsOraclePPTOn.cond
    ((by realize_ppt) : ComputableInPolyTime (fun x : A => (agmwAsAnd x.2.2.2).isSome) E encBool)
    hAnd (IsOraclePPTOn.cond
      ((by realize_ppt) : ComputableInPolyTime
        (fun x : A => (agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2).isSome) E encBool)
      hOpen hCom)).congr fun x _ _ _ => ?_
  cases ha : agmwAsAnd x.2.2.2 with
  | some p => simp [agmwCheckPeer, ha, hCheckAnd, hCheckOpen]
  | none =>
    cases hg : agmwGateOpen (1 - x.2.1) x.2.2.1 x.2.2.2 <;>
      simp [agmwCheckPeer, ha, hg, hCheckOpen, hCheckCom]

private theorem oppt_netStartWire_and :
    IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetAndCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetAndCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit (agmwSlotLocAnd x.2.wire)
            (agmwStartAndShareVal x.2.state x.2.party x.2.w1 x.2.w2))
          let _ ← qAGMWSub x.2.party (.proveAnd (agmwSlotShare x.2.w1)
            (agmwSlotShare x.2.w2) (agmwSlotLocAnd x.2.wire))
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulAB x.2.wire)
            (agmwSpecAB x.2.wire x.2.w1 x.2.w2))
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulBA x.2.wire)
            (agmwSpecBA x.2.wire x.2.w1 x.2.w2))
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party
            { x.2.state.partyList x.2.party with
              started := x.2.wire :: (x.2.state.partyList x.2.party).started })) := by
  refine oppt_qsub ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · refine oppt_qsub ?_ ?_ ?_ ?_
      · realize_ppt
      · realize_ppt
      · realize_ppt
      · refine oppt_qsub ?_ ?_ ?_ ?_
        · realize_ppt
        · realize_ppt
        · realize_ppt
        · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)

private theorem oppt_netStartWire_other :
    IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOtherCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOtherCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound
          (if (agmwGateOpen x.2.party x.2.wire x.2.op).isSome = true then (do
             let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
               (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op))
             let _ ← qAGMWSub x.2.party (.openLin x.2.ids)
             pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
               (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op)
               true))
           else (do
             let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
               (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op))
             pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
               (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op)
               true))) := by
  let E := encProd (encPPTParam 2) encAGMWNetOtherCtx
  let hOpen : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOtherCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
            (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op))
          let _ ← qAGMWSub x.2.party (.openLin x.2.ids)
          pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
            (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party)
              x.2.wire x.2.op) true)) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · refine oppt_qsub ?_ ?_ ?_ ?_
      · realize_ppt
      · realize_ppt
      · realize_ppt
      · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  let hNoOpen : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOtherCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
            (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party) x.2.wire x.2.op))
          pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
            (agmwLocalShareWord x.2.party (x.2.state.partyList x.2.party)
              x.2.wire x.2.op) true)) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  have hc : ComputableInPolyTime
      (fun x : PPTParam 2 × AGMWNetOtherCtx => (agmwGateOpen x.2.party x.2.wire x.2.op).isSome)
      E encBool := by realize_ppt
  exact (IsOraclePPTOn.cond hc hOpen hNoOpen).congr fun x _ _ _ => by
    split_ifs <;> rfl

private theorem oppt_netStartWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netStartWireWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  let A := HybridNetCtx × (Fin 2 × ℕ × AuthGMWWireOp 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
  have _ := hcap
  have hAnd : ComputableInPolyTime (fun x : A => (agmwAsAnd x.2.2.2).isSome) E encBool := by
    realize_ppt
  have hGuard : ComputableInPolyTime
      (fun x : A => agmwStartWireGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList x.2.1) x.2.2.1 x.2.2.2 &&
        ((x.1.2.partyList x.2.1).wireCmd.lookup x.2.2.1).elim false
          (fun op' => decide (op' = x.2.2.2))) E encBool := by
    realize_ppt
  have hCor : ComputableInPolyTime (fun x : A => decide (x.2.1 ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  let hAndCtx := oppt_netStartWire_and.preprocess (by
    realize_ppt : ComputableInPolyTime (fun x : A =>
      (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, ((agmwAsAnd x.2.2.2).getD (0, 0)).1,
        ((agmwAsAnd x.2.2.2).getD (0, 0)).2⟩))
      E (encProd (encPPTParam 2) encAGMWNetAndCtx))
  let hOtherCtx := oppt_netStartWire_other.preprocess (by
    realize_ppt : ComputableInPolyTime (fun x : A =>
      (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, x.2.2.2,
        ((agmwGateOpen x.2.1 x.2.2.1 x.2.2.2).getD ([], false)).1⟩))
      E (encProd (encPPTParam 2) encAGMWNetOtherCtx))
  let hBranch := IsOraclePPTOn.cond hAnd hAndCtx hOtherCtx
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : A => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound) hcomMulPartyPort
      (by realize_ppt : ComputableInPolyTime (fun x : A => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  let hGuarded := IsOraclePPTOn.cond hGuard hBranch hPure
  refine (IsOraclePPTOn.cond hCor hPure hGuarded).congr fun x _ _ _ => ?_
  dsimp only [netStartWireWord, agmwStartAndShareVal, agmwNetUpdateShareState]
  by_cases hc : x.2.1 ∈ x.1.1.corrupted
  · simp [hc]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hcmd : (x.1.2.partyList x.2.1).wireCmd.lookup x.2.2.1 with
    | none => simp
    | some op' =>
      by_cases heq : op' = x.2.2.2
      · subst heq
        simp only [Option.elim_some, decide_true, Bool.and_true]
        by_cases hg : agmwStartWireGuardWord (cap x.1.1.secParam)
            (x.1.2.partyList x.2.1) x.2.2.1 x.2.2.2 = true
        · simp only [hg, ↓reduceIte]
          cases ha : agmwAsAnd x.2.2.2 with
          | some p => simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            cases ho : agmwGateOpen x.2.1 x.2.2.1 x.2.2.2 with
            | some q => rcases q with ⟨ids, exp⟩; simp
            | none => simp
        · simp [hg]
      · simp [heq]

private theorem oppt_netFinishAndShare_body :
    IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let r1 ← qAGMWSub x.2.party (.queryMul (agmwMulAB x.2.wire))
          let r2 ← qAGMWSub x.2.party (.queryMul (agmwMulBA x.2.wire))
          if ((agmwExtractMulShare r1).isSome && (agmwExtractMulShare r2).isSome) = true then (do
            let _ ← qAGMWSub x.2.party (.commit (agmwSlotShare x.2.wire)
              (agmwFinishAndShareVal x.2.state x.2.party x.2.wire r1 r2))
            let _ ← qAGMWSub x.2.party (.openLin (agmwLinAnd x.2.wire))
            pure (AGMWNetR.ack, agmwNetUpdateShareState x.2.state x.2.party x.2.wire
              (agmwFinishAndShareVal x.2.state x.2.party x.2.wire r1 r2) false))
          else pure (AGMWNetR.ack, x.2.state)) := by
  refine oppt_qsub ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · refine hcomMulPartyPort.lowerWith_cond ?_ ?_ ?_
      · realize_ppt
      · refine oppt_qsub ?_ ?_ ?_ ?_
        · realize_ppt
        · realize_ppt
        · realize_ppt
        · refine oppt_qsub ?_ ?_ ?_ ?_
          · realize_ppt
          · realize_ppt
          · realize_ppt
          · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
      · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)

private theorem oppt_netFinishAndShare {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) encNat))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinishAndShareWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (Fin 2 × ℕ)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd (encFinEnum (Fin 2)) encNat)
  have _ := hcap
  have hAnd : ComputableInPolyTime
      (fun x : A => (agmwAsAnd (((x.1.2.partyList x.2.1).wireCmd.lookup x.2.2).getD
        (.input 0))).isSome) E encBool := by realize_ppt
  have hGuard : ComputableInPolyTime
      (fun x : A => agmwFinishAndGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList x.2.1) x.2.2) E encBool := by realize_ppt
  have hCor : ComputableInPolyTime (fun x : A => decide (x.2.1 ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : A => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound) hcomMulPartyPort
      (by realize_ppt : ComputableInPolyTime (fun x : A => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  let hBody := oppt_netFinishAndShare_body.preprocess (by
    realize_ppt : ComputableInPolyTime (fun x : A =>
      (x.1.1, ⟨x.1.2, x.2.1, x.2.2, 0⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx))
  let hCond := IsOraclePPTOn.cond hGuard (IsOraclePPTOn.cond hAnd hBody hPure) hPure
  refine (IsOraclePPTOn.cond hCor hPure hCond).congr fun x _ _ _ => ?_
  dsimp only [netFinishAndShareWord, agmwFinishAndShareVal, agmwNetUpdateShareState]
  by_cases hc : x.2.1 ∈ x.1.1.corrupted
  · simp [hc]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hg : agmwFinishAndGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList x.2.1) x.2.2 = true
    · simp only [hg, ↓reduceIte]
      cases hcmd : (x.1.2.partyList x.2.1).wireCmd.lookup x.2.2 with
      | none => simp [agmwAsAnd]
      | some op =>
        cases op with
        | input _ => simp [agmwAsAnd]
        | gate g =>
          cases g with
          | const _ | not _ | xor _ _ => simp [agmwAsAnd]
          | and w₁ w₂ =>
            simp only [Option.getD_some, agmwAsAnd, Option.isSome_some, ↓reduceIte]
            congr 2; congr 1; funext r1; congr 1; funext r2
            cases agmwExtractMulShare r1 <;> cases agmwExtractMulShare r2 <;> simp
    · simp [hg]

private theorem oppt_netFinalizeWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encAuthGMWWireOp 2)))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × AuthGMWWireOp 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinalizeWireWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × AuthGMWWireOp 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encAuthGMWWireOp 2))
  let net := WordInterface.net hcomMulPartyPort
  have _ := hcap
  let hMaybe (j : Fin 2) : IsOraclePPTOn E encBool fun x : A =>
        ProbOracleComp.lowerWith net x.1.1.replyBound
          (netMaybeCanFinalizeWord (cap x.1.1.secParam) x.1.1.corrupted j
            (x.1.2.partyList j) x.2.1 x.2.2) :=
    have hc1 : ComputableInPolyTime (fun x : A => decide (j ∈ x.1.1.corrupted)) E encBool := by
      realize_ppt
    have hc2 : ComputableInPolyTime
        (fun x : A => agmwFinalizeGuardWord (cap x.1.1.secParam)
          (x.1.2.partyList j) x.2.1 x.2.2) E encBool := by realize_ppt
    (IsOraclePPTOn.cond hc1
      (WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound)
        hcomMulPartyPort (ComputableInPolyTime.const true))
      (IsOraclePPTOn.cond hc2
        (oppt_agmwCheckPeer.preprocess (by
          realize_ppt : ComputableInPolyTime
            (fun x : A => (x.1.1.replyBound, j, x.2.1, x.2.2))
            E (encProd encUnary (encProd (encFinEnum (Fin 2))
              (encProd encNat (encAuthGMWWireOp 2))))))
        (WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound)
          hcomMulPartyPort (ComputableInPolyTime.const false)))).congr
      fun x _ _ _ => by
        dsimp only [netMaybeCanFinalizeWord, net]
        by_cases hj : j ∈ x.1.1.corrupted
        · simp [hj]
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hg : agmwFinalizeGuardWord (cap x.1.1.secParam)
              (x.1.2.partyList j) x.2.1 x.2.2 = true
          · simp [hg]
          · simp [hg]
  exact (WordPort.lowerWith_bind hcomMulPartyPort (hMaybe 0)
    (WordPort.lowerWith_bind hcomMulPartyPort ((hMaybe 1).preprocess (.fst _ _))
      (WordPort.lowerWith_pure (lim := fun x : (A × Bool) × Bool => x.1.1.1.1.replyBound)
        hcomMulPartyPort (by realize_ppt)))).congr
    fun _ _ _ _ => rfl

private theorem oppt_netSendOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encFinEnum (Fin 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netSendOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × Fin 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encFinEnum (Fin 2)))
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let rm ← qAGMWSub (1 - x.2.role) (.queryMul (agmwMulPad x.2.wire x.2.role))
          if (agmwExtractMulShare rm).isSome = true then (do
            let _ ← qAGMWSub (1 - x.2.role) (.openLin (agmwLinOpen x.2.wire x.2.role))
            pure (AGMWNetR.ack, x.2.state.setParty (1 - x.2.role)
              { x.2.state.partyList (1 - x.2.role) with
                openSent := (x.2.wire, x.2.role) ::
                  (x.2.state.partyList (1 - x.2.role)).openSent }))
          else pure (AGMWNetR.ack, x.2.state)) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · refine hcomMulPartyPort.lowerWith_cond ?_ ?_ ?_
      · realize_ppt
      · refine oppt_qsub ?_ ?_ ?_ ?_
        · realize_ppt
        · realize_ppt
        · realize_ppt
        · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
      · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  have hc1 : ComputableInPolyTime (fun x : A => decide ((1 - x.2.2) ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  have hc2 : ComputableInPolyTime
      (fun x : A => agmwSendOpenGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList (1 - x.2.2)) x.2.1 x.2.2) E encBool := by realize_ppt
  let hBodyPre := hBody.preprocess (by
    realize_ppt : ComputableInPolyTime (fun x : A => (x.1.1, ⟨x.1.2, 0, x.2.1, x.2.2⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx))
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : A => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound) hcomMulPartyPort
      (by realize_ppt : ComputableInPolyTime (fun x : A => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  refine (IsOraclePPTOn.cond hc1 hPure (IsOraclePPTOn.cond hc2 hBodyPre hPure)).congr
    fun x _ _ _ => ?_
  dsimp only [netSendOpenWord]
  simp only [decide_eq_true_eq]
  split_ifs <;> try rfl
  congr 2; congr 1; funext rm; cases agmwExtractMulShare rm <;> rfl

private theorem oppt_netFinalizeOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd encNat (encFinEnum (Fin 2))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netFinalizeOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  let A := HybridNetCtx × (ℕ × Fin 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd encNat (encFinEnum (Fin 2)))
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let rm ← qAGMWSub x.2.role (.queryMul (agmwMulPad x.2.wire x.2.role))
          let ro ← qAGMWSub x.2.role (.queryOpen (agmwLinOpen x.2.wire x.2.role))
          if ((agmwExtractMulShare rm).isSome && (agmwExtractOpened ro).isSome) = true then
            pure (AGMWNetR.ack, x.2.state.setParty x.2.role
              { x.2.state.partyList x.2.role with
                opened := (x.2.wire,
                  ((x.2.state.partyList x.2.role).share.lookup x.2.wire).getD false ^^
                    ((agmwExtractOpened ro).getD false ^^
                      (agmwExtractMulShare rm).getD false)) ::
                  (x.2.state.partyList x.2.role).opened })
          else pure (AGMWNetR.ack, x.2.state)) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · refine oppt_qsub ?_ ?_ ?_ ?_
      · realize_ppt
      · realize_ppt
      · realize_ppt
      · refine hcomMulPartyPort.lowerWith_cond ?_ ?_ ?_
        · realize_ppt
        · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
        · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  have hc1 : ComputableInPolyTime (fun x : A => decide (x.2.2 ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  have hc2 : ComputableInPolyTime
      (fun x : A => agmwFinalizeOpenGuardWord (cap x.1.1.secParam)
        (x.1.2.partyList x.2.2) x.2.1 x.2.2) E encBool := by realize_ppt
  let hBodyPre := hBody.preprocess (by
    realize_ppt : ComputableInPolyTime (fun x : A => (x.1.1, ⟨x.1.2, 0, x.2.1, x.2.2⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx))
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : A => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound) hcomMulPartyPort
      (by realize_ppt : ComputableInPolyTime (fun x : A => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  refine (IsOraclePPTOn.cond hc1 hPure (IsOraclePPTOn.cond hc2 hBodyPre hPure)).congr
    fun x _ _ _ => ?_
  dsimp only [netFinalizeOpenWord]
  simp only [decide_eq_true_eq]
  split_ifs <;> try rfl
  congr 2; congr 1; funext rm; congr 1; funext ro
  cases agmwExtractMulShare rm <;> cases agmwExtractOpened ro <;> rfl

private theorem oppt_netInitZero :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) (encFinEnum (Fin 2)))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × Fin 2 =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netInitZeroWord x.1.1.corrupted x.2 x.1.2) := by
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) (encFinEnum (Fin 2))
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.commit agmwSlotZero false)
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party
            { x.2.state.partyList x.2.party with zeroCommitted := true })) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  have hc1 : ComputableInPolyTime (fun x : HybridNetCtx × Fin 2 => decide (x.2 ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x : HybridNetCtx × Fin 2 =>
      !(x.1.2.partyList x.2).zeroCommitted)
      E encBool := by realize_ppt
  let hBodyPre := hBody.preprocess (by
    realize_ppt : ComputableInPolyTime
      (fun x : HybridNetCtx × Fin 2 => (x.1.1, ⟨x.1.2, x.2, 0, 0⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx))
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : HybridNetCtx × Fin 2 =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : HybridNetCtx × Fin 2 => x.1.1.replyBound)
      hcomMulPartyPort (by realize_ppt : ComputableInPolyTime
        (fun x : HybridNetCtx × Fin 2 => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  exact (IsOraclePPTOn.cond hc1 hPure (IsOraclePPTOn.cond hc2 hBodyPre hPure)).congr
    fun x _ _ _ => by dsimp only [netInitZeroWord]; simp only [decide_eq_true_eq]; split_ifs <;> rfl

private theorem oppt_netStartOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encFinEnum (Fin 2)))))
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × (Fin 2 × ℕ × Fin 2) =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (netStartOpenWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  let A := HybridNetCtx × (Fin 2 × ℕ × Fin 2)
  let E := encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encProd (encFinEnum (Fin 2)) (encProd encNat (encFinEnum (Fin 2))))
  have _ := hcap
  let hBody : IsOraclePPTOn (encProd (encPPTParam 2) encAGMWNetOpenCtx)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : PPTParam 2 × AGMWNetOpenCtx =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.replyBound (do
          let _ ← qAGMWSub x.2.party (.reqMul (agmwMulPad x.2.wire x.2.role)
            (agmwSpecPad x.2.wire x.2.role))
          pure (AGMWNetR.ack, x.2.state.setParty x.2.party
            { x.2.state.partyList x.2.party with
              openStarted := (x.2.wire, x.2.role) ::
                (x.2.state.partyList x.2.party).openStarted })) := by
    refine oppt_qsub ?_ ?_ ?_ ?_
    · realize_ppt
    · realize_ppt
    · realize_ppt
    · exact WordPort.lowerWith_pure hcomMulPartyPort (by realize_ppt)
  have hc1 : ComputableInPolyTime (fun x : A => decide (x.2.1 ∈ x.1.1.corrupted))
      E encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x : A =>
      agmwStartOpenGuardWord (cap x.1.1.secParam) (x.1.2.partyList x.2.1) x.2.2.1 x.2.2.2 &&
        (x.1.2.partyList x.2.1).openVote.contains (x.2.2.1, x.2.2.2)) E encBool := by
    realize_ppt
  let hBodyPre := hBody.preprocess (by
    realize_ppt : ComputableInPolyTime
      (fun x : A => (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩))
      E (encProd (encPPTParam 2) encAGMWNetOpenCtx))
  let hPure : IsOraclePPTOn E (encProd agmwNetPort.reply encAGMW2HybridWordState)
      (fun x : A => ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (pure (AGMWNetR.ack, x.1.2))) :=
    WordPort.lowerWith_pure (lim := fun x : A => x.1.1.replyBound) hcomMulPartyPort
      (by realize_ppt : ComputableInPolyTime (fun x : A => (AGMWNetR.ack, x.1.2))
        E (encProd agmwNetPort.reply encAGMW2HybridWordState))
  exact (IsOraclePPTOn.cond hc1 hPure (IsOraclePPTOn.cond hc2 hBodyPre hPure)).congr
    fun x _ _ _ => by
      dsimp only [netStartOpenWord]; simp only [decide_eq_true_eq]; split_ifs <;> rfl

private def agmwNetQTag (q : AGMWNetQ) : Fin 8 :=
  encAGMWNetQ_elim q (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) (fun _ => 4)
    (fun _ => 5) (fun _ => 6) (fun _ => 7)

private theorem computable_agmwNetQTag :
    ComputableInPolyTime (fun x : HybridNetCtx × AGMWNetQ => agmwNetQTag x.2)
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query)
      (encFinEnum (Fin 8)) :=
  (encAGMWNetQ_elim_polyTime (encP := encProd (encPPTParam 2) encAGMW2HybridWordState)
    (encE := encFinEnum (Fin 8))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3)
    (g4 := fun _ => 4) (g5 := fun _ => 5) (g6 := fun _ => 6) (g7 := fun _ => 7)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq fun _ => rfl

private theorem computable_agmwNetQTag_eq (k : Fin 8) :
    ComputableInPolyTime (fun x : HybridNetCtx × AGMWNetQ => decide (agmwNetQTag x.2 = k))
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query) encBool :=
  (ComputableInPolyTime.of_finite (fun t : Fin 8 => decide (t = k))).comp computable_agmwNetQTag

private theorem oppt_agmwNetHandleWord_lo {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : HybridNetCtx × AGMWNetQ =>
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
          (match x.2 with
          | .initZero i => netInitZeroWord x.1.1.corrupted i x.1.2
          | .startWire i w op =>
            netStartWireWord (cap x.1.1.secParam) x.1.1.corrupted i w op x.1.2
          | .finishAndShare i w =>
            netFinishAndShareWord (cap x.1.1.secParam) x.1.1.corrupted i w x.1.2
          | .finalizeWire w op =>
            netFinalizeWireWord (cap x.1.1.secParam) x.1.1.corrupted w op x.1.2
          | _ => pure (.ack, x.1.2)) := by
  let a0 : ComputableInPolyTime (fun q => match q with | .initZero i => i | _ => 0)
      agmwNetPort.query (encFinEnum (Fin 2)) := by
    refine ((encAGMWNetQ_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 2))
      (g0 := (·.2)) (g1 := fun _ => 0) (g2 := fun _ => 0) (g3 := fun _ => 0)
      (g4 := fun _ => 0) (g5 := fun _ => 0) (g6 := fun _ => 0) (g7 := fun _ => 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
    all_goals realize_ppt
  let a1 : ComputableInPolyTime (fun q => match q with
        | .startWire i w op => (i, w, op) | _ => (0, 0, .input 0))
      agmwNetPort.query (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2))) := by
    refine ((encAGMWNetQ_elim_polyTime (encP := encUnit)
      (encE := encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
      (g0 := fun _ => (0, 0, .input 0)) (g1 := (·.2)) (g2 := fun _ => (0, 0, .input 0))
      (g3 := fun _ => (0, 0, .input 0)) (g4 := fun _ => (0, 0, .input 0))
      (g5 := fun _ => (0, 0, .input 0)) (g6 := fun _ => (0, 0, .input 0))
      (g7 := fun _ => (0, 0, .input 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
    all_goals realize_ppt
  let a2 : ComputableInPolyTime
      (fun q => match q with | .finishAndShare i w => (i, w) | _ => (0, 0))
      agmwNetPort.query (encProd (encFinEnum (Fin 2)) encNat) := by
    refine ((encAGMWNetQ_elim_polyTime (encP := encUnit)
      (encE := encProd (encFinEnum (Fin 2)) encNat) (g0 := fun _ => (0, 0))
      (g1 := fun _ => (0, 0)) (g2 := (·.2)) (g3 := fun _ => (0, 0)) (g4 := fun _ => (0, 0))
      (g5 := fun _ => (0, 0)) (g6 := fun _ => (0, 0)) (g7 := fun _ => (0, 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
    all_goals realize_ppt
  let a3 : ComputableInPolyTime
      (fun q => match q with | .finalizeWire w op => (w, op) | _ => (0, .input 0))
      agmwNetPort.query (encProd encNat (encAuthGMWWireOp 2)) := by
    refine ((encAGMWNetQ_elim_polyTime (encP := encUnit)
      (encE := encProd encNat (encAuthGMWWireOp 2)) (g0 := fun _ => (0, .input 0))
      (g1 := fun _ => (0, .input 0)) (g2 := fun _ => (0, .input 0)) (g3 := (·.2))
      (g4 := fun _ => (0, .input 0)) (g5 := fun _ => (0, .input 0))
      (g6 := fun _ => (0, .input 0)) (g7 := fun _ => (0, .input 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
    all_goals realize_ppt
  let hIdle := WordPort.lowerWith_pure (lim := fun x : HybridNetCtx × AGMWNetQ => x.1.1.replyBound)
    hcomMulPartyPort ((by realize_ppt) : ComputableInPolyTime (fun x : HybridNetCtx × AGMWNetQ =>
      (AGMWNetR.ack, x.1.2)) (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState)
      agmwNetPort.query) (encProd agmwNetPort.reply encAGMW2HybridWordState))
  exact (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 0)
      (oppt_netInitZero.preprocess
        ((ComputableInPolyTime.fst _ _).prod (a0.comp (ComputableInPolyTime.snd _ _))))
    (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 1)
      ((oppt_netStartWire hcap).preprocess
        ((ComputableInPolyTime.fst _ _).prod (a1.comp (ComputableInPolyTime.snd _ _))))
    (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 2)
      ((oppt_netFinishAndShare hcap).preprocess
        ((ComputableInPolyTime.fst _ _).prod (a2.comp (ComputableInPolyTime.snd _ _))))
    (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 3)
      ((oppt_netFinalizeWire hcap).preprocess
        ((ComputableInPolyTime.fst _ _).prod (a3.comp (ComputableInPolyTime.snd _ _))))
      hIdle)))).congr fun x _ _ _ => by
    rcases x with ⟨⟨p, st⟩, q⟩
    cases q <;> simp [agmwNetQTag, encAGMWNetQ_elim, encAGMWNetQ_toSum]

/-- `agmwNetHandleWord` is uniform strict oracle PPT over `hcomMulPartyPort`. -/
theorem oppt_agmwNetHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encAGMW2HybridWordState) agmwNetPort.query)
      (encProd agmwNetPort.reply encAGMW2HybridWordState)
      fun x : (PPTParam 2 × AGMW2HybridWordState) × AGMWNetQ =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) p.replyBound
          (agmwNetHandleWord (cap p.secParam) p.corrupted x.2 st) := by
  let P := encProd (encPPTParam 2) encAGMW2HybridWordState
  let R := encProd agmwNetPort.reply encAGMW2HybridWordState
  let h7 : IsOraclePPTOn (encProd P encUnit) R fun x : HybridNetCtx × Unit =>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) x.1.1.replyBound
        (.pure (.ack, agmwSetAbortWord x.1.1.corrupted x.1.2)) :=
    WordPort.lowerWith_pure (lim := fun x : HybridNetCtx × Unit => x.1.1.replyBound)
      hcomMulPartyPort (by realize_ppt)
  have hlo : ComputableInPolyTime
      (fun x : HybridNetCtx × AGMWNetQ => decide ((agmwNetQTag x.2).val < 4))
      (encProd P agmwNetPort.query) encBool :=
    (ComputableInPolyTime.of_finite (fun t : Fin 8 => decide (t.val < 4))).comp
      computable_agmwNetQTag
  let a4 : ComputableInPolyTime (fun q => encAGMWNetQ_elim q (fun _ => (0, 0, 0))
      (fun _ => (0, 0, 0)) (fun _ => (0, 0, 0)) (fun _ => (0, 0, 0)) id (fun _ => (0, 0, 0))
      (fun _ => (0, 0, 0)) (fun _ => (0, 0, 0)))
      agmwNetPort.query (encProd (encFinEnum (Fin 2)) (encProd encNat (encFinEnum (Fin 2)))) :=
    ((encAGMWNetQ_elim_polyTime (encP := encUnit)
      (encE := encProd (encFinEnum (Fin 2)) (encProd encNat (encFinEnum (Fin 2))))
      (g0 := fun _ => (0, 0, 0)) (g1 := fun _ => (0, 0, 0)) (g2 := fun _ => (0, 0, 0))
      (g3 := fun _ => (0, 0, 0)) (g4 := fun p => p.2) (g5 := fun _ => (0, 0, 0))
      (g6 := fun _ => (0, 0, 0)) (g7 := fun _ => (0, 0, 0))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
  let a5 : ComputableInPolyTime (fun q => encAGMWNetQ_elim q (fun _ => (0, 0)) (fun _ => (0, 0))
      (fun _ => (0, 0)) (fun _ => (0, 0)) (fun _ => (0, 0)) id id (fun _ => (0, 0)))
      agmwNetPort.query (encProd encNat (encFinEnum (Fin 2))) :=
    ((encAGMWNetQ_elim_polyTime (encP := encUnit)
      (encE := encProd encNat (encFinEnum (Fin 2)))
      (g0 := fun _ => (0, 0)) (g1 := fun _ => (0, 0)) (g2 := fun _ => (0, 0))
      (g3 := fun _ => (0, 0)) (g4 := fun _ => (0, 0)) (g5 := fun p => p.2)
      (g6 := fun p => p.2) (g7 := fun _ => (0, 0))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
  have hdisp :=
    IsOraclePPTOn.cond (computable_agmwNetQTag_eq 4)
      ((oppt_netStartOpen hcap).preprocess
        ((ComputableInPolyTime.fst _ _).prod (a4.comp (ComputableInPolyTime.snd _ _))))
      (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 5)
        ((oppt_netSendOpen hcap).preprocess
          ((ComputableInPolyTime.fst _ _).prod (a5.comp (ComputableInPolyTime.snd _ _))))
      (IsOraclePPTOn.cond (computable_agmwNetQTag_eq 6)
        ((oppt_netFinalizeOpen hcap).preprocess
          ((ComputableInPolyTime.fst _ _).prod (a5.comp (ComputableInPolyTime.snd _ _))))
        (h7.preprocess ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.const ()).comp (ComputableInPolyTime.snd _ _))))))
  exact (IsOraclePPTOn.cond hlo (oppt_agmwNetHandleWord_lo hcap) hdisp).congr
    fun x _ _ _ => by
      rcases x with ⟨⟨p, st⟩, q⟩
      dsimp only
      cases q <;> simp [agmwNetHandleWord, agmwNetQTag, encAGMWNetQ_elim, encAGMWNetQ_toSum]

end Cslib.Crypto.Protocols.UC

end
