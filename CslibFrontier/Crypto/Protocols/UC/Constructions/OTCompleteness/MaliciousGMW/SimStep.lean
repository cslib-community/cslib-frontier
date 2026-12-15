/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-Step Certificates and Bounded `fAuthGMW` for Malicious GMW

Defines the finite-state bounded ideal functionality `fAuthGMWBounded n M` (bisimilar to
`fAuthGMW n (fun _ => M)` via `BoundedAuthState.toAuthState`), and the lowered step-PPT
certificates used by `Certificates.lean` for `fAuthGMWBounded`, `maliciousGMWAuthHybrid`, and
`maliciousGMWAuthSim`.

## Model boundary

All constructions belong to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No
equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded`: finite-state bounded presentation of
  `fAuthGMW n (fun _ => M)`.

## Main results

* `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_empty`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_stepInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_stepBackdoor`: exact transition coupling
  between `fAuthGMWBounded n M` and `fAuthGMW n (fun _ => M)`.
* `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_onInput_isPPT`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_onBackdoor_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_handle_isOraclePPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_handle_isOraclePPT`: lowered word-step strict-PPT
  certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.Circuits

attribute [local instance]
  finite_sfeInput finite_sfeStatus finite_authGMWOutput
  finite_gmwAuthIdealR finite_gmwAuthRealR finite_boundedAuthState
  finite_finGateOp finite_finWireOp

private theorem nonempty_boundedAuthState (n M : ℕ) : Nonempty (BoundedAuthState n M) := ⟨{}⟩

attribute [local instance] nonempty_boundedAuthState

/-! ### Bounded wire-index and query projections -/

private def narrowNat (M w : ℕ) : Option (Fin M) :=
  if h : w < M then some ⟨w, h⟩ else none

private theorem foldr_ite_eq_some_of_mem {α : Type} (w : α → ℕ)
    (L : List α) {k : α} (hk : k ∈ L) (hw : ∀ x ∈ L, w x = w k → x = k) :
    L.foldr (fun x rest => if w x = w k then some x else rest) none = some k := by
  induction L with
  | nil => cases hk
  | cons a L ih =>
    simp only [List.foldr_cons]
    by_cases ha : w a = w k
    · have : a = k := hw a (List.mem_cons_self) ha
      subst this
      simp
    · simp only [ha, ↓reduceIte]
      exact ih (List.mem_cons.mp hk |>.resolve_left (fun h => ha (by subst h; rfl)))
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))

private theorem foldr_ite_eq_none {α : Type} (p : α → Bool) (L : List α)
    (hp : ∀ x ∈ L, p x = false) :
    L.foldr (fun x rest => if p x = true then some x else rest) none = none := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [hp a List.mem_cons_self, ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]

private theorem narrowNat_eq_foldr (M w : ℕ) :
    narrowNat M w =
      (List.finRange M).foldr (fun k rest => if w = k.val then some k else rest) none := by
  by_cases hw : w < M
  · simp only [narrowNat, hw, ↓reduceDIte]
    symm
    have hfold := foldr_ite_eq_some_of_mem (fun k : Fin M => k.val) (List.finRange M)
      (List.mem_finRange ⟨w, hw⟩) (fun x _ hx => Fin.ext hx)
    simpa only [eq_comm (a := w)] using hfold
  · simp only [narrowNat, hw, ↓reduceDIte]
    symm
    have hfold := foldr_ite_eq_none (fun k : Fin M => decide (w = k.val)) (List.finRange M)
      fun x _ => decide_eq_false (fun heq => hw (heq ▸ x.isLt))
    simpa only [decide_eq_true_eq] using hfold

private theorem computable_narrowNat (M : ℕ) :
    ComputableInPolyTime (narrowNat M) encNat (encFinite (Option (Fin M))) := by
  have hfold : ∀ L : List (Fin M), ComputableInPolyTime
      (fun w : ℕ => L.foldr (fun k rest => if w = k.val then some k else rest) none)
      encNat (encFinite (Option (Fin M))) := by
    intro L
    induction L with
    | nil => exact ComputableInPolyTime.const none
    | cons k ks ih =>
      exact ((ComputableInPolyTime.id'.decide_eq' (ComputableInPolyTime.const k.val)).ite
        (ComputableInPolyTime.const (some k)) ih).of_enc_eq fun w => by
        simp [decide_eq_true_eq]
  exact (hfold (List.finRange M)).of_enc_eq fun w => by rw [narrowNat_eq_foldr]

private theorem computable_ofGateOp? (M : ℕ) :
    ComputableInPolyTime (FinGateOp.ofGateOp? M) encAuthGMWGateOp
      (encFinite (Option (FinGateOp M))) := by
  have hnat := computable_narrowNat M
  have hnot : ComputableInPolyTime
      (fun w : ℕ => (narrowNat M w).map FinGateOp.not)
      encNat (encFinite (Option (FinGateOp M))) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Option (Fin M)))
      (encOut := encFinite (Option (FinGateOp M))) (Option.map FinGateOp.not)).comp hnat
  let mkPair (con : Fin M → Fin M → FinGateOp M) : ℕ × ℕ → Option (FinGateOp M) :=
    fun p => Option.map₂ con (narrowNat M p.1) (narrowNat M p.2)
  have hpair (con : Fin M → Fin M → FinGateOp M) :
      ComputableInPolyTime (mkPair con) (encProd encNat encNat)
        (encFinite (Option (FinGateOp M))) :=
    (ComputableInPolyTime.of_finite (encOut := encFinite (Option (FinGateOp M)))
      (fun p : Option (Fin M) × Option (Fin M) => Option.map₂ con p.1 p.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod
        (hnat.comp (ComputableInPolyTime.snd _ _)))
  have hsum : ComputableInPolyTime
      (Sum.elim (fun b => some (FinGateOp.const b))
        (Sum.elim (fun w => (narrowNat M w).map FinGateOp.not)
          (Sum.elim (mkPair FinGateOp.xor) (mkPair FinGateOp.and))))
      (encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat))))
      (encFinite (Option (FinGateOp M))) :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.sumElim hnot
        (ComputableInPolyTime.sumElim (hpair FinGateOp.xor) (hpair FinGateOp.and)))
  refine (hsum.comp (ComputableInPolyTime.of_eq (encIn := encAuthGMWGateOp)
    (f := authGMWGateOpEquiv) fun _ => rfl)).of_enc_eq fun op => ?_
  cases op with
  | const _ => rfl
  | not w =>
    by_cases h : w < M <;>
      simp [authGMWGateOpEquiv, FinGateOp.ofGateOp?, narrowNat, h]
  | xor w₁ w₂ =>
    by_cases h₁ : w₁ < M <;> by_cases h₂ : w₂ < M <;>
      simp [authGMWGateOpEquiv, FinGateOp.ofGateOp?, mkPair, narrowNat, h₁, h₂, Option.map₂]
  | and w₁ w₂ =>
    by_cases h₁ : w₁ < M <;> by_cases h₂ : w₂ < M <;>
      simp [authGMWGateOpEquiv, FinGateOp.ofGateOp?, mkPair, narrowNat, h₁, h₂, Option.map₂]

private inductive BoundedAuthInput (n M : ℕ) : Type
  | commitInput (w : Option (Fin M)) (owner : Fin n) (b : Bool)
  | gate (w : Option (Fin M)) (op : Option (FinGateOp M))
  | openTo (w : Option (Fin M)) (r : Fin n)
  | queryWire (w : Option (Fin M))
  | queryOpen (w : Option (Fin M))
  deriving DecidableEq

private theorem finite_boundedAuthInput (n M : ℕ) : Finite (BoundedAuthInput n M) := by
  exact Finite.of_equiv
    ((Option (Fin M) × Fin n × Bool) ⊕ (Option (Fin M) × Option (FinGateOp M)) ⊕
      (Option (Fin M) × Fin n) ⊕ Option (Fin M) ⊕ Option (Fin M))
    { toFun
        | .inl (w, o, b) => .commitInput w o b
        | .inr (.inl (w, op)) => .gate w op
        | .inr (.inr (.inl (w, r))) => .openTo w r
        | .inr (.inr (.inr (.inl w))) => .queryWire w
        | .inr (.inr (.inr (.inr w))) => .queryOpen w
      invFun
        | .commitInput w o b => .inl (w, o, b)
        | .gate w op => .inr (.inl (w, op))
        | .openTo w r => .inr (.inr (.inl (w, r)))
        | .queryWire w => .inr (.inr (.inr (.inl w)))
        | .queryOpen w => .inr (.inr (.inr (.inr w)))
      left_inv := fun x => by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

attribute [local instance] finite_boundedAuthInput

private inductive BoundedAuthBackQ (n M : ℕ) : Type
  | queryWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | queryOpen (w : Option (Fin M)) (r : Fin n)
  | deliverWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | deliverOpen (w : Option (Fin M)) (r : Fin n)
  | abort
  deriving DecidableEq

private theorem finite_boundedAuthBackQ (n M : ℕ) : Finite (BoundedAuthBackQ n M) := by
  exact Finite.of_equiv
    ((Option (Fin M) × Option (FinWireOp n M)) ⊕ (Option (Fin M) × Fin n) ⊕
      (Option (Fin M) × Option (FinWireOp n M)) ⊕ (Option (Fin M) × Fin n) ⊕ Unit)
    { toFun
        | .inl (w, op) => .queryWire w op
        | .inr (.inl (w, r)) => .queryOpen w r
        | .inr (.inr (.inl (w, op))) => .deliverWire w op
        | .inr (.inr (.inr (.inl (w, r)))) => .deliverOpen w r
        | .inr (.inr (.inr (.inr ()))) => .abort
      invFun
        | .queryWire w op => .inl (w, op)
        | .queryOpen w r => .inr (.inl (w, r))
        | .deliverWire w op => .inr (.inr (.inl (w, op)))
        | .deliverOpen w r => .inr (.inr (.inr (.inl (w, r))))
        | .abort => .inr (.inr (.inr (.inr ())))
      left_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

attribute [local instance] finite_boundedAuthBackQ

private def narrowAuthInput (n M : ℕ) : AuthGMWInput n → BoundedAuthInput n M
  | .commitInput w owner b => .commitInput (narrowNat M w) owner b
  | .gate w op => .gate (narrowNat M w) (FinGateOp.ofGateOp? M op)
  | .openTo w r => .openTo (narrowNat M w) r
  | .queryWire w => .queryWire (narrowNat M w)
  | .queryOpen w => .queryOpen (narrowNat M w)

private def narrowAuthBackQ (n M : ℕ) : AuthGMWBackQ n → BoundedAuthBackQ n M
  | .queryWire w op => .queryWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .queryOpen w r => .queryOpen (narrowNat M w) r
  | .deliverWire w op => .deliverWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .deliverOpen w r => .deliverOpen (narrowNat M w) r
  | .abort => .abort

private abbrev GMWRealQTag (n wIn M : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn))
    (Unit ⊕ RoutedNetQ n (BoundedAuthInput n M) (BoundedAuthBackQ n M))

private theorem finite_gmwRealQTag (n wIn M : ℕ) : Finite (GMWRealQTag n wIn M) :=
  inferInstance

attribute [local instance] finite_gmwRealQTag

private def narrowRealQ (n wIn M : ℕ) : GMWAuthRealQ n wIn → GMWRealQTag n wIn M
  | .inl p => .inl p
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl (i, x))) => .inr (.inr (.inl (i, narrowAuthInput n M x)))
  | .inr (.inr (.inr bq)) => .inr (.inr (.inr (narrowAuthBackQ n M bq)))

private theorem computable_narrowAuthInput (n M : ℕ) [NeZero n] :
    ComputableInPolyTime (narrowAuthInput n M) (authGMWInputPort n).query
      (encFinite (BoundedAuthInput n M)) := by
  have hnat := computable_narrowNat M
  have hgate := computable_ofGateOp? M
  let out := encFinite (BoundedAuthInput n M)
  let encFinPair := encProd (encFinEnum (Fin n)) encBool
  let encIn1 := encProd (encFinite (Option (Fin M))) encFinPair
  have hc1 : ComputableInPolyTime
      (fun x : ℕ × Fin n × Bool => BoundedAuthInput.commitInput (narrowNat M x.1) x.2.1 x.2.2)
      (encProd encNat encFinPair) out :=
    (ComputableInPolyTime.of_finite (encIn := encIn1) (encOut := out)
      (fun p : Option (Fin M) × Fin n × Bool => BoundedAuthInput.commitInput p.1 p.2.1 p.2.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.id'.comp (ComputableInPolyTime.snd _ _)))
  have hc2 : ComputableInPolyTime
      (fun x : ℕ × AuthGMWGateOp =>
        BoundedAuthInput.gate (narrowNat M x.1) (FinGateOp.ofGateOp? M x.2))
      (encProd encNat encAuthGMWGateOp) out :=
    (ComputableInPolyTime.of_finite (encOut := out)
      (fun p : Option (Fin M) × Option (FinGateOp M) => BoundedAuthInput.gate p.1 p.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod (hgate.comp (ComputableInPolyTime.snd _ _)))
  have hc3 : ComputableInPolyTime
      (fun x : ℕ × Fin n => BoundedAuthInput.openTo (narrowNat M x.1) x.2)
      (encProd encNat (encFinEnum (Fin n))) out :=
    (ComputableInPolyTime.of_finite
        (encIn := encProd (encFinite (Option (Fin M))) (encFinEnum (Fin n)))
        (encOut := out)
      (fun p : Option (Fin M) × Fin n => BoundedAuthInput.openTo p.1 p.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.id'.comp (ComputableInPolyTime.snd _ _)))
  have hc4 : ComputableInPolyTime
      (fun w : ℕ => BoundedAuthInput.queryWire (n := n) (narrowNat M w))
      encNat out := (ComputableInPolyTime.of_finite (encOut := out) _).comp hnat
  have hc5 : ComputableInPolyTime
      (fun w : ℕ => BoundedAuthInput.queryOpen (n := n) (narrowNat M w))
      encNat out := (ComputableInPolyTime.of_finite (encOut := out) _).comp hnat
  have hsum := ComputableInPolyTime.sumElim hc1 (ComputableInPolyTime.sumElim hc2
    (ComputableInPolyTime.sumElim hc3 (ComputableInPolyTime.sumElim hc4 hc5)))
  refine (hsum.comp (ComputableInPolyTime.of_eq (encIn := (authGMWInputPort n).query)
    (f := authGMWInputEquiv n) fun x => (authGMWInputPort_query_apply n x).symm)).of_enc_eq
    fun x => ?_
  cases x <;> rfl

private theorem computable_ofWireOp? (n M : ℕ) :
    ComputableInPolyTime (FinWireOp.ofWireOp? (n := n) M)
      ((authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp))
      (encFinite (Option (FinWireOp n M))) := by
  have h1 : ComputableInPolyTime (fun i : Fin n => some (FinWireOp.input (M := M) i))
      (encFinEnum (Fin n)) (encFinite (Option (FinWireOp n M))) :=
    ComputableInPolyTime.of_finite _
  have h2 : ComputableInPolyTime
      (fun op : AuthGMWGateOp => (FinGateOp.ofGateOp? M op).map FinWireOp.gate)
      encAuthGMWGateOp (encFinite (Option (FinWireOp n M))) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Option (FinGateOp M)))
      (encOut := encFinite (Option (FinWireOp n M))) (Option.map FinWireOp.gate)).comp
      (computable_ofGateOp? M)
  refine ((ComputableInPolyTime.sumElim h1 h2).comp
    (ComputableInPolyTime.of_eq (f := authGMWWireOpEquiv n) fun _ => rfl)).of_enc_eq fun op => ?_
  cases op <;> rfl

private theorem computable_narrowAuthBackQ (n M : ℕ) [NeZero n] :
    ComputableInPolyTime (narrowAuthBackQ n M) (authGMWBackPort n).query
      (encFinite (BoundedAuthBackQ n M)) := by
  have hnat := computable_narrowNat M
  have hwop := computable_ofWireOp? n M
  let out := encFinite (BoundedAuthBackQ n M)
  have hpair (con : Option (Fin M) → Option (FinWireOp n M) → BoundedAuthBackQ n M) :
      ComputableInPolyTime (fun x : ℕ × AuthGMWWireOp n =>
        con (narrowNat M x.1) (FinWireOp.ofWireOp? M x.2))
      (encProd encNat ((authGMWWireOpEquiv n).toEmbedding.trans
        (encSum (encFinEnum (Fin n)) encAuthGMWGateOp))) out :=
    (ComputableInPolyTime.of_finite (encOut := out)
      (fun p : Option (Fin M) × Option (FinWireOp n M) => con p.1 p.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod (hwop.comp (ComputableInPolyTime.snd _ _)))
  have hopen (con : Option (Fin M) → Fin n → BoundedAuthBackQ n M) :
      ComputableInPolyTime (fun x : ℕ × Fin n => con (narrowNat M x.1) x.2)
      (encProd encNat (encFinEnum (Fin n))) out :=
    (ComputableInPolyTime.of_finite
        (encIn := encProd (encFinite (Option (Fin M))) (encFinEnum (Fin n)))
        (encOut := out)
      (fun p : Option (Fin M) × Fin n => con p.1 p.2)).comp
      ((hnat.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.id'.comp (ComputableInPolyTime.snd _ _)))
  let eWireOp :=
    (authGMWWireOpEquiv n).toEmbedding.trans (encSum (encFinEnum (Fin n)) encAuthGMWGateOp)
  let eBranch := encSum (encProd encNat eWireOp) (encProd encNat (encFinEnum (Fin n)))
  have hbranch1 := ComputableInPolyTime.sumElim
    (hpair BoundedAuthBackQ.queryWire) (hopen BoundedAuthBackQ.queryOpen)
  have hbranch2 := ComputableInPolyTime.sumElim
    (hpair BoundedAuthBackQ.deliverWire) (hopen BoundedAuthBackQ.deliverOpen)
  have hopt : ComputableInPolyTime
      (Option.elim · BoundedAuthBackQ.abort (Sum.elim
        (Sum.elim (fun x : ℕ × AuthGMWWireOp n =>
            BoundedAuthBackQ.queryWire (narrowNat M x.1) (FinWireOp.ofWireOp? M x.2))
          (fun x : ℕ × Fin n => BoundedAuthBackQ.queryOpen (narrowNat M x.1) x.2))
        (Sum.elim (fun x : ℕ × AuthGMWWireOp n =>
            BoundedAuthBackQ.deliverWire (narrowNat M x.1) (FinWireOp.ofWireOp? M x.2))
          (fun x : ℕ × Fin n => BoundedAuthBackQ.deliverOpen (narrowNat M x.1) x.2))))
      (encSilentOption (encSum eBranch eBranch)) out :=
    ComputableInPolyTime.id'.optionElimWithInput
      (ComputableInPolyTime.const BoundedAuthBackQ.abort)
      ((ComputableInPolyTime.sumElim hbranch1 hbranch2).comp (ComputableInPolyTime.snd _ _))
  refine (hopt.comp (ComputableInPolyTime.of_eq (encIn := (authGMWBackPort n).query)
    (f := authGMWBackQEquiv n) fun q => (authGMWBackPort_query_apply n q).symm)).of_enc_eq
    fun q => ?_
  cases q <;> rfl

private theorem computable_narrowRealQ (n wIn wOut M : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun w : List Bool =>
        narrowRealQ n wIn M ((gmwAuthRealNetPort n wIn wOut).queryDecoder.decode w))
      encBits (encFinite (GMWRealQTag n wIn M)) := by
  let out := encFinite (GMWRealQTag n wIn M)
  have hparty : ComputableInPolyTime (fun p : Fin n × SFEInput (BitString wIn) => Sum.inl p)
      (sfePartyPort n wIn wOut).query out := ComputableInPolyTime.of_finite _
  have hunit : ComputableInPolyTime (fun _ : Unit => (Sum.inr (.inl ()) : GMWRealQTag n wIn M))
      gmwAuthUnitPort.query out := ComputableInPolyTime.of_finite _
  let encSubP := encProd (encFinEnum (Fin n)) (encFinite (BoundedAuthInput n M))
  have hsubP : ComputableInPolyTime
      (fun p : Fin n × AuthGMWInput n =>
        (Sum.inr (.inr (.inl (p.1, narrowAuthInput n M p.2))) : GMWRealQTag n wIn M))
      (authGMWPartyPort n).query out :=
    (ComputableInPolyTime.of_finite (encIn := encSubP) (encOut := out)
      (fun q : Fin n × BoundedAuthInput n M => Sum.inr (.inr (.inl q)))).comp
      ((ComputableInPolyTime.id'.comp (ComputableInPolyTime.fst _ _)).prod
        ((computable_narrowAuthInput n M).comp (ComputableInPolyTime.snd _ _)))
  have hsubB : ComputableInPolyTime
      (fun bq : AuthGMWBackQ n =>
        (Sum.inr (.inr (.inr (narrowAuthBackQ n M bq))) : GMWRealQTag n wIn M))
      (authGMWBackPort n).query out :=
    (ComputableInPolyTime.of_finite (encOut := out)
      (fun qb : BoundedAuthBackQ n M => Sum.inr (.inr (.inr qb)))).comp
      (computable_narrowAuthBackQ n M)
  have hreal : ComputableInPolyTime (narrowRealQ n wIn M)
      (gmwAuthRealNetPort n wIn wOut).query out :=
    (ComputableInPolyTime.sumElim hparty
      (ComputableInPolyTime.sumElim hunit (ComputableInPolyTime.sumElim hsubP hsubB))).of_enc_eq
      fun q => by rcases q with _ | ⟨⟩ | ⟨_, _⟩ | _ <;> rfl
  exact hreal.comp (gmwAuthRealNetPort n wIn wOut).queryDecoder.computableInPolyTime

/-! ### Finite-state `fAuthGMWBounded` and coupling with `fAuthGMW` -/

/-- Party-port step on `BoundedAuthState n M`, induced from `AuthGMWState.onInput`. -/
@[expose] def BoundedAuthState.stepInput {n M : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (b : BoundedAuthState n M) : Option AuthGMWOutput × BoundedAuthState n M :=
  let res := b.toAuthState.onInput i x
  (res.1, BoundedAuthState.ofAuthState M res.2)

/-- Backdoor step on `BoundedAuthState n M`, induced from `AuthGMWState.onBackdoor`. -/
@[expose] def BoundedAuthState.stepBackdoor {n M : ℕ} (q : AuthGMWBackQ n)
    (b : BoundedAuthState n M) : AuthGMWBackR n × BoundedAuthState n M :=
  let res := b.toAuthState.onBackdoor q
  (res.1, BoundedAuthState.ofAuthState M res.2)

/-- Finite-state capacity-`M` presentation of `fAuthGMW n (fun _ => M)`. -/
@[expose] def fAuthGMWBounded (n M : ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := BoundedAuthState n M
  init _ _ := pure {}
  onInput i x b := pure (b.stepInput i x)
  onBackdoor q b := pure (b.stepBackdoor q)

/-- The initial bounded state embeds to `{ cap := M }`. -/
theorem BoundedAuthState.toAuthState_empty (n M : ℕ) :
    ({} : BoundedAuthState n M).toAuthState = { cap := M } := by
  dsimp only [BoundedAuthState.toAuthState]
  congr 1 <;> funext <;> simp

/-- `BoundedAuthState.stepInput` commutes with `BoundedAuthState.toAuthState` and
`AuthGMWState.onInput`. -/
theorem BoundedAuthState.toAuthState_stepInput {n M : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (b : BoundedAuthState n M) :
    (b.stepInput i x).2.toAuthState = (b.toAuthState.onInput i x).2 :=
  BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onInput i x)

/-- `BoundedAuthState.stepBackdoor` commutes with `BoundedAuthState.toAuthState` and
`AuthGMWState.onBackdoor`. -/
theorem BoundedAuthState.toAuthState_stepBackdoor {n M : ℕ} (q : AuthGMWBackQ n)
    (b : BoundedAuthState n M) :
    (b.stepBackdoor q).2.toAuthState = (b.toAuthState.onBackdoor q).2 :=
  BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onBackdoor q)

private def evalNarrowNat {M : ℕ} : Option (Fin M) → ℕ
  | some k => k.val
  | none => M

private def unnarrowGateOp {M : ℕ} : Option (FinGateOp M) → AuthGMWGateOp
  | some op => op.toGateOp
  | none => .not M

private def unnarrowWireOp {n M : ℕ} : Option (FinWireOp n M) → AuthGMWWireOp n
  | some op => op.toWireOp
  | none => .gate (.not M)

/-- Re-embed a bounded `BoundedAuthInput n M` into `AuthGMWInput n`. -/
private def unnarrowInput {n M : ℕ} : BoundedAuthInput n M → AuthGMWInput n
  | .commitInput w o b => .commitInput (evalNarrowNat w) o b
  | .gate w op => .gate (evalNarrowNat w) (unnarrowGateOp op)
  | .openTo w r => .openTo (evalNarrowNat w) r
  | .queryWire w => .queryWire (evalNarrowNat w)
  | .queryOpen w => .queryOpen (evalNarrowNat w)

/-- Re-embed a bounded `BoundedAuthBackQ n M` into `AuthGMWBackQ n`. -/
private def unnarrowBackQ {n M : ℕ} : BoundedAuthBackQ n M → AuthGMWBackQ n
  | .queryWire w op => .queryWire (evalNarrowNat w) (unnarrowWireOp op)
  | .queryOpen w r => .queryOpen (evalNarrowNat w) r
  | .deliverWire w op => .deliverWire (evalNarrowNat w) (unnarrowWireOp op)
  | .deliverOpen w r => .deliverOpen (evalNarrowNat w) r
  | .abort => .abort

private theorem narrowNat_lt_iff (M w : ℕ) :
    evalNarrowNat (narrowNat M w) < M ↔ w < M := by
  unfold narrowNat evalNarrowNat
  split_ifs with h <;> simp [h]

private theorem evalNarrowNat_of_lt {M w : ℕ} (hw : w < M) :
    evalNarrowNat (narrowNat M w) = w := by
  simp [narrowNat, evalNarrowNat, hw]

private theorem inBounds_unnarrowGateOp (M : ℕ) (op : AuthGMWGateOp) :
    (unnarrowGateOp (FinGateOp.ofGateOp? M op)).inBounds M = op.inBounds M := by
  cases op with
  | const _ => rfl
  | not w₁ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]
  | xor w₁ w₂ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]
  | and w₁ w₂ =>
    dsimp only [FinGateOp.ofGateOp?]
    split_ifs with h <;> simp [unnarrowGateOp, AuthGMWGateOp.inBounds, FinGateOp.toGateOp, h]

private theorem unnarrowGateOp_of_inBounds {M : ℕ} {op : AuthGMWGateOp}
    (h : op.inBounds M = true) :
    unnarrowGateOp (FinGateOp.ofGateOp? M op) = op := by
  cases op with
  | const _ => rfl
  | not w₁ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h]
  | xor w₁ w₂ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h.1, h.2]
  | and w₁ w₂ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [unnarrowGateOp, FinGateOp.ofGateOp?, FinGateOp.toGateOp, h.1, h.2]

private theorem inBounds_unnarrowWireOp {n : ℕ} (M : ℕ) (op : AuthGMWWireOp n) :
    (unnarrowWireOp (FinWireOp.ofWireOp? M op)).inBounds M = op.inBounds M := by
  cases op with
  | input _ => rfl
  | gate g =>
    have hin := inBounds_unnarrowGateOp M g
    cases hgo : FinGateOp.ofGateOp? M g with
    | none => simpa [unnarrowWireOp, FinWireOp.ofWireOp?, AuthGMWWireOp.inBounds,
        unnarrowGateOp, hgo] using hin
    | some fg => simpa [unnarrowWireOp, FinWireOp.ofWireOp?, AuthGMWWireOp.inBounds,
        FinWireOp.toWireOp, unnarrowGateOp, hgo] using hin

private theorem unnarrowWireOp_of_inBounds {n M : ℕ} {op : AuthGMWWireOp n}
    (h : op.inBounds M = true) :
    unnarrowWireOp (FinWireOp.ofWireOp? M op) = op := by
  cases op with
  | input _ => rfl
  | gate g =>
    have hg := unnarrowGateOp_of_inBounds (M := M) (op := g) h
    cases hgo : FinGateOp.ofGateOp? M g with
    | none =>
      have hin := inBounds_unnarrowGateOp M g
      rw [hgo] at hin
      dsimp only [AuthGMWWireOp.inBounds, unnarrowGateOp, Option.map, Option.elim,
        AuthGMWGateOp.inBounds] at hin h
      rw [← hin] at h
      exact False.elim (Nat.lt_irrefl M (of_decide_eq_true h))
    | some fg =>
      rw [hgo] at hg
      simp only [unnarrowWireOp, FinWireOp.ofWireOp?, hgo, FinWireOp.toWireOp]
      exact congrArg AuthGMWWireOp.gate (by simpa [unnarrowGateOp] using hg)

private theorem onInput_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (i : Fin n) (x : AuthGMWInput n) :
    a.onInput i x = a.onInput i (unnarrowInput (narrowAuthInput n M x)) := by
  cases x with
  | gate w op =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap, inBounds_unnarrowGateOp]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (a.wireCmd w i).isNone = true
    · rw [evalNarrowNat_of_lt h.1, unnarrowGateOp_of_inBounds h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (a.wireCmd (evalNarrowNat (narrowNat M w)) i).isNone = true) := by
        rintro ⟨hw', hop', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        rw [evalNarrowNat_of_lt hw] at hcmd'
        exact h ⟨hw, hop', hcmd'⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | commitInput w _ _ | openTo w _ | queryWire w | queryOpen w =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M <;> simp [evalNarrowNat_of_lt, narrowNat_lt_iff, hw]

private theorem onBackdoor_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (q : AuthGMWBackQ n) :
    a.onBackdoor q = a.onBackdoor (unnarrowBackQ (narrowAuthBackQ n M q)) := by
  cases q with
  | queryWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · rw [ite_eq_left hw, ite_eq_left ((narrowNat_lt_iff M w).mpr hw), evalNarrowNat_of_lt hw]
      by_cases hop : op.inBounds M = true
      · congr 2; funext i; simp [hop, unnarrowWireOp_of_inBounds hop]
      · congr 2; funext i; simp [hop, inBounds_unnarrowWireOp]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  | deliverWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap, inBounds_unnarrowWireOp]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (!a.aborted) = true ∧
        (a.wires w).isNone = true ∧ ∀ i : Fin n, a.wireCmd w i = some op
    · rw [evalNarrowNat_of_lt h.1, unnarrowWireOp_of_inBounds h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (!a.aborted) = true ∧ (a.wires (evalNarrowNat (narrowNat M w))).isNone = true ∧
          ∀ i : Fin n, a.wireCmd (evalNarrowNat (narrowNat M w)) i =
            some (unnarrowWireOp (FinWireOp.ofWireOp? M op))) := by
        rintro ⟨hw', hop', hab', hnone', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        have hnone : (a.wires w).isNone = true := by rwa [evalNarrowNat_of_lt hw] at hnone'
        have hcmd : ∀ i : Fin n, a.wireCmd w i = some op := fun i => by
          simpa [evalNarrowNat_of_lt hw, unnarrowWireOp_of_inBounds hop'] using hcmd' i
        exact h ⟨hw, hop', hab', hnone, hcmd⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | queryOpen w r | deliverOpen w r =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M <;> simp [hw, evalNarrowNat_of_lt, narrowNat_lt_iff]
  | abort => rfl

private theorem wordStep_pure_of_narrow_isPPT {Q R S QT : Type}
    [Finite S] [Nonempty S] [Finite QT] {encQT : QT ↪ List Bool}
    (port : WordPort Q R) (narrowQ : Q → QT) (unnarrowQ : QT → Q)
    (step : Q → S → R × S)
    (hnarrow : ComputableInPolyTime (fun w : List Bool => narrowQ (port.queryDecoder.decode w))
      encBits encQT)
    (heq : ∀ (q : Q) (s : S), step q s = step (unnarrowQ (narrowQ q)) s) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port (finiteWordCodec S) fun q s => pure (step q s)) := by
  let codec := finiteWordCodec S
  let fn : QT × S → List Bool × List Bool := fun (qt, s) =>
    let res := step (unnarrowQ qt) s
    (port.reply res.1, codec.enc res.2)
  have hfn : ComputableInPolyTime fn (encProd encQT (encFinite S))
      (encProd encBits encBits) := ComputableInPolyTime.of_finite _
  have hcomp : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        fn (narrowQ (port.queryDecoder.decode p.1), codec.decode p.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    hfn.comp ((hnarrow.comp (ComputableInPolyTime.fst _ _)).prod
      ((computable_finiteWordCodec_decode S).comp (ComputableInPolyTime.snd _ _)))
  refine hcomp.isPPTOn.congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep, StateT.run, fn]
  rw [map_pure, ProbComp.eval_pure]
  conv_rhs => rw [heq]
  rfl

/-- Word-level `onInput` step of `fAuthGMWBounded n M` is uniform strict PPT. -/
theorem fAuthGMWBounded_onInput_isPPT (n M : ℕ) [NeZero n] :
    let codec := @finiteWordCodec (BoundedAuthState n M) (finite_boundedAuthState n M) ⟨{}⟩
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWPartyPort n) codec
        fun q => (fAuthGMWBounded n M).onInput q.1 q.2) := by
  intro codec
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  dsimp only [codec, fAuthGMWBounded]
  exact wordStep_pure_of_narrow_isPPT (S := BoundedAuthState n M) (authGMWPartyPort n)
    (fun q => (q.1, narrowAuthInput n M q.2)) (fun q => (q.1, unnarrowInput q.2))
    (fun q b => b.stepInput q.1 q.2)
    (((ComputableInPolyTime.of_finite (encOut := encFinite (Fin n)) id).comp
        (WordPort.computable_partyIndex (n := n) (authGMWInputPort n))).prod
      ((computable_narrowAuthInput n M).comp
        ((ComputableInPolyTime.snd _ _).comp
          (authGMWPartyPort n).queryDecoder.computableInPolyTime)))
    fun q b => by
      dsimp only [BoundedAuthState.stepInput]
      rw [onInput_unnarrow_eq (M := M) (a := b.toAuthState) rfl]

/-- Word-level `onBackdoor` step of `fAuthGMWBounded n M` is uniform strict PPT. -/
theorem fAuthGMWBounded_onBackdoor_isPPT (n M : ℕ) [NeZero n] :
    let codec := @finiteWordCodec (BoundedAuthState n M) (finite_boundedAuthState n M) ⟨{}⟩
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWBackPort n) codec (fAuthGMWBounded n M).onBackdoor) := by
  intro codec
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  dsimp only [codec, fAuthGMWBounded]
  exact wordStep_pure_of_narrow_isPPT (S := BoundedAuthState n M) (authGMWBackPort n)
    (narrowAuthBackQ n M) unnarrowBackQ
    (fun q b => b.stepBackdoor q)
    ((computable_narrowAuthBackQ n M).comp (authGMWBackPort n).queryDecoder.computableInPolyTime)
    fun q b => by
      dsimp only [BoundedAuthState.stepBackdoor]
      rw [onBackdoor_unnarrow_eq (M := M) (a := b.toAuthState) rfl]

/-! ### Zero-coin finite-reply lowering helper -/

private abbrev NoCoins {Q : Type} : ℕ ⊕ Q → Prop := Sum.elim (fun _ => False) (fun _ => True)

private theorem isOraclePPTOn_lowerWith_of_noCoins {Q R α : Type}
    (port : WordPort Q R) [Finite R] {out : α ↪ List Bool}
    (p : ProbOracleComp (netSpec Q R) α)
    (hp : OracleComp.QueriesSatisfy (NoCoins (Q := Q)) p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net port) limit p) := by
  have hbindFin : ∀ {β : Type} [Finite β] {mid : β ↪ List Bool}
      {first : ℕ → FunctionOracleComp Unit β} {cont : β → ProbOracleComp (netSpec Q R) α},
      IsOraclePPTOn (Operation := Unit) encUnary mid first →
      (∀ b, IsOraclePPTOn (Operation := Unit) encUnary out
        (fun limit => ProbOracleComp.lowerWith (WordInterface.net port) limit (cont b))) →
      IsOraclePPTOn (Operation := Unit) encUnary out (fun limit => first limit >>= fun b =>
        ProbOracleComp.lowerWith (WordInterface.net port) limit (cont b)) :=
    fun h1 h2 => h1.bind_with (IsOraclePPTOn.finite_cases (tag := Prod.snd)
      (ComputableInPolyTime.snd encUnary _)
      (fun b => (h2 b).preprocess (ComputableInPolyTime.fst encUnary _)))
  induction p with
  | pure a =>
    exact ((ComputableInPolyTime.const (encIn := encUnary) (encOut := out) a).isPPTOn.isOraclePPTOn
      (Operation := Unit)).congr fun _ _ _ _ => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl _ => cases hq
    | inr req =>
      have hqPPT := port.isOraclePPTOn_netCall
        (ComputableInPolyTime.const (encIn := encUnary) req) ComputableInPolyTime.id'
      exact (hbindFin hqPPT fun r => ih r (hcont r)).congr fun _ _ _ _ => rfl

/-! ### Lowered word-step PPT certificate for `maliciousGMWAuthHybrid` -/

private theorem noCoins_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.QueriesSatisfy (NoCoins (Q := Fin n × AuthGMWInput n)) (sendAuthCmds i cmds) := by
  induction cmds with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih => exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih

private theorem noCoins_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.QueriesSatisfy (NoCoins (Q := Fin n × AuthGMWInput n)) (pollOpenList i ws) := by
  induction ws with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih =>
    exact (OracleComp.QueriesSatisfy.query trivial).bind fun r =>
      ih.bind fun res => by
        rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;>
          exact OracleComp.QueriesSatisfy.pure _

/-- Lowered word-level handler step of `maliciousGMWAuthHybrid` is uniform strict oracle PPT. -/
theorem maliciousGMWAuthHybrid_handle_isOraclePPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    let codec := fun (_ : ℕ) (_ : Finset (Fin n)) => finiteWordCodec (Fin n → Bool)
    let iI := WordInterface.net (authGMWPartyPort n)
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut) gmwAuthUnitPort
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (maliciousGMWAuthHybrid n wIn wOut C) iI iE codec x.1 x.2.1 x.2.2) := by
  intro codec iI iE
  have _ : Finite (SFEInput (BitString wIn)) := finite_sfeInput wIn
  have _ : Finite (SFEOutput (BitString wOut)) := finite_sfeOutput wOut
  let decSt := (finiteWordCodec (Fin n → Bool)).decode
  let encSt := (finiteWordCodec (Fin n → Bool)).enc
  let encH := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let encQ := encFinite ((Fin n × SFEInput (BitString wIn)) ⊕ Unit)
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      Finset (Fin n) × ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) × (Fin n → Bool) :=
    fun x => (x.1.corrupted, iE.decodeQuery x.2.1.1 x.2.1.2, decSt x.2.2)
  have hdecQ : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => iE.decodeQuery x.2.1.1 x.2.1.2)
      encH encQ :=
    (ComputableInPolyTime.finite_cases (tagEncoding := encFinite iE.Channel) (output := encQ)
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => match ch with
        | .inl () => Sum.inl ((sfePartyPort n wIn wOut).queryDecoder.decode x.2.1.2)
        | .inr () => Sum.inr ())
      (by realize_ppt [encH, encHandlerCall]) fun ch => by
        rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
        · have _ := (sfePartyPort n wIn wOut).queryDecoder.computableInPolyTime
          realize_ppt [encH, encHandlerCall]
        · exact ComputableInPolyTime.const (Sum.inr ())).of_enc_eq fun x => by
        rcases x.2.1.1 with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  have htag : ComputableInPolyTime tag encH
      (encProd (encFinite (Finset (Fin n))) (encProd encQ (encFinite (Fin n → Bool)))) := by
    have hcor : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
        encH (encFinite (Finset (Fin n))) := by realize_ppt [encH, encHandlerCall]
    have hdecSt : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => decSt x.2.2)
        encH (encFinite (Fin n → Bool)) :=
      (computable_finiteWordCodec_decode (Fin n → Bool)).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    exact hcor.prod (hdecQ.prod hdecSt)
  refine (IsOraclePPTOn.finite_cases
    (branch := fun (p : Finset (Fin n) × ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) ×
          (Fin n → Bool))
        (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
      (fun res => (iE.reply p.2.1 res.1, encSt res.2)) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound
          (((maliciousGMWAuthHybrid n wIn wOut C 0 p.1).handle p.2.1).run p.2.2))
    htag fun ⟨Cset, q, st⟩ => ?_).congr fun x _ _ _ => rfl
  rcases q with ⟨i, x⟩ | ⟨⟩
  · have hno : OracleComp.QueriesSatisfy (NoCoins (Q := Fin n × AuthGMWInput n))
        (((maliciousGMWAuthHybrid n wIn wOut C 0 Cset).handle (.inl (i, x))).run st) := by
      cases x with
      | input v =>
        dsimp only [maliciousGMWAuthHybrid, StateT.run]
        split_ifs
        · exact OracleComp.QueriesSatisfy.pure _
        · exact (noCoins_sendAuthCmds i _).bind fun _ => OracleComp.QueriesSatisfy.pure _
      | query =>
        dsimp only [maliciousGMWAuthHybrid, StateT.run]
        exact (noCoins_pollOpenList i _).bind fun res => by
          cases res <;> exact OracleComp.QueriesSatisfy.pure _
    exact ((isOraclePPTOn_lowerWith_of_noCoins (authGMWPartyPort n)
        (out := encFinite (Option (SFEOutput (BitString wOut)) × (Fin n → Bool))) _ hno).map
      (ComputableInPolyTime.of_finite (encOut := encProd encBits encBits)
        fun res => (iE.reply (.inl (i, x)) res.1, encSt res.2))).preprocess
      (input := encH) (prepare := fun x => x.1.replyBound)
      (by realize_ppt [encH, encHandlerCall])
  · have hno : OracleComp.QueriesSatisfy (NoCoins (Q := Fin n × AuthGMWInput n))
        (((maliciousGMWAuthHybrid n wIn wOut C 0 Cset).handle (.inr ())).run st) :=
      OracleComp.QueriesSatisfy.pure _
    exact ((isOraclePPTOn_lowerWith_of_noCoins (authGMWPartyPort n)
        (out := encFinite (Unit × (Fin n → Bool))) _ hno).map
      (ComputableInPolyTime.of_finite (encOut := encProd encBits encBits)
        fun res => (iE.reply (.inr ()) res.1, encSt res.2))).preprocess
      (input := encH) (prepare := fun x => x.1.replyBound)
      (by realize_ppt [encH, encHandlerCall])

/-! ### Lowered word-step PPT certificate for `maliciousGMWAuthSim` -/

private def unnarrowRealQ {n wIn M : ℕ} : GMWRealQTag n wIn M → GMWAuthRealQ n wIn
  | .inl p => .inl p
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl (i, xi))) => .inr (.inr (.inl (i, unnarrowInput xi)))
  | .inr (.inr (.inr qb)) => .inr (.inr (.inr (unnarrowBackQ qb)))

private theorem gmwSimCorruptOpenReply_unnarrow_eq {n wIn wOut M : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {a : AuthGMWState n}
    (hcap : a.cap = M) (i : Fin n) (w : ℕ) :
    gmwSimCorruptOpenReply (wIn := wIn) (wOut := wOut) C a i w =
      gmwSimCorruptOpenReply C a i (evalNarrowNat (narrowNat M w)) := by
  dsimp only [gmwSimCorruptOpenReply]
  rw [hcap]
  by_cases hw : w < M <;> simp [hw, evalNarrowNat_of_lt, narrowNat_lt_iff]

private theorem maliciousGMWAuthSim_handle_unnarrow_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn) (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b =
      ((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle
        (unnarrowRealQ (narrowRealQ n wIn (gmwCapVal n wIn wOut C) q))).run b := by
  let M := gmwCapVal n wIn wOut C
  have hsync_cap : ∀ st : SFEStatus n,
      (gmwSimSyncHonest C Cset st.submitted b.toAuthState).cap = M := fun _ => rfl
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs with huniv
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · rfl
    · rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      rw [onInput_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      rw [onBackdoor_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · rfl
    · rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      split_ifs with hi
      · congr 1; funext st
        have hin := onInput_unnarrow_eq (hsync_cap st) i x
        cases x with
        | queryOpen w =>
          dsimp only [narrowAuthInput, unnarrowInput]
          rw [gmwSimCorruptOpenReply_unnarrow_eq C (hsync_cap st) i w]
        | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
          dsimp only [narrowAuthInput, unnarrowInput] at hin ⊢
          rw [hin]
      · rfl
    · dsimp only [narrowRealQ, unnarrowRealQ]
      congr 1; funext st
      cases bq with
      | abort => rfl
      | deliverOpen w r =>
        dsimp only [narrowAuthBackQ, unnarrowBackQ]
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        by_cases hw : w < M
        · have hwl : w < gmwCapVal n wIn wOut C := hw
          simp [evalNarrowNat_of_lt hwl]
        · have hwl : ¬ w < gmwCapVal n wIn wOut C := hw
          have hw' : ¬ evalNarrowNat (narrowNat M w) < M := (narrowNat_lt_iff M w).not.mpr hw
          have hwl' : ¬ evalNarrowNat (narrowNat M w) < gmwCapVal n wIn wOut C := hw'
          have hstep := onBackdoor_unnarrow_eq (hsync_cap st) (.deliverOpen w r)
          dsimp only [narrowAuthBackQ, unnarrowBackQ] at hstep
          have hop1 : a₁.opened w r = false := by
            dsimp only [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState]
            simp [hwl]
          have hop1' : a₁.opened (evalNarrowNat (narrowNat M w)) r = false := by
            dsimp only [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState]
            simp [hwl']
          have hbk1 : (a₁.onBackdoor (.deliverOpen w r)).2 = a₁ := by
            dsimp only [AuthGMWState.onBackdoor]
            rw [hsync_cap st]
            simp [hw]
          have hbk2 : (a₁.onBackdoor (.deliverOpen (evalNarrowNat (narrowNat M w)) r)).2 = a₁ := by
            dsimp only [AuthGMWState.onBackdoor]
            rw [hsync_cap st]
            simp [hw']
          have hop2 : (a₁.onBackdoor (.deliverOpen w r)).2.opened w r = false := by
            rw [hbk1]; exact hop1
          have hop2' : (a₁.onBackdoor (.deliverOpen (evalNarrowNat (narrowNat M w)) r)).2.opened
              (evalNarrowNat (narrowNat M w)) r = false := by
            rw [hbk2]; exact hop1'
          dsimp only [a₁, M] at hop1 hop1' hop2 hop2' hstep
          rw [hop1, hop1', hop2, hop2']
          simp [hstep]
      | _ =>
        dsimp only
        rw [← onBackdoor_unnarrow_eq (hsync_cap st)]
        rfl

private theorem noCoins_gmwPollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun r => by
    rcases r with _ | (_ | _) <;> exact OracleComp.QueriesSatisfy.pure _

private theorem noCoins_gmwSimFlushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwSimFlushCorruptAux (n := n) (wIn := wIn) (wOut := wOut) Cset a L) := by
  induction L with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih
    · exact ih

private theorem noCoins_gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (a : AuthGMWState n) (i : Fin n) (w : ℕ) :
    OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (gmwSimCorruptOpenReply (n := n) (wIn := wIn) (wOut := wOut) C a i w) := by
  dsimp only [gmwSimCorruptOpenReply]
  split_ifs
  · exact OracleComp.QueriesSatisfy.pure _
  · exact (OracleComp.QueriesSatisfy.query trivial).bind fun r => by
      rcases r with (_ | ⟨_ | _⟩) | _ <;> exact OracleComp.QueriesSatisfy.pure _
  all_goals exact OracleComp.QueriesSatisfy.pure _

/-- Lowered word-level handler step of `maliciousGMWAuthSim` is uniform strict oracle PPT. -/
theorem maliciousGMWAuthSim_handle_isOraclePPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    let M := gmwCapVal n wIn wOut C
    let codec := fun (_ : ℕ) (_ : Finset (Fin n)) =>
      @finiteWordCodec (BoundedAuthState n M) (finite_boundedAuthState n M) ⟨{}⟩
    let iI := WordInterface.net (gmwAuthIdealNetPort n wIn wOut)
    let iE := WordInterface.net (gmwAuthRealNetPort n wIn wOut)
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (maliciousGMWAuthSim n wIn wOut C) iI iE codec x.1 x.2.1 x.2.2) := by
  intro M codec iI iE
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  let realPort := gmwAuthRealNetPort n wIn wOut
  let codec' := finiteWordCodec (BoundedAuthState n M)
  let encH := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      Finset (Fin n) × GMWRealQTag n wIn M × BoundedAuthState n M :=
    fun x => (x.1.corrupted, narrowRealQ n wIn M (realPort.queryDecoder.decode x.2.1.2),
      codec'.decode x.2.2)
  have htag : ComputableInPolyTime tag encH
      (encProd (encFinite (Finset (Fin n)))
        (encProd (encFinite (GMWRealQTag n wIn M)) (encFinite (BoundedAuthState n M)))) := by
    have hdecQ : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          narrowRealQ n wIn M (realPort.queryDecoder.decode x.2.1.2))
        encH (encFinite (GMWRealQTag n wIn M)) :=
      (computable_narrowRealQ n wIn wOut M).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hdecSt : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => codec'.decode x.2.2)
        encH (encFinite (BoundedAuthState n M)) :=
      (computable_finiteWordCodec_decode (BoundedAuthState n M)).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hcor : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
        encH (encFinite (Finset (Fin n))) := by realize_ppt [encH, encHandlerCall]
    exact hcor.prod (hdecQ.prod hdecSt)
  refine (IsOraclePPTOn.finite_cases
    (branch := fun (p : Finset (Fin n) × GMWRealQTag n wIn M × BoundedAuthState n M)
        (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
      (fun res => (realPort.reply res.1, codec'.enc res.2)) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound
          (((maliciousGMWAuthSim n wIn wOut C 0 p.1).handle (unnarrowRealQ p.2.1)).run p.2.2))
    htag fun ⟨Cset, qt, b⟩ => ?_).congr fun x _ _ _ => by
      dsimp only [tag, wordHandle, codec, codec', iE, WordInterface.net, realPort]
      rw [← maliciousGMWAuthSim_handle_unnarrow_eq]
      rfl
  have hno : OracleComp.QueriesSatisfy (NoCoins (Q := GMWAuthIdealQ n wIn))
      (((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle (unnarrowRealQ qt)).run b) := by
    dsimp only [maliciousGMWAuthSim, StateT.run]
    split_ifs
    · rcases qt with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact OracleComp.QueriesSatisfy.pure _
    · rcases qt with _ | ⟨⟨⟩ | ⟨⟨i, xi⟩ | qb⟩⟩
      · exact OracleComp.QueriesSatisfy.pure _
      · exact OracleComp.QueriesSatisfy.pure _
      · dsimp only [unnarrowRealQ]
        split_ifs
        · refine noCoins_gmwPollSFEStatus.bind fun _ => ?_
          cases xi with
          | queryOpen _ =>
            exact (noCoins_gmwSimCorruptOpenReply C _ _ _).bind fun _ =>
              OracleComp.QueriesSatisfy.pure _
          | _ => exact OracleComp.QueriesSatisfy.pure _
        · exact OracleComp.QueriesSatisfy.pure _
      · dsimp only [unnarrowRealQ]
        refine noCoins_gmwPollSFEStatus.bind fun _ => ?_
        cases qb with
        | abort =>
          exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
            OracleComp.QueriesSatisfy.pure _
        | deliverOpen _ _ =>
          refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
          dsimp only [unnarrowBackQ, gmwSimFlushCorrupt]
          split_ifs
          · refine (noCoins_gmwSimFlushCorruptAux Cset _ _).bind fun _ => ?_
            exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
              OracleComp.QueriesSatisfy.pure _
          · exact (noCoins_gmwSimFlushCorruptAux Cset _ _).bind fun _ =>
              OracleComp.QueriesSatisfy.pure _
          · exact OracleComp.QueriesSatisfy.pure _
        | _ => exact OracleComp.QueriesSatisfy.pure _
  exact ((isOraclePPTOn_lowerWith_of_noCoins (gmwAuthIdealNetPort n wIn wOut)
      (out := encFinite (GMWAuthRealR n wOut × BoundedAuthState n M)) _ hno).map
    (ComputableInPolyTime.of_finite (encOut := encProd encBits encBits)
      fun res => (realPort.reply res.1, codec'.enc res.2))).preprocess
    (input := encH) (prepare := fun x => x.1.replyBound)
    (by realize_ppt [encH, encHandlerCall])

end Cslib.Crypto.Protocols.UC
