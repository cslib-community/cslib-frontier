/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-Step Certificates and Bounded `fAuthGMW` for Malicious GMW

Defines the generic finite-state `WordCodec` (`finiteWordCodec`), polynomial-time bounded wire
projections (`narrowNat`, `BoundedAuthInput`, `BoundedAuthBackQ`, `narrowRealQ`), the finite-state
bounded ideal functionality `fAuthGMWBounded n M` (bisimilar to `fAuthGMW n (fun _ => M)` via
`BoundedAuthState.toAuthState`), and the lowered step-PPT certificates used by `Certificates.lean`
for `fsfe`, `fAuthGMWBounded`, `maliciousGMWAuthHybrid`, and `maliciousGMWAuthSim`.

## Model boundary

All constructions belong to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No
equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.finiteWordCodec`: generic `WordCodec S` for any `[Finite S]
  [Nonempty S]` type over `encFinite S`.
* `Cslib.Crypto.Protocols.UC.narrowNat`, `Cslib.Crypto.Protocols.UC.BoundedAuthInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthBackQ`, `Cslib.Crypto.Protocols.UC.GMWRealQTag`,
  `Cslib.Crypto.Protocols.UC.narrowRealQ`: finite-domain projections of `AuthGMWInput`,
  `AuthGMWBackQ`, and `GMWAuthRealQ` at fixed wire capacity `M`.
* `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepInput`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded`: finite-state bounded presentation of
  `fAuthGMW n (fun _ => M)`.
* `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_stepInput`,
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
  finite_gmwAuthIdealR finite_boundedAuthState
  finite_finGateOp finite_finWireOp

theorem nonempty_boundedAuthState (n M : ℕ) : Nonempty (BoundedAuthState n M) := ⟨{}⟩

attribute [local instance] nonempty_boundedAuthState

/-! ### Finite-state `WordCodec` -/

/-- Canonical `WordCodec` for any finite nonempty state type `S` using `encFinite S`. -/
noncomputable def finiteWordCodec (S : Type) [Finite S] [Nonempty S] : WordCodec S where
  enc := encFinite S
  decode w :=
    let _ := Fintype.ofFinite S
    if h : w.length < Fintype.card S then (Fintype.equivFin S).symm ⟨w.length, h⟩
    else Classical.arbitrary S
  decode_enc s := by
    let _ := Fintype.ofFinite S
    simp [encFinite]

private theorem encFinite_finiteWordCodec_decode (S : Type) [Finite S] [Nonempty S]
    (w : List Bool) :
    let _ := Fintype.ofFinite S
    encFinite S ((finiteWordCodec S).decode w) =
      if w.length < Fintype.card S then encUnary w.length
      else encFinite S (Classical.arbitrary S) := by
  let _ := Fintype.ofFinite S
  dsimp only [finiteWordCodec]
  split_ifs <;> simp [encFinite]

/-- Decoding into a finite nonempty state type via `finiteWordCodec` is computable in polynomial
time from `encBits` to `encFinite S`. -/
theorem computable_finiteWordCodec_decode (S : Type) [Finite S] [Nonempty S] :
    ComputableInPolyTime (finiteWordCodec S).decode encBits (encFinite S) := by
  let _ := Fintype.ofFinite S
  have hcomp : ComputableInPolyTime
      (fun w : List Bool =>
        if w.length < Fintype.card S then encUnary w.length
        else encFinite S (Classical.arbitrary S))
      encBits encBits := by
    have hlen : ComputableInPolyTime List.length encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hlt : ComputableInPolyTime (fun w : List Bool => decide (w.length < Fintype.card S))
        encBits encBool := by realize_ppt
    exact ComputableInPolyTime.ite_decide hlt hlen.encoding_comp (ComputableInPolyTime.const _)
  exact hcomp.of_enc_eq fun w => encFinite_finiteWordCodec_decode S w

/-- Re-encoding a decoded state word (`enc ∘ decode`) via `finiteWordCodec` is uniformly
computable in polynomial time on `PPTParam n × List Bool`. -/
theorem computable_finiteWordCodec_normalize {n : ℕ} (S : Type) [Finite S] [Nonempty S] :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (finiteWordCodec S).enc ((finiteWordCodec S).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (computable_finiteWordCodec_decode S).encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam n) encBits)

/-- Encoding under `finiteWordCodec S` equals `encFinite S`. -/
theorem finiteWordCodec_enc (S : Type) [Finite S] [Nonempty S] :
    (finiteWordCodec S).enc = encFinite S := by
  exact rfl

/-! ### Bounded wire-index and query projections -/

/-- Project a wire index `w : ℕ` into `Option (Fin M)` (`some ⟨w, h⟩` when `w < M`, else `none`).
-/
@[expose] def narrowNat (M w : ℕ) : Option (Fin M) :=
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

/-- `narrowNat M` is computable in polynomial time from binary `encNat` to `encFinite`. -/
theorem computable_narrowNat (M : ℕ) :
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

/-- `FinGateOp.ofGateOp? M` narrows `AuthGMWGateOp` to `Option (FinGateOp M)` in polynomial time.
-/
theorem computable_ofGateOp? (M : ℕ) :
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
      simp [authGMWGateOpEquiv, encAuthGMWGateOp_toSum, FinGateOp.ofGateOp?, narrowNat, h]
  | xor w₁ w₂ =>
    by_cases h₁ : w₁ < M <;> by_cases h₂ : w₂ < M <;>
      simp [authGMWGateOpEquiv, encAuthGMWGateOp_toSum, FinGateOp.ofGateOp?, mkPair, narrowNat,
        h₁, h₂, Option.map₂]
  | and w₁ w₂ =>
    by_cases h₁ : w₁ < M <;> by_cases h₂ : w₂ < M <;>
      simp [authGMWGateOpEquiv, encAuthGMWGateOp_toSum, FinGateOp.ofGateOp?, mkPair, narrowNat,
        h₁, h₂, Option.map₂]

/-- Finite projection of `AuthGMWInput n` at wire capacity `M`. -/
inductive BoundedAuthInput (n M : ℕ) : Type
  | commitInput (w : Option (Fin M)) (owner : Fin n) (b : Bool)
  | gate (w : Option (Fin M)) (op : Option (FinGateOp M))
  | openTo (w : Option (Fin M)) (r : Fin n)
  | queryWire (w : Option (Fin M))
  | queryOpen (w : Option (Fin M))
  deriving DecidableEq

/-- `BoundedAuthInput n M` is finite for every fixed `n` and `M`. -/
theorem finite_boundedAuthInput (n M : ℕ) : Finite (BoundedAuthInput n M) := by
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

/-- Finite projection of `AuthGMWBackQ n` at wire capacity `M`. -/
inductive BoundedAuthBackQ (n M : ℕ) : Type
  | queryWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | queryOpen (w : Option (Fin M)) (r : Fin n)
  | deliverWire (w : Option (Fin M)) (op : Option (FinWireOp n M))
  | deliverOpen (w : Option (Fin M)) (r : Fin n)
  | abort
  deriving DecidableEq

/-- `BoundedAuthBackQ n M` is finite for every fixed `n` and `M`. -/
theorem finite_boundedAuthBackQ (n M : ℕ) : Finite (BoundedAuthBackQ n M) := by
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

/-- Narrow `AuthGMWInput n` to `BoundedAuthInput n M`. -/
@[expose] def narrowAuthInput (n M : ℕ) : AuthGMWInput n → BoundedAuthInput n M
  | .commitInput w owner b => .commitInput (narrowNat M w) owner b
  | .gate w op => .gate (narrowNat M w) (FinGateOp.ofGateOp? M op)
  | .openTo w r => .openTo (narrowNat M w) r
  | .queryWire w => .queryWire (narrowNat M w)
  | .queryOpen w => .queryOpen (narrowNat M w)

/-- Narrow `AuthGMWBackQ n` to `BoundedAuthBackQ n M`. -/
@[expose] def narrowAuthBackQ (n M : ℕ) : AuthGMWBackQ n → BoundedAuthBackQ n M
  | .queryWire w op => .queryWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .queryOpen w r => .queryOpen (narrowNat M w) r
  | .deliverWire w op => .deliverWire (narrowNat M w) (FinWireOp.ofWireOp? M op)
  | .deliverOpen w r => .deliverOpen (narrowNat M w) r
  | .abort => .abort

/-- Finite projection of `GMWAuthRealQ n wIn` at wire capacity `M`. -/
abbrev GMWRealQTag (n wIn M : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn))
    (Unit ⊕ RoutedNetQ n (BoundedAuthInput n M) (BoundedAuthBackQ n M))

/-- `GMWRealQTag n wIn M` is finite for every fixed `n`, `wIn`, and `M`. -/
theorem finite_gmwRealQTag (n wIn M : ℕ) : Finite (GMWRealQTag n wIn M) :=
  inferInstance

attribute [local instance] finite_gmwRealQTag

/-- Narrow `GMWAuthRealQ n wIn` to `GMWRealQTag n wIn M`. -/
@[expose] def narrowRealQ (n wIn M : ℕ) : GMWAuthRealQ n wIn → GMWRealQTag n wIn M
  | .inl p => .inl p
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl (i, x))) => .inr (.inr (.inl (i, narrowAuthInput n M x)))
  | .inr (.inr (.inr bq)) => .inr (.inr (.inr (narrowAuthBackQ n M bq)))

/-- `narrowAuthInput n M` is computable in polynomial time from `(authGMWInputPort n).query`. -/
theorem computable_narrowAuthInput (n M : ℕ) [NeZero n] :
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
    (f := authGMWInputEquiv n) fun _ => rfl)).of_enc_eq fun x => ?_
  cases x <;> rfl

/-- `FinWireOp.ofWireOp? M` is computable in polynomial time. -/
theorem computable_ofWireOp? (n M : ℕ) :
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

/-- `narrowAuthBackQ n M` is computable in polynomial time from `(authGMWBackPort n).query`. -/
theorem computable_narrowAuthBackQ (n M : ℕ) [NeZero n] :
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
  have hsum := ComputableInPolyTime.sumElim (hpair BoundedAuthBackQ.queryWire)
    (ComputableInPolyTime.sumElim (hopen BoundedAuthBackQ.queryOpen)
      (ComputableInPolyTime.sumElim (hpair BoundedAuthBackQ.deliverWire)
        (ComputableInPolyTime.sumElim (hopen BoundedAuthBackQ.deliverOpen)
          (ComputableInPolyTime.of_finite (encIn := encUnit) (encOut := out) fun _ => .abort))))
  refine (hsum.comp (ComputableInPolyTime.of_eq (encIn := (authGMWBackPort n).query)
    (f := authGMWBackQEquiv n) fun _ => rfl)).of_enc_eq fun q => ?_
  cases q <;> rfl

/-- Decoding a real-network word and narrowing wire indices to `Fin M` is computable in polynomial
time from `encBits` to `encFinite (GMWRealQTag n wIn M)`. -/
theorem computable_narrowRealQ (n wIn wOut M : ℕ) [NeZero n] :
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

/-- Convert an `Option (Fin M)` back to `ℕ`, defaulting out-of-range indices to `M`. -/
@[expose] def evalNarrowNat {M : ℕ} : Option (Fin M) → ℕ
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

private theorem onInput_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (i : Fin n) (x : AuthGMWInput n) :
    a.onInput i x = a.onInput i (unnarrowInput (narrowAuthInput n M x)) := by
  cases x with
  | commitInput w o v =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [evalNarrowNat_of_lt hw, hw]
    · simp [show ¬ evalNarrowNat (narrowNat M w) < M from (narrowNat_lt_iff M w).not.mpr hw, hw]
  | gate w op =>
    have hinb : (unnarrowGateOp (FinGateOp.ofGateOp? M op)).inBounds M = op.inBounds M := by
      cases op with
      | const _ => rfl
      | not w₁ =>
        simp only [unnarrowGateOp, FinGateOp.ofGateOp?, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinGateOp.toGateOp, h]
      | xor w₁ w₂ =>
        simp only [unnarrowGateOp, FinGateOp.ofGateOp?, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinGateOp.toGateOp, h]
      | and w₁ w₂ =>
        simp only [unnarrowGateOp, FinGateOp.ofGateOp?, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinGateOp.toGateOp, h]
    have heqop : op.inBounds M = true →
        unnarrowGateOp (FinGateOp.ofGateOp? M op) = op := by
      intro h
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
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap, hinb]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (a.wireCmd w i).isNone = true
    · rw [evalNarrowNat_of_lt h.1, heqop h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (a.wireCmd (evalNarrowNat (narrowNat M w)) i).isNone = true) := by
        rintro ⟨hw', hop', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        rw [evalNarrowNat_of_lt hw] at hcmd'
        exact h ⟨hw, hop', hcmd'⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | openTo w r =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [evalNarrowNat_of_lt hw, hw]
    · simp [show ¬ evalNarrowNat (narrowNat M w) < M from (narrowNat_lt_iff M w).not.mpr hw, hw]
  | queryWire w =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [evalNarrowNat_of_lt hw, hw]
    · simp [show ¬ evalNarrowNat (narrowNat M w) < M from (narrowNat_lt_iff M w).not.mpr hw, hw]
  | queryOpen w =>
    dsimp only [narrowAuthInput, unnarrowInput, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [evalNarrowNat_of_lt hw, hw]
    · simp [show ¬ evalNarrowNat (narrowNat M w) < M from (narrowNat_lt_iff M w).not.mpr hw, hw]

private theorem onBackdoor_unnarrow_eq {n M : ℕ} {a : AuthGMWState n} (hcap : a.cap = M)
    (q : AuthGMWBackQ n) :
    a.onBackdoor q = a.onBackdoor (unnarrowBackQ (narrowAuthBackQ n M q)) := by
  have hinb : ∀ op : AuthGMWWireOp n,
      (unnarrowWireOp (FinWireOp.ofWireOp? M op)).inBounds M = op.inBounds M := fun op => by
    cases op with
    | input _ => rfl
    | gate g =>
      cases g with
      | const _ => rfl
      | not w₁ =>
        simp only [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?,
          AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp, h]
      | xor w₁ w₂ =>
        simp only [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?,
          AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp, h]
      | and w₁ w₂ =>
        simp only [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?,
          AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]
        split_ifs with h <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp, h]
  have heqop : ∀ op : AuthGMWWireOp n, op.inBounds M = true →
      unnarrowWireOp (FinWireOp.ofWireOp? M op) = op := fun op h => by
    cases op with
    | input _ => rfl
    | gate g =>
      cases g <;> simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds,
        decide_eq_true_eq] at h
      · rfl
      · simp [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, FinWireOp.toWireOp,
          FinGateOp.toGateOp, h]
      · simp [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, FinWireOp.toWireOp,
          FinGateOp.toGateOp, h.1, h.2]
      · simp [unnarrowWireOp, FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, FinWireOp.toWireOp,
          FinGateOp.toGateOp, h.1, h.2]
  cases q with
  | queryWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · rw [ite_eq_left hw, ite_eq_left ((narrowNat_lt_iff M w).mpr hw), evalNarrowNat_of_lt hw]
      by_cases hop : op.inBounds M = true
      · congr 2; funext i; simp [hop, heqop op hop]
      · congr 2; funext i; simp [hop, hinb op]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  | queryOpen w r =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · simp [hw, evalNarrowNat_of_lt hw]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  | deliverWire w op =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap, hinb op]
    by_cases h : w < M ∧ op.inBounds M = true ∧ (!a.aborted) = true ∧
        (a.wires w).isNone = true ∧ ∀ i : Fin n, a.wireCmd w i = some op
    · rw [evalNarrowNat_of_lt h.1, heqop op h.2.1]
    · have hcnd : ¬ (evalNarrowNat (narrowNat M w) < M ∧ op.inBounds M = true ∧
          (!a.aborted) = true ∧ (a.wires (evalNarrowNat (narrowNat M w))).isNone = true ∧
          ∀ i : Fin n, a.wireCmd (evalNarrowNat (narrowNat M w)) i =
            some (unnarrowWireOp (FinWireOp.ofWireOp? M op))) := by
        rintro ⟨hw', hop', hab', hnone', hcmd'⟩
        have hw : w < M := (narrowNat_lt_iff M w).mp hw'
        have hnone : (a.wires w).isNone = true := by
          rwa [evalNarrowNat_of_lt hw] at hnone'
        have hcmd : ∀ i : Fin n, a.wireCmd w i = some op := fun i => by
          simpa [evalNarrowNat_of_lt hw, heqop op hop'] using hcmd' i
        exact h ⟨hw, hop', hab', hnone, hcmd⟩
      rw [ite_eq_right h, ite_eq_right hcnd]
  | deliverOpen w r =>
    dsimp only [narrowAuthBackQ, unnarrowBackQ, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · simp [hw, evalNarrowNat_of_lt hw]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  | abort => rfl

/-- Word-level `onInput` step of `fAuthGMWBounded n M` is uniform strict PPT. -/
theorem fAuthGMWBounded_onInput_isPPT (n M : ℕ) [NeZero n] :
    let codec := finiteWordCodec (BoundedAuthState n M)
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWPartyPort n) codec
        fun q => (fAuthGMWBounded n M).onInput q.1 q.2) := by
  intro codec
  let fn : (Fin n × BoundedAuthInput n M) × BoundedAuthState n M → List Bool × List Bool :=
    fun ((i, xi), b) =>
      let res := b.stepInput i (unnarrowInput xi)
      ((authGMWPartyPort n).reply res.1, codec.enc res.2)
  have hfn : ComputableInPolyTime fn
      (encProd (encProd (encFinite (Fin n)) (encFinite (BoundedAuthInput n M)))
        (encFinite (BoundedAuthState n M)))
      (encProd encBits encBits) := ComputableInPolyTime.of_finite _
  have hdecQ : ComputableInPolyTime
      (fun w : List Bool =>
        let q := (authGMWPartyPort n).queryDecoder.decode w
        (q.1, narrowAuthInput n M q.2))
      encBits (encProd (encFinite (Fin n)) (encFinite (BoundedAuthInput n M))) :=
    ((ComputableInPolyTime.of_finite id).comp
        (WordPort.computable_partyIndex (n := n) (authGMWInputPort n))).prod
      ((computable_narrowAuthInput n M).comp
        ((ComputableInPolyTime.snd _ _).comp
          (authGMWPartyPort n).queryDecoder.computableInPolyTime))
  have hcomp : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        fn ((let q := (authGMWPartyPort n).queryDecoder.decode p.1; (q.1, narrowAuthInput n M q.2)),
          codec.decode p.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    hfn.comp ((hdecQ.comp (ComputableInPolyTime.fst _ _)).prod
      ((computable_finiteWordCodec_decode (BoundedAuthState n M)).comp
        (ComputableInPolyTime.snd _ _)))
  refine hcomp.isPPTOn.congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep, fAuthGMWBounded, StateT.run, BoundedAuthState.stepInput,
    fn]
  rw [map_pure]
  simp only [ProbComp.eval_pure]
  conv_rhs => rw [onInput_unnarrow_eq (a := (codec.decode p.2).toAuthState) rfl]
  rfl

/-- Word-level `onBackdoor` step of `fAuthGMWBounded n M` is uniform strict PPT. -/
theorem fAuthGMWBounded_onBackdoor_isPPT (n M : ℕ) [NeZero n] :
    let codec := finiteWordCodec (BoundedAuthState n M)
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (authGMWBackPort n) codec (fAuthGMWBounded n M).onBackdoor) := by
  intro codec
  let fn : BoundedAuthBackQ n M × BoundedAuthState n M → List Bool × List Bool :=
    fun (qb, b) =>
      let res := b.stepBackdoor (unnarrowBackQ qb)
      ((authGMWBackPort n).reply res.1, codec.enc res.2)
  have hfn : ComputableInPolyTime fn
      (encProd (encFinite (BoundedAuthBackQ n M)) (encFinite (BoundedAuthState n M)))
      (encProd encBits encBits) := ComputableInPolyTime.of_finite _
  have hdecQ : ComputableInPolyTime
      (fun w : List Bool => narrowAuthBackQ n M ((authGMWBackPort n).queryDecoder.decode w))
      encBits (encFinite (BoundedAuthBackQ n M)) :=
    (computable_narrowAuthBackQ n M).comp (authGMWBackPort n).queryDecoder.computableInPolyTime
  have hcomp : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        fn (narrowAuthBackQ n M ((authGMWBackPort n).queryDecoder.decode p.1), codec.decode p.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    hfn.comp ((hdecQ.comp (ComputableInPolyTime.fst _ _)).prod
      ((computable_finiteWordCodec_decode (BoundedAuthState n M)).comp
        (ComputableInPolyTime.snd _ _)))
  refine hcomp.isPPTOn.congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep, fAuthGMWBounded, StateT.run,
    BoundedAuthState.stepBackdoor, fn]
  rw [map_pure]
  simp only [ProbComp.eval_pure]
  conv_rhs => rw [onBackdoor_unnarrow_eq (a := (codec.decode p.2).toAuthState) rfl]
  rfl

/-! ### Lowered word-step PPT certificates for `maliciousGMWAuthHybrid` -/

private theorem isOraclePPTOn_lowerWith_sendAuthCmds {n : ℕ} [NeZero n]
    (i : Fin n) (cmds : List (AuthGMWInput n)) :
    IsOraclePPTOn (Operation := Unit) (encProd (encPPTParam n) (encFinite (Fin n → Bool))) encUnit
      (fun x => ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n))
        x.1.replyBound (sendAuthCmds i cmds)) := by
  let enc := encProd (encPPTParam n) (encFinite (Fin n → Bool))
  have hlim : ComputableInPolyTime (fun x : PPTParam n × (Fin n → Bool) => x.1.replyBound)
      enc encUnary := by realize_ppt
  induction cmds with
  | nil => exact (authGMWPartyPort n).lowerWith_pure (ComputableInPolyTime.const ())
  | cons cmd rest ih =>
    exact (authGMWPartyPort n).lowerWith_queryThen hlim
      (ComputableInPolyTime.const (i, cmd)) ih

private theorem isOraclePPTOn_lowerWith_pollOpenList {n : ℕ} [NeZero n]
    (i : Fin n) (ws : List ℕ) :
    IsOraclePPTOn (Operation := Unit) (encProd (encPPTParam n) (encFinite (Fin n → Bool)))
      (encSilentOption (encSilentOption encBits))
      (fun x => ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n))
        x.1.replyBound (Option.map (sfeOutputEquiv (List Bool)) <$> pollOpenList i ws)) := by
  have _ : Finite AuthGMWOutput := finite_authGMWOutput
  let encOut := encSilentOption (encSilentOption encBits)
  let enc := encProd (encPPTParam n) (encFinite (Fin n → Bool))
  have hlim : ComputableInPolyTime (fun x : PPTParam n × (Fin n → Bool) => x.1.replyBound)
      enc encUnary := by realize_ppt
  induction ws with
  | nil =>
    refine ((authGMWPartyPort n).lowerWith_pure (lim := fun x => x.1.replyBound) (eb := encOut)
      (ComputableInPolyTime.const (some (some [])))).congr fun _ _ _ _ => ?_
    simp [pollOpenList, sfeOutputEquiv]
  | cons w rest ih =>
    have hstep : IsOraclePPTOn (Operation := Unit) enc encOut fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n)) x.1.replyBound
          (queryNet (i, .queryOpen w) >>= fun r =>
            (Option.map (sfeOutputEquiv (List Bool)) <$> pollOpenList i rest) >>= fun o =>
              pure (match r, o.map (sfeOutputEquiv (List Bool)).symm with
                | some (.opened b), some (.output bs) => some (some (b :: bs))
                | some .aborted, _ => some none
                | _, some .aborted => some none
                | _, _ => none)) := by
      refine (authGMWPartyPort n).lowerWith_queryBind hlim
        (ComputableInPolyTime.const (i, AuthGMWInput.queryOpen w)) fun r => ?_
      refine (authGMWPartyPort n).lowerWith_bind ih (ec := encOut) ?_
      let encInner := encProd (encProd enc encOut) (encSilentOption encBits)
      have hcomb : ComputableInPolyTime
          (fun p : (PPTParam n × (Fin n → Bool)) × Option (Option (List Bool)) =>
            match r, p.2.map (sfeOutputEquiv (List Bool)).symm with
            | some (.opened b), some (.output bs) => some (some (b :: bs))
            | some .aborted, _ => some none
            | _, some .aborted => some none
            | _, _ => none)
          (encProd enc encOut) encOut := by
        let hnilInner : ComputableInPolyTime
            (fun p : ((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool) =>
              p.2.elim (some none) (fun _ => none))
            encInner encOut :=
          ComputableInPolyTime.optionElimWithInput
            (ComputableInPolyTime.snd (encProd enc encOut) (encSilentOption encBits))
            (ComputableInPolyTime.const (encIn := encInner) (encOut := encOut) (some none))
            (ComputableInPolyTime.const (encIn := encProd encInner encBits)
              (encOut := encOut) none)
        let hnilInner' : ComputableInPolyTime
            (fun p : ((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool) =>
              (fun _ (o' : Option (List Bool)) => o'.elim (some none) (fun _ => none)) p.1 p.2)
            encInner encOut :=
          hnilInner
        let hnilBranch : ComputableInPolyTime
            (fun p : (PPTParam n × (Fin n → Bool)) × Option (Option (List Bool)) =>
              match p.2 with
              | some none => some none
              | _ => none)
            (encProd enc encOut) encOut :=
          (ComputableInPolyTime.optionElimWithInput
            (body := fun _ (o' : Option (List Bool)) => o'.elim (some none) (fun _ => none))
            (ComputableInPolyTime.snd enc encOut)
            (ComputableInPolyTime.const (encIn := encProd enc encOut) (encOut := encOut) none)
            hnilInner').of_enc_eq fun ⟨_, o⟩ => by
            rcases o with _ | (_ | bs) <;> rfl
        rcases r with _ | (_ | b | _)
        · exact hnilBranch.of_enc_eq fun ⟨_, o⟩ => by
            rcases o with _ | (_ | bs) <;> simp [sfeOutputEquiv]
        · exact hnilBranch.of_enc_eq fun ⟨_, o⟩ => by
            rcases o with _ | (_ | bs) <;> simp [sfeOutputEquiv]
        · let hsomeInner : ComputableInPolyTime
              (fun p : ((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                  Option (List Bool) =>
                (fun _ (o' : Option (List Bool)) =>
                  o'.elim (some none) (fun bs => some (some (b :: bs)))) p.1 p.2)
              encInner encOut :=
            ComputableInPolyTime.optionElimWithInput
              (body := fun _ (bs : List Bool) => some (some (b :: bs)))
              (ComputableInPolyTime.snd (encProd enc encOut) (encSilentOption encBits))
              (ComputableInPolyTime.const (encIn := encInner) (encOut := encOut) (some none))
              (by
                change ComputableInPolyTime
                  (fun x : (((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                      Option (List Bool)) × List Bool => some (some (b :: x.2)))
                  (encProd encInner encBits) encOut
                realize_ppt)
          exact (ComputableInPolyTime.optionElimWithInput
            (body := fun _ (o' : Option (List Bool)) =>
              o'.elim (some none) (fun bs => some (some (b :: bs))))
            (ComputableInPolyTime.snd enc encOut)
            (ComputableInPolyTime.const (encIn := encProd enc encOut) (encOut := encOut) none)
            hsomeInner).of_enc_eq fun ⟨_, o⟩ => by
            rcases o with _ | (_ | bs) <;> simp [sfeOutputEquiv]
        · exact ComputableInPolyTime.const (some none)
      exact (authGMWPartyPort n).lowerWith_pure (lim := fun p => p.1.1.replyBound) hcomb
    refine hstep.congr fun x _ _ _ => ?_
    refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    simp only [pollOpenList, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    refine congrArg
      (Bind.bind (ProbOracleComp.simulate
        ((WordInterface.net (authGMWPartyPort n)).lowerQuery x.1.replyBound)
        (ProbOracleComp.query (i, AuthGMWInput.queryOpen w))))
      (funext fun r => congrArg
        (Bind.bind (ProbOracleComp.simulate
          ((WordInterface.net (authGMWPartyPort n)).lowerQuery x.1.replyBound)
          (pollOpenList i rest)))
        (funext fun tail => ?_))
    rcases r with _ | (_ | b | _) <;> rcases tail with _ | (_ | bs) <;>
      simp [ProbOracleComp.simulate_pure, sfeOutputEquiv]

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
  let decSt := (finiteWordCodec (Fin n → Bool)).decode
  let encSt := (finiteWordCodec (Fin n → Bool)).enc
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      Finset (Fin n) × ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) :=
    fun x => (x.1.corrupted, iE.decodeQuery x.2.1.1 x.2.1.2)
  let encH := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hch : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      encH (encFinite iE.Channel) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hword : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.2)
      encH encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  let encQ := encFinite ((Fin n × SFEInput (BitString wIn)) ⊕ Unit)
  have hdecQ : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => iE.decodeQuery x.2.1.1 x.2.1.2)
      encH encQ :=
    (ComputableInPolyTime.finite_cases (tagEncoding := encFinite iE.Channel) (output := encQ)
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => match ch with
        | .inl () => Sum.inl ((sfePartyPort n wIn wOut).queryDecoder.decode x.2.1.2)
        | .inr () => Sum.inr ())
      hch fun ch => by
        rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
        · exact (ComputableInPolyTime.of_finite (encIn := (sfePartyPort n wIn wOut).query)
              (encOut := encQ) Sum.inl).comp
            ((sfePartyPort n wIn wOut).queryDecoder.computableInPolyTime.comp hword)
        · exact ComputableInPolyTime.const (Sum.inr ())).of_enc_eq fun x => by
        rcases hcx : x.2.1.1 with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  have hcor : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
      encH (encFinite (Finset (Fin n))) :=
    (by realize_ppt :
      ComputableInPolyTime (fun p : PPTParam n => p.corrupted) (encPPTParam n)
        (encFinite (Finset (Fin n)))).comp (ComputableInPolyTime.fst _ _)
  have htag : ComputableInPolyTime tag encH (encProd (encFinite (Finset (Fin n))) encQ) :=
    hcor.prod hdecQ
  refine (IsOraclePPTOn.finite_cases
    (branch := fun (p : Finset (Fin n) × ((Fin n × SFEInput (BitString wIn)) ⊕ Unit))
        (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
      (fun res => (iE.reply p.2 res.1, encSt res.2)) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound
          (((maliciousGMWAuthHybrid n wIn wOut C x.1.secParam p.1).handle p.2).run (decSt x.2.2)))
    htag fun p => ?_).congr fun x _ _ _ => rfl
  rcases p with ⟨Cset, q⟩
  let prep : PPTParam n × (iE.Channel × List Bool) × List Bool → PPTParam n × (Fin n → Bool) :=
    fun x => (x.1, decSt x.2.2)
  have hprep : ComputableInPolyTime prep
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd (encPPTParam n) (encFinite (Fin n → Bool))) := by
    have _ := computable_finiteWordCodec_decode (Fin n → Bool)
    realize_ppt [prep]
  suffices hres : IsOraclePPTOn (Operation := Unit)
      (encProd (encPPTParam n) (encFinite (Fin n → Bool))) (encProd encBits encBits)
      (fun p =>
        (fun res => (iE.reply q res.1, encSt res.2)) <$>
          ProbOracleComp.lowerWith iI p.1.replyBound
            (((maliciousGMWAuthHybrid n wIn wOut C p.1.secParam Cset).handle q).run p.2)) by
    exact hres.preprocess hprep
  rcases q with ⟨i, x⟩ | ⟨⟩
  · cases x with
    | input v =>
      have hnoop : IsOraclePPTOn (Operation := Unit)
          (encProd (encPPTParam n) (encFinite (Fin n → Bool))) (encProd encBits encBits)
          (fun p => ProbOracleComp.lowerWith iI p.1.replyBound
            (pure (iE.reply (.inl (i, .input v)) none, encSt p.2))) :=
        (authGMWPartyPort n).lowerWith_pure
          ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin n → Bool))
            (encOut := encProd encBits encBits)
            fun st : Fin n → Bool => (iE.reply (.inl (i, .input v)) none, encSt st)).comp
            (ComputableInPolyTime.snd _ _))
      have hsend : IsOraclePPTOn (Operation := Unit)
          (encProd (encPPTParam n) (encFinite (Fin n → Bool))) (encProd encBits encBits)
          (fun p => ProbOracleComp.lowerWith iI p.1.replyBound
            (do sendAuthCmds i (gmwPartyCmds n wIn wOut C i v)
                pure (iE.reply (.inl (i, .input v)) none, encSt (Function.update p.2 i true)))) :=
        (authGMWPartyPort n).lowerWith_bind
          (isOraclePPTOn_lowerWith_sendAuthCmds i (gmwPartyCmds n wIn wOut C i v))
          ((authGMWPartyPort n).lowerWith_pure
            ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin n → Bool))
              (encOut := encProd encBits encBits)
              (fun st : Fin n → Bool =>
                (iE.reply (.inl (i, .input v)) none, encSt (Function.update st i true)))).comp
              ((ComputableInPolyTime.snd (encPPTParam n) (encFinite (Fin n → Bool))).comp
                (ComputableInPolyTime.fst _ _))))
      refine ((authGMWPartyPort n).lowerWith_cond
        ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin n → Bool)) (encOut := encBool)
          fun st : Fin n → Bool => st i).comp (ComputableInPolyTime.snd _ _))
        hnoop hsend).congr fun p _ _ _ => ?_
      refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
      dsimp only [maliciousGMWAuthHybrid, StateT.run, Function.comp_apply]
      by_cases hst : p.2 i = true
      · simp only [hst]
        rfl
      · simp only [hst, ↓reduceIte, Bool.false_eq_true]
        rw [ProbOracleComp.lowerWith_bind]
        conv_rhs => erw [ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp, bind_assoc]
        congr 1
    | query =>
      have hpoll := isOraclePPTOn_lowerWith_pollOpenList i (gmwPartyOpenWires n wIn wOut C i)
      let outWord : Option (Option (List Bool)) → Option (SFEOutput (BitString wOut)) :=
        fun res? =>
          match res?.map (sfeOutputEquiv (List Bool)).symm with
          | some (.output (_ :: bs)) => some (.output fun j : Fin wOut => bs.getD j.val false)
          | some .aborted => some .aborted
          | _ => none
      have houtWord : ComputableInPolyTime
          (fun z : (PPTParam n × (Fin n → Bool)) × Option (Option (List Bool)) =>
            (iE.reply (.inl (i, .query)) (outWord z.2), encSt z.1.2))
          (encProd (encProd (encPPTParam n) (encFinite (Fin n → Bool)))
            (encSilentOption (encSilentOption encBits)))
          (encProd encBits encBits) := by
        have hp1 : ComputableInPolyTime
            (fun z : (PPTParam n × (Fin n → Bool)) × Option (Option (List Bool)) => encSt z.1.2)
            (encProd (encProd (encPPTParam n) (encFinite (Fin n → Bool)))
              (encSilentOption (encSilentOption encBits))) encBits :=
          (ComputableInPolyTime.of_finite (encIn := encFinite (Fin n → Bool)) (encOut := encBits)
            encSt).comp
            ((ComputableInPolyTime.snd (encPPTParam n) (encFinite (Fin n → Bool))).comp
              (ComputableInPolyTime.fst _ _))
        let encZ := encProd (encProd (encPPTParam n) (encFinite (Fin n → Bool)))
          (encSilentOption (encSilentOption encBits))
        let encZ' := encProd encZ (encSilentOption encBits)
        let hnone : List Bool := iE.reply (.inl (i, .query)) none
        let habort : List Bool := iE.reply (.inl (i, .query)) (some .aborted)
        have hbits : ComputableInPolyTime
            (fun x : (((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool)) × List Bool =>
              iE.reply (.inl (i, .query))
                (some (.output fun j : Fin wOut => x.2.tail.getD j.val false)))
            (encProd encZ' encBits) encBits := by
          let bitOut : List Bool → List Bool := fun bs =>
            iE.reply (.inl (i, .query)) (some (.output fun j : Fin wOut => bs.getD j.val false))
          have hdec : ComputableInPolyTime
              (fun bs : List Bool => (bitStringDecoder wOut).decode bs) encBits
              (encBitString wOut) := (bitStringDecoder wOut).computableInPolyTime
          have hpad : ComputableInPolyTime bitOut encBits encBits := by
            have : bitOut = fun bs => (sfePartyPort n wIn wOut).reply
                (some (.output ((bitStringDecoder wOut).decode bs))) :=
              funext fun bs => by
                dsimp only [bitOut]
                congr 3
                funext j
                rw [bitStringDecoder_decode_eq]
            rw [this]
            change ComputableInPolyTime
              (fun bs => (sfePartyPort n wIn wOut).reply
                (some (.output ((bitStringDecoder wOut).decode bs))))
              encBits encBits
            realize_ppt
          exact hpad.comp (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.snd _ _))
        have hite : ComputableInPolyTime
            (fun x : (((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool)) × List Bool =>
              if decide x.2.isEmpty then hnone else
                iE.reply (.inl (i, .query))
                  (some (.output fun j : Fin wOut => x.2.tail.getD j.val false)))
            (encProd encZ' encBits) encBits :=
          ComputableInPolyTime.ite_decide
            (by realize_ppt :
              ComputableInPolyTime
                (fun x : (((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                    Option (List Bool)) × List Bool => decide x.2.isEmpty)
                (encProd encZ' encBits) encBool)
            (ComputableInPolyTime.const (encIn := encProd encZ' encBits) (encOut := encBits) hnone)
            hbits
        have hinner : ComputableInPolyTime
            (fun y : ((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool) =>
              y.2.elim habort fun bs =>
                if decide bs.isEmpty then hnone else
                  iE.reply (.inl (i, .query))
                    (some (.output fun j : Fin wOut => bs.tail.getD j.val false)))
            encZ' encBits :=
          ComputableInPolyTime.optionElimWithInput
            (body := fun _ (bs : List Bool) =>
              if decide bs.isEmpty then hnone else
                iE.reply (.inl (i, .query))
                  (some (.output fun j : Fin wOut => bs.tail.getD j.val false)))
            (ComputableInPolyTime.snd encZ (encSilentOption encBits))
            (ComputableInPolyTime.const (encIn := encZ') (encOut := encBits) habort)
            hite
        have hinner' : ComputableInPolyTime
            (fun y : ((PPTParam n × (Fin n → Bool)) × Option (Option (List Bool))) ×
                Option (List Bool) =>
              (fun _ (o' : Option (List Bool)) =>
                o'.elim habort fun bs =>
                  if decide bs.isEmpty then hnone else
                    iE.reply (.inl (i, .query))
                      (some (.output fun j : Fin wOut => bs.tail.getD j.val false))) y.1 y.2)
            encZ' encBits :=
          hinner
        have hout : ComputableInPolyTime
            (fun z : (PPTParam n × (Fin n → Bool)) × Option (Option (List Bool)) =>
              iE.reply (.inl (i, .query)) (outWord z.2))
            encZ encBits :=
          (ComputableInPolyTime.optionElimWithInput
            (body := fun _ (o' : Option (List Bool)) =>
              o'.elim habort fun bs =>
                if decide bs.isEmpty then hnone else
                  iE.reply (.inl (i, .query))
                    (some (.output fun j : Fin wOut => bs.tail.getD j.val false)))
            (ComputableInPolyTime.snd (encProd (encPPTParam n) (encFinite (Fin n → Bool)))
              (encSilentOption (encSilentOption encBits)))
            (ComputableInPolyTime.const (encIn := encZ) (encOut := encBits) hnone)
            hinner').of_enc_eq fun ⟨_, o⟩ => by
            rcases o with _ | (_ | (_ | _)) <;> simp [outWord, sfeOutputEquiv, hnone, habort]
        exact hout.prod hp1
      refine ((authGMWPartyPort n).lowerWith_bind
        (k := fun p res? => pure (iE.reply (.inl (i, .query)) (outWord res?), encSt p.2))
        hpoll
        ((authGMWPartyPort n).lowerWith_pure (lim := fun z => z.1.1.replyBound) houtWord)).congr
        fun p _ _ _ => ?_
      refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
      dsimp only [maliciousGMWAuthHybrid, StateT.run, outWord]
      conv_lhs => rw [map_eq_bind_pure_comp, bind_assoc, ProbOracleComp.lowerWith_bind]
      conv_rhs => erw [ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp, bind_assoc]
      congr 1
      funext res?
      have hpb (a : Option (SFEOutput (BitString wOut)) × (Fin n → Bool))
          (f : Option (SFEOutput (BitString wOut)) × (Fin n → Bool) → List Bool × List Bool) :
          (pure a >>= pure ∘ f : FunctionOracleComp Unit (List Bool × List Bool)) = pure (f a) :=
        pure_bind a (pure ∘ f)
      dsimp only [Function.comp_apply]
      rw [pure_bind, ProbOracleComp.lowerWith_pure, ProbOracleComp.lowerWith_pure]
      erw [hpb]
      rcases res? with _ | (_ | (_ | _)) <;>
        (simp only [sfeOutputEquiv, Option.map_none, Option.map_some, Equiv.symm_apply_apply]; rfl)
  · refine ((authGMWPartyPort n).lowerWith_pure (lim := fun p => p.1.replyBound)
      ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin n → Bool))
        (encOut := encProd encBits encBits)
        (fun st : Fin n → Bool => (iE.reply (.inr ()) (), encSt st))).comp
        (ComputableInPolyTime.snd _ _))).congr fun p _ _ _ => rfl

/-! ### Lowered word-step PPT certificate for `maliciousGMWAuthSim` -/

/-- Factored transition of `maliciousGMWAuthSim n wIn wOut C` indexed by `Cset` and the finite
query projection `GMWRealQTag n wIn (gmwCapVal n wIn wOut C)`. -/
private def simHandleOfTag (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (qt : GMWRealQTag n wIn (gmwCapVal n wIn wOut C))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)) :=
  let M := gmwCapVal n wIn wOut C
  if Cset = Finset.univ then
    match qt with
    | .inl _ => pure (.inl none, b)
    | .inr (.inl ()) => pure (.inr (.inl ()), b)
    | .inr (.inr (.inl (i, xi))) =>
      let (rep, a') := b.toAuthState.onInput i (unnarrowInput xi)
      pure (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a')
    | .inr (.inr (.inr qb)) =>
      let (rep, a') := b.toAuthState.onBackdoor (unnarrowBackQ qb)
      pure (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a')
  else
    match qt with
    | .inl _ => pure (.inl none, b)
    | .inr (.inl ()) => pure (.inr (.inl ()), b)
    | .inr (.inr (.inl (i, xi))) =>
      if i ∈ Cset then do
        let st ← gmwPollSFEStatus
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        match xi with
        | .queryOpen w => do
          let rep ← gmwSimCorruptOpenReply C a₁ i (evalNarrowNat w)
          return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
        | _ =>
          let (rep, a₂) := a₁.onInput i (unnarrowInput xi)
          return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
      else
        pure (.inr (.inr (.inl none)), b)
    | .inr (.inr (.inr qb)) => do
      let st ← gmwPollSFEStatus
      let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
      match qb with
      | .abort => do
        let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
          (.inr .abort)
        return (.inr (.inr (.inr .ack)),
          BoundedAuthState.ofAuthState M { a₁ with aborted := true })
      | .deliverOpen w r =>
        let (_, a₂) := a₁.onBackdoor (.deliverOpen (evalNarrowNat w) r)
        let sync : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
          if a₂.opened (evalNarrowNat w) r && !a₁.opened (evalNarrowNat w) r then do
            gmwSimFlushCorrupt Cset a₁
            if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
              let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                (.inr (.deliver r))
              pure ()
            else pure ()
          else pure ()
        do
          sync
          return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
      | _ =>
        let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ qb)
        return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)

/-- `maliciousGMWAuthSim`'s transition agrees identically with `simHandleOfTag` at `narrowRealQ`.
-/
private theorem maliciousGMWAuthSim_handle_eq_simHandleOfTag (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn) (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b =
      simHandleOfTag n wIn wOut C Cset (narrowRealQ n wIn (gmwCapVal n wIn wOut C) q) b := by
  let M := gmwCapVal n wIn wOut C
  have hsync_cap : ∀ st : SFEStatus n,
      (gmwSimSyncHonest C Cset st.submitted b.toAuthState).cap = M := fun _ => rfl
  have hopen : ∀ (a : AuthGMWState n) (i : Fin n) (w : ℕ), a.cap = M →
      gmwSimCorruptOpenReply (wIn := wIn) (wOut := wOut) C a i w =
        gmwSimCorruptOpenReply C a i (evalNarrowNat (narrowNat M w)) := fun a i w hcap => by
    dsimp only [gmwSimCorruptOpenReply]
    rw [hcap]
    by_cases hw : w < M
    · simp [hw, evalNarrowNat_of_lt hw]
    · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
  dsimp only [maliciousGMWAuthSim, simHandleOfTag, StateT.run]
  split_ifs with huniv
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · rfl
    · rfl
    · dsimp only [narrowRealQ]
      rw [onInput_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
    · dsimp only [narrowRealQ]
      rw [onBackdoor_unnarrow_eq (a := b.toAuthState) rfl]
      rfl
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · rfl
    · rfl
    · dsimp only [narrowRealQ]
      split_ifs with hi
      · cases x with
        | queryOpen w =>
          congr 1; funext st
          simp only [hopen (gmwSimSyncHonest C Cset st.submitted b.toAuthState) i w (hsync_cap st)]
          rfl
        | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
          congr 1; funext st
          dsimp only
          rw [← onInput_unnarrow_eq (hsync_cap st)]
          rfl
      · rfl
    · dsimp only [narrowRealQ]
      congr 1; funext st
      cases bq with
      | abort => rfl
      | deliverOpen w r =>
        dsimp only [narrowAuthBackQ]
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        have hstep : a₁.onBackdoor (.deliverOpen w r) =
            a₁.onBackdoor (.deliverOpen (evalNarrowNat (narrowNat M w)) r) := by
          dsimp only [AuthGMWState.onBackdoor]
          rw [hsync_cap st]
          by_cases hw : w < M
          · simp [hw, evalNarrowNat_of_lt hw]
          · simp [hw, (narrowNat_lt_iff M w).not.mpr hw]
        have hop1 : a₁.opened w r = a₁.opened (evalNarrowNat (narrowNat M w)) r := by
          dsimp only [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState]
          by_cases hw : w < M
          · simp [evalNarrowNat_of_lt hw]
          · simp [hw, narrowNat, evalNarrowNat, M]
        have hop2 : (a₁.onBackdoor (.deliverOpen w r)).2.opened w r =
            (a₁.onBackdoor (.deliverOpen (evalNarrowNat (narrowNat M w)) r)).2.opened
              (evalNarrowNat (narrowNat M w)) r := by
          rw [hstep]
          dsimp only [AuthGMWState.onBackdoor]
          rw [hsync_cap st]
          by_cases hw : w < M
          · simp [hw, evalNarrowNat_of_lt hw]
          · have hw' : ¬ evalNarrowNat (narrowNat M w) < M := (narrowNat_lt_iff M w).not.mpr hw
            simp [hw', hop1]
        rw [hop1, hop2, hstep]
      | queryWire _ _ | queryOpen _ _ | deliverWire _ _ =>
        dsimp only
        rw [← onBackdoor_unnarrow_eq (hsync_cap st)]
        rfl

private theorem isOraclePPTOn_lowerWith_gmwPollSFEStatus {n wIn wOut : ℕ} [NeZero n]
    {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ} (hlim : ComputableInPolyTime lim ea encUnary) :
    let idealPort := gmwAuthIdealNetPort n wIn wOut
    IsOraclePPTOn (Operation := Unit) ea (encFinite (SFEStatus n))
      (fun a => ProbOracleComp.lowerWith (WordInterface.net idealPort) (lim a)
        gmwPollSFEStatus) := by
  intro idealPort
  have _ : Finite (GMWAuthIdealR n wOut) := finite_gmwAuthIdealR n wOut
  refine (idealPort.lowerWith_queryBind hlim (ComputableInPolyTime.const (.inr .query))
    fun r => ?_).congr fun _ _ _ _ => rfl
  rcases r with _ | (st | _)
  · exact idealPort.lowerWith_pure (ComputableInPolyTime.const _)
  · exact idealPort.lowerWith_pure (ComputableInPolyTime.const st)
  · exact idealPort.lowerWith_pure (ComputableInPolyTime.const _)

private theorem isOraclePPTOn_lowerWith_flushAux {n wIn wOut M : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (L : List (Fin n)) :
    let idealPort := gmwAuthIdealNetPort n wIn wOut
    let _ := finite_boundedAuthState n M
    let _ := finite_sfeStatus n
    IsOraclePPTOn (Operation := Unit)
      (encProd (encPPTParam n)
        (encProd (encFinite (BoundedAuthState n M)) (encFinite (SFEStatus n))))
      encUnit
      (fun x => ProbOracleComp.lowerWith (WordInterface.net idealPort) x.1.replyBound
        (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset
          (gmwSimSyncHonest C Cset x.2.2.submitted x.2.1.toAuthState) L)) := by
  intro idealPort _ _
  have _ : Finite (GMWAuthIdealR n wOut) := finite_gmwAuthIdealR n wOut
  let enc := encProd (encPPTParam n)
    (encProd (encFinite (BoundedAuthState n M)) (encFinite (SFEStatus n)))
  have hlim : ComputableInPolyTime
      (fun x : PPTParam n × (BoundedAuthState n M × SFEStatus n) => x.1.replyBound)
      enc encUnary := by realize_ppt
  induction L with
  | nil => exact idealPort.lowerWith_pure (ComputableInPolyTime.const ())
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs with hc
    · have hq : ComputableInPolyTime
          (fun x : PPTParam n × (BoundedAuthState n M × SFEStatus n) =>
            (.inl (c, .input (fun k =>
              ((gmwSimSyncHonest C Cset x.2.2.submitted x.2.1.toAuthState).inputVal
                (gmwInputWire n wIn c k) c).getD false)) : GMWAuthIdealQ n wIn))
          enc idealPort.query :=
        (ComputableInPolyTime.of_finite (encOut := idealPort.query)
          (fun p : BoundedAuthState n M × SFEStatus n =>
            .inl (c, .input (fun k =>
              ((gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState).inputVal
                (gmwInputWire n wIn c k) c).getD false)))).comp
          (ComputableInPolyTime.snd _ _)
      exact idealPort.lowerWith_queryThen hlim hq ih
    · exact ih

private theorem maliciousGMWAuthSim_handle_corruptInput_isOraclePPT {n wIn wOut : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (i : Fin n) (xi : BoundedAuthInput n (gmwCapVal n wIn wOut C)) :
    let M := gmwCapVal n wIn wOut C
    let iI := WordInterface.net (gmwAuthIdealNetPort n wIn wOut)
    let realPort := gmwAuthRealNetPort n wIn wOut
    let encS := encFinite (BoundedAuthState n M)
    let codec' := finiteWordCodec (BoundedAuthState n M)
    let encY := encProd (encPPTParam n) (encProd encS (encFinite (SFEStatus n)))
    let retWord : GMWAuthRealR n wOut × BoundedAuthState n M → List Bool × List Bool :=
      fun res => (realPort.reply res.1, codec'.enc res.2)
    IsOraclePPTOn (Operation := Unit) encY (encProd encBits encBits)
      (fun y => ProbOracleComp.lowerWith iI y.1.replyBound (retWord <$>
        let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
        match xi with
        | .queryOpen w => do
          let rep ← gmwSimCorruptOpenReply C a₁ i (evalNarrowNat w)
          return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
        | _ =>
          let (rep, a₂) := a₁.onInput i (unnarrowInput xi)
          return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂))) := by
  intro M iI realPort encS codec' encY retWord
  let idealPort := gmwAuthIdealNetPort n wIn wOut
  let hpureY (g : BoundedAuthState n M × SFEStatus n →
      GMWAuthRealR n wOut × BoundedAuthState n M) :
      IsOraclePPTOn (Operation := Unit) encY (encProd encBits encBits)
        (fun y => ProbOracleComp.lowerWith iI y.1.replyBound (retWord <$> pure (g y.2))) :=
    idealPort.lowerWith_pure ((ComputableInPolyTime.of_finite
      (fun p => retWord (g p))).comp (ComputableInPolyTime.snd _ _))
  cases xi with
  | queryOpen w =>
    let nw := evalNarrowNat w
    by_cases hcapW : nw < M
    · by_cases hzb : nw = gmwZeroBarrier n wIn
      · exact (hpureY fun p =>
          let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
          let rep := if a₁.opened nw i then some (.opened false)
            else if a₁.aborted then some .aborted else none
          (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)).congr
          fun y _ _ _ => by
            refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
            dsimp only [gmwSimCorruptOpenReply, nw]
            rw [show (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).cap = M from rfl]
            have hcapW' : evalNarrowNat w < M := hcapW
            have hzb' : evalNarrowNat w = gmwZeroBarrier n wIn := hzb
            by_cases h1 : (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).opened
                (evalNarrowNat w) i = true
            · have hzbCap : gmwZeroBarrier n wIn < M := hzb ▸ hcapW
              have h1zb : (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).opened
                  (gmwZeroBarrier n wIn) i = true := hzb' ▸ h1
              simp only [hzb', hzbCap, h1zb, and_self, ↓reduceIte]
              rfl
            · by_cases hab :
                  (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).aborted = true
              · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                rfl
              · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                rfl
      · by_cases hout : gmwOutBase n wIn C ≤ nw ∧ nw < M
        · have hcond : ComputableInPolyTime
              (fun y : PPTParam n × BoundedAuthState n M × SFEStatus n =>
                (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).opened nw i)
              encY encBool :=
            (ComputableInPolyTime.of_finite (encIn := encProd encS (encFinite (SFEStatus n)))
              (encOut := encBool)
              fun p : BoundedAuthState n M × SFEStatus n =>
                (gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState).opened nw i).comp
              (ComputableInPolyTime.snd _ _)
          have hlimY : ComputableInPolyTime
              (fun y : PPTParam n × BoundedAuthState n M × SFEStatus n => y.1.replyBound)
              encY encUnary := by realize_ppt
          have hquery := idealPort.lowerWith_queryBind hlimY
            (ComputableInPolyTime.const (.inl (i, .query))) fun r =>
            hpureY fun p =>
              let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
              let j := (finProdFinEquiv.symm (⟨nw - gmwOutBase n wIn C,
                by simp only [M, gmwCapVal_eq] at hout; omega⟩ : Fin (n * wOut))).2
              let rep := match r with
                | .inl (some (.output out)) => some (.opened (out j))
                | _ => (a₁.wires nw).map .opened
              (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
          have hno := hpureY fun p =>
            let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
            let rep := if a₁.aborted then some .aborted else none
            (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
          exact (idealPort.lowerWith_cond hcond hquery hno).congr fun y _ _ _ => by
            refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
            dsimp only [gmwSimCorruptOpenReply, nw]
            rw [show (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).cap = M from rfl]
            have hcapW' : evalNarrowNat w < M := hcapW
            have hzb' : evalNarrowNat w ≠ gmwZeroBarrier n wIn := hzb
            have hout' : gmwOutBase n wIn C ≤ evalNarrowNat w ∧
                evalNarrowNat w < gmwCapVal n wIn wOut C := hout
            by_cases h1 :
                (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).opened
                  (evalNarrowNat w) i = true
            · simp only [hcapW', h1, and_self, ↓reduceIte, hzb', hout'.1, hout'.2, ↓reduceDIte]
              rw [ProbOracleComp.lowerWith_bind]
              conv_rhs =>
                rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc, ProbOracleComp.lowerWith_bind]
              congr 1
              funext r
              simp only [map_pure]
              rcases r with (_ | ⟨_ | out⟩) | _ <;> rfl
            · by_cases hab :
                  (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).aborted = true
              · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                rfl
              · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                rfl
        · exact (hpureY fun p =>
            let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
            let rep := if a₁.opened nw i then (a₁.wires nw).map .opened
              else if a₁.aborted then some .aborted else none
            (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)).congr
            fun y _ _ _ => by
              refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
              dsimp only [gmwSimCorruptOpenReply, nw]
              rw [show (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).cap = M from rfl]
              have hcapW' : evalNarrowNat w < M := hcapW
              have hzb' : evalNarrowNat w ≠ gmwZeroBarrier n wIn := hzb
              have hout' : ¬ (gmwOutBase n wIn C ≤ evalNarrowNat w ∧
                  evalNarrowNat w < gmwCapVal n wIn wOut C) := hout
              by_cases h1 :
                  (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).opened
                    (evalNarrowNat w) i = true
              · simp only [hcapW', h1, and_self, ↓reduceIte, hzb', hout', ↓reduceDIte]
                rfl
              · by_cases hab :
                    (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).aborted = true
                · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                  rfl
                · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, hab]
                  rfl
    · exact (hpureY fun p =>
        let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
        let rep := if a₁.aborted then some .aborted else none
        (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)).congr
        fun y _ _ _ => by
          refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
          dsimp only [gmwSimCorruptOpenReply, nw]
          rw [show (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).cap = M from rfl]
          have hcapW' : ¬ evalNarrowNat w < M := hcapW
          by_cases hab : (gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState).aborted = true
          · simp only [hcapW', false_and, ↓reduceIte, hab]
            rfl
          · simp only [hcapW', false_and, ↓reduceIte, hab]
            rfl
  | commitInput w o b =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onInput i (unnarrowInput (.commitInput w o b))
      (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
  | gate w op =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onInput i (unnarrowInput (.gate w op))
      (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
  | openTo w r =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onInput i (unnarrowInput (.openTo w r))
      (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
  | queryWire w =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onInput i (unnarrowInput (.queryWire w))
      (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)

private theorem maliciousGMWAuthSim_handle_backdoor_isOraclePPT {n wIn wOut : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (qb : BoundedAuthBackQ n (gmwCapVal n wIn wOut C)) :
    let M := gmwCapVal n wIn wOut C
    let iI := WordInterface.net (gmwAuthIdealNetPort n wIn wOut)
    let realPort := gmwAuthRealNetPort n wIn wOut
    let encS := encFinite (BoundedAuthState n M)
    let codec' := finiteWordCodec (BoundedAuthState n M)
    let encY := encProd (encPPTParam n) (encProd encS (encFinite (SFEStatus n)))
    let retWord : GMWAuthRealR n wOut × BoundedAuthState n M → List Bool × List Bool :=
      fun res => (realPort.reply res.1, codec'.enc res.2)
    IsOraclePPTOn (Operation := Unit) encY (encProd encBits encBits)
      (fun y => ProbOracleComp.lowerWith iI y.1.replyBound (retWord <$>
        let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
        match qb with
        | .abort => do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr .abort)
          return (.inr (.inr (.inr .ack)),
            BoundedAuthState.ofAuthState M { a₁ with aborted := true })
        | .deliverOpen w r =>
          let (_, a₂) := a₁.onBackdoor (.deliverOpen (evalNarrowNat w) r)
          let sync : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
            if a₂.opened (evalNarrowNat w) r && !a₁.opened (evalNarrowNat w) r then do
              gmwSimFlushCorrupt Cset a₁
              if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
                let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                  (.inr (.deliver r))
                pure ()
              else pure ()
            else pure ()
          do
            sync
            return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
        | _ =>
          let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ qb)
          return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂))) := by
  intro M iI realPort encS codec' encY retWord
  let idealPort := gmwAuthIdealNetPort n wIn wOut
  let hpureY (g : BoundedAuthState n M × SFEStatus n →
      GMWAuthRealR n wOut × BoundedAuthState n M) :
      IsOraclePPTOn (Operation := Unit) encY (encProd encBits encBits)
        (fun y => ProbOracleComp.lowerWith iI y.1.replyBound (retWord <$> pure (g y.2))) :=
    idealPort.lowerWith_pure ((ComputableInPolyTime.of_finite
      (fun p => retWord (g p))).comp (ComputableInPolyTime.snd _ _))
  have hlimY : ComputableInPolyTime
      (fun y : PPTParam n × (BoundedAuthState n M × SFEStatus n) => y.1.replyBound)
      encY encUnary := by realize_ppt
  cases qb with
  | abort =>
    exact (idealPort.lowerWith_queryThen hlimY (ComputableInPolyTime.const (.inr .abort))
      (hpureY fun p =>
        let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
        (.inr (.inr (.inr .ack)),
          BoundedAuthState.ofAuthState M { a₁ with aborted := true }))).congr
      fun y _ _ _ => by
        refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
        rw [ProbOracleComp.lowerWith_bind]
        conv_rhs => rw [map_eq_bind_pure_comp, bind_assoc, ProbOracleComp.lowerWith_bind]
        congr 1
  | deliverOpen w r =>
    let nw := evalNarrowNat w
    have hflp : ComputableInPolyTime
        (fun y : PPTParam n × (BoundedAuthState n M × SFEStatus n) =>
          let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
          let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
          a₂.opened nw r && !a₁.opened nw r)
        encY encBool :=
      (ComputableInPolyTime.of_finite (encIn := encProd encS (encFinite (SFEStatus n)))
        (encOut := encBool)
        fun p : BoundedAuthState n M × SFEStatus n =>
          let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
          let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
          a₂.opened nw r && !a₁.opened nw r).comp (ComputableInPolyTime.snd _ _)
    have hall : ComputableInPolyTime
        (fun y : PPTParam n × (BoundedAuthState n M × SFEStatus n) =>
          let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
          let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
          decide (r ∈ Cset) || (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r))
        encY encBool :=
      (ComputableInPolyTime.of_finite (encIn := encProd encS (encFinite (SFEStatus n)))
        (encOut := encBool)
        fun p : BoundedAuthState n M × SFEStatus n =>
          let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
          let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
          decide (r ∈ Cset) || (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r)).comp
        (ComputableInPolyTime.snd _ _)
    have hdel : IsOraclePPTOn (Operation := Unit) encY encUnit
        (fun y => ProbOracleComp.lowerWith iI y.1.replyBound
          (let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
           let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
           if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then
             queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
               (.inr (.deliver r)) >>= fun _ => pure ()
           else pure ())) :=
      (idealPort.lowerWith_cond hall
        (idealPort.lowerWith_queryThen hlimY (ComputableInPolyTime.const (.inr (.deliver r)))
          (idealPort.lowerWith_pure (ComputableInPolyTime.const ())))
        (idealPort.lowerWith_pure (ComputableInPolyTime.const ()))).congr fun y _ _ _ => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        split_ifs <;> rfl
    have hsync : IsOraclePPTOn (Operation := Unit) encY encUnit
        (fun y => ProbOracleComp.lowerWith iI y.1.replyBound
          (let a₁ := gmwSimSyncHonest C Cset y.2.2.submitted y.2.1.toAuthState
           let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
           if a₂.opened nw r && !a₁.opened nw r then do
             gmwSimFlushCorrupt Cset a₁
             if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
               let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                 (.inr (.deliver r))
               pure ()
             else pure ()
           else pure ())) :=
      idealPort.lowerWith_cond hflp
        (idealPort.lowerWith_bind (isOraclePPTOn_lowerWith_flushAux C Cset (List.finRange n))
          (hdel.preprocess (ComputableInPolyTime.fst _ _)))
        (idealPort.lowerWith_pure (ComputableInPolyTime.const ()))
    refine (idealPort.lowerWith_bind hsync
      ((hpureY fun p =>
        let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
        let a₂ := (a₁.onBackdoor (.deliverOpen nw r)).2
        (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)).preprocess
        (ComputableInPolyTime.fst _ _))).congr fun y _ _ _ => by
      refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
      dsimp only [nw]
      rw [ProbOracleComp.lowerWith_bind]
      conv_rhs => rw [map_eq_bind_pure_comp, bind_assoc, ProbOracleComp.lowerWith_bind]
  | queryWire w r =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ (.queryWire w r))
      (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
  | queryOpen w r =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ (.queryOpen w r))
      (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
  | deliverWire w op =>
    exact hpureY fun p =>
      let a₁ := gmwSimSyncHonest C Cset p.2.submitted p.1.toAuthState
      let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ (.deliverWire w op))
      (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)

private theorem runWith_lowerWith_map_bind {α β : Type} {ι : Type} {I : ι → Type}
    (iI : WordInterface I) {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool)) (lim : ℕ)
    (m : ProbOracleComp I α) (f : β → List Bool × List Bool)
    (g : α → ProbOracleComp I β) (k : α → ProbOracleComp I (List Bool × List Bool))
    (hfg : ∀ x, f <$> g x = k x) (sO : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI lim (m >>= k)) sO =
      ProbOracleComp.runWith oracle
        (f <$> ProbOracleComp.lowerWith iI lim (m >>= g)) sO := by
  refine congrArg (fun p => ProbOracleComp.runWith oracle p sO) ?_
  rw [ProbOracleComp.lowerWith_bind]
  conv_rhs => erw [map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind, bind_assoc]
  congr 1
  funext st
  rw [← hfg st, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, map_eq_bind_pure_comp]
  conv_rhs => rw [ProbOracleComp.lowerWith]

/-- Lowered word-level handler step of `maliciousGMWAuthSim` is uniform strict oracle PPT. -/
theorem maliciousGMWAuthSim_handle_isOraclePPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    let M := gmwCapVal n wIn wOut C
    let codec := fun (_ : ℕ) (_ : Finset (Fin n)) => finiteWordCodec (BoundedAuthState n M)
    let iI := WordInterface.net (gmwAuthIdealNetPort n wIn wOut)
    let iE := WordInterface.net (gmwAuthRealNetPort n wIn wOut)
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (maliciousGMWAuthSim n wIn wOut C) iI iE codec x.1 x.2.1 x.2.2) := by
  intro M codec iI iE
  let idealPort := gmwAuthIdealNetPort n wIn wOut
  let realPort := gmwAuthRealNetPort n wIn wOut
  let encS := encFinite (BoundedAuthState n M)
  let tag : PPTParam n × (iE.Channel × List Bool) × List Bool →
      Finset (Fin n) × GMWRealQTag n wIn M :=
    fun x => (x.1.corrupted, narrowRealQ n wIn M (realPort.queryDecoder.decode x.2.1.2))
  have hcor : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encFinite (Finset (Fin n))) :=
    (by realize_ppt :
      ComputableInPolyTime (fun p : PPTParam n => p.corrupted) (encPPTParam n)
        (encFinite (Finset (Fin n)))).comp (ComputableInPolyTime.fst _ _)
  have hdecQ : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        narrowRealQ n wIn M (realPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encFinite (GMWRealQTag n wIn M)) :=
    (computable_narrowRealQ n wIn wOut M).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have htag : ComputableInPolyTime tag
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd (encFinite (Finset (Fin n))) (encFinite (GMWRealQTag n wIn M))) :=
    hcor.prod hdecQ
  let codec' := finiteWordCodec (BoundedAuthState n M)
  refine (IsOraclePPTOn.finite_cases
    (branch := fun (p : Finset (Fin n) × GMWRealQTag n wIn M)
        (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
      (fun res => (realPort.reply res.1, codec'.enc res.2)) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound
          (simHandleOfTag n wIn wOut C p.1 p.2 (codec'.decode x.2.2)))
    htag fun p => ?_).congr fun x _ _ _ => by
    dsimp only [tag, codec', codec]
    rw [← maliciousGMWAuthSim_handle_eq_simHandleOfTag]
    rfl
  rcases p with ⟨Cset, qt⟩
  let prep : PPTParam n × (iE.Channel × List Bool) × List Bool →
      PPTParam n × BoundedAuthState n M :=
    fun x => (x.1, codec'.decode x.2.2)
  have hprep : ComputableInPolyTime prep
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd (encPPTParam n) encS) := by
    have _ := computable_finiteWordCodec_decode (BoundedAuthState n M)
    realize_ppt [prep]
  suffices hres : IsOraclePPTOn (Operation := Unit) (encProd (encPPTParam n) encS)
      (encProd encBits encBits)
      (fun p =>
        (fun res => (realPort.reply res.1, codec'.enc res.2)) <$>
          ProbOracleComp.lowerWith iI p.1.replyBound
            (simHandleOfTag n wIn wOut C Cset qt p.2)) by
    exact hres.preprocess hprep
  let retWord : GMWAuthRealR n wOut × BoundedAuthState n M → List Bool × List Bool :=
    fun res => (realPort.reply res.1, (finiteWordCodec (BoundedAuthState n M)).enc res.2)
  have hlim : ComputableInPolyTime (fun p : PPTParam n × BoundedAuthState n M => p.1.replyBound)
      (encProd (encPPTParam n) encS) encUnary := by realize_ppt
  have hpure (f : BoundedAuthState n M → GMWAuthRealR n wOut × BoundedAuthState n M) :
      IsOraclePPTOn (Operation := Unit) (encProd (encPPTParam n) encS) (encProd encBits encBits)
        (fun p => ProbOracleComp.lowerWith iI p.1.replyBound (retWord <$> pure (f p.2))) :=
    idealPort.lowerWith_pure ((ComputableInPolyTime.of_finite (fun b => retWord (f b))).comp
      (ComputableInPolyTime.snd _ _))
  by_cases huniv : Cset = Finset.univ
  · simp only [simHandleOfTag, huniv, ↓reduceIte]
    rcases qt with _ | ⟨⟨⟩ | ⟨⟨i, xi⟩ | qb⟩⟩
    · exact hpure fun b => (.inl none, b)
    · exact hpure fun b => (.inr (.inl ()), b)
    · exact hpure fun b =>
        let (rep, a') := b.toAuthState.onInput i (unnarrowInput xi)
        (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a')
    · exact hpure fun b =>
        let (rep, a') := b.toAuthState.onBackdoor (unnarrowBackQ qb)
        (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a')
  · let reassoc : (PPTParam n × BoundedAuthState n M) × SFEStatus n →
        PPTParam n × (BoundedAuthState n M × SFEStatus n) :=
      fun y => (y.1.1, (y.1.2, y.2))
    have hreassoc : ComputableInPolyTime reassoc
        (encProd (encProd (encPPTParam n) encS) (encFinite (SFEStatus n)))
        (encProd (encPPTParam n) (encProd encS (encFinite (SFEStatus n)))) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    simp only [simHandleOfTag, huniv, ↓reduceIte]
    rcases qt with _ | ⟨⟨⟩ | ⟨⟨i, xi⟩ | qb⟩⟩
    · exact hpure fun b => (.inl none, b)
    · exact hpure fun b => (.inr (.inl ()), b)
    · by_cases hi : i ∈ Cset
      · simp only [hi, ↓reduceIte]
        let kCorrupt : PPTParam n × BoundedAuthState n M → SFEStatus n →
            ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
              (List Bool × List Bool) :=
          fun p st => retWord <$>
            let a₁ := gmwSimSyncHonest C Cset st.submitted p.2.toAuthState
            match xi with
            | .queryOpen w => do
              let rep ← gmwSimCorruptOpenReply C a₁ i (evalNarrowNat w)
              return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
            | _ =>
              let (rep, a₂) := a₁.onInput i (unnarrowInput xi)
              return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
        have hk : IsOraclePPTOn (Operation := Unit)
            (encProd (encProd (encPPTParam n) encS) (encFinite (SFEStatus n)))
            (encProd encBits encBits)
            (fun z => ProbOracleComp.lowerWith (WordInterface.net idealPort) z.1.1.replyBound
              (kCorrupt z.1 z.2)) :=
          (((maliciousGMWAuthSim_handle_corruptInput_isOraclePPT C Cset i xi).preprocess
            hreassoc).congr fun _ _ _ _ => by
              dsimp only [kCorrupt, reassoc, idealPort, realPort, retWord, codec', M]
              cases xi <;> rfl)
        exact (idealPort.lowerWith_bind (k := kCorrupt)
            (isOraclePPTOn_lowerWith_gmwPollSFEStatus hlim) hk).congr
          fun p _ o sO => by
            dsimp only [kCorrupt, M]
            cases xi <;>
              exact runWith_lowerWith_map_bind (WordInterface.net idealPort) o _ _ retWord _ _
                (fun _ => rfl) sO
      · simp only [hi, ↓reduceIte]
        exact hpure fun b => (.inr (.inr (.inl none)), b)
    · let kBack : PPTParam n × BoundedAuthState n M → SFEStatus n →
          ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
            (List Bool × List Bool) :=
        fun p st => retWord <$>
          let a₁ := gmwSimSyncHonest C Cset st.submitted p.2.toAuthState
          match qb with
          | .abort => do
            let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
              (.inr .abort)
            return (.inr (.inr (.inr .ack)),
              BoundedAuthState.ofAuthState M { a₁ with aborted := true })
          | .deliverOpen w r =>
            let (_, a₂) := a₁.onBackdoor (.deliverOpen (evalNarrowNat w) r)
            let sync : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
              if a₂.opened (evalNarrowNat w) r && !a₁.opened (evalNarrowNat w) r then do
                gmwSimFlushCorrupt Cset a₁
                if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
                  let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                    (.inr (.deliver r))
                  pure ()
                else pure ()
              else pure ()
            do
              sync
              return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
          | _ =>
            let (rep, a₂) := a₁.onBackdoor (unnarrowBackQ qb)
            return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
      have hk : IsOraclePPTOn (Operation := Unit)
          (encProd (encProd (encPPTParam n) encS) (encFinite (SFEStatus n)))
          (encProd encBits encBits)
          (fun z => ProbOracleComp.lowerWith (WordInterface.net idealPort) z.1.1.replyBound
            (kBack z.1 z.2)) :=
        (((maliciousGMWAuthSim_handle_backdoor_isOraclePPT C Cset qb).preprocess
          hreassoc).congr fun _ _ _ _ => by
            dsimp only [kBack, reassoc, idealPort, realPort, retWord, codec', M]
            cases qb <;> rfl)
      exact (idealPort.lowerWith_bind (k := kBack)
          (isOraclePPTOn_lowerWith_gmwPollSFEStatus hlim) hk).congr
        fun p _ o sO => by
          dsimp only [kBack, M]
          cases qb <;>
            exact runWith_lowerWith_map_bind (WordInterface.net idealPort) o _ _ retWord _ _
              (fun _ => rfl) sO

end Cslib.Crypto.Protocols.UC
