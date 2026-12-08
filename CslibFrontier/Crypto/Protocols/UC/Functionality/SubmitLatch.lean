/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Shared Honest-Submitter Write-Once Latch Relation

Shared step relation `SubmitLatchRel` used by single-sender/single-dealer ideal UC functionalities
(`fbc` in `Broadcast.lean` and `fvss` in `VSS.lean`) whose state tracks a fixed submitter-honesty
predicate `honest : S → Prop`, a write-once `submitted : S → Option M` field, and a write-once
`outcome : S → Option (Option M)` field that, when the submitter is honest, can only latch
`some m` for the recorded `submitted = some m`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubmitLatchRel`: reflexive, transitive per-activation relation for an
  honest-submitter write-once latch.

## Interface

This module provides only the `SubmitLatchRel` definition and its step-preservation interface (no
standalone main results):

* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.refl`, `Cslib.Crypto.Protocols.UC.SubmitLatchRel.trans`:
  reflexivity and transitivity of `SubmitLatchRel`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.of_eq`: preservation under transitions leaving
  `honest`, `submitted`, and `outcome` unchanged.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.submit`: preservation when an honest or corrupt
  submitter records `submitted` while `submitted` is `none` and `outcome` is unchanged.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.finalize`: preservation when finalizing an existing
  `submitted = some m` into `outcome := some (some m)`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.corruptLatch`: preservation when a corrupt submitter
  latches `outcome` while `outcome` is `none`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.honest_outcome_of_none`: honest-submitter validity
  from any state with `honest s₁` and `outcome s₁ = none`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Reflexive, transitive per-activation invariant of an honest-submitter write-once latch:
- `honest_iff`: submitter honesty (`honest`) is preserved across transitions;
- `submitted_mono`: `submitted` is write-once;
- `outcome_mono`: `outcome` is write-once;
- `honest_outcome`: when the submitter is honest (`honest s₁`), any latched `outcome` equals
  `some m` for the recorded `submitted = some m`. -/
structure SubmitLatchRel {S M : Type} (honest : S → Prop) (submitted : S → Option M)
    (outcome : S → Option (Option M)) (s₁ s₂ : S) : Prop where
  honest_iff : honest s₂ ↔ honest s₁
  submitted_mono : ∀ m, submitted s₁ = some m → submitted s₂ = some m
  outcome_mono : ∀ v, outcome s₁ = some v → outcome s₂ = some v
  honest_outcome : honest s₁ →
    (∀ v, outcome s₁ = some v → ∃ m, submitted s₁ = some m ∧ v = some m) →
    ∀ v, outcome s₂ = some v → ∃ m, submitted s₂ = some m ∧ v = some m

namespace SubmitLatchRel

/-- `SubmitLatchRel` is reflexive. -/
theorem refl {S M : Type} (honest : S → Prop) (submitted : S → Option M)
    (outcome : S → Option (Option M)) (s : S) :
    SubmitLatchRel honest submitted outcome s s :=
  ⟨Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- `SubmitLatchRel` is transitive. -/
theorem trans {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {a b c : S}
    (hab : SubmitLatchRel honest submitted outcome a b)
    (hbc : SubmitLatchRel honest submitted outcome b c) :
    SubmitLatchRel honest submitted outcome a c :=
  ⟨hbc.honest_iff.trans hab.honest_iff,
    fun m hm => hbc.submitted_mono m (hab.submitted_mono m hm),
    fun v hv => hbc.outcome_mono v (hab.outcome_mono v hv),
    fun ha hinv => hbc.honest_outcome (hab.honest_iff.mpr ha) (hab.honest_outcome ha hinv)⟩

/-- Any transition preserving `honest`, `submitted`, and `outcome` satisfies `SubmitLatchRel`. -/
theorem of_eq {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hsub : submitted s₂ = submitted s₁) (hout : outcome s₂ = outcome s₁) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon, fun _ h => hsub ▸ h, fun _ h => hout ▸ h, fun _ hinv v hv => by
    obtain ⟨m, hm, rfl⟩ := hinv v (hout ▸ hv)
    exact ⟨m, hsub ▸ hm, rfl⟩⟩

/-- Recording a submission while `submitted` is `none` and `outcome` is unchanged preserves
`SubmitLatchRel`. -/
theorem submit {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hsub : (submitted s₁).isNone = true) (hout' : outcome s₂ = outcome s₁) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => by rw [Option.isNone_iff_eq_none.mp hsub] at hm; cases hm),
    (fun _ hv => hout' ▸ hv),
    (fun _ hinv v hv => by
      have ⟨m, hm, _⟩ := hinv v (hout' ▸ hv)
      rw [Option.isNone_iff_eq_none.mp hsub] at hm; cases hm)⟩

/-- Finalizing `submitted = some m` into `outcome = some (some m)` while `outcome` is `none`
preserves `SubmitLatchRel`. -/
theorem finalize {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} {m : M} (hhon : honest s₂ ↔ honest s₁)
    (hsub : submitted s₁ = some m) (hout : (outcome s₁).isNone = true)
    (hsub' : submitted s₂ = submitted s₁) (hout' : outcome s₂ = some (some m)) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => hsub' ▸ hm),
    (fun _ hv => by rw [Option.isNone_iff_eq_none.mp hout] at hv; cases hv),
    (fun _ _ _ hv => ⟨m, hsub'.trans hsub, Option.some.inj (hout' ▸ hv).symm⟩)⟩

/-- Latching `outcome` by a dishonest submitter (`¬ honest s₁`) while `outcome` is `none` preserves
`SubmitLatchRel`. -/
theorem corruptLatch {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hnot : ¬ honest s₁) (hout : (outcome s₁).isNone = true)
    (hsub' : submitted s₂ = submitted s₁) : SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => hsub' ▸ hm),
    (fun _ hv => by rw [Option.isNone_iff_eq_none.mp hout] at hv; cases hv),
    (fun h => absurd h hnot)⟩

/-- Starting from any state `s₁` with `honest s₁` and `outcome s₁ = none`, any outcome reached
along a `SubmitLatchRel`-preserving transition equals `some m` for `submitted s₂ = some m`. -/
theorem honest_outcome_of_none {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S}
    (hrel : SubmitLatchRel honest submitted outcome s₁ s₂) (hhon : honest s₁)
    (hout : outcome s₁ = none) {v : Option M} (hv : outcome s₂ = some v) :
    ∃ m, submitted s₂ = some m ∧ v = some m :=
  hrel.honest_outcome hhon (fun _ h => by rw [hout] at h; cases h) v hv

end SubmitLatchRel

end Cslib.Crypto.Protocols.UC
