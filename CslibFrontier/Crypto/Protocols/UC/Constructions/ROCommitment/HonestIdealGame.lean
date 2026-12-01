/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestGames
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Honest-Committer Game `G₂` for the Random-Oracle Commitment

Third game of the chain that proves `roCommitProtocol` secure when the committer is honest
(`0 ∉ C`); `HonestGames.lean` has the games `G₀` and `G₁`. The game `G₂` (`g2Step`) is the ideal
execution of `fcom` with the simulator `roCommitSim`, written as one step function on the pair of
the simulator state and the functionality state, with one ghost bit added. The bit records
whether the opening `(b, r)` was in the simulated oracle cache when the simulator sampled and
recorded it; no step reads it.

`G₂` is linked to both of its neighbours:

* `g2_to_ideal`: without the ghost bit, `G₂` is the ideal execution.
* `g2_simulates_g1`: `G₂` simulates `G₁` along `g2Relate`. A state of `G₂` determines a
  distribution on states of `G₁`, which samples what the simulator has not recorded yet: the
  salt if no opening is recorded, and the digest if no digest is recorded. Recording is not
  disclosure. Once the committer has committed, the simulator records a digest when it first
  answers `readCommit` or judges a `deliverCommit` for the honest receiver; once the committer
  has opened, it records an opening (and a digest, if none is recorded) when it first answers
  `readOpen` or judges a `deliverOpen`. A delivery makes it record its fresh value even if the
  delivered one does not match, and the reply is `ack` either way. The simulation holds on the
  states that satisfy `G2Inv`; the initial state does (`g2Inv_init`), and every step preserves
  the invariant (`g2Step_preserves_inv`).

`HonestCommitter.lean` bounds the probability of the bad event of `G₁` through `g2Relate` and
states the result. All statements here are about this library's call-bounded execution model;
see the scope and model notes of `ROCommitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.G2State`, `Cslib.Crypto.Protocols.UC.g2Step`: the state and the step
  function of `G₂`.
* `Cslib.Crypto.Protocols.UC.G2Inv`: the invariant relating the simulator state to the state of
  the functionality.
* `Cslib.Crypto.Protocols.UC.g2Relate`: the distribution on states of `G₁` given by a state of
  `G₂`, with the translation `Cslib.Crypto.Protocols.UC.simRecToRO` of receiver states.

## Main results

* `Cslib.Crypto.Protocols.UC.g2Inv_init`, `Cslib.Crypto.Protocols.UC.g2Step_preserves_inv`: the
  invariant holds in the initial state and is preserved by every step.
* `Cslib.Crypto.Protocols.UC.g2_to_ideal`: `G₂` has the output distribution of the ideal
  execution.
* `Cslib.Crypto.Protocols.UC.g2_simulates_g1`: running a program against `G₂` and then sampling
  a state of `G₁` with `g2Relate` is running the program against `G₁`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### The game `G₂` -/

/-- State of the ghost-instrumented ideal game `G₂`, pairing the simulator and ideal commitment
functionality states with the ghost bit `badAtReveal`, set when the simulator records the
opening. -/
structure G2State : Type where
  /-- Simulator state. -/
  sim : ROCommitSimState := {}
  /-- Ideal commitment functionality state. -/
  fcomState : CommitmentState := .idle
  /-- Ghost bit: whether the sampled `(b, r)` was in the cache when the simulator recorded it. -/
  badAtReveal : Bool := false

/-- Single-step handler of the ghost-instrumented ideal game `G₂` for honest committer `0 ∉ C`. -/
@[expose] noncomputable def g2Step (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) : PMF (ROExecSpec q × G2State) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, s.fcomState with
      | .commit b, .idle => PMF.pure (none, { s with fcomState := .committed b false })
      | .openCom, .active b ph =>
        PMF.pure (none, { s with fcomState := .active b { ph with opened := true } })
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, s.fcomState with
        | .query, .active b ph =>
          if ph.openDelivered then PMF.pure (some (.opened b), s)
          else if ph.recDelivered then PMF.pure (some .receipt, s)
          else PMF.pure (none, s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match s.sim.simCommit with
    | some h => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
    | none =>
      match s.fcomState with
      | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
      | .active _ _ =>
        (dyadicSample outBits κ).eval.map fun h =>
          (.inr (.inl (.commitMsg (some h))), { s with sim := { s.sim with simCommit := some h } })
  | .inr (.inr (.inl .readOpen)) =>
    match s.sim.simOpen with
    | some o => PMF.pure (.inr (.inl (.openMsg (some o))), s)
    | none =>
      match s.fcomState with
      | .active b ph =>
        if ph.opened then
          match s.sim.simCommit with
          | some h =>
            (dyadicSample saltBits κ).eval.map fun r =>
              (.inr (.inl (.openMsg (some (b, r)))),
                { s with
                  sim := { s.sim with cache := ((b, r), h) :: s.sim.cache, simOpen := some (b, r) }
                  badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
          | none =>
            (dyadicSample outBits κ).eval.bind fun h =>
              (dyadicSample saltBits κ).eval.map fun r =>
                (.inr (.inl (.openMsg (some (b, r)))),
                  { s with
                    sim := { s.sim with
                      cache := ((b, r), h) :: s.sim.cache
                      simCommit := some h
                      simOpen := some (b, r) }
                    badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
        else PMF.pure (.inr (.inl (.openMsg none)), s)
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .waiting =>
        match s.sim.simCommit with
        | some h =>
          if c = h then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph => .active b { ph with recDelivered := true }
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .committed c }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            (dyadicSample outBits κ).eval.map fun h =>
              let sim₁ := { s.sim with simCommit := some h }
              if c = h then
                (.inr (.inl .ack),
                  { s with
                    sim := { sim₁ with recState := .committed c }
                    fcomState := .active b { ph with recDelivered := true } })
              else (.inr (.inl .ack), { s with sim := sim₁ })
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .committed hRec =>
        match s.sim.simOpen with
        | some o' =>
          if o = o' then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph =>
                if ph.opened && ph.recDelivered then
                  .active b { ph with openDelivered := true }
                else .active b ph
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .opened }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            if ph.opened then
              (dyadicSample saltBits κ).eval.map fun r =>
                let sim₁ : ROCommitSimState :=
                  { s.sim with
                    cache := ((b, r), hRec) :: s.sim.cache
                    simOpen := some (b, r) }
                let badF := (s.sim.cache.lookup (b, r)).isSome
                if o = (b, r) then
                  let sF' : CommitmentState :=
                    if ph.opened && ph.recDelivered then
                      .active b { ph with openDelivered := true }
                    else .active b ph
                  (.inr (.inl .ack),
                    { sim := { sim₁ with recState := .opened }
                      fcomState := sF'
                      badAtReveal := badF })
                else (.inr (.inl .ack), { s with sim := sim₁, badAtReveal := badF })
            else PMF.pure (.inr (.inl .ack), s)
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (.inr (.inr (.inl (some v))), { s with sim := { s.sim with cache := cache' } })
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
      (.inr (.inr (.inr v)), { s with sim := { s.sim with cache := cache' } })

/-! ### The invariant of `G₂` -/

/-- Reachable state invariant of `G₂` relating simulator and ideal functionality states. -/
@[expose] def G2Inv (C : Finset (Fin 2)) (s : G2State) : Prop :=
  (s.fcomState = .idle →
    s.sim.simCommit = none ∧ s.sim.simOpen = none ∧ s.sim.recState = .waiting) ∧
  (∀ b ph, s.fcomState = .active b ph →
    (ph.opened = false → s.sim.simOpen = none) ∧
    (∀ o, s.sim.simOpen = some o → o.1 = b ∧ s.sim.simCommit.isSome = true) ∧
    (s.sim.recState = .opened → s.sim.simOpen.isSome = true) ∧
    ((1 : Fin 2) ∈ C →
      s.sim.recState = .waiting ∧ ph.recDelivered = false ∧ ph.openDelivered = false) ∧
    ((1 : Fin 2) ∉ C →
      (s.sim.recState = .waiting ↔ ph.recDelivered = false ∧ ph.openDelivered = false) ∧
      (∀ hRec, s.sim.recState = .committed hRec →
        s.sim.simCommit = some hRec ∧ ph.recDelivered = true ∧ ph.openDelivered = false) ∧
      (s.sim.recState = .opened →
        ph.opened = true ∧ ph.recDelivered = true ∧ ph.openDelivered = true)))

/-- The initial state of `G₂` satisfies the invariant. -/
theorem g2Inv_init (C : Finset (Fin 2)) : G2Inv C {} :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩

/-- Under `G2Inv C`, an active state with `simCommit = none` has `simOpen = none` and
`recState = .waiting`. -/
private theorem g2Inv_none_aux {C : Finset (Fin 2)} {s : G2State} {b₀ : Bool}
    {ph : CommitmentPhase} (hinv : G2Inv C s) (hf : s.fcomState = .active b₀ ph)
    (hsc : s.sim.simCommit = none) : s.sim.simOpen = none ∧ s.sim.recState = .waiting := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hinv.2 b₀ ph hf
  have hso : s.sim.simOpen = none := by
    cases hso' : s.sim.simOpen with
    | none => rfl
    | some o => have := (h2 o hso').2; simp [hsc] at this
  refine ⟨hso, ?_⟩
  by_cases h1c : (1 : Fin 2) ∈ C
  · exact (h4 h1c).1
  · cases hr : s.sim.recState with
    | waiting => rfl
    | committed hRec => have := ((h5 h1c).2.1 hRec hr).1; simp [hsc] at this
    | opened => have := h3 hr; simp [hso] at this

/-- The invariant of `G₂` in a state in which the receiver has just accepted the digest `c`:
the functionality is active with the receipt delivered and the opening not delivered, and the
simulator has recorded the commitment `c` and the receiver status `.committed c`. -/
private theorem g2Inv_of_accept {C : Finset (Fin 2)} (h1c : (1 : Fin 2) ∉ C) {s : G2State}
    {b : Bool} {ph : CommitmentPhase} {c : ℕ} (hf : s.fcomState = .active b ph)
    (hrec : s.sim.recState = .committed c) (hsc : s.sim.simCommit = some c)
    (hdel : ph.recDelivered = true) (hopenD : ph.openDelivered = false)
    (h1 : ph.opened = false → s.sim.simOpen = none)
    (h2 : ∀ o, s.sim.simOpen = some o → o.1 = b) : G2Inv C s := by
  refine ⟨fun h => by simp [hf] at h, fun b' ph' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := ValComState.active.inj (hf.symm.trans h')
  refine ⟨h1, fun o ho => ⟨h2 o ho, by simp [hsc]⟩, fun h => by simp [hrec] at h,
    fun h => absurd h h1c, fun _ => ?_⟩
  refine ⟨by simp [hrec, hdel], fun hRec hr => ?_, fun h => by simp [hrec] at h⟩
  rw [hrec] at hr
  obtain rfl := ROCommitSimRec.committed.inj hr
  exact ⟨hsc, hdel, hopenD⟩

/-- The invariant of `G₂` after the simulator has recorded the opening of an opened commitment:
the new state `t` differs from a state `s` that satisfies the invariant only in the simulator's
oracle cache, in its recorded digest `h` (the one recorded in `s`, if there was one) and in its
recorded opening `(b, r)`, which carries the committed bit. -/
private theorem g2Inv_of_reveal {C : Finset (Fin 2)} {s t : G2State} {b : Bool}
    {ph : CommitmentPhase} {h r : ℕ} (hinv : G2Inv C s) (hf : s.fcomState = .active b ph)
    (hop : ph.opened = true) (htf : t.fcomState = .active b ph)
    (hrec : t.sim.recState = s.sim.recState) (hsc : t.sim.simCommit = some h)
    (hso : t.sim.simOpen = some (b, r)) (hh : ∀ h', s.sim.simCommit = some h' → h' = h) :
    G2Inv C t := by
  obtain ⟨_, _, _, h4, h5⟩ := hinv.2 b ph hf
  refine ⟨fun hi => by simp [htf] at hi, fun b' ph' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := ValComState.active.inj (htf.symm.trans h')
  refine ⟨fun hfalse => by simp [hop] at hfalse, fun o ho => ?_, fun _ => by simp [hso],
    fun h1c => by rw [hrec]; exact h4 h1c, fun h1c => ?_⟩
  · obtain rfl := Option.some.inj (hso.symm.trans ho)
    exact ⟨rfl, by simp [hsc]⟩
  · obtain ⟨ha, hb, hc⟩ := h5 h1c
    rw [hrec]
    exact ⟨ha, fun hRec hr => ⟨by rw [hsc, hh hRec (hb hRec hr).1], (hb hRec hr).2⟩, hc⟩

/-- Every step of `G₂` preserves the invariant `G2Inv C`. -/
theorem g2Step_preserves_inv (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) (hinv : G2Inv C s) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support, G2Inv C x.2 := by
  rcases hinv with ⟨hidle, hact⟩
  intro ⟨a, s'⟩ hm
  have hsame : s' = s → G2Inv C s' := fun h => h ▸ ⟨hidle, hact⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | commit b =>
        cases hf : s.fcomState with
        | idle =>
          obtain ⟨hsc, hso, hrec⟩ := hidle hf
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          refine ⟨by simp [ValComState.committed], fun b' ph h => ?_⟩
          simp only [ValComState.committed, ValComState.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun _ => hso, fun o ho => by simp [hso] at ho,
            fun ho => by simp [hrec] at ho, fun _ => ⟨hrec, rfl, rfl⟩, fun _ => ?_⟩
          exact ⟨by simp [hrec], fun _ hr => by simp [hrec] at hr, fun hr => by simp [hrec] at hr⟩
        | active b₀ ph =>
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      | openCom =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | active b₀ ph =>
          obtain ⟨_, h2, h3, h4, h5⟩ := hact b₀ ph hf
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          refine ⟨by simp, fun b' ph' h => ?_⟩
          simp only [ValComState.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp, h2, h3, fun h1c => h4 h1c, fun h1c => ?_⟩
          obtain ⟨ha, hb, hc⟩ := h5 h1c
          exact ⟨ha, hb, fun hr => ⟨rfl, (hc hr).2.1, (hc hr).2.2⟩⟩
      | query =>
        cases hf : s.fcomState <;> (
          simp only [g2Step, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl))
  · simp only [g2Step, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · cases hf : s.fcomState with
    | idle =>
      -- With an idle functionality the simulator has recorded nothing, and no network query
      -- changes the state.
      obtain ⟨hsc, hso, hrec⟩ := hidle hf
      cases q <;> (
        simp only [g2Step, hsc, hso, hrec, hf, ite_self, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl)
    | active b₀ ph =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hact b₀ ph hf
      cases q with
      | readCommit =>
        cases hsc : s.sim.simCommit with
        | some h =>
          simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | none =>
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨h, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          refine ⟨by simp, fun b' ph' h' => ?_⟩
          obtain ⟨rfl, rfl⟩ := ValComState.active.inj h'
          refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, h3, h4, fun h1c => ?_⟩
          obtain ⟨ha, hb, hc⟩ := h5 h1c
          exact ⟨ha, fun hRec hr => by have := (hb hRec hr).1; simp [hsc] at this, hc⟩
      | readOpen =>
        cases hso : s.sim.simOpen with
        | some o =>
          simp only [g2Step, hso, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | none =>
          by_cases hop : ph.opened = true
          · cases hsc : s.sim.simCommit with
            | some h =>
              simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨r, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact g2Inv_of_reveal ⟨hidle, hact⟩ hf hop rfl rfl rfl rfl
                fun _ hh' => (Option.some.inj (hsc.symm.trans hh')).symm
            | none =>
              simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.mem_support_bind_iff] at hm
              obtain ⟨h, _, hm⟩ := hm
              simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨r, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact g2Inv_of_reveal ⟨hidle, hact⟩ hf hop rfl rfl rfl rfl
                fun _ hh' => nomatch hsc.symm.trans hh'
          · simp only [g2Step, hso, hf, hop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      | deliverCommit c =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        · obtain ⟨ha, _, _⟩ := h5 h1c
          cases hrec : s.sim.recState with
          | committed _ | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
          | waiting =>
            obtain ⟨_, hopenD⟩ := ha.mp hrec
            cases hsc : s.sim.simCommit with
            | some h =>
              by_cases hch : c = h
              · simp only [g2Step, h1c, hrec, hsc, hch, hf, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                exact g2Inv_of_accept h1c rfl rfl rfl rfl hopenD h1 fun o ho => (h2 o ho).1
              · simp only [g2Step, h1c, hrec, hsc, hch, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
            | none =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h
              · simp only [hch, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                exact g2Inv_of_accept h1c rfl rfl rfl rfl hopenD h1 fun o ho => (h2 o ho).1
              · simp only [hch, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := ValComState.active.inj h'
                refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, by simp,
                  fun hc' => absurd hc' h1c, fun _ => ?_⟩
                exact ⟨by simpa [hrec] using ha, fun hRec hr => by simp at hr, by simp⟩
      | deliverOpen o =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        · cases hrec : s.sim.recState with
          | waiting | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
          | committed hRec =>
            obtain ⟨_, hb, _⟩ := h5 h1c
            obtain ⟨hsc, hrecD, _⟩ := hb hRec hrec
            cases hso : s.sim.simOpen with
            | some o' =>
              have hop : ph.opened = true := by
                cases h : ph.opened with
                | true => rfl
                | false => have := h1 h; simp [hso] at this
              by_cases hoo : o = o'
              · simp only [g2Step, h1c, hrec, hso, hoo, hf, hop, hrecD, Bool.and_self,
                  ↓reduceIte, PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := ValComState.active.inj h'
                refine ⟨by simp, fun o₁ ho₁ => h2 o₁ (hso.trans ho₁), fun _ => by simp,
                  fun hc' => absurd hc' h1c, fun _ => ?_⟩
                exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
              · simp only [g2Step, h1c, hrec, hso, hoo, ↓reduceIte, PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
            | none =>
              by_cases hop : ph.opened = true
              · simp only [g2Step, h1c, hrec, hso, hf, hop, hrecD, Bool.and_self, ↓reduceIte,
                  PMF.mem_support_map_iff] at hm
                obtain ⟨r, _, heq⟩ := hm
                by_cases hoo : o = (b₀, r)
                · simp only [hoo, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                  refine ⟨by simp, fun b' ph' h' => ?_⟩
                  obtain ⟨rfl, rfl⟩ := ValComState.active.inj h'
                  refine ⟨by simp, fun o₁ ho₁ => ?_, fun _ => by simp,
                    fun hc' => absurd hc' h1c, fun _ => ?_⟩
                  · simp only [Option.some.injEq] at ho₁; subst ho₁; simp [hsc]
                  · exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
                · simp only [hoo, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                  exact g2Inv_of_reveal ⟨hidle, hact⟩ hf hop rfl hrec.symm hsc rfl
                    fun _ hh' => (Option.some.inj (hsc.symm.trans hh')).symm
              · simp only [g2Step, h1c, hrec, hso, hf, hop, Bool.false_eq_true, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, cache'⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨hidle, hact⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨v, cache'⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact ⟨hidle, hact⟩

/-! ### `G₂` is the ideal execution -/

/-- A simulator activation that returns without asking the functionality leaves the
state of the functionality as it is. -/
private theorem closeEval_lr_pure {σA α : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (a : α) (sA : σA) (sF : CommitmentState) :
    (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (R := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (pure (a, sA))) sF)).map
      (Equiv.prodAssoc _ _ _) = PMF.pure (a, (sA, sF)) := by
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

/-- The simulator asks the functionality on its backdoor and goes on with the reply: the
functionality takes the pure step `ValComState.stepBackdoor`. -/
private theorem closeEval_lr_backdoor {β : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (q : CommitmentBackdoor)
    (k : RoutedNetR CommitmentOutput (Option CommitmentOutput) →
      ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) β)
    (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
          (queryNet (NetQ := RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
            (NetR := RoutedNetR CommitmentOutput (Option CommitmentOutput)) (.inr q) >>= k)) sF) =
      Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
          (k (.inr (sF.stepBackdoor q).1))) (sF.stepBackdoor q).2) := by
  rw [Machine.liftRightProgram_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_ideal_queryNet_inr fcom κ C]

/-- Without its final state, `G₂` is the ideal execution: when the committer is honest
(`0 ∉ C`), a run of the environment against `g2Step` from the initial state has the output
distribution of the execution of `fcom` with the simulator `roCommitSim`. -/
theorem g2_to_ideal (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (Z κ z) {}).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval := by
  rw [exec, SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ C)]
  let rep : G2State → ROCommitSimState × CommitmentState := fun s => (s.sim, s.fcomState)
  have hstep : ∀ q s,
      (g2Step saltBits outBits κ C q s).map (fun (a, s') => (a, rep s')) =
        Machine.closeEval (((execMachine fcom.toProtocol
          (roCommitSim saltBits outBits) κ C).handle q).run (rep s)) := by
    intro q s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · erw [closeEval_ideal_inl saltBits outBits κ C h0]
        simp only [g2Step, ↓reduceIte, rep]
        cases x <;> cases hf : s.fcomState <;>
          (simp [hf, fcom, fcomVal, ValComState.stepInput, StateT.run, ProbComp.eval_pure,
            PMF.pure_map]; rfl)
      · by_cases h1c : (1 : Fin 2) ∈ C
        · rw [execMachine_handle_inl_of_mem _ _ _ _ h1c]
          erw [StateT.run_pure, Machine.closeEval_pure]
          simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, rep, PMF.pure_map]
        · erw [closeEval_ideal_inl saltBits outBits κ C h1c]
          simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, rep]
          cases x <;> cases hf : s.fcomState with
          | idle =>
            simp [hf, fcom, fcomVal, ValComState.stepInput, ValComState.receiverView, one_ne_zero,
              StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl
          | active b ph =>
            simp only [fcom, fcomVal, ValComState.stepInput, ValComState.receiverView,
              one_ne_zero, ↓reduceIte, StateT.run]
            (try split_ifs) <;> (simp only [hf, ProbComp.eval_pure, PMF.pure_map]; rfl)
    · erw [closeEval_ideal_inr_inl]; simp only [g2Step, rep, PMF.pure_map]; rfl
    · erw [Machine.closeEval_comp_handle]
      cases q
      case deliverCommit c =>
        simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run, rep]
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        · cases hrec : s.sim.recState with
          | committed _ | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.pure_map]
            exact (closeEval_lr_pure _ _ _).symm
          | waiting =>
            simp only [g2Step, h1c, hrec, h0, ↓reduceIte]
            cases hsc : s.sim.simCommit with
            | some h =>
              by_cases hch : c = h
              · simp only [hch, ↓reduceIte]
                erw [closeEval_lr_backdoor]
                cases hf : s.fcomState <;> (
                  simp only [ValComState.stepBackdoor, Machine.liftRightProgram_pure,
                    PMF.pure_map]
                  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl)
              · simp only [hch, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
            | none =>
              erw [closeEval_lr_backdoor]
              cases hf : s.fcomState with
              | idle =>
                simp only [hf, ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_map]
                exact (closeEval_lr_pure _ _ _).symm
              | active b ph =>
                cases hop : ph.opened <;> (
                  simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
                  erw [Machine.runFrom_bind, Machine.runFrom_sample]
                  simp only [Machine.closeEval_bind, Machine.closeEval_map,
                    Machine.closeEval_sample, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun h => ?_)
                  by_cases hch : c = h
                  · simp only [hch, ↓reduceIte]
                    erw [closeEval_lr_backdoor]
                    simp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit, hop,
                      Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl
                  · simp only [hch, ↓reduceIte, Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl)
      case deliverOpen o =>
        simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run, rep]
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        · cases hrec : s.sim.recState with
          | waiting | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.pure_map]
            exact (closeEval_lr_pure _ _ _).symm
          | committed hRec =>
            simp only [g2Step, h1c, hrec, h0, ↓reduceIte]
            cases hso : s.sim.simOpen with
            | some o' =>
              by_cases hoo : o = o'
              · simp only [hoo, ↓reduceIte]
                erw [closeEval_lr_backdoor]
                cases hf : s.fcomState with
                | idle =>
                  simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen,
                    Machine.liftRightProgram_pure, PMF.pure_map]
                  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
                | active b ph =>
                  simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen,
                    Machine.liftRightProgram_pure]
                  split_ifs <;> (
                    simp only [PMF.pure_map]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl)
              · simp only [hoo, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
            | none =>
              erw [closeEval_lr_backdoor]
              cases hf : s.fcomState with
              | idle =>
                simp only [hf, ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_map]
                exact (closeEval_lr_pure _ _ _).symm
              | active b ph =>
                cases hop : ph.opened with
                | false =>
                  simp only [hf, ValComState.stepBackdoor, ValComState.backdoorView, hop,
                    Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
                  exact (closeEval_lr_pure _ _ _).symm
                | true =>
                  simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, ↓reduceIte]
                  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
                  erw [Machine.runFrom_bind, Machine.runFrom_sample]
                  simp only [Machine.closeEval_bind, Machine.closeEval_map,
                    Machine.closeEval_sample, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun r => ?_)
                  by_cases hoo : o = (b, r)
                  · simp only [hoo, ↓reduceIte]
                    erw [closeEval_lr_backdoor]
                    simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen, hop,
                      Machine.liftRightProgram_pure]
                    split_ifs <;> (
                      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl)
                  · simp only [hoo, ↓reduceIte, Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl
      -- The two reads have the same shape: a recorded reply is repeated; otherwise the simulator
      -- asks the functionality, and an idle one has nothing to report. This leaves an active
      -- functionality, once for `readCommit` and once for `readOpen`.
      all_goals
        simp only [liftAdversary, Machine.liftRight, roCommitSim, g2Step, h0, ↓reduceIte,
          StateT.run, rep]
        split <;> rename_i hrec <;> simp only [hrec]
        · simp only [PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        erw [closeEval_lr_backdoor]
        rcases hf : s.fcomState with _ | ⟨b, ph⟩
        · simp only [hf, ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_map]
          exact (closeEval_lr_pure _ _ _).symm
      · -- `readCommit`: the simulator records and returns a fresh digest, whatever the phase.
        cases hop : ph.opened <;> (
          simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, Bool.false_eq_true,
            ↓reduceIte]
          erw [PMF.map_comp, closeEval_ideal_sample_pure]; rfl)
      · -- `readOpen`: nothing to report before the committer has opened; afterwards a fresh
        -- salt, and a fresh digest too if none has been recorded.
        cases hop : ph.opened with
        | false =>
          simp only [hf, ValComState.stepBackdoor, ValComState.backdoorView, hop,
            Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          exact (closeEval_lr_pure _ _ _).symm
        | true =>
          simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, ↓reduceIte]
          cases hsc : s.sim.simCommit with
          | some h =>
            simp only [pure_bind, PMF.map_comp]; erw [closeEval_ideal_sample_pure]; rfl
          | none =>
            rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
            erw [Machine.runFrom_bind, Machine.runFrom_sample]
            simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
              PMF.map_bind, PMF.bind_map, Function.comp_apply]
            refine congrArg (PMF.bind _) (funext fun h => ?_)
            erw [PMF.map_comp, closeEval_ideal_sample_pure]; rfl
    · erw [closeEval_ideal_roParty]
      by_cases hi : i ∈ C
      · simp only [g2Step, hi, ↓reduceIte, rep, PMF.map_comp]; rfl
      · simp only [g2Step, hi, ↓reduceIte, rep, PMF.pure_map]; rfl
    · erw [closeEval_ideal_roBackdoor]
      simp only [g2Step, rep, PMF.map_comp]; rfl
  exact runWith_map_fst_of_invariant (g2Step saltBits outBits κ C)
    (fun q st => Machine.closeEval (((execMachine fcom.toProtocol
      (roCommitSim saltBits outBits) κ C).handle q).run st))
    rep (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) (Z κ z) {} trivial

/-! ### `G₂` simulates `G₁` -/

/-- Map a simulator receiver delivery state to the honest receiver's local state given bit `b`. -/
def simRecToRO (b : Bool) : ROCommitSimRec → ROReceiverState
  | .waiting => .waiting
  | .committed hRec => .committed hRec
  | .opened => .opened b

/-- Probabilistic state relation coupling `G₂` to `G₁`: it samples the digest `h` and the salt
`r` of the honest committer where the simulator has not recorded a digest or an opening yet. -/
@[expose] noncomputable def g2Relate (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State) :
    PMF HonestState :=
  match s.fcomState with
  | .idle =>
    PMF.pure { cache := s.sim.cache, status := .idle, opened := false, recState := .waiting }
  | .active b phase =>
    match s.sim.simCommit, s.sim.simOpen with
    | none, _ =>
      (dyadicSample saltBits κ).eval.bind fun r =>
        (dyadicSample outBits κ).eval.map fun h =>
          { cache := s.sim.cache, status := .pending b h r,
            opened := phase.opened, recState := .waiting }
    | some h, none =>
      (dyadicSample saltBits κ).eval.map fun r =>
        { cache := s.sim.cache, status := .pending b h r,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }
    | some h, some o =>
      PMF.pure
        { cache := s.sim.cache, status := .revealed b h o.2 s.badAtReveal,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }

/-- Lazy random-oracle memoization in `G₂` commutes with `g2Relate` into `G₁`'s `honestROEval`. -/
private theorem g2Relate_ro_comm {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (wrap : ℕ → β) (q : ROCommitQuery) (s : G2State) :
    ((memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (wrap v, { s with sim := { s.sim with cache := cache' } })).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      (g2Relate saltBits outBits κ s).bind fun hs =>
        (honestROEval false outBits κ q hs).map fun (v, hs') => (wrap v, hs') := by
  cases hlook : s.sim.cache.lookup q with
  | some v =>
    simp only [memoize, hlook]
    cases hf : s.fcomState with
    | idle =>
      simp only [g2Relate, honestROEval, hf, hlook, PMF.map, PMF.pure_bind,
        PMF.monad_pure_eq_pure, Function.comp_apply]
    | active b₀ ph =>
      cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
        simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, PMF.map, PMF.bind_bind,
          PMF.pure_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
  | none =>
    simp only [memoize, hlook]
    cases hf : s.fcomState with
    | idle =>
      simp only [g2Relate, honestROEval, hf, hlook, PMF.map, PMF.bind_bind, PMF.pure_bind,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
    | active b₀ ph =>
      cases hsc : s.sim.simCommit with
      | none =>
        simp only [g2Relate, honestROEval, hf, hsc, hlook, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, Function.comp_apply]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
      | some h =>
        cases hso : s.sim.simOpen with
        | none =>
          simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
          exact PMF.bind_comm _ _ _
        | some o =>
          simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, PMF.map, PMF.bind_bind,
            PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]

/-- A pure no-op step on both sides trivially preserves `g2Relate`. -/
private theorem g2Relate_pure_noop {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (a : β) (s : G2State) (f : HonestState → PMF (β × HonestState))
    (hf : ∀ hs, f hs = PMF.pure (a, hs)) :
    (PMF.pure (a, s)).bind
        (fun (a', s') => (g2Relate saltBits outBits κ s').map (a', ·)) =
      (g2Relate saltBits outBits κ s).bind f := by
  simp only [PMF.pure_bind, PMF.map]
  exact congrArg (PMF.bind _) (funext fun hs => (hf hs).symm)

/-- `G₂` simulates `G₁`: running a program against `g2Step` from the initial state and then
sampling a state of `G₁` from the final state with `g2Relate` has the distribution of running
the program against `honestStep false` from the initial state. -/
theorem g2_simulates_g1 {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog {}).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      ProbOracleComp.runWith (honestStep false saltBits outBits κ C) prog {} := by
  have hstep : ∀ q s, G2Inv C s →
      (g2Step saltBits outBits κ C q s).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
        (g2Relate saltBits outBits κ s).bind (honestStep false saltBits outBits κ C q) := by
    intro q s hinv
    have ⟨hidle, hact⟩ := hinv
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x with
        | commit b =>
          cases hf : s.fcomState with
          | idle =>
            obtain ⟨hsc, hso, _⟩ := hidle hf
            simp only [g2Step, g2Relate, honestStep, ↓reduceIte, Bool.false_eq_true, hf,
              ValComState.committed, hsc, hso, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
            rfl
          | active b₀ ph =>
            cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        | openCom =>
          cases hf : s.fcomState with
          | idle =>
            simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, PMF.pure_bind, PMF.pure_map]
          | active b₀ ph =>
            cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        | query =>
          simp only [g2Step, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, ↓reduceIte]
      · by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by
            simp only [honestStep, one_ne_zero, h1c, ↓reduceIte]
        · cases hf : s.fcomState with
          | idle => cases x <;> simp [g2Step, g2Relate, honestStep, h1c, hf]
          | active b₀ ph =>
            obtain ⟨_, _, _, _, h5⟩ := hact b₀ ph hf
            obtain ⟨ha, hb, hc⟩ := h5 h1c
            cases hsc : s.sim.simCommit with
            | none =>
              obtain ⟨_, hwait⟩ := g2Inv_none_aux hinv hf hsc
              obtain ⟨hrecD, hopenD⟩ := ha.mp hwait
              cases x <;> simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc,
                hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | some h =>
              cases hrec : s.sim.recState with
              | waiting =>
                obtain ⟨hrecD, hopenD⟩ := ha.mp hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | committed hRec =>
                obtain ⟨_, hrecD, hopenD⟩ := hb hRec hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | opened =>
                obtain ⟨_, _, hopenD⟩ := hc hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hopenD, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
    · simp only [g2Step]
      exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep]
    · cases hf : s.fcomState with
      | idle =>
        -- With an idle functionality both games answer every network query without changing
        -- their state.
        obtain ⟨hsc, hso, hrec⟩ := hidle hf
        cases q <;> by_cases h1c : (1 : Fin 2) ∈ C <;>
          simp only [g2Step, g2Relate, honestStep, h1c, hf, hsc, hso, hrec, Bool.false_eq_true,
            ↓reduceIte, PMF.pure_bind, PMF.pure_map]
      | active b₀ ph =>
        obtain ⟨h1, h2, h3, _, h5⟩ := hact b₀ ph hf
        cases q with
        | readCommit =>
          cases hsc : s.sim.simCommit with
          | some h =>
            cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          | none =>
            obtain ⟨hso, hrec⟩ := g2Inv_none_aux hinv hf hsc
            simp only [g2Step, g2Relate, honestStep, hf, hsc, hso, hrec, simRecToRO,
              PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            exact PMF.bind_comm _ _ _
        | readOpen =>
          cases hop : ph.opened with
          | false =>
            have hso : s.sim.simOpen = none := h1 hop
            cases hsc : s.sim.simCommit <;>
              simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, Bool.false_eq_true,
                ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          | true =>
            cases hso : s.sim.simOpen with
            | some o =>
              obtain ⟨hob, hsc_some⟩ := h2 o hso
              cases hsc : s.sim.simCommit with
              | none => simp [hsc] at hsc_some
              | some h =>
                have ho_eq : (b₀, o.2) = o := Prod.ext hob.symm rfl
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ho_eq, ↓reduceIte,
                  PMF.pure_bind, PMF.pure_map]
            | none =>
              cases hsc : s.sim.simCommit with
              | some h =>
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ↓reduceIte,
                  PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | none =>
                obtain ⟨_, hrec⟩ := g2Inv_none_aux hinv hf hsc
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, hrec, simRecToRO,
                  ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
                exact PMF.bind_comm _ _ _
        | deliverCommit c =>
          by_cases h1c : (1 : Fin 2) ∈ C
          · simp only [g2Step, h1c, ↓reduceIte]
            exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by
              simp only [honestStep, h1c, ↓reduceIte]
          · obtain ⟨_, hb, _⟩ := h5 h1c
            cases hrec : s.sim.recState with
            | committed hRec =>
              cases hsc : s.sim.simCommit with
              | none => have := (hb hRec hrec).1; simp [hsc] at this
              | some h =>
                cases hso : s.sim.simOpen <;>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | opened =>
              have hso_some := h3 hrec
              cases hso : s.sim.simOpen with
              | none => simp [hso] at hso_some
              | some o =>
                have hsc_some := (h2 o hso).2
                cases hsc : s.sim.simCommit with
                | none => simp [hsc] at hsc_some
                | some h =>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.pure_bind, PMF.pure_map]
            | waiting =>
              cases hsc : s.sim.simCommit with
              | some h =>
                by_cases hch : c = h <;> cases hso : s.sim.simOpen <;>
                  simp only [g2Step, g2Relate, honestStep, h1c, hrec, hsc, hso, hch, hf,
                    simRecToRO, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
              | none =>
                obtain ⟨hso, _⟩ := g2Inv_none_aux hinv hf hsc
                have hlhs : (g2Step saltBits outBits κ C
                      (.inr (.inr (.inl (.deliverCommit c)))) s).bind
                    (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
                    (dyadicSample outBits κ).eval.bind fun h =>
                      (dyadicSample saltBits κ).eval.bind fun r =>
                        PMF.pure (.inr (.inl .ack),
                          { cache := s.sim.cache, status := .pending b₀ h r,
                            opened := ph.opened,
                            recState := if c = h then .committed c else .waiting }) := by
                  simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.bind_map]
                  refine congrArg (PMF.bind _) (funext fun h => ?_)
                  by_cases hch : c = h <;>
                    simp [g2Relate, hch, hso, simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind,
                      Function.comp_apply]
                rw [hlhs, PMF.bind_comm]
                simp only [g2Relate, honestStep, h1c, hsc, hf, ↓reduceIte,
                  PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        | deliverOpen o =>
          by_cases h1c : (1 : Fin 2) ∈ C
          · simp only [g2Step, h1c, ↓reduceIte]
            exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by
              simp only [honestStep, h1c, ↓reduceIte]
          · obtain ⟨_, hb, _⟩ := h5 h1c
            cases hrec : s.sim.recState with
            | waiting =>
              cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
                simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                  simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | opened =>
              have hso_some := h3 hrec
              cases hso : s.sim.simOpen with
              | none => simp [hso] at hso_some
              | some o' =>
                have hsc_some := (h2 o' hso).2
                cases hsc : s.sim.simCommit with
                | none => simp [hsc] at hsc_some
                | some h =>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.pure_bind, PMF.pure_map]
            | committed hRec =>
              obtain ⟨hsc, hrecD, _⟩ := hb hRec hrec
              cases hop : ph.opened with
              | false =>
                have hso : s.sim.simOpen = none := h1 hop
                simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso, hop,
                  simRecToRO, Bool.false_eq_true, PMF.map, PMF.bind_bind, PMF.pure_bind,
                  Function.comp_apply]
              | true =>
                cases hso : s.sim.simOpen with
                | some o' =>
                  obtain ⟨hob, _⟩ := h2 o' hso
                  have ho_eq : (b₀, o'.2) = o' := Prod.ext hob.symm rfl
                  by_cases hoo : o = o' <;>
                    simp [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrecD,
                      hoo, ho_eq, simRecToRO]
                | none =>
                  simp only [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrecD,
                    simRecToRO, Bool.and_self, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun r => ?_)
                  by_cases hoo : o = (b₀, r) <;> simp [hoo, hop]
    · by_cases hi : i ∈ C
      · simp only [g2Step, hi, ↓reduceIte]
        refine (g2Relate_ro_comm saltBits outBits κ
          (fun v => (.inr (.inr (.inl (some v))) :
            RoutedNetR CommitmentOutput ROCommitFullNetR)) q s).trans ?_
        exact congrArg (PMF.bind _) (funext fun hs => by simp only [honestStep, hi, ↓reduceIte])
      · simp only [g2Step, hi, ↓reduceIte]
        exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, hi, ↓reduceIte]
    · simp only [g2Step]
      exact g2Relate_ro_comm saltBits outBits κ
        (fun v => (.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR)) q s
  have hinit : g2Relate saltBits outBits κ {} = PMF.pure {} := rfl
  simpa only [hinit, PMF.pure_bind] using
    ProbOracleComp.runWith_simulation_of_invariant (g2Step saltBits outBits κ C)
      (honestStep false saltBits outBits κ C) (g2Relate saltBits outBits κ) (G2Inv C)
      (fun q s hinv a s' hm => g2Step_preserves_inv saltBits outBits κ C q s hinv (a, s') hm)
      hstep prog {} (g2Inv_init C)

end Cslib.Crypto.Protocols.UC

end
