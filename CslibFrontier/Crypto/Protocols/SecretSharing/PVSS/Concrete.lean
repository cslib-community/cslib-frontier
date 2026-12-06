/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.PVSS
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete soundness of the distribution check of Schoenmakers' PVSS

`CslibFrontier.Crypto.Protocols.SecretSharing.PVSS` proves the algebra of the distribution check:
from two accepting Chaum–Pedersen transcripts with different challenges for a party, the party's
encrypted share is consistent with the commitments (`deal_fork_witness`), and consistency on an
authorized set gives one polynomial that explains the whole dealing (`extract_poly_of_dleq`). It
takes the forks as inputs. This module adds the probability: with the challenge drawn uniformly
after the dealer has committed, a dealing that no polynomial explains is accepted with probability
at most `1 / |C|`.

In `dealSoundnessGame` the dealer outputs a dealing and, for every party, a first message and a
response to each challenge (`DealProof`). One challenge is then drawn for all parties, and the
dealer wins when every party of the set `s` accepts although the dealing is not
`Dealing.ValidOn s`: no polynomial of degree at most the threshold explains the commitments and
the encrypted shares of `s`. For `s` authorized and `g ≠ 0` every dealer wins with probability at
most `1 / |C|` (`dealSoundnessGame_succWithin`), for every class of dealers: an invalid dealing is
inconsistent at some party of `s`, and that party accepts at most one challenge.

The bound is attained by `guessingDealer`, which publishes any invalid dealing and prepares first
messages that answer one guessed challenge (`succProbability_dealSoundnessGame_guessingDealer`).

The statements are information-theoretic. They concern the three-move check with a uniform
challenge, not the non-interactive scheme, and they say nothing about privacy: the published
commitments reveal `secret • g`, and privacy of the transcript is computational and open in the
underlying module.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.PVSS.Dealing.ValidOn`: one polynomial explains the
  commitments and the encrypted shares of a set of parties.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.DealProof`,
  `Cslib.Crypto.Protocols.SecretSharing.PVSS.DealProof.AcceptedBy`: a dealer's output, and its
  acceptance by a set of parties at a challenge.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.dealSoundnessGame`: the soundness game.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.guessingDealer`: the dealer that guesses the challenge.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.PVSS.Dealing.validOn_of_consistent`: consistency at every
  party of an authorized set gives validity on the set.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.dealSoundnessGame_succWithin`: soundness error
  `1 / |C|`.
* `Cslib.Crypto.Protocols.SecretSharing.PVSS.succProbability_dealSoundnessGame_guessingDealer`:
  the guessing dealer wins with probability exactly `1 / |C|`.

## References

The scheme is Schoenmakers' PVSS as formalized in the underlying module, which states that no copy
of the source was checked; none was consulted here. The game and its error are this module's
formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.PVSS

open Cslib Cslib.Probability Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal ENNReal

section Fixed

variable {q : ℕ} [Fact q.Prime] {Party G C : Type} [Fintype Party] [AddCommGroup G]
  [Module (ZMod q) G] [DecidableEq G] {setup : Setup q Party G}

/-- The dealing is valid on the set `s`: one coefficient vector `a` explains every commitment
`d.commit j = a j • setup.g` and the encrypted share `evalPoly setup.shamir a i • pk i` of every
party `i ∈ s`. -/
@[expose] def Dealing.ValidOn (pk : Party → G) (d : Dealing setup) (s : Finset Party) : Prop :=
  ∃ a : Fin (setup.shamir.threshold + 1) → ZMod q,
    (∀ j, d.commit j = a j • setup.g) ∧ ∀ i ∈ s, d.encShare i = evalPoly setup.shamir a i • pk i

omit [DecidableEq G] in
/-- When `setup.g ≠ 0`, a dealing whose statement is true at every party of an authorized set `s`
is valid on `s`: the witnesses give forks, and `extract_poly_of_dleq` interpolates them. -/
theorem Dealing.validOn_of_consistent (hg : setup.g ≠ 0) (pk : Party → G) (d : Dealing setup)
    {s : Finset Party} (hs : Shamir.authorized setup.shamir s)
    (h : ∀ i ∈ s, ∃ β : ZMod q,
      β • setup.g = evalCommit setup d.commit i ∧ β • pk i = d.encShare i) :
    d.ValidOn pk s := by
  classical
  choose β hβ using fun i : s => h i.val i.property
  obtain ⟨a, ha, henc⟩ := extract_poly_of_dleq (Function.Embedding.refl (ZMod q)) setup pk d hs
    (fun i => ⟨(0, 0), 0, 0, 1, β i, zero_ne_one⟩) fun i => by
      simp [DleqFork.AcceptsOn, dealStatement, hβ i]
  exact ⟨a, ha, henc hg⟩

/-- A dealer's output in the soundness game: a dealing and, for every party, the first message of
the Chaum–Pedersen proof and the response to each challenge. -/
structure DealProof (setup : Setup q Party G) (C : Type) where
  /-- The published dealing. -/
  dealing : Dealing setup
  /-- The first message of the proof for each party. -/
  commit : Party → G × G
  /-- The response of the proof for each party, to each challenge. -/
  respond : Party → C → ZMod q

/-- Every party of `s` accepts its proof at the challenge `c`. -/
@[expose] def DealProof.AcceptedBy (ι : C ↪ ZMod q) (pk : Party → G) (p : DealProof setup C)
    (s : Finset Party) (c : C) : Prop :=
  ∀ i ∈ s, dealCheck ι setup pk p.dealing i ⟨p.commit i, c, p.respond i c⟩ = true

/-- The soundness game of the distribution check: the dealer outputs a `DealProof`, one uniform
challenge is drawn for all parties, and the dealer wins when every party of `s` accepts although
the dealing is not valid on `s`. -/
@[expose] noncomputable def dealSoundnessGame [Fintype C] [Nonempty C] (ι : C ↪ ZMod q)
    (pk : Party → G) (s : Finset Party) (A : ProbComp (DealProof setup C)) : Game :=
  open scoped Classical in
  A.eval.bind fun p => (PMF.uniformOfFintype C).map fun c =>
    decide (p.AcceptedBy ι pk s c ∧ ¬ p.dealing.ValidOn pk s)

/-- The dealer that publishes the dealing `d` and, for every party, the first message that the
response `0` answers at the guessed challenge `c₀`. -/
@[expose] def guessingDealer (ι : C ↪ ZMod q) (d : Dealing setup) (c₀ : C) :
    DealProof setup C where
  dealing := d
  commit i := (-(ι c₀ • evalCommit setup d.commit i), -(ι c₀ • d.encShare i))
  respond _ _ := 0

open scoped Classical in
/-- For a dealing that is not valid on an authorized set `s`, the parties of `s` all accept a
uniform challenge with probability at most `1 / |C|`: some party's statement is false, and by
`deal_fork_witness` it accepts at most one challenge. -/
private theorem DealProof.map_acceptedBy_apply_true_le [Fintype C] [Nonempty C] (ι : C ↪ ZMod q)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s) (p : DealProof setup C)
    (hp : ¬ p.dealing.ValidOn pk s) :
    ((PMF.uniformOfFintype C).map fun c => decide (p.AcceptedBy ι pk s c)) true ≤
      (Fintype.card C : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi, hinc⟩ : ∃ i ∈ s, ¬ ∃ β : ZMod q,
      β • setup.g = evalCommit setup p.dealing.commit i ∧ β • pk i = p.dealing.encShare i := by
    by_contra hall
    exact hp (Dealing.validOn_of_consistent hg pk p.dealing hs fun i hi =>
      not_not.mp fun hn => hall ⟨i, hi, hn⟩)
  refine PMF.uniformOfFintype_bind_pure_apply_true_le fun c₁ h₁ c₂ h₂ => ?_
  by_contra hne
  have hacc : ∀ c, p.AcceptedBy ι pk s c →
      (chaumPedersen ι setup.g).Accepts (dealStatement setup pk p.dealing i) (p.commit i) c
        (p.respond i c) := fun c hc =>
    (dealCheck_eq_accepts ι setup pk p.dealing i ⟨p.commit i, c, p.respond i c⟩).mp (hc i hi)
  exact hinc (deal_fork_witness ι setup pk p.dealing i
    ⟨p.commit i, c₁, p.respond i c₁, c₂, p.respond i c₂, hne⟩
    ⟨hacc c₁ (of_decide_eq_true h₁), hacc c₂ (of_decide_eq_true h₂)⟩)

/-- **The soundness error is attained.** For a dealing `d` that is not valid on the authorized set
`s`, the dealer that guesses the challenge wins `dealSoundnessGame` with probability exactly
`1 / |C|`. -/
theorem succProbability_dealSoundnessGame_guessingDealer [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s) (d : Dealing setup) (hd : ¬ d.ValidOn pk s) (c₀ : C) :
    Game.succProbability (dealSoundnessGame ι pk s (pure (guessingDealer ι d c₀))) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  classical
  have hiff : ∀ c, (guessingDealer ι d c₀).AcceptedBy ι pk s c ↔ c = c₀ := by
    intro c
    constructor
    · intro hc
      by_contra hne
      have hacc : ∀ i ∈ s,
          0 = -(ι c₀ • evalCommit setup d.commit i) + ι c • evalCommit setup d.commit i ∧
            0 = -(ι c₀ • d.encShare i) + ι c • d.encShare i := fun i hi => by
        simpa [dealCheck, dleqCheck, dealStatement, guessingDealer] using hc i hi
      let setup₀ : Setup q Party G := ⟨setup.shamir, 0, setup.h⟩
      let d₀ : Dealing setup₀ := ⟨d.commit, d.encShare⟩
      have hev : ∀ i, evalCommit ⟨setup.shamir, 0, setup.h⟩ d.commit i =
          evalCommit setup d.commit i := fun _ => rfl
      have hfork : ∀ i : s,
          DleqFork.AcceptsOn ι setup₀.g (dealStatement setup₀ pk d₀ i.val)
            ⟨(guessingDealer ι d c₀).commit i.val, c, 0, c₀, 0, hne⟩ := fun i =>
        ⟨by simpa [dealStatement, guessingDealer, setup₀, d₀, hev, chaumPedersen_accepts_iff]
            using hacc i.val i.property,
          by simp [dealStatement, guessingDealer, setup₀, d₀, hev, chaumPedersen_accepts_iff]⟩
      obtain ⟨a, ha, -⟩ := extract_poly_of_dleq ι setup₀ pk d₀ hs _ hfork
      refine hd ⟨0, fun j => by simpa [setup₀, d₀] using ha j, fun i hi => ?_⟩
      have hsub : (ι c - ι c₀) • d.encShare i = 0 := by
        rw [sub_smul, sub_eq_neg_add]
        exact (hacc i hi).2.symm
      have henc : d.encShare i = 0 :=
        (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ι.injective.ne hne))
      simp [henc, evalPoly]
    · rintro rfl i _
      simp [dealCheck, dleqCheck, dealStatement, guessingDealer]
  have hgame : dealSoundnessGame ι pk s (pure (guessingDealer ι d c₀)) =
      (PMF.uniformOfFintype C).map fun c => decide (c = c₀) := by
    simp only [dealSoundnessGame, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg (fun f => (PMF.uniformOfFintype C).map f) (funext fun c => ?_)
    exact decide_eq_decide.mpr ⟨fun h => (hiff c).mp h.1, fun h => ⟨(hiff c).mpr h, hd⟩⟩
  rw [hgame, Game.succProbability, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
  simp

end Fixed

variable {Resource : Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
  {Party G C : ℕ → Type} [∀ κ, Fintype (Party κ)] [∀ κ, AddCommGroup (G κ)]
  [∀ κ, Module (ZMod (q κ)) (G κ)] [∀ κ, DecidableEq (G κ)] [∀ κ, Fintype (C κ)]
  [∀ κ, Nonempty (C κ)]

/-- **Soundness of the distribution check, concretely.** When `g ≠ 0` and the set `s κ` is
authorized, every dealer wins `dealSoundnessGame` with probability at most `1 / |C|`, for every
class of dealers: a dealing accepted by `s κ` is valid on `s κ` except with that probability. -/
theorem dealSoundnessGame_succWithin (ι : ∀ κ, C κ ↪ ZMod (q κ))
    (setup : ∀ κ, Setup (q κ) (Party κ) (G κ)) (hg : ∀ κ, (setup κ).g ≠ 0)
    (pk : ∀ κ, Party κ → G κ) (s : ∀ κ, Finset (Party κ))
    (hs : ∀ κ, Shamir.authorized (setup κ).shamir (s κ))
    (Within : ℕ → Resource → (∀ κ, ProbComp (DealProof (setup κ) (C κ))) → Prop) :
    Game.SuccWithin (fun A κ => dealSoundnessGame (ι κ) (pk κ) (s κ) (A κ)) Within
      (fun κ _ => (Fintype.card (C κ) : ℝ≥0)⁻¹) := fun κ _ A _ => by
  classical
  have hle : (dealSoundnessGame (ι κ) (pk κ) (s κ) (A κ)) true ≤
      (Fintype.card (C κ) : ℝ≥0∞)⁻¹ := by
    refine PMF.bind_apply_le_on_support _ fun p _ => ?_
    by_cases hp : p.dealing.ValidOn (pk κ) (s κ)
    · simp [hp]
    · refine le_trans (PMF.map_true_mono _ fun c _ hc => ?_)
        (DealProof.map_acceptedBy_apply_true_le (ι κ) (hg κ) (pk κ) (hs κ) p hp)
      exact decide_eq_true (of_decide_eq_true hc).1
  exact (ENNReal.toNNReal_mono (by simp) hle).trans_eq (by simp)

end Cslib.Crypto.Protocols.SecretSharing.PVSS
