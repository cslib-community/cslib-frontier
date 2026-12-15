/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Protocols.MPC.CleveComputational
public import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete Security, Finite-Control Budgets, and Round Bounds for Computational Coin Flipping

This module develops concrete, non-asymptotic security bounds, finite-control adversary resource
models, round-count lower bounds, zero-round honest-bias characterizations, and fixed-`n`
impossibility theorems for `CslibFrontier/Crypto/Protocols/MPC/CleveComputational.lean` (`#11047`):

1. **Finite-control deterministic and faulty-party resource models (`DetControlProfile`,
   `FaultyControlProfile`, `WithinFaultyControl`):**
   * `DetControlProfile` bounds work-tape count `k`, control-state cardinality `Nat.card State`,
     and length-indexed time and space schedules `(time, space)` on `Turing.MultiTapeTM` via
     `WithinDetControlProfile`.
   * `FaultyControlProfile` bundles a finite-control `ControlTime.ControlProfile` for `init`,
     `DetControlProfile`s for `(send, recv, output)`, per-step `stateGrowth`, and per-parameter
     `adviceLen` (`WithinFaultyMachine`, `WithinFaultyControl`), ruling out `#5285` non-uniform
     control-state inflation (`WithinDetControlProfile.pos_states`,
     `WithinFaultyMachine.pos_states`).
   * `WithinFaultyMachine.isPPT` and `exists_faultyControlProfile_of_isPPT` give a bidirectional
     bridge between uniform `FaultyParty.IsPPT` and polynomial `FaultyControlProfile`s.
2. **Concrete `Game.Concrete` interface and asymptotic recovery:**
   * `BitSelectionScheme.corruptAGame` and `BitSelectionScheme.corruptBGame` expose adversarial
     output distributions as `Cslib.Crypto.Game`, matching `biasAgainstA`/`biasAgainstB` under
     `Game.guessingAdvantage` and arbitrary target probability `p : I` under
     `Game.advantage ... (Probability.PMF.coin p)`.
   * `BitSelectionScheme.isSecure_of_controlWithin` and
     `MultiBitSelectionScheme.isCoalitionSecure_of_controlWithin` recover asymptotic
     `BitSelectionScheme.IsSecure` and `MultiBitSelectionScheme.IsCoalitionSecure` from negligible
     finite-control concrete bounds.
3. **Reference-`p` concrete advantage bounds and round-count lower bounds:**
   * `cleve_twoParty_advantage_coin_lower_bound` and `cleve_multiparty_partition_coin_lower_bound`
     prove non-asymptotic concrete `Game.advantage ... (coin p)` lower bounds for arbitrary `p : I`.
   * `cleve_twoParty_rounds_lower_bound` / `cleve_twoParty_nat_rounds_lower_bound` and
     `cleve_multiparty_steps_lower_bound` / `cleve_multiparty_nat_steps_lower_bound` show that
     achieving `ε`-consistency with concrete bias at most `δ > 0` requires at least
     `⌈(ε / δ - 1) / 4⌉` rounds (or sequential protocol steps).
4. **Exact zero-round computational trade-off and positive characterization (`S.rounds n = 0`):**
   * `agreeProb_sub_half_eq_of_rounds_eq_zero`, `cleve_twoParty_zero_round_tradeoff`, and
     `cleve_twoParty_zero_round_honest_bias` prove the independent-product identity, the
     computational `pA ≤ 1 - agree ∨ agree ≤ pA` trade-off, and simultaneous bias on both honest
     outputs without adaptive aborts.
   * `zero_rounds_indistinguishableWithin_of_honest_coin` establishes `0`-error concrete security
     for `0`-round schemes whose honest parties both output `coin p`.
5. **Fixed-`n` finite-control impossibility (two-party and multiparty):**
   * `cleve_twoParty_concrete_impossibility`,
     `cleve_multiparty_half_concrete_impossibility`, and
     `cleve_multiparty_two_t_concrete_impossibility` refute concrete `(WithinFaultyControl, ε)`
     security against `coin p` at any fixed security parameter `n` whose error budget lies below
     `(agree - 1 / 2 - |p - 1 / 2|) / (4 * R + 1)`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.DetControlProfile`,
  `.WithinDetControlProfile`: finite-control deterministic Turing machine resource profiles.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.FaultyControlProfile`,
  `.WithinFaultyMachine`, `.WithinFaultyControl`: finite-control resource profiles for uniform
  `FaultyParty` adversaries and advice strings.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.BitSelectionScheme.corruptAGame`,
  `.BitSelectionScheme.corruptBGame`, `.BitSelectionScheme.agreeProb`,
  `.BitSelectionScheme.honestOutAProb`, `.BitSelectionScheme.honestOutBProb`,
  `.MultiBitSelectionScheme.agreeProb`: game-level concrete views and agreement probabilities.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleveAdviceBound`: exact encoded advice length
  sufficient for Cleve's two-party fail-stop strategies.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.WithinDetControlProfile.pos_states`,
  `.WithinDetControlProfile.computableInPolyTime`,
  `.exists_withinDetControlProfile_of_computableInPolyTime`,
  `.WithinFaultyMachine.isPPT`, `.exists_faultyControlProfile_of_isPPT`: finite-control resource
  equivalences and zero-state non-vacuity.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.BitSelectionScheme.isSecure_of_controlWithin`,
  `.MultiBitSelectionScheme.isCoalitionSecure_of_controlWithin`: concrete-to-asymptotic
  security recovery under finite-control `WithinFaultyControl`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_advantage_coin_lower_bound`,
  `.cleve_multiparty_partition_coin_lower_bound`: concrete `Game.advantage ... (coin p)` lower
  bounds.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_rounds_lower_bound`,
  `.cleve_twoParty_nat_rounds_lower_bound`, `.cleve_multiparty_steps_lower_bound`,
  `.cleve_multiparty_nat_steps_lower_bound`: concrete round-count and step-count lower bounds.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_zero_round_tradeoff`,
  `.cleve_twoParty_zero_round_honest_bias`, `.honestOutAProb_eq_of_rounds_eq_zero`,
  `.honestOutBProb_eq_of_rounds_eq_zero`, `.biasAgainst_cleveFaulty_zero_rounds`,
  `.zero_rounds_indistinguishableWithin_of_honest_coin`: exact zero-round computational trade-offs
  and positive characterization.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_concrete_impossibility`,
  `.cleve_multiparty_half_concrete_impossibility`,
  `.cleve_multiparty_two_t_concrete_impossibility`: fixed-`n` concrete finite-control impossibility
  for two-party and multiparty coin flipping.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 and 3.1–3.2, pp. 364–368.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open Cslib.Probability.ControlTime
open scoped ENNReal NNReal unitInterval

/-! ### 1. Finite-control resource profiles for `FaultyParty` -/

/-- Concrete finite-control resource profile for deterministic multi-tape Turing machines,
bounding work-tape count `tapes`, control-state cardinality `states`, and input-length-indexed
time and space bounds `(time, space)`. -/
structure DetControlProfile where
  /-- Maximum number of work tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Step bound indexed by encoded input length. -/
  time : ℕ → ℕ
  /-- Work-tape space bound indexed by encoded input length. -/
  space : ℕ → ℕ

namespace DetControlProfile

/-- Componentwise ordering on deterministic finite-control profiles. -/
@[expose] def Le (a b : DetControlProfile) : Prop :=
  a.tapes ≤ b.tapes ∧ a.states ≤ b.states ∧ (∀ m, a.time m ≤ b.time m) ∧
    ∀ m, a.space m ≤ b.space m

/-- A deterministic finite-control profile is polynomial when both `time` and `space` are
polynomially bounded in the encoded input length (while `tapes` and `states` are fixed constants).
-/
@[expose] def IsPolynomial (d : DetControlProfile) : Prop :=
  PolynomiallyBounded d.time ∧ PolynomiallyBounded d.space

end DetControlProfile

/-- Deterministic finite-control realization of `f` within `(d.tapes, d.states, d.time, d.space)`.
Fixing `(d.tapes, d.states)` prevents `n`-dependent hardwired table inflation (`#5285`). -/
@[expose] def WithinDetControlProfile {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (d : DetControlProfile) (f : α → β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
    k ≤ d.tapes ∧ Nat.card State ≤ d.states ∧
    tm.ComputesFunInTimeAndSpace input output f
      (fun a => d.time (input a).length) (fun a => d.space (input a).length)

namespace WithinDetControlProfile

/-- Enlarging a deterministic finite-control profile componentwise preserves admissibility. -/
theorem mono {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {d₁ d₂ : DetControlProfile} {f : α → β}
    (h : WithinDetControlProfile input output d₁ f) (hle : d₁.Le d₂) :
    WithinDetControlProfile input output d₂ f := by
  rcases h with ⟨k, State, hfin, tm, hk, hs, hcomp⟩
  exact ⟨k, State, hfin, tm, hk.trans hle.1, hs.trans hle.2.1,
    hcomp.mono (fun a => hle.2.2.1 _) (fun a => hle.2.2.2 _)⟩

/-- Every deterministic finite-control realization uses strictly positive control states, because
every `MultiTapeTM` has an initial state `q₀`. -/
theorem pos_states {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {d : DetControlProfile} {f : α → β} (h : WithinDetControlProfile input output d f) :
    0 < d.states := by
  rcases h with ⟨_, State, _, tm, _, hs, _⟩
  have : Nonempty State := ⟨tm.q₀⟩
  exact Nat.lt_of_lt_of_le Nat.card_pos hs

/-- Zero control states cannot realize any deterministic function. -/
theorem not_zero_states {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tapes : ℕ} {time space : ℕ → ℕ} {f : α → β} :
    ¬ WithinDetControlProfile input output ⟨tapes, 0, time, space⟩ f :=
  fun h => (Nat.not_lt_zero 0) (pos_states h)

/-- A deterministic finite-control realization with polynomial `time` and `space` schedules is
`ComputableInPolyTime`. -/
theorem computableInPolyTime {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {d : DetControlProfile} {f : α → β}
    (hd : d.IsPolynomial) (h : WithinDetControlProfile input output d f) :
    ComputableInPolyTime f input output := by
  rcases h with ⟨k, State, hfin, tm, _, _, hcomp⟩
  exact ⟨d.time, d.space, hd.1, hd.2, k, State, hfin, tm, hcomp⟩

end WithinDetControlProfile

/-- Every `ComputableInPolyTime` function admits a polynomial deterministic finite-control
profile. -/
theorem exists_withinDetControlProfile_of_computableInPolyTime {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f input output) :
    ∃ d : DetControlProfile, d.IsPolynomial ∧ WithinDetControlProfile input output d f := by
  rcases hf.exists_bounds with ⟨t, s, ht, hs, k, State, hfin, tm, hcomp⟩
  exact ⟨⟨k, Nat.card State, t, s⟩, ⟨ht, hs⟩, k, State, hfin, tm, le_rfl, le_rfl, hcomp⟩

/-- Concrete finite-control resource profile for a `FaultyParty` and its advice string at security
parameter `n`. -/
structure FaultyControlProfile where
  /-- Finite-control profile for the randomized `init` stage. -/
  init : ControlProfile
  /-- Deterministic finite-control profile for `send`. -/
  send : DetControlProfile
  /-- Deterministic finite-control profile for `recv`. -/
  recv : DetControlProfile
  /-- Deterministic finite-control profile for `output`. -/
  output : DetControlProfile
  /-- Additive per-round state-length growth budget indexed by security parameter `n`. -/
  stateGrowth : ℕ → ℕ
  /-- Encoded advice-length cap indexed by security parameter `n`. -/
  adviceLen : ℕ → ℕ

namespace FaultyControlProfile

/-- Componentwise ordering on `FaultyControlProfile`. -/
@[expose] def Le (P₁ P₂ : FaultyControlProfile) : Prop :=
  P₁.init.tapes ≤ P₂.init.tapes ∧ P₁.init.states ≤ P₂.init.states ∧
    (∀ m, P₁.init.profile m ≤ P₂.init.profile m) ∧
    P₁.send.Le P₂.send ∧ P₁.recv.Le P₂.recv ∧ P₁.output.Le P₂.output ∧
    (∀ n, P₁.stateGrowth n ≤ P₂.stateGrowth n) ∧ (∀ n, P₁.adviceLen n ≤ P₂.adviceLen n)

/-- A `FaultyControlProfile` is polynomial when all stage schedules, `stateGrowth`, and
`adviceLen` are polynomially bounded (while tape counts and state cardinalities are fixed). -/
@[expose] def IsPolynomial (P : FaultyControlProfile) : Prop :=
  PolynomiallyBounded P.init.profile ∧ P.send.IsPolynomial ∧ P.recv.IsPolynomial ∧
    P.output.IsPolynomial ∧ PolynomiallyBounded P.stateGrowth ∧ PolynomiallyBounded P.adviceLen

end FaultyControlProfile

/-- Machine-level finite-control admissibility for a uniform `FaultyParty` under `P` (independent
of the specific advice string `adv`). -/
@[expose] def WithinFaultyMachine (P : FaultyControlProfile) (F : FaultyParty) : Prop :=
  WithinControlProfile (Encoding.encProd encUnary F.encAdvice) F.encState 0 P.init
      (fun p => F.init p.1 p.2) ∧
    WithinDetControlProfile (encPartySendInput F.State F.encState)
      (Encoding.encProd F.encState Encoding.encBits) P.send
      (fun x => F.send x.secParam x.round x.state) ∧
    WithinDetControlProfile (encPartyRecvInput F.State F.encState) F.encState P.recv
      (fun x => F.recv x.secParam x.round x.state x.msg) ∧
    WithinDetControlProfile (encPartyOutputInput F.State F.encState) Encoding.encBool P.output
      (fun x => F.output x.secParam x.state) ∧
    (∀ n j st, (F.encState (F.send n j st).1).length ≤ (F.encState st).length + P.stateGrowth n) ∧
    (∀ n j st, (F.encState (F.recv n j st [])).length ≤ (F.encState st).length + P.stateGrowth n)

/-- Full finite-control admissibility at security parameter `n` for an adversary pair
`⟨F, adv⟩ : Σ F : FaultyParty, F.Advice`. -/
@[expose] def WithinFaultyControl (n : ℕ) (P : FaultyControlProfile)
    (A : Σ F : FaultyParty, F.Advice) : Prop :=
  WithinFaultyMachine P A.1 ∧ (A.1.encAdvice A.2).length ≤ P.adviceLen n

namespace WithinFaultyMachine

/-- Enlarging `FaultyControlProfile` componentwise preserves `WithinFaultyMachine`. -/
theorem mono {P₁ P₂ : FaultyControlProfile} {F : FaultyParty}
    (h : WithinFaultyMachine P₁ F) (hle : P₁.Le P₂) :
    WithinFaultyMachine P₂ F := by
  rcases h with ⟨hinit, hsend, hrecv, hout, hgs, hgr⟩
  refine ⟨hinit.mono hle.1 hle.2.1 (fun _ => hle.2.2.1 _), hsend.mono hle.2.2.2.1,
    hrecv.mono hle.2.2.2.2.1, hout.mono hle.2.2.2.2.2.1, fun n j st => ?_, fun n j st => ?_⟩
  · exact (hgs n j st).trans (Nat.add_le_add_left (hle.2.2.2.2.2.2.1 n) _)
  · exact (hgr n j st).trans (Nat.add_le_add_left (hle.2.2.2.2.2.2.1 n) _)

/-- Every finite-control faulty party has strictly positive state-space bounds across all four
machine components (`init`, `send`, `recv`, `output`). -/
theorem pos_states {P : FaultyControlProfile} {F : FaultyParty} (h : WithinFaultyMachine P F) :
    0 < P.init.states ∧ 0 < P.send.states ∧ 0 < P.recv.states ∧ 0 < P.output.states := by
  rcases h with ⟨hinit, hsend, hrecv, hout, _, _⟩
  refine ⟨?_, hsend.pos_states, hrecv.pos_states, hout.pos_states⟩
  by_contra hzero
  have hz : P.init.states = 0 := by omega
  rcases hinit with ⟨k, State, _, machine, _, hcard, _⟩
  have : Nonempty State := ⟨machine.initial⟩
  have hpos : 0 < Nat.card State := Nat.card_pos
  omega

private theorem polyBounded_profile {α : Type} {enc : α ↪ List Bool} {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    PolyBounded (fun a => (enc a).length) (fun a => f (enc a).length) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact PolyBounded.of_forall_le c d fun a => hle (enc a).length

/-- Every `WithinFaultyMachine` realization under a polynomial `FaultyControlProfile` yields
`FaultyParty.IsPPT`. -/
theorem isPPT {P : FaultyControlProfile} {F : FaultyParty}
    (hP : P.IsPolynomial) (h : WithinFaultyMachine P F) : F.IsPPT := by
  rcases h with ⟨hinit, hsend, hrecv, hout, hgs, hgr⟩
  refine ⟨?_, hsend.computableInPolyTime hP.2.1, hrecv.computableInPolyTime hP.2.2.1,
    hout.computableInPolyTime hP.2.2.2.1, ⟨P.stateGrowth, hP.2.2.2.2.1, hgs, hgr⟩⟩
  exact hinit.computesInTimeOn.isPPTOn (polyBounded_profile hP.1)

end WithinFaultyMachine

/-- Enlarging `FaultyControlProfile` preserves `WithinFaultyControl`. -/
theorem WithinFaultyControl.mono {n : ℕ} {P₁ P₂ : FaultyControlProfile}
    {A : Σ F : FaultyParty, F.Advice} (h : WithinFaultyControl n P₁ A) (hle : P₁.Le P₂) :
    WithinFaultyControl n P₂ A :=
  ⟨h.1.mono hle, h.2.trans (hle.2.2.2.2.2.2.2 n)⟩

/-- Every uniform PPT faulty party `F.IsPPT` together with any polynomial advice-length bound `B`
admits a polynomial `FaultyControlProfile` satisfying `WithinFaultyMachine`. -/
theorem exists_faultyControlProfile_of_isPPT (F : FaultyParty) (hF : F.IsPPT)
    (B : ℕ → ℕ) (hB : PolynomiallyBounded B) :
    ∃ P : FaultyControlProfile, P.IsPolynomial ∧ P.adviceLen = B ∧ WithinFaultyMachine P F := by
  obtain ⟨bInit, hbInit, hwInit⟩ := exists_withinControlProfile_of_isPPTOn hF.init_ppt
  obtain ⟨dSend, hdSend, hwSend⟩ :=
    exists_withinDetControlProfile_of_computableInPolyTime hF.send_poly
  obtain ⟨dRecv, hdRecv, hwRecv⟩ :=
    exists_withinDetControlProfile_of_computableInPolyTime hF.recv_poly
  obtain ⟨dOut, hdOut, hwOut⟩ :=
    exists_withinDetControlProfile_of_computableInPolyTime hF.output_poly
  obtain ⟨g, hg, hgs, hgr⟩ := hF.state_growth
  exact ⟨⟨bInit, dSend, dRecv, dOut, g, B⟩, ⟨hbInit, hdSend, hdRecv, hdOut, hg, hB⟩, rfl,
    hwInit 0, hwSend, hwRecv, hwOut, hgs, hgr⟩

/-- Every uniform PPT faulty party `F.IsPPT` and polynomial advice bound `B` gives a uniform
polynomial `FaultyControlProfile` covering `⟨F, adv⟩` at every `n` and `adv` with
`(F.encAdvice adv).length ≤ B n`. -/
theorem exists_faultyControlProfile_of_isPPT_advice (F : FaultyParty) (hF : F.IsPPT)
    (B : ℕ → ℕ) (hB : PolynomiallyBounded B) :
    ∃ P : FaultyControlProfile, P.IsPolynomial ∧ P.adviceLen = B ∧
      ∀ n adv, (F.encAdvice adv).length ≤ B n → WithinFaultyControl n P ⟨F, adv⟩ := by
  obtain ⟨P, hP, rfl, hmach⟩ := exists_faultyControlProfile_of_isPPT F hF B hB
  exact ⟨P, hP, rfl, fun _ _ hadv => ⟨hmach, hadv⟩⟩

/-! ### 2. `Game.Concrete` interface and asymptotic recovery -/

namespace BitSelectionScheme

/-- Game distribution of party `B`'s output when party `A` is corrupted by `A.1` with advice
`A.2`. -/
@[expose] noncomputable def corruptAGame (S : BitSelectionScheme)
    (A : Σ F : FaultyParty, F.Advice) (n : ℕ) : Game :=
  (ProbComp.eval (execInteractive (A.1.withAdvice A.2) S.partyB (S.rounds n) n)).map Prod.snd

/-- Game distribution of party `A`'s output when party `B` is corrupted by `A.1` with advice
`A.2`. -/
@[expose] noncomputable def corruptBGame (S : BitSelectionScheme)
    (A : Σ F : FaultyParty, F.Advice) (n : ℕ) : Game :=
  (ProbComp.eval (execInteractive S.partyA (A.1.withAdvice A.2) (S.rounds n) n)).map Prod.fst

/-- Honest agreement probability `Pr[outA = outB]` at security parameter `n`. -/
@[expose] noncomputable def agreeProb (S : BitSelectionScheme) (n : ℕ) : ℝ :=
  (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal

/-- Honest output marginal probability `Pr[outA = true]` at security parameter `n`. -/
@[expose] noncomputable def honestOutAProb (S : BitSelectionScheme) (n : ℕ) : ℝ :=
  (((ProbComp.eval (S.honestRun n)).map Prod.fst) true).toReal

/-- Honest output marginal probability `Pr[outB = true]` at security parameter `n`. -/
@[expose] noncomputable def honestOutBProb (S : BitSelectionScheme) (n : ℕ) : ℝ :=
  (((ProbComp.eval (S.honestRun n)).map Prod.snd) true).toReal

end BitSelectionScheme

/-- Honest agreement probability `Pr[out rep₀ = out rep₁]` for a multiparty scheme `M` at security
parameter `n`. -/
@[expose] noncomputable def MultiBitSelectionScheme.agreeProb {m : ℕ}
    (M : MultiBitSelectionScheme m) (rep₀ rep₁ : Fin m) (n : ℕ) : ℝ :=
  (((ProbComp.eval (M.honestRun n)).map fun out => decide (out rep₀ = out rep₁)) true).toReal

/-- The `Game.guessingAdvantage` of `S.corruptAGame ⟨F, adv⟩ n` equals `S.biasAgainstA F adv n`.
-/
theorem coe_guessingAdvantage_corruptAGame (S : BitSelectionScheme) (F : FaultyParty)
    (adv : F.Advice) (n : ℕ) :
    (Game.guessingAdvantage (S.corruptAGame ⟨F, adv⟩ n) : ℝ) = S.biasAgainstA F adv n := by
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  rfl

/-- The `Game.guessingAdvantage` of `S.corruptBGame ⟨F, adv⟩ n` equals `S.biasAgainstB F adv n`.
-/
theorem coe_guessingAdvantage_corruptBGame (S : BitSelectionScheme) (F : FaultyParty)
    (adv : F.Advice) (n : ℕ) :
    (Game.guessingAdvantage (S.corruptBGame ⟨F, adv⟩ n) : ℝ) = S.biasAgainstB F adv n := by
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  rfl

/-- The `Game.advantage` of `S.corruptAGame ⟨F, adv⟩ n` against `PMF.coin p` is the real distance
of party `B`'s output probability from `(p : ℝ)`. -/
theorem coe_advantage_coin_corruptAGame (S : BitSelectionScheme) (F : FaultyParty)
    (adv : F.Advice) (n : ℕ) (p : I) :
    (Game.advantage (S.corruptAGame ⟨F, adv⟩ n) (coin p) : ℝ) =
      |((S.corruptAGame ⟨F, adv⟩ n) true).toReal - (p : ℝ)| := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, coin_apply_toReal]
  simp only [↓reduceIte]

/-- The `Game.advantage` of `S.corruptBGame ⟨F, adv⟩ n` against `PMF.coin p` is the real distance
of party `A`'s output probability from `(p : ℝ)`. -/
theorem coe_advantage_coin_corruptBGame (S : BitSelectionScheme) (F : FaultyParty)
    (adv : F.Advice) (n : ℕ) (p : I) :
    (Game.advantage (S.corruptBGame ⟨F, adv⟩ n) (coin p) : ℝ) =
      |((S.corruptBGame ⟨F, adv⟩ n) true).toReal - (p : ℝ)| := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, coin_apply_toReal]
  simp only [↓reduceIte]

/-- **Concrete-to-asymptotic recovery (two-party):** finite-control concrete
`Game.IndistinguishableWithin` bounds on both `S.corruptAGame` and `S.corruptBGame` against a fair
coin with an error surface `ε n P` that is negligible for every polynomial `FaultyControlProfile`
imply uniform `BitSelectionScheme.IsSecure`. -/
theorem BitSelectionScheme.isSecure_of_controlWithin (S : BitSelectionScheme)
    {ε : ℕ → FaultyControlProfile → ℝ≥0}
    (hA : Game.IndistinguishableWithin S.corruptAGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl ε)
    (hB : Game.IndistinguishableWithin S.corruptBGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl ε)
    (hneg : ∀ P : FaultyControlProfile, P.IsPolynomial → Negligible fun n => ε n P) :
    S.IsSecure := by
  intro F hF B hBpoly
  obtain ⟨P, hP, _, hcov⟩ := exists_faultyControlProfile_of_isPPT_advice F hF B hBpoly
  refine ⟨fun n => ε n P, hneg P hP, fun n adv hadv => ⟨?_, ?_⟩⟩
  · have hw := hcov n adv hadv
    rw [← coe_guessingAdvantage_corruptAGame]
    exact NNReal.coe_le_coe.mpr (hA n P ⟨F, adv⟩ hw)
  · have hw := hcov n adv hadv
    rw [← coe_guessingAdvantage_corruptBGame]
    exact NNReal.coe_le_coe.mpr (hB n P ⟨F, adv⟩ hw)

/-- **Concrete-to-asymptotic recovery (multiparty):** finite-control concrete
`Game.IndistinguishableWithin` bounds across every `t`-bounded partition `side` recover uniform
`MultiBitSelectionScheme.IsCoalitionSecure`. -/
theorem MultiBitSelectionScheme.isCoalitionSecure_of_controlWithin {m t : ℕ}
    (M : MultiBitSelectionScheme m) {ε : ℕ → FaultyControlProfile → ℝ≥0}
    (hA : ∀ (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
      (rep₁ : Fin m) (hrep₁ : side rep₁ = 1), (Finset.univ.filter fun i => side i = 0).card ≤ t →
      Game.IndistinguishableWithin (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptAGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl ε)
    (hB : ∀ (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
      (rep₁ : Fin m) (hrep₁ : side rep₁ = 1), (Finset.univ.filter fun i => side i = 1).card ≤ t →
      Game.IndistinguishableWithin (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptBGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl ε)
    (hneg : ∀ P : FaultyControlProfile, P.IsPolynomial → Negligible fun n => ε n P) :
    M.IsCoalitionSecure t := by
  intro side rep₀ hrep₀ rep₁ hrep₁ F hF B hBpoly
  obtain ⟨P, hP, _, hcov⟩ := exists_faultyControlProfile_of_isPPT_advice F hF B hBpoly
  refine ⟨fun hcard => ⟨fun n => ε n P, hneg P hP, fun n adv hadv => ?_⟩,
    fun hcard => ⟨fun n => ε n P, hneg P hP, fun n adv hadv => ?_⟩⟩
  · rw [← coe_guessingAdvantage_corruptAGame]
    exact NNReal.coe_le_coe.mpr (hA side rep₀ hrep₀ rep₁ hrep₁ hcard n P ⟨F, adv⟩ (hcov n adv hadv))
  · rw [← coe_guessingAdvantage_corruptBGame]
    exact NNReal.coe_le_coe.mpr (hB side rep₀ hrep₀ rep₁ hrep₁ hcard n P ⟨F, adv⟩ (hcov n adv hadv))

/-! ### 3. Reference-`p` concrete bounds and round-count lower bounds -/

/-- Exact advice-target bound sufficient for Cleve's two-party fail-stop strategies:
`0` when `S.rounds n = 0`, and `S.rounds n - 1` when `0 < S.rounds n`. -/
@[expose] def cleveAdviceTarget (S : BitSelectionScheme) (n : ℕ) : ℕ :=
  if S.rounds n = 0 then 0 else S.rounds n - 1

/-- Encoded advice-length cap `2 * cleveAdviceTarget S n + 5` sufficient for Cleve's strategies. -/
@[expose] def cleveAdviceBound (S : BitSelectionScheme) (n : ℕ) : ℕ :=
  2 * cleveAdviceTarget S n + 5

private theorem polynomiallyBounded_cleveAdviceBound (S : BitSelectionScheme) (hPPT : S.IsPPT) :
    PolynomiallyBounded (cleveAdviceBound S) := by
  have hr : PolynomiallyBounded S.rounds := hPPT.rounds_poly.polynomiallyBounded
  have ht : PolynomiallyBounded (cleveAdviceTarget S) :=
    hr.mono (Filter.Eventually.of_forall fun n => by
      dsimp only [cleveAdviceTarget]; split_ifs <;> omega)
  change PolynomiallyBounded fun n => 2 * cleveAdviceTarget S n + 5
  fun_prop

/-- Concrete `Game.advantage` lower bound against `PMF.coin p` for any `p ∈ [0, 1]` and any
two-party `BitSelectionScheme`: some advice `adv` with `(encAbortAdvice adv).length ≤
cleveAdviceBound S n` forces `(agree - 1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1)` advantage
against `coin p` on either `corruptAGame` or `corruptBGame`. -/
theorem cleve_twoParty_advantage_coin_lower_bound (S : BitSelectionScheme) (n : ℕ) (p : I) :
    ∃ adv : AbortAdvice, (encAbortAdvice adv).length ≤ cleveAdviceBound S n ∧
      ((S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤
          (Game.advantage (S.corruptAGame ⟨cleveFaultyA S, adv⟩ n) (coin p) : ℝ) ∨
       (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤
          (Game.advantage (S.corruptBGame ⟨cleveFaultyB S, adv⟩ n) (coin p) : ℝ)) := by
  obtain ⟨adv, hle, hsub, hbias⟩ := cleve_twoParty_ref_bias_lower_bound S n (p : ℝ)
  have hlen : (encAbortAdvice adv).length ≤ cleveAdviceBound S n := by
    rw [length_encAbortAdvice]
    dsimp only [cleveAdviceBound, cleveAdviceTarget]
    split_ifs with hz
    · rw [hz] at hle; omega
    · have := hsub (Nat.pos_of_ne_zero hz); omega
  refine ⟨adv, hlen, ?_⟩
  rcases hbias with h | h
  · exact Or.inl (h.trans_eq (coe_advantage_coin_corruptAGame S (cleveFaultyA S) adv n p).symm)
  · exact Or.inr (h.trans_eq (coe_advantage_coin_corruptBGame S (cleveFaultyB S) adv n p).symm)

/-- **Concrete round-count lower bound (raw bias form):** if every Cleve fail-stop strategy with
advice length `≤ cleveAdviceBound S n` shifts neither party's output away from `coin p` by more
than `δ > 0`, then `S.rounds n` must be at least
`((S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / δ - 1) / 4`. -/
theorem cleve_twoParty_rounds_lower_bound_of_bias_le (S : BitSelectionScheme) (n : ℕ) (p : I)
    {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ adv, (encAbortAdvice adv).length ≤ cleveAdviceBound S n →
      (Game.advantage (S.corruptAGame ⟨cleveFaultyA S, adv⟩ n) (coin p) : ℝ) ≤ δ)
    (hB : ∀ adv, (encAbortAdvice adv).length ≤ cleveAdviceBound S n →
      (Game.advantage (S.corruptBGame ⟨cleveFaultyB S, adv⟩ n) (coin p) : ℝ) ≤ δ) :
    ((S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / δ - 1) / 4 ≤ (S.rounds n : ℝ) := by
  obtain ⟨adv, hlen, hbias⟩ := cleve_twoParty_advantage_coin_lower_bound S n p
  have hle : (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤ δ := by
    rcases hbias with h | h
    · exact h.trans (hA adv hlen)
    · exact h.trans (hB adv hlen)
  have hden : (0 : ℝ) < 4 * S.rounds n + 1 := by positivity
  have hmul : S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2| ≤ δ * (4 * S.rounds n + 1) :=
    (div_le_iff₀ hden).mp hle
  have hdiv : (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / δ ≤ 4 * S.rounds n + 1 :=
    (div_le_iff₀ hδ).mpr (by linarith)
  linarith

/-- **Concrete round-count lower bound under `WithinFaultyControl`:** for any `ε`-consistent
scheme satisfying `(WithinFaultyControl, εA)` and `(WithinFaultyControl, εB)` against a fair coin
on profiles `P_A, P_B` admitting `cleveFaultyA S` and `cleveFaultyB S` with advice budget at least
`cleveAdviceBound S n`, `S.rounds n` satisfies `((ε / δ - 1) / 4) ≤ S.rounds n` for
`δ := max (εA n P_A) (εB n P_B) > 0`. -/
theorem cleve_twoParty_rounds_lower_bound (S : BitSelectionScheme) {ε : ℝ}
    (hcons : S.IsEpsConsistent ε) {εA εB : ℕ → FaultyControlProfile → ℝ≥0}
    (hsecA : Game.IndistinguishableWithin S.corruptAGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl εA)
    (hsecB : Game.IndistinguishableWithin S.corruptBGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl εB)
    {P_A P_B : FaultyControlProfile}
    (hmA : WithinFaultyMachine P_A (cleveFaultyA S))
    (hmB : WithinFaultyMachine P_B (cleveFaultyB S))
    (n : ℕ) (hadvA : cleveAdviceBound S n ≤ P_A.adviceLen n)
    (hadvB : cleveAdviceBound S n ≤ P_B.adviceLen n)
    (hδ : 0 < max (εA n P_A : ℝ) (εB n P_B : ℝ)) :
    (ε / max (εA n P_A : ℝ) (εB n P_B : ℝ) - 1) / 4 ≤ (S.rounds n : ℝ) := by
  let pHalf : I := ⟨1 / 2, by norm_num⟩
  have hbound := cleve_twoParty_rounds_lower_bound_of_bias_le S n pHalf hδ
    (fun adv hlen => by
      have hw : WithinFaultyControl n P_A ⟨cleveFaultyA S, adv⟩ := ⟨hmA, hlen.trans hadvA⟩
      have ha := hsecA n P_A ⟨cleveFaultyA S, adv⟩ hw
      rw [coin_eq_uniformOfFintype (by rfl)]
      exact (NNReal.coe_le_coe.mpr ha).trans (le_max_left _ _))
    (fun adv hlen => by
      have hw : WithinFaultyControl n P_B ⟨cleveFaultyB S, adv⟩ := ⟨hmB, hlen.trans hadvB⟩
      have hb := hsecB n P_B ⟨cleveFaultyB S, adv⟩ hw
      rw [coin_eq_uniformOfFintype (by rfl)]
      exact (NNReal.coe_le_coe.mpr hb).trans (le_max_right _ _))
  have hcons_n : 1 / 2 + ε ≤ S.agreeProb n := hcons n
  have habs : |(pHalf : ℝ) - 1 / 2| = 0 := by simp [pHalf]
  rw [habs, sub_zero] at hbound
  have hnum : ε ≤ S.agreeProb n - 1 / 2 := by linarith
  exact (div_le_div_of_nonneg_right (sub_le_sub_right
    (div_le_div_of_nonneg_right hnum hδ.le) 1) (by norm_num)).trans hbound

/-- Natural-number ceiling form of `cleve_twoParty_rounds_lower_bound`:
`Nat.ceil ((ε / δ - 1) / 4) ≤ S.rounds n`. -/
theorem cleve_twoParty_nat_rounds_lower_bound (S : BitSelectionScheme) {ε : ℝ}
    (hcons : S.IsEpsConsistent ε) {εA εB : ℕ → FaultyControlProfile → ℝ≥0}
    (hsecA : Game.IndistinguishableWithin S.corruptAGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl εA)
    (hsecB : Game.IndistinguishableWithin S.corruptBGame (fun _ _ => uniformOfFintype Bool)
      WithinFaultyControl εB)
    {P_A P_B : FaultyControlProfile}
    (hmA : WithinFaultyMachine P_A (cleveFaultyA S))
    (hmB : WithinFaultyMachine P_B (cleveFaultyB S))
    (n : ℕ) (hadvA : cleveAdviceBound S n ≤ P_A.adviceLen n)
    (hadvB : cleveAdviceBound S n ≤ P_B.adviceLen n)
    (hδ : 0 < max (εA n P_A : ℝ) (εB n P_B : ℝ)) :
    Nat.ceil ((ε / max (εA n P_A : ℝ) (εB n P_B : ℝ) - 1) / 4) ≤ S.rounds n :=
  Nat.ceil_le.mpr
    (cleve_twoParty_rounds_lower_bound S hcons hsecA hsecB hmA hmB n hadvA hadvB hδ)

/-- Concrete `Game.advantage` lower bound against `PMF.coin p` for an arbitrary two-coalition
partition of a multiparty scheme `M`. -/
theorem cleve_multiparty_partition_coin_lower_bound {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (n : ℕ) (p : I) :
    let S := twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁
    ∃ adv : AbortAdvice, (encAbortAdvice adv).length ≤ cleveAdviceBound S n ∧
      ((M.agreeProb rep₀ rep₁ n - 1 / 2 - |(p : ℝ) - 1 / 2|) /
          (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) ≤
          (Game.advantage (S.corruptAGame ⟨cleveFaultyA S, adv⟩ n) (coin p) : ℝ) ∨
       (M.agreeProb rep₀ rep₁ n - 1 / 2 - |(p : ℝ) - 1 / 2|) /
          (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) ≤
          (Game.advantage (S.corruptBGame ⟨cleveFaultyB S, adv⟩ n) (coin p) : ℝ)) := by
  dsimp only
  have hagree : (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).agreeProb n =
      M.agreeProb rep₀ rep₁ n :=
    honestRun_twoPartyOfMulti_agree M side rep₀ hrep₀ rep₁ hrep₁ n
  rw [← hagree]
  exact cleve_twoParty_advantage_coin_lower_bound
    (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n p

/-- Concrete sequential-step lower bound for `ε`-consistent multiparty schemes along any
two-coalition partition `(side, rep₀, rep₁)`. -/
theorem cleve_multiparty_steps_lower_bound {m : ℕ} (M : MultiBitSelectionScheme m) {ε : ℝ}
    (hcons : M.IsEpsConsistent ε) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    {εA εB : ℕ → FaultyControlProfile → ℝ≥0}
    (hsecA : Game.IndistinguishableWithin
      (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptAGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl εA)
    (hsecB : Game.IndistinguishableWithin
      (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptBGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl εB)
    {P_A P_B : FaultyControlProfile}
    (hmA : WithinFaultyMachine P_A (cleveFaultyA (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁)))
    (hmB : WithinFaultyMachine P_B (cleveFaultyB (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁)))
    (n : ℕ)
    (hadvA : cleveAdviceBound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n ≤ P_A.adviceLen n)
    (hadvB : cleveAdviceBound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n ≤ P_B.adviceLen n)
    (hδ : 0 < max (εA n P_A : ℝ) (εB n P_B : ℝ)) :
    (ε / max (εA n P_A : ℝ) (εB n P_B : ℝ) - 1) / 4 ≤
      ((M.rounds n * M.roundSteps.length : ℕ) : ℝ) := by
  have hcons2 : (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).IsEpsConsistent ε := by
    intro k
    rw [honestRun_twoPartyOfMulti_agree M side rep₀ hrep₀ rep₁ hrep₁ k]
    exact hcons k rep₀ rep₁
  exact cleve_twoParty_rounds_lower_bound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁)
    hcons2 hsecA hsecB hmA hmB n hadvA hadvB hδ

/-- Natural-number ceiling form of `cleve_multiparty_steps_lower_bound`. -/
theorem cleve_multiparty_nat_steps_lower_bound {m : ℕ} (M : MultiBitSelectionScheme m) {ε : ℝ}
    (hcons : M.IsEpsConsistent ε) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    {εA εB : ℕ → FaultyControlProfile → ℝ≥0}
    (hsecA : Game.IndistinguishableWithin
      (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptAGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl εA)
    (hsecB : Game.IndistinguishableWithin
      (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).corruptBGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl εB)
    {P_A P_B : FaultyControlProfile}
    (hmA : WithinFaultyMachine P_A (cleveFaultyA (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁)))
    (hmB : WithinFaultyMachine P_B (cleveFaultyB (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁)))
    (n : ℕ)
    (hadvA : cleveAdviceBound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n ≤ P_A.adviceLen n)
    (hadvB : cleveAdviceBound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n ≤ P_B.adviceLen n)
    (hδ : 0 < max (εA n P_A : ℝ) (εB n P_B : ℝ)) :
    Nat.ceil ((ε / max (εA n P_A : ℝ) (εB n P_B : ℝ) - 1) / 4) ≤
      M.rounds n * M.roundSteps.length :=
  Nat.ceil_le.mpr (cleve_multiparty_steps_lower_bound M hcons side rep₀ hrep₀ rep₁ hrep₁
    hsecA hsecB hmA hmB n hadvA hadvB hδ)

/-! ### 4. Exact zero-round computational trade-off and positive characterization -/

private theorem honestRun_eq_prod_of_rounds_eq_zero (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    ProbComp.eval (S.honestRun n) =
      ((ProbComp.eval (S.partyA.init n)).map (S.partyA.output n)).bind fun a =>
        ((ProbComp.eval (S.partyB.init n)).map (S.partyB.output n)).map (a, ·) := by
  simp only [BitSelectionScheme.honestRun, execInteractive, hzero, execRounds,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, Function.comp_apply,
    PMF.pure_bind]

/-- At `S.rounds n = 0`, `S.honestOutAProb n` equals the marginal probability of `S.partyA`
outputting `true` directly from `init`. -/
theorem honestOutAProb_eq_of_rounds_eq_zero (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    S.honestOutAProb n =
      (((ProbComp.eval (S.partyA.init n)).map (S.partyA.output n)) true).toReal := by
  have hconst (a : Bool) : (ProbComp.eval (S.partyB.init n)).map (fun _ => a) = PMF.pure a := by
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  simp only [BitSelectionScheme.honestOutAProb, honestRun_eq_prod_of_rounds_eq_zero S hzero,
    PMF.map_bind, PMF.map_comp, Function.comp_def, hconst, PMF.bind_pure]

/-- At `S.rounds n = 0`, `S.honestOutBProb n` equals the marginal probability of `S.partyB`
outputting `true` directly from `init`. -/
theorem honestOutBProb_eq_of_rounds_eq_zero (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    S.honestOutBProb n =
      (((ProbComp.eval (S.partyB.init n)).map (S.partyB.output n)) true).toReal := by
  simp only [BitSelectionScheme.honestOutBProb, honestRun_eq_prod_of_rounds_eq_zero S hzero,
    PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

private theorem agree_prod_bool (μA μB : PMF Bool) :
    ((μA.bind fun a => μB.map (a, ·)).map fun ab => decide (ab.1 = ab.2)) true =
      μA true * μB true + μA false * μB false := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply, PMF.map_apply,
    tsum_bool]
  simp [add_comm]

/-- At `S.rounds n = 0`, `S.agreeProb n` factors as the independent Bernoulli product
`pA * pB + (1 - pA) * (1 - pB)`. -/
theorem agreeProb_eq_of_rounds_eq_zero (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    S.agreeProb n =
      S.honestOutAProb n * S.honestOutBProb n +
        (1 - S.honestOutAProb n) * (1 - S.honestOutBProb n) := by
  let μA := (ProbComp.eval (S.partyA.init n)).map (S.partyA.output n)
  let μB := (ProbComp.eval (S.partyB.init n)).map (S.partyB.output n)
  have hA : S.honestOutAProb n = (μA true).toReal := honestOutAProb_eq_of_rounds_eq_zero S hzero
  have hB : S.honestOutBProb n = (μB true).toReal := honestOutBProb_eq_of_rounds_eq_zero S hzero
  have hagree : S.agreeProb n =
      ((μA true) * (μB true) + (μA false) * (μB false)).toReal := by
    rw [BitSelectionScheme.agreeProb, honestRun_eq_prod_of_rounds_eq_zero S hzero, agree_prod_bool]
  rw [hagree, hA, hB,
    ENNReal.toReal_add (ENNReal.mul_ne_top (μA.apply_ne_top _) (μB.apply_ne_top _))
      (ENNReal.mul_ne_top (μA.apply_ne_top _) (μB.apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_false_eq_one_sub, toReal_false_eq_one_sub]

/-- Centered independent-product identity for `S.rounds n = 0`:
`S.agreeProb n - 1 / 2 = 2 * (S.honestOutAProb n - 1 / 2) * (S.honestOutBProb n - 1 / 2)`. -/
theorem agreeProb_sub_half_eq_of_rounds_eq_zero (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    S.agreeProb n - 1 / 2 =
      2 * (S.honestOutAProb n - 1 / 2) * (S.honestOutBProb n - 1 / 2) := by
  rw [agreeProb_eq_of_rounds_eq_zero S hzero]
  ring

private theorem zero_round_marginal_tradeoff {pA pB : ℝ} (_hpA0 : 0 ≤ pA) (_hpA1 : pA ≤ 1)
    (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    pA ≤ 1 - (pA * pB + (1 - pA) * (1 - pB)) ∨ pA * pB + (1 - pA) * (1 - pB) ≤ pA := by
  set agree := pA * pB + (1 - pA) * (1 - pB)
  rcases le_or_gt agree (1 / 2) with hhalf | hhalf
  · rcases le_or_gt pA (1 / 2) with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases le_or_gt pA (1 / 2) with hp | hp
    · have hle : agree ≤ 1 - pA := by
        have : (1 - 2 * pA) * pB ≥ 0 := mul_nonneg (by linarith) hpB0
        linarith
      exact Or.inl (by linarith)
    · have hle : agree ≤ pA := by
        have : (2 * pA - 1) * (1 - pB) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        linarith
      exact Or.inr hle

/-- **Computational zero-round trade-off** (analogue of `cleve_zero_round_bound`): whenever
`S.rounds n = 0`, BOTH honest output marginals satisfy `p_i ≤ 1 - S.agreeProb n ∨ S.agreeProb n ≤
p_i`. -/
theorem cleve_twoParty_zero_round_tradeoff (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) :
    (S.honestOutAProb n ≤ 1 - S.agreeProb n ∨ S.agreeProb n ≤ S.honestOutAProb n) ∧
      (S.honestOutBProb n ≤ 1 - S.agreeProb n ∨ S.agreeProb n ≤ S.honestOutBProb n) := by
  have hpA0 : 0 ≤ S.honestOutAProb n := ENNReal.toReal_nonneg
  have hpA1 : S.honestOutAProb n ≤ 1 := by
    rw [honestOutAProb_eq_of_rounds_eq_zero S hzero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  have hpB0 : 0 ≤ S.honestOutBProb n := ENNReal.toReal_nonneg
  have hpB1 : S.honestOutBProb n ≤ 1 := by
    rw [honestOutBProb_eq_of_rounds_eq_zero S hzero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  rw [agreeProb_eq_of_rounds_eq_zero S hzero]
  refine ⟨zero_round_marginal_tradeoff hpA0 hpA1 hpB0 hpB1, ?_⟩
  simpa only [mul_comm] using zero_round_marginal_tradeoff hpB0 hpB1 hpA0 hpA1

/-- At `S.rounds n = 0`, BOTH honest party marginals simultaneously have distance at least
`S.agreeProb n - 1 / 2 - |p - 1 / 2|` from any reference probability `p : ℝ`. -/
theorem cleve_twoParty_zero_round_honest_bias (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) (p : ℝ) :
    S.agreeProb n - 1 / 2 - |p - 1 / 2| ≤ |S.honestOutAProb n - p| ∧
      S.agreeProb n - 1 / 2 - |p - 1 / 2| ≤ |S.honestOutBProb n - p| := by
  rcases cleve_twoParty_zero_round_tradeoff S hzero with ⟨hA, hB⟩
  have half_le (x : ℝ) (hx : x ≤ 1 - S.agreeProb n ∨ S.agreeProb n ≤ x) :
      S.agreeProb n - 1 / 2 - |p - 1 / 2| ≤ |x - p| := by
    have hhalf : S.agreeProb n - 1 / 2 ≤ |x - 1 / 2| := by
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs (x - 1 / 2))
      · exact le_trans (by linarith) (le_abs_self (x - 1 / 2))
    linarith [abs_sub_le x p (1 / 2), abs_sub_comm (1 / 2 : ℝ) p]
  exact ⟨half_le _ hA, half_le _ hB⟩

/-- At `S.rounds n = 0`, the simple non-adaptive initial-quit advice `⟨false, 0, false⟩`
(encoded length `5`) simultaneously forces BOTH `corruptAGame` and `corruptBGame` to have
advantage at least `S.agreeProb n - 1 / 2 - |p - 1 / 2|` against `coin p`. -/
theorem biasAgainst_cleveFaulty_zero_rounds (S : BitSelectionScheme) {n : ℕ}
    (hzero : S.rounds n = 0) (p : I) :
    let adv₀ : AbortAdvice := ⟨false, 0, false⟩
    (encAbortAdvice adv₀).length = 5 ∧
      (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2| ≤
          (Game.advantage (S.corruptAGame ⟨cleveFaultyA S, adv₀⟩ n) (coin p) : ℝ) ∧
       S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2| ≤
          (Game.advantage (S.corruptBGame ⟨cleveFaultyB S, adv₀⟩ n) (coin p) : ℝ)) := by
  dsimp only
  have hlen : (encAbortAdvice ⟨false, 0, false⟩).length = 5 := by simp
  have hA : S.corruptAGame ⟨cleveFaultyA S, ⟨false, 0, false⟩⟩ n =
      (ProbComp.eval (S.partyB.init n)).map (S.partyB.output n) := by
    simp only [BitSelectionScheme.corruptAGame, execInteractive, hzero, execRounds,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rfl
  have hB : S.corruptBGame ⟨cleveFaultyB S, ⟨false, 0, false⟩⟩ n =
      (ProbComp.eval (S.partyA.init n)).map (S.partyA.output n) := by
    simp only [BitSelectionScheme.corruptBGame, execInteractive, hzero, execRounds,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rfl
  obtain ⟨hbA, hbB⟩ := cleve_twoParty_zero_round_honest_bias S hzero (p : ℝ)
  rw [honestOutAProb_eq_of_rounds_eq_zero S hzero] at hbA
  rw [honestOutBProb_eq_of_rounds_eq_zero S hzero] at hbB
  refine ⟨hlen, ?_, ?_⟩
  · exact hbB.trans_eq
      ((congrArg (fun μ => |(μ true).toReal - (p : ℝ)|) hA.symm).trans
        (coe_advantage_coin_corruptAGame S (cleveFaultyA S) ⟨false, 0, false⟩ n p).symm)
  · exact hbA.trans_eq
      ((congrArg (fun μ => |(μ true).toReal - (p : ℝ)|) hB.symm).trans
        (coe_advantage_coin_corruptBGame S (cleveFaultyB S) ⟨false, 0, false⟩ n p).symm)

/-- **Positive `0`-round concrete security characterization:** if `S.rounds n = 0` at every `n`
and both honest parties output `PMF.coin p` on `init`, then `S` achieves `0`-error concrete
`Game.IndistinguishableWithin` against `PMF.coin p` under EVERY resource predicate `Within`
(and at `p = 1 / 2`, recovers `S.IsSecure`), with exact honest agreement `p ^ 2 + (1 - p) ^ 2`. -/
theorem zero_rounds_indistinguishableWithin_of_honest_coin (S : BitSelectionScheme) (p : I)
    (hzero : ∀ n, S.rounds n = 0)
    (hA : ∀ n, (ProbComp.eval (S.partyA.init n)).map (S.partyA.output n) = coin p)
    (hB : ∀ n, (ProbComp.eval (S.partyB.init n)).map (S.partyB.output n) = coin p)
    {Resource : Type*}
    (Within : ℕ → Resource → (Σ F : FaultyParty, F.Advice) → Prop) :
    Game.IndistinguishableWithin S.corruptAGame (fun _ _ => coin p) Within (fun _ _ => 0) ∧
      Game.IndistinguishableWithin S.corruptBGame (fun _ _ => coin p) Within (fun _ _ => 0) ∧
      (∀ n, S.agreeProb n = (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) := by
  refine ⟨fun n _ ⟨F, adv⟩ _ => ?_, fun n _ ⟨F, adv⟩ _ => ?_, fun n => ?_⟩
  · have hgame : S.corruptAGame ⟨F, adv⟩ n = coin p := by
      simp only [BitSelectionScheme.corruptAGame, execInteractive, hzero n, execRounds,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
      change (ProbComp.eval (S.partyB.init n)).map (S.partyB.output n) = coin p
      exact hB n
    rw [hgame]
    exact (Game.advantage_self _).le
  · have hgame : S.corruptBGame ⟨F, adv⟩ n = coin p := by
      simp only [BitSelectionScheme.corruptBGame, execInteractive, hzero n, execRounds,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
      change (ProbComp.eval (S.partyA.init n)).map (S.partyA.output n) = coin p
      exact hA n
    rw [hgame]
    exact (Game.advantage_self _).le
  · rw [agreeProb_eq_of_rounds_eq_zero S (hzero n),
      honestOutAProb_eq_of_rounds_eq_zero S (hzero n),
      honestOutBProb_eq_of_rounds_eq_zero S (hzero n), hA n, hB n, coin_apply_toReal]
    simp only [↓reduceIte]
    ring

/-! ### 5. Fixed-`n` finite-control impossibility (two-party and multiparty) -/

/-- Explicit polynomial `FaultyControlProfile` existence for `cleveFaultyA S` with any polynomial
advice bound `adviceLen`. -/
theorem exists_faultyControlProfile_cleveFaultyA (S : BitSelectionScheme) (hPPT : S.IsPPT)
    (adviceLen : ℕ → ℕ) (hadv : PolynomiallyBounded adviceLen) :
    ∃ P : FaultyControlProfile, P.IsPolynomial ∧ P.adviceLen = adviceLen ∧
      WithinFaultyMachine P (cleveFaultyA S) :=
  exists_faultyControlProfile_of_isPPT (cleveFaultyA S) (isPPT_cleveFaultyA S hPPT) adviceLen hadv

/-- Explicit polynomial `FaultyControlProfile` existence for `cleveFaultyB S` with any polynomial
advice bound `adviceLen`. -/
theorem exists_faultyControlProfile_cleveFaultyB (S : BitSelectionScheme) (hPPT : S.IsPPT)
    (adviceLen : ℕ → ℕ) (hadv : PolynomiallyBounded adviceLen) :
    ∃ P : FaultyControlProfile, P.IsPolynomial ∧ P.adviceLen = adviceLen ∧
      WithinFaultyMachine P (cleveFaultyB S) :=
  exists_faultyControlProfile_of_isPPT (cleveFaultyB S) (isPPT_cleveFaultyB S hPPT) adviceLen hadv

/-- Fixed-`n` concrete impossibility given explicit finite-control profiles `(P_A, P_B)` covering
`cleveFaultyA S` and `cleveFaultyB S` with advice capacity at least `cleveAdviceBound S n`. -/
theorem not_indistinguishableWithin_cleve_twoParty_of_profiles (S : BitSelectionScheme)
    (n : ℕ) (p : I) {εA εB : ℕ → FaultyControlProfile → ℝ≥0}
    {P_A P_B : FaultyControlProfile}
    (hmA : WithinFaultyMachine P_A (cleveFaultyA S))
    (hmB : WithinFaultyMachine P_B (cleveFaultyB S))
    (hadvA : cleveAdviceBound S n ≤ P_A.adviceLen n)
    (hadvB : cleveAdviceBound S n ≤ P_B.adviceLen n)
    (hlt : max (εA n P_A : ℝ) (εB n P_B : ℝ) <
      (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / (4 * S.rounds n + 1 : ℝ)) :
    ¬ (Game.IndistinguishableWithin S.corruptAGame (fun _ _ => coin p) WithinFaultyControl εA ∧
       Game.IndistinguishableWithin S.corruptBGame (fun _ _ => coin p) WithinFaultyControl εB) := by
  rintro ⟨hsecA, hsecB⟩
  obtain ⟨adv, hlen, hbias⟩ := cleve_twoParty_advantage_coin_lower_bound S n p
  rcases hbias with hA | hB
  · have hw : WithinFaultyControl n P_A ⟨cleveFaultyA S, adv⟩ := ⟨hmA, hlen.trans hadvA⟩
    have hltA : εA n P_A < Game.advantage (S.corruptAGame ⟨cleveFaultyA S, adv⟩ n) (coin p) :=
      NNReal.coe_lt_coe.mp ((le_max_left _ _).trans_lt (hlt.trans_le hA))
    exact Game.IndistinguishableWithin.not_of_lt n P_A ⟨cleveFaultyA S, adv⟩ hw hltA hsecA
  · have hw : WithinFaultyControl n P_B ⟨cleveFaultyB S, adv⟩ := ⟨hmB, hlen.trans hadvB⟩
    have hltB : εB n P_B < Game.advantage (S.corruptBGame ⟨cleveFaultyB S, adv⟩ n) (coin p) :=
      NNReal.coe_lt_coe.mp ((le_max_right _ _).trans_lt (hlt.trans_le hB))
    exact Game.IndistinguishableWithin.not_of_lt n P_B ⟨cleveFaultyB S, adv⟩ hw hltB hsecB

/-- **Fixed-`n` finite-control concrete impossibility (two-party):** for every uniform strict PPT
`BitSelectionScheme`, there exist polynomial `FaultyControlProfile`s `(P_A, P_B)` (with exact
advice bound `cleveAdviceBound S`) such that at every fixed security parameter `n` and reference
probability `p ∈ [0, 1]`, no scheme is concretely `(WithinFaultyControl, εA)`- and
`(WithinFaultyControl, εB)`-indistinguishable from `coin p` once
`max (εA n P_A) (εB n P_B) < (S.agreeProb n - 1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1)`. -/
theorem cleve_twoParty_concrete_impossibility
    (S : BitSelectionScheme) (hPPT : S.IsPPT) :
    ∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
      P_A.adviceLen = cleveAdviceBound S ∧ P_B.adviceLen = cleveAdviceBound S ∧
      ∀ (n : ℕ) (p : I) (εA εB : ℕ → FaultyControlProfile → ℝ≥0),
        max (εA n P_A : ℝ) (εB n P_B : ℝ) <
          (S.agreeProb n - 1 / 2 - |(p : ℝ) - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) →
        ¬ (Game.IndistinguishableWithin S.corruptAGame (fun _ _ => coin p)
              WithinFaultyControl εA ∧
           Game.IndistinguishableWithin S.corruptBGame (fun _ _ => coin p)
              WithinFaultyControl εB) := by
  have hB := polynomiallyBounded_cleveAdviceBound S hPPT
  obtain ⟨P_A, hPA, hadvA, hmA⟩ := exists_faultyControlProfile_cleveFaultyA S hPPT _ hB
  obtain ⟨P_B, hPB, hadvB, hmB⟩ := exists_faultyControlProfile_cleveFaultyB S hPPT _ hB
  refine ⟨P_A, P_B, hPA, hPB, hadvA, hadvB, fun n p εA εB hlt => ?_⟩
  exact not_indistinguishableWithin_cleve_twoParty_of_profiles S n p hmA hmB (by rw [hadvA])
    (by rw [hadvB]) hlt

private theorem agreeProb_twoPartyOfMulti {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (n : ℕ) :
    (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).agreeProb n = M.agreeProb rep₀ rep₁ n :=
  honestRun_twoPartyOfMulti_agree M side rep₀ hrep₀ rep₁ hrep₁ n

/-- **Fixed-`n` finite-control concrete impossibility (multiparty `⌈m / 2⌉` corruptions):** for
every `m ≥ 2` and uniform strict PPT `MultiBitSelectionScheme m`, against the explicit balanced
partition `halfSide m` (having both sides of cardinality `≤ (m + 1) / 2`), there exist polynomial
`FaultyControlProfile`s `(P_A, P_B)` refuting concrete `(WithinFaultyControl, εA)` /
`(WithinFaultyControl, εB)` security against `coin p` at any fixed `n` where `max (εA n P_A)
(εB n P_B) < (M.agreeProb rep₀ rep₁ n - 1 / 2 - |p - 1 / 2|) /
(4 * M.rounds n * M.roundSteps.length + 1)`. -/
theorem cleve_multiparty_half_concrete_impossibility
    {m : ℕ} (hm : 2 ≤ m) (M : MultiBitSelectionScheme m) (hPPT : M.IsPPT) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by change halfSide m ⟨0, _⟩ = 0; simp [halfSide]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by change halfSide m ⟨(m + 1) / 2, _⟩ = 1; simp [halfSide]
    let S := twoPartyOfMulti M (halfSide m) rep₀ hrep₀ rep₁ hrep₁
    (Finset.univ.filter fun i => halfSide m i = 0).card ≤ (m + 1) / 2 ∧
      (Finset.univ.filter fun i => halfSide m i = 1).card ≤ (m + 1) / 2 ∧
      ∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
        P_A.adviceLen = cleveAdviceBound S ∧ P_B.adviceLen = cleveAdviceBound S ∧
        ∀ (n : ℕ) (p : I) (εA εB : ℕ → FaultyControlProfile → ℝ≥0),
          max (εA n P_A : ℝ) (εB n P_B : ℝ) <
            (M.agreeProb rep₀ rep₁ n - 1 / 2 - |(p : ℝ) - 1 / 2|) /
              (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) →
          ¬ (Game.IndistinguishableWithin S.corruptAGame (fun _ _ => coin p)
                WithinFaultyControl εA ∧
             Game.IndistinguishableWithin S.corruptBGame (fun _ _ => coin p)
                WithinFaultyControl εB) := by
  intro rep₀ rep₁ hrep₀ hrep₁ S
  have hS : S.IsPPT := isPPT_twoPartyOfMulti M hPPT (halfSide m) rep₀ hrep₀ rep₁ hrep₁
  have hcard : ∀ c : Fin 2, (Finset.univ.filter fun i => halfSide m i = c).card ≤ (m + 1) / 2 :=
    fun c => by rw [card_halfSide_filter]; split_ifs <;> omega
  refine ⟨hcard 0, hcard 1, ?_⟩
  obtain ⟨P_A, P_B, hPA, hPB, hadvA, hadvB, himp⟩ :=
    cleve_twoParty_concrete_impossibility S hS
  refine ⟨P_A, P_B, hPA, hPB, hadvA, hadvB, fun n p εA εB hlt => himp n p εA εB ?_⟩
  rwa [agreeProb_twoPartyOfMulti M (halfSide m) rep₀ hrep₀ rep₁ hrep₁ n]

/-- **Fixed-`n` finite-control concrete impossibility (`m = 2 * t` parties with `t ≥ 1`
corruptions):** specializes `cleve_multiparty_half_concrete_impossibility` to `m = 2 * t`. -/
theorem cleve_multiparty_two_t_concrete_impossibility
    {t : ℕ} (ht : 1 ≤ t) (M : MultiBitSelectionScheme (2 * t)) (hPPT : M.IsPPT) :
    let rep₀ : Fin (2 * t) := ⟨0, by omega⟩
    let rep₁ : Fin (2 * t) := ⟨t, by omega⟩
    let hrep₀ : halfSide (2 * t) rep₀ = 0 := by
      change halfSide (2 * t) ⟨0, _⟩ = 0; simp [halfSide]; omega
    let hrep₁ : halfSide (2 * t) rep₁ = 1 := by
      change halfSide (2 * t) ⟨t, _⟩ = 1; simp [halfSide]; omega
    let S := twoPartyOfMulti M (halfSide (2 * t)) rep₀ hrep₀ rep₁ hrep₁
    (Finset.univ.filter fun i => halfSide (2 * t) i = 0).card ≤ t ∧
      (Finset.univ.filter fun i => halfSide (2 * t) i = 1).card ≤ t ∧
      ∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
        P_A.adviceLen = cleveAdviceBound S ∧ P_B.adviceLen = cleveAdviceBound S ∧
        ∀ (n : ℕ) (p : I) (εA εB : ℕ → FaultyControlProfile → ℝ≥0),
          max (εA n P_A : ℝ) (εB n P_B : ℝ) <
            (M.agreeProb rep₀ rep₁ n - 1 / 2 - |(p : ℝ) - 1 / 2|) /
              (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) →
          ¬ (Game.IndistinguishableWithin S.corruptAGame (fun _ _ => coin p)
                WithinFaultyControl εA ∧
             Game.IndistinguishableWithin S.corruptBGame (fun _ _ => coin p)
                WithinFaultyControl εB) := by
  intro rep₀ rep₁ hrep₀ hrep₁ S
  have hS : S.IsPPT :=
    isPPT_twoPartyOfMulti M hPPT (halfSide (2 * t)) rep₀ hrep₀ rep₁ hrep₁
  have hcard : ∀ c : Fin 2, (Finset.univ.filter fun i => halfSide (2 * t) i = c).card ≤ t :=
    fun c => by rw [card_halfSide_filter]; split_ifs <;> omega
  refine ⟨hcard 0, hcard 1, ?_⟩
  obtain ⟨P_A, P_B, hPA, hPB, hadvA, hadvB, himp⟩ :=
    cleve_twoParty_concrete_impossibility S hS
  refine ⟨P_A, P_B, hPA, hPB, hadvA, hadvB, fun n p εA εB hlt => himp n p εA εB ?_⟩
  rwa [agreeProb_twoPartyOfMulti M (halfSide (2 * t)) rep₀ hrep₀ rep₁ hrep₁ n]

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
