/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Plain-Model Two-Party CRS Protocol Interface

This module defines `LocalCRSParty`, `PlainCRSProtocol`, the unauthenticated network port types
`CRSNetQ` / `CRSNetR` / `crsExecSpec`, and the compilation `PlainCRSProtocol.toProtocol` into a
two-party `UC.Protocol` with independent private party initialization (no shared setup), along
with its activation call-budget theorems `toProtocol_isBounded` and `toProtocol_polyBounded`.

See `CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS` for the split-execution attack,
quantitative lower bounds, impossibility theorems against `fcrs 2 sample`, and closed witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.UC.LocalCRSParty`, `Cslib.Crypto.Protocols.UC.PlainCRSProtocol`:
  local reactive party and two-party plain-model protocol without shared setup.
* `Cslib.Crypto.Protocols.UC.CRSNetQ`, `Cslib.Crypto.Protocols.UC.CRSNetR`,
  `Cslib.Crypto.Protocols.UC.crsExecSpec`, `Cslib.Crypto.Protocols.UC.PlainCRSProtocol.toProtocol`:
  unauthenticated network ports and `UC.Protocol` compilation.
* `Cslib.Crypto.Protocols.UC.runPair`, `Cslib.Crypto.Protocols.UC.honestRun`,
  `Cslib.Crypto.Protocols.UC.honestMarg0`, `Cslib.Crypto.Protocols.UC.honestMarg1`:
  simultaneous-round honest execution and output marginals.
* `Cslib.Crypto.Protocols.UC.maxAtom`, `Cslib.Crypto.Protocols.UC.someProb`,
  `Cslib.Crypto.Protocols.UC.disagreePred`, `Cslib.Crypto.Protocols.UC.disagreeProb`:
  maximum CRS atom mass, output presence probability, and independent marginal disagreement.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainCRSProtocol.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PlainCRSProtocol.toProtocol_polyBounded`:
  per-activation and polynomial call budgets of `PlainCRSProtocol.toProtocol`.
* `Cslib.Crypto.Protocols.UC.maxAtom_eq_of_forall_eq`:
  exact `maxAtom` evaluation for uniform distributions.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Sec. 3.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and static corruptions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- A single local reactive party with independent private initialization, message-driven state
transitions, and a non-consuming output read returning `Option CRS`. -/
structure LocalCRSParty (InMsg OutMsg CRS : Type) : Type 1 where
  /-- Local private state of the party. -/
  State : Type
  /-- Independent private initialization at security parameter `kappa`. -/
  init : ℕ → ProbComp State
  /-- One network-driven activation taking an optional incoming message (`none` before round 1)
  and producing an outgoing message plus the updated private state. -/
  step : ℕ → State → Option InMsg → ProbComp (OutMsg × State)
  /-- Non-consuming read of the party's current output. -/
  output : ℕ → State → Option CRS

/-- A plain-model two-party protocol for realizing `fcrs 2 sample`: two local parties initialized
independently with no shared state or setup functionality. -/
structure PlainCRSProtocol (Msg0 Msg1 CRS : Type) : Type 1 where
  /-- Party `0`. -/
  party0 : LocalCRSParty Msg1 Msg0 CRS
  /-- Party `1`. -/
  party1 : LocalCRSParty Msg0 Msg1 CRS

/-- Unauthenticated network queries for a two-party plain-model CRS protocol: deliver an optional
message to party `0` (`step0`) or party `1` (`step1`). -/
inductive CRSNetQ (Msg0 Msg1 : Type) : Type
  | step0 (m1 : Option Msg1)
  | step1 (m0 : Option Msg0)

/-- Network replies emitted by party `0` (`reply0`) or party `1` (`reply1`). -/
inductive CRSNetR (Msg0 Msg1 : Type) : Type
  | reply0 (m0 : Msg0)
  | reply1 (m1 : Msg1)

/-- Execution port specification for a plain-model two-party CRS protocol. -/
abbrev crsExecSpec (Msg0 Msg1 CRS : Type) :
    (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1) → Type :=
  execSpec 2 Unit CRS (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
    (RoutedNetR CRS (CRSNetR Msg0 Msg1))

/-- Compile a `PlainCRSProtocol` into a two-party `UC.Protocol` with independent initialization
and unauthenticated network activation ports. -/
def PlainCRSProtocol.toProtocol {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS) :
    Protocol 2 Unit CRS (CRSNetQ Msg0 Msg1) (CRSNetR Msg0 Msg1) :=
  fun κ _ => {
    State := P.party0.State × P.party1.State
    init := do
      let s0 ← P.party0.init κ
      let s1 ← P.party1.init κ
      return (s0, s1)
    handle
      | .inl (i, ()) => fun st =>
        pure (if i = 0 then P.party0.output κ st.1 else P.party1.output κ st.2, st)
      | .inr (.step0 m1) => fun st =>
        ProbOracleComp.sample ((fun (m0, s0') => (CRSNetR.reply0 m0, (s0', st.2))) <$>
          P.party0.step κ st.1 m1)
      | .inr (.step1 m0) => fun st =>
        ProbOracleComp.sample ((fun (m1, s1') => (CRSNetR.reply1 m1, (st.1, s1'))) <$>
          P.party1.step κ st.2 m0) }

/-- Activation call budget for `P.toProtocol kappa C`. -/
theorem PlainCRSProtocol.toProtocol_isBounded {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) {κ bI0 bI1 bS0 bS1 : ℕ}
    (hI0 : (P.party0.init κ).IsQueryBounded bI0)
    (hI1 : (P.party1.init κ).IsQueryBounded bI1)
    (hS0 : ∀ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded bS0)
    (hS1 : ∀ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded bS1)
    (C : Finset (Fin 2)) :
    (P.toProtocol κ C).IsBounded (max (bI0 + bI1) (max bS0 bS1)) := by
  refine ⟨(hI0.bind fun _ => hI1.bind fun _ => .pure _ 0).mono (by omega), fun q st => ?_⟩
  rcases q with ⟨i, ⟨⟩⟩ | (⟨m1⟩ | ⟨m0⟩)
  · exact .pure _ _
  · exact (Machine.isQueryBounded_sample
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS0 st.1 m1))).mono (by omega)
  · exact (Machine.isQueryBounded_sample
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS1 st.2 m0))).mono (by omega)

/-- Polynomial activation call budget for `P.toProtocol`. -/
theorem PlainCRSProtocol.toProtocol_polyBounded {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) {pI0 pI1 pS0 pS1 : Polynomial ℕ}
    (hI0 : ∀ κ, (P.party0.init κ).IsQueryBounded (pI0.eval κ))
    (hI1 : ∀ κ, (P.party1.init κ).IsQueryBounded (pI1.eval κ))
    (hS0 : ∀ κ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded (pS0.eval κ))
    (hS1 : ∀ κ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded (pS1.eval κ)) :
    P.toProtocol.PolyBounded (pI0 + pI1 + pS0 + pS1) := fun κ C =>
  (P.toProtocol_isBounded (hI0 κ) (hI1 κ) (hS0 κ) (hS1 κ) C).mono (by
    simp only [Polynomial.eval_add]
    omega)

/-! ### Honest `r`-round execution, marginals, and unpredictability -/

open scoped NNReal

/-- Run `r` simultaneous rounds between `P.party0` and `P.party1` from states `(s0, s1)` and
previous messages `(prev0, prev1)`. -/
def runPair {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) :
    ℕ → P.party0.State → P.party1.State → Option Msg0 → Option Msg1 →
    ProbComp (P.party0.State × P.party1.State)
  | 0, s0, s1, _, _ => pure (s0, s1)
  | r + 1, s0, s1, prev0, prev1 => do
      let (m0, s0') ← P.party0.step κ s0 prev1
      let (m1, s1') ← P.party1.step κ s1 prev0
      runPair P κ r s0' s1' (some m0) (some m1)

/-- Full honest `r`-round execution of `P` starting from independent initial states. -/
def honestRun {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ) :
    ProbComp (Option CRS × Option CRS) := do
  let s0 ← P.party0.init κ
  let s1 ← P.party1.init κ
  let (s0', s1') ← runPair P κ r s0 s1 none none
  return (P.party0.output κ s0', P.party1.output κ s1')

/-- Marginal output distribution of party `0` in an honest `r`-round execution. -/
noncomputable def honestMarg0 {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS)
    (κ r : ℕ) : PMF (Option CRS) :=
  (honestRun P κ r).eval.map Prod.fst

/-- Marginal output distribution of party `1` in an honest `r`-round execution. -/
noncomputable def honestMarg1 {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS)
    (κ r : ℕ) : PMF (Option CRS) :=
  (honestRun P κ r).eval.map Prod.snd

/-- Maximum point mass `sup_c rho(c)` of a distribution `rho : PMF CRS`, in `NNReal`. -/
noncomputable def maxAtom {CRS : Type} (ρ : PMF CRS) : ℝ≥0 :=
  ⨆ c : CRS, (ρ c).toNNReal

/-- For a uniform distribution `rho` assigning mass `p` (in `NNReal`) to every outcome,
`maxAtom rho` equals `p`. -/
theorem maxAtom_eq_of_forall_eq {CRS : Type} {ρ : PMF CRS} {p : ℝ≥0}
    (hp : ∀ c, ρ c = p) : maxAtom ρ = p := by
  obtain ⟨c₀, _⟩ := ρ.support_nonempty
  have : Nonempty CRS := ⟨c₀⟩
  simp only [maxAtom, hp, ENNReal.toNNReal_coe, ciSup_const]

/-- Probability that an `Option CRS` draw is `some _`, in `NNReal`. -/
noncomputable def someProb {CRS : Type} (μ : PMF (Option CRS)) : ℝ≥0 :=
  (μ.map Option.isSome true).toNNReal

/-- Boolean disagreement predicate: `true` iff both sides are `some` and distinct. -/
def disagreePred {CRS : Type} [DecidableEq CRS] (o0 o1 : Option CRS) : Bool :=
  match o0, o1 with
  | some c0, some c1 => decide (c0 ≠ c1)
  | _, _ => false

/-- Probability that two independent draws from `mu0` and `mu1` are both `some` and distinct. -/
noncomputable def disagreeProb {CRS : Type} [DecidableEq CRS]
    (μ0 μ1 : PMF (Option CRS)) : ℝ≥0 :=
  Cslib.Crypto.Game.succProbability (μ0.bind fun o0 => μ1.map fun o1 => disagreePred o0 o1)

end Cslib.Crypto.Protocols.UC
