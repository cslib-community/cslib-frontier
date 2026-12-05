/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators
public import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `(t, ε)` `Game.IndistinguishableWithin` security for DDH oblivious transfer

This module lifts the per-instance DDH oblivious transfer protocol (`ddhOTProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.DDHOT`) and the fair-coin DDH OT protocol family
(`ddhOTProbFamily`, `CslibFrontier.Crypto.Protocols.MPC.DDHOT.Family`, `DDHOT.Simulators`) into
concrete `Game.IndistinguishableWithin` bounds across all static coalitions and recovers the
asymptotic `ProtocolFamily.SemiHonestSecure` statement.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DDHDistinguisher.WithinTime`: concrete halting-step budget
  predicate for DDH distinguishers indexed by `F.encDDHInput` length.

## Main results

* `Cslib.Crypto.Protocols.MPC.ddhOT_sender_indistinguishableWithin`: `0`-error concrete sender
  privacy of `ddhOTProtocol` against arbitrary distinguishers.
* `Cslib.Crypto.Protocols.MPC.ddhOT_receiver_indistinguishableWithin`: concrete DDH reduction for
  `ddhOTProtocol` against a corrupted receiver.
* `Cslib.Crypto.Protocols.MPC.ddhOTUnchecked_malicious_not_indistinguishableWithin`: concrete
  malicious-receiver separation below `1 - (Fintype.card G : ℝ)⁻¹` for `ddhOTUncheckedProtocol`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_empty_semiHonestWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_sender_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_sender_semiHonestWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_receiver_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_receiver_semiHonestWithin`: concrete
  `Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` bounds for
  `ddhOTProbFamily` (`2 / 2 ^ n` unconditional statistical sender error and `εDDH + 14 / 2 ^ n`
  receiver error).
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.ddhOTProbFamily_semiHonestSecure_of_withinTime`:
  asymptotic recovery of `ddhOTProbFamily_semiHonestSecure` from concrete `DDH` within
  `DDHDistinguisher.WithinTime`.
-/

public section

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Per-instance `ddhOTProtocol` concrete security and malicious-receiver separation -/

namespace Cslib.Crypto.Protocols.MPC

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- **Per-instance `0`-error sender privacy** of `ddhOTProtocol`: against a corrupted sender `{0}`,
every distinguisher (regardless of resources) has distinguishing advantage `0`. -/
theorem ddhOT_sender_indistinguishableWithin {Resource : Type*} (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (x : (i : Fin 2) → OTIn G i)
    (Within : ℕ → Resource → (((i : ({0} : Finset (Fin 2))) →
      PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (otFunctionality G) {0} (ddhOTSenderSim g q) x D)
      (fun D _ => semiHonestRealGame (ddhOTProtocol g q) noOracleWorld {0} x D)
      Within (fun _ _ => 0) := fun _ _ D _ =>
  (semiHonestAdvantage_ddhOT_sender g q x D).le

/-- **Per-instance concrete receiver reduction** for `ddhOTProtocol`: any concrete `ddhAdvantage`
bound `εDDH` along `(WithinDDH, mapRes)` transfers directly to `ddhOTProtocol` against `{1}` with
`0` statistical loss. -/
theorem ddhOT_receiver_indistinguishableWithin {OTRes DDHRes : Type*}
    (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (x : (i : Fin 2) → OTIn G i)
    (WithinOT : ℕ → OTRes → (((i : ({1} : Finset (Fin 2))) →
      PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) → Prop)
    (WithinDDH : ℕ → DDHRes → (G → G → G → ProbComp Bool) → Prop)
    (mapRes : ℕ → OTRes → DDHRes) (εDDH : ℕ → DDHRes → ℝ≥0)
    (hDDH : ∀ n rD A, WithinDDH n rD A → ddhAdvantage q g A ≤ εDDH n rD)
    (hMap : ∀ n r D, WithinOT n r D → WithinDDH n (mapRes n r) (ddhOTReduction g q x D)) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (otFunctionality G) {1} (ddhOTReceiverSim g q) x D)
      (fun D _ => semiHonestRealGame (ddhOTProtocol g q) noOracleWorld {1} x D)
      WithinOT (fun n r => εDDH n (mapRes n r)) := by
  intro n r D hD
  change semiHonestAdvantage (ddhOTProtocol g q) noOracleWorld (otFunctionality G) {1}
    (ddhOTReceiverSim g q) x D ≤ εDDH n (mapRes n r)
  rw [semiHonestAdvantage_ddhOT_receiver_eq g q hgen x D]
  exact hDDH n (mapRes n r) (ddhOTReduction g q x D) (hMap n r D hD)

/-- **Concrete malicious-receiver separation** for `ddhOTUncheckedProtocol`: no simulator `S` can
achieve `Game.IndistinguishableWithin` error strictly below `1 - (Fintype.card G : ℝ)⁻¹` over any
inhabited resource predicate. -/
theorem ddhOTUnchecked_malicious_not_indistinguishableWithin {Resource : Type*}
    [Fintype G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] (b₀ b₁ : ZMod q)
    (S : ProbComp (Bool × (G → ProbComp (G × G))))
    (Within : ℕ → Resource → Unit → Prop) (n : ℕ) (r : Resource) (hw : Within n r ())
    {ε : ℕ → Resource → ℝ≥0} (hlt : (ε n r : ℝ) < 1 - (Fintype.card G : ℝ)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun _ _ => ProbComp.eval (ddhOTUncheckedRealGame g q b₀ b₁))
      (fun _ _ => ProbComp.eval (ddhOTUncheckedIdealGame S))
      Within ε := by
  intro hind
  have hle : (Game.advantage (ProbComp.eval (ddhOTUncheckedRealGame g q b₀ b₁))
      (ProbComp.eval (ddhOTUncheckedIdealGame S)) : ℝ) ≤ ε n r :=
    NNReal.coe_le_coe.mpr (hind n r () hw)
  have hge := ddhOTUnchecked_malicious_receiver_advantage g q b₀ b₁ S
  linarith

end Cslib.Crypto.Protocols.MPC

/-! ### Fair-coin `ddhOTProbFamily` concrete security and asymptotic recovery -/

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Protocols.MPC

variable (F : PrimeOrderGroupFamily)

/-- At security parameter `n`, DDH distinguisher `D` halts within `t (F.encDDHInput x).length`
steps under one uniform halting machine realizing `D`. -/
@[expose] def DDHDistinguisher.WithinTime (n : ℕ) (t : ℕ → ℕ)
    (D : F.DDHDistinguisher) : Prop :=
  ∃ T : F.DDHInput → ℕ,
    (∀ x, x.secParam = n → T x ≤ t (F.encDDHInput x).length) ∧
    ComputesInTimeOn F.encDDHInput encBool T fun x =>
      D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

variable {F} in
/-- Enlarging the halting-step budget preserves `DDHDistinguisher.WithinTime`. -/
theorem DDHDistinguisher.WithinTime.mono {n : ℕ} {t₁ t₂ : ℕ → ℕ} {D : F.DDHDistinguisher}
    (h : D.WithinTime F n t₁) (hle : ∀ l, t₁ l ≤ t₂ l) :
    D.WithinTime F n t₂ :=
  let ⟨T, hleT, hcomp⟩ := h
  ⟨T, fun x hx => (hleT x hx).trans (hle _), hcomp⟩

variable {F} in
/-- Any uniform strict PPT `DDHDistinguisher` admits a polynomially bounded length-indexed
halting budget for `DDHDistinguisher.WithinTime`. -/
theorem DDHDistinguisher.IsPPT.withinTime {D : F.DDHDistinguisher} (hD : D.IsPPT) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ n, D.WithinTime F n t := by
  obtain ⟨T, hT, hcomp⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := hT.exists_le
  let t : ℕ → ℕ := fun l => c * (l + 1) ^ d
  have ht : PolynomiallyBounded t :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  exact ⟨t, ht, fun _ => ⟨T, fun x _ => hle x, hcomp⟩⟩

/-- Concrete `0`-error empty-coalition (`∅`) security for `F.ddhOTProbFamily` under any
environment resource predicate `Within`. -/
theorem ddhOTProbFamily_empty_semiHonestWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily ∅ → Prop) :
    F.ddhOTProbFamily.SemiHonestWithin setup ∅ F.ddhOTEncoding Within (fun _ _ => 0) := by
  refine ProtocolFamily.SemiHonestWithin.of_perfect
    (SimulatorFamily.isPPT_empty F.ddhOTEncoding) Within fun n d x => ?_
  simp only [ddhOTProbProtocol, evalWith_ddhOTProtocolWith, Protocol.realJoint, eval_idealJoint,
    otFunctionality, Functionality.ofDeterministic, SimulatorFamily.empty, pmf_norm, Prod.map, id]
  have hconst (raw₀ : DDHOTSenderBitCoins) (bBits : List Bool) :
      (Finset.restrict ∅ (ddhOTViewsWith (F.generator d)
          (DDHOTSenderBitCoins.toSenderCoins (F.order d))
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x raw₀ bBits),
        otOutputs x) =
        ((fun i : (∅ : Finset (Fin 2)) => isEmptyElim i), otOutputs x) :=
    Prod.ext (funext fun i => nomatch i.property) rfl
  simp only [hconst, PMF.bind_const]

/-- **Unconditional concrete statistical sender security** for `F.ddhOTProbFamily`: against a
corrupted sender (`{0}`), every environment (regardless of resources) has advantage at most
`2 / 2 ^ n` between the real game and `F.ddhOTSenderSimProb`. -/
theorem ddhOTProbFamily_sender_indistinguishableWithin {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily {0} → Prop) :
    Game.IndistinguishableWithin (F.ddhOTProbFamily.realGame setup {0})
      (F.ddhOTProbFamily.idealGame setup {0} F.ddhOTSenderSimProb)
      Within (fun n _ => 2 / 2 ^ n) :=
  fun n _ Z _ => F.advantage_ddhOTProbSenderGame_le setup Z n

/-- Concrete `ProtocolFamily.SemiHonestWithin` form of unconditional statistical sender privacy for
`F.ddhOTProbFamily` at error `2 / 2 ^ n`. -/
theorem ddhOTProbFamily_sender_semiHonestWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily {0} → Prop) :
    F.ddhOTProbFamily.SemiHonestWithin setup {0} F.ddhOTEncoding Within (fun n _ => 2 / 2 ^ n) :=
  ⟨F.ddhOTSenderSimProb, F.isPPT_ddhOTSenderSimProb,
    F.ddhOTProbFamily_sender_indistinguishableWithin setup Within⟩

/-- **Concrete computational receiver security** for `F.ddhOTProbFamily`: if DDH is
`Game.IndistinguishableWithin` with error `εDDH` under `WithinDDH` and
`F.ddhOTReceiverToDDHDistinguisher` maps `WithinOT n r` into `WithinDDH n (mapRes n r)`, then
`F.ddhOTProbFamily` against `{1}` satisfies `Game.IndistinguishableWithin` with error
`εDDH n (mapRes n r) + 14 / 2 ^ n`. -/
theorem ddhOTProbFamily_receiver_indistinguishableWithin {OTRes DDHRes : Type*}
    (setup : ℕ → PMF F.Desc)
    {WithinOT : ℕ → OTRes → Environment F.ddhOTProbFamily {1} → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → OTRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinDDH n (mapRes n r) (F.ddhOTReceiverToDDHDistinguisher Z)) :
    Game.IndistinguishableWithin (F.ddhOTProbFamily.realGame setup {1})
      (F.ddhOTProbFamily.idealGame setup {1} F.ddhOTReceiverSimProb)
      WithinOT (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) := by
  simpa only [one_mul] using
    Game.IndistinguishableWithin.of_reduction hDDH F.ddhOTReceiverToDDHDistinguisher mapRes
      (fun _ _ => 1) (fun n _ => 14 / 2 ^ n) hMap
      fun n _ Z _ => by
        simpa only [one_mul] using F.advantage_ddhOTProbReceiverGame_le setup Z n

/-- Concrete `ProtocolFamily.SemiHonestWithin` form of computational receiver security for
`F.ddhOTProbFamily` at error `εDDH n (mapRes n r) + 14 / 2 ^ n`. -/
theorem ddhOTProbFamily_receiver_semiHonestWithin {OTRes DDHRes : Type*}
    (setup : ℕ → PMF F.Desc)
    {WithinOT : ℕ → OTRes → Environment F.ddhOTProbFamily {1} → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → OTRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinDDH n (mapRes n r) (F.ddhOTReceiverToDDHDistinguisher Z)) :
    F.ddhOTProbFamily.SemiHonestWithin setup {1} F.ddhOTEncoding WithinOT
      (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) :=
  ⟨F.ddhOTReceiverSimProb, F.isPPT_ddhOTReceiverSimProb,
    F.ddhOTProbFamily_receiver_indistinguishableWithin setup mapRes hDDH hMap⟩

/-- Concrete `Game.IndistinguishableWithin` DDH security with respect to
`DDHDistinguisher.WithinTime` and negligible error per polynomial schedule recovers asymptotic
`F.DDH setup` and therefore `F.ddhOTProbFamily.SemiHonestSecure setup I F.ddhOTEncoding`. -/
theorem DDH.ddhOTProbFamily_semiHonestSecure_of_withinTime {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {εDDH : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (DDHDistinguisher.WithinTime F) εDDH)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun n => εDDH n t)
    (I : Finset (Fin 2)) :
    F.ddhOTProbFamily.SemiHonestSecure setup I F.ddhOTEncoding := by
  have hDDH_asymp : F.DDH setup :=
    hDDH.indistinguishable (fun r : ℕ → (ℕ → ℕ) => ∃ t, r = (fun _ => t) ∧ PolynomiallyBounded t)
      (fun D hD => by
        obtain ⟨t, ht, hw⟩ := DDHDistinguisher.IsPPT.withinTime hD
        exact ⟨fun _ => t, ⟨t, rfl, ht⟩, hw⟩)
      (fun r ⟨t, hr, ht⟩ => hr ▸ hneg t ht)
  exact DDH.ddhOTProbFamily_semiHonestSecure hDDH_asymp I

end Cslib.Crypto.PrimeOrderGroupFamily
