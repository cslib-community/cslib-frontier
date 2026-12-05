/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer

/-!
# Concrete DDH-to-UC Security Bounds for CRS-Hybrid 1-out-of-2 Oblivious Transfer

Packages the ideal-sampling concrete bounds of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer` (`pvwOTProtocolIdeal F d` vs
`(fot Bool).toProtocol` with straight-line simulator `pvwOTSimIdeal F d` and general composed
simulator `compSim (pvwOTSimIdeal F d) A`) into `Game.IndistinguishableWithin` statements across
all four static corruption sets (`C = {0}`, `{0, 1}`, `{1}`, and `∅`), including explicit
`(t, q)` environment budgets via `Game.WithinTimeAndQueries encBool`.

## Scope and resource note

As documented in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol`,
`pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and `pvwDDHDistinguisher` sample exponents via the
`noncomputable` finite-uniform primitive `pvwUnifExp` (`ProbComp.unifFin`). Consequently,
`pvwDDHDistinguisher` is not realized by a fair-coin `MultiTapePTM`, so honest-sender concrete DDH
transfer takes a resource predicate `WithinDDH` and resource mapper `mapRes` relating the UC
environment budget to the DDH distinguisher budget `pvwDDHDistinguisher F C (absorbAdversary C A Z)
draw`. Corrupted-sender cases (`(0 : Fin 2) ∈ C`) hold unconditionally with exact `0` error and
no DDH assumption.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwBothHonestQueryOverhead`: schedule/bookkeeping helper (`q + 1`)
  passed into `mapRes`/`hWithin` in the `C = ∅` CRS-setup setting (not a proved `IsQueryBounded`
  bound on `pvwDDHDistinguisher`).

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOT_corruptSender_indistinguishableWithin`: exact `0`-error
  concrete UC bound whenever `(0 : Fin 2) ∈ C` (`C = {0}` and `C = {0, 1}`).
* `Cslib.Crypto.Protocols.UC.pvwOT_corruptReceiver_indistinguishableWithin`: concrete
  `εDDH κ (mapRes κ r) + (F.order (d κ))⁻¹` bound for `C = {1}`.
* `Cslib.Crypto.Protocols.UC.pvwOT_bothHonest_indistinguishableWithin`: concrete
  `εDDH κ (mapRes κ r) + (F.order (d κ))⁻¹` bound for `C = ∅`.
* `Cslib.Crypto.Protocols.UC.pvwOT_dummy_indistinguishableWithin`: unified four-corruption
  concrete `Game.IndistinguishableWithin` bound against `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.pvwOT_indistinguishableWithin`: unified four-corruption concrete
  `Game.IndistinguishableWithin` bound for any `ExecAdversary A` with `compSim (pvwOTSimIdeal F d)
  A`.
* `Cslib.Crypto.Protocols.UC.pvwOT_dummy_withinTime`: concrete `(Game.WithinTime encBool, ...)`
  instantiation on closed `PVWEnvironment` runs.
* `Cslib.Crypto.Protocols.UC.pvwOT_dummy_withinTimeAndQueries`: concrete
  `(Game.WithinTimeAndQueries encBool)` instantiation on lowered `PVWEnvironment` runs.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Schedule/bookkeeping helper (`q + 1`) passed into `mapRes` and `hWithin` in the `C = ∅`
setting to account for the additional fresh CRS exponent `y` alongside the `q` lowered environment
steps (`pvwDDHDistinguisher` uses `noncomputable` `pvwUnifExp` and is not proven `IsQueryBounded`
here). -/
@[expose] def pvwBothHonestQueryOverhead (q : ℕ) : ℕ := q + 1

private theorem advantage_pvwOT_le_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ) ≤
      if (0 : Fin 2) ∈ C then 0
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ := by
  have hreal : Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ =
      (draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C (absorbAdversary C A Z) κ z).eval :=
    congrArg (fun f => (draw κ).eval.bind f)
      (funext fun z => congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z))
  have hideal : Computational.sampled
      (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ =
      (draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C (absorbAdversary C A Z) κ z).eval :=
    congrArg (fun f => (draw κ).eval.bind f)
      (funext fun z => congrArg ProbComp.eval (exec_compSim _ (pvwOTSimIdeal F d) A C Z κ z))
  rw [hreal, hideal]
  exact advantage_pvwOT_dummy_sampled_le_ideal F d C (absorbAdversary C A Z) draw κ

/-- **Corrupted-sender concrete bound (`0 ∈ C`, i.e., `C = {0}` or `C = {0, 1}`):** exact `0`-error
concrete `Game.IndistinguishableWithin` bound for `pvwOTProtocolIdeal F d` against
`(fot Bool).toProtocol` with simulator `compSim (pvwOTSimIdeal F d) A`, requiring no DDH
assumption and holding for arbitrary `(Resource, Within)`. -/
theorem pvwOT_corruptSender_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have hle := advantage_pvwOT_le_ideal F d C A Z draw κ
  simpa [h0] using hle

/-- **Unified four-corruption concrete bound for an arbitrary adversary `A`:** reduces concrete UC
distinguishability of `pvwOTProtocolIdeal F d` vs `(fot Bool).toProtocol` (with simulator
`compSim (pvwOTSimIdeal F d) A`) to concrete `Game.IndistinguishableWithin` DDH security `hDDH`,
with exact `0` error when `0 ∈ C` and `εDDH κ (mapRes κ r) + (F.order (d κ))⁻¹` when `0 ∉ C`. -/
theorem pvwOT_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ)
      WithinUC
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  intro κ r Z hw
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa [h0] using pvwOT_corruptSender_indistinguishableWithin F d h0 A draw WithinUC κ r Z hw
  · simp only [h0, ↓reduceIte]
    refine (advantage_pvwOT_le_ideal F d C A Z draw κ).trans ?_
    simp only [h0, ↓reduceIte]
    exact add_le_add
      (hDDH κ (mapRes κ r) (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw)
        (hWithin h0 κ r Z hw))
      le_rfl

/-- **Corrupted-receiver concrete bound (`C = {1}`):** honest-sender specialization of
`pvwOT_indistinguishableWithin` at `C = {1}`. -/
theorem pvwOT_corruptReceiver_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F {1} (absorbAdversary {1} A Z) draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A {1} Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) {1} Z) draw κ)
      WithinUC (fun κ r => εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  simpa [h0] using pvwOT_indistinguishableWithin F d {1} A draw hDDH WithinUC mapRes
    (fun _ => hWithin)

/-- **Both-honest concrete bound (`C = ∅`):** honest-sender specialization of
`pvwOT_indistinguishableWithin` at `C = ∅`. -/
theorem pvwOT_bothHonest_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F ∅ (absorbAdversary ∅ A Z) draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A ∅ Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) ∅ Z) draw κ)
      WithinUC (fun κ r => εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  simpa [h0] using pvwOT_indistinguishableWithin F d ∅ A draw hDDH WithinUC mapRes
    (fun _ => hWithin)

/-- **Unified four-corruption concrete bound for `dummyAdversary`:** eliminates `absorbAdversary`
via `exec_dummyAdversary` and `pvwOTSimIdeal F d`. -/
theorem pvwOT_dummy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → PVWEnvironment → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F C Z draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z) draw κ)
      WithinUC
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  intro κ r Z hw
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    have heq : (Computational.sampled
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z) draw κ) =
        Computational.sampled (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z) draw κ := by
      simp only [Computational.sampled]
      exact congrArg _ (funext fun z => eval_exec_pvwOT_corruptSender_ideal F d h0 Z κ z)
    rw [heq, Game.advantage_self]
  · simp only [h0, ↓reduceIte]
    refine (advantage_pvwOT_dummy_sampled_le_ideal F d C Z draw κ).trans ?_
    simp only [h0, ↓reduceIte]
    exact add_le_add (hDDH κ (mapRes κ r) (pvwDDHDistinguisher F C Z draw) (hWithin h0 κ r Z hw))
      le_rfl

/-- Concrete `(Game.WithinTime encBool)` specialization on closed empty-auxiliary `PVWEnvironment`
executions. -/
theorem pvwOT_dummy_withinTime (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2))
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    (mapRes : ℕ → ℕ → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ t (Z : PVWEnvironment),
      Game.WithinTime encBool κ t (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z) →
      WithinDDH κ (mapRes κ t) (pvwDDHDistinguisher F C Z (fun _ => pure []))) :
    Game.IndistinguishableWithin
      (fun (Z : PVWEnvironment) κ =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun (Z : PVWEnvironment) κ =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ []).eval)
      (fun κ t (Z : PVWEnvironment) =>
        Game.WithinTime encBool κ t (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z))
      (fun κ t =>
        if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapRes κ t) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  simpa [Computational.sampled] using
    pvwOT_dummy_indistinguishableWithin F d C (fun _ => pure []) hDDH
      (fun κ t (Z : PVWEnvironment) =>
        Game.WithinTime encBool κ t (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z))
      mapRes hWithin

/-- Concrete `(Game.WithinTimeAndQueries encBool)` specialization for lowered `PVWEnvironment` runs
on empty auxiliary input `draw := fun _ => pure []`, tracking explicit `(t, q)` environment
budgets and CRS setup overhead `pvwBothHonestQueryOverhead r.2`. -/
theorem pvwOT_dummy_withinTimeAndQueries (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (wire : WordInterface PVWExecSpec) (L : ℕ → List Bool → ℕ)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    (mapRes : ℕ → ℕ × ℕ → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ r (Z : PVWEnvironment),
      @Game.WithinTimeAndQueries wire.Channel Bool wire.decEq encBool κ r
        (fun n z => (Z n z).lowerWith wire (L n z)) →
      WithinDDH κ (mapRes κ (r.1, if (1 : Fin 2) ∈ C then r.2 else pvwBothHonestQueryOverhead r.2))
        (pvwDDHDistinguisher F C Z (fun _ => pure []))) :
    Game.IndistinguishableWithin
      (fun (Z : PVWEnvironment) κ =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun (Z : PVWEnvironment) κ =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) (Z : PVWEnvironment) =>
        @Game.WithinTimeAndQueries wire.Channel Bool wire.decEq encBool κ r
          (fun n z => (Z n z).lowerWith wire (L n z)))
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0
        else
          εDDH κ (mapRes κ (r.1, if (1 : Fin 2) ∈ C then r.2 else pvwBothHonestQueryOverhead r.2))
            + (F.order (d κ) : ℝ≥0)⁻¹) := by
  simpa [Computational.sampled] using
    pvwOT_dummy_indistinguishableWithin F d C (fun _ => pure []) hDDH
      (fun κ (r : ℕ × ℕ) (Z : PVWEnvironment) =>
        @Game.WithinTimeAndQueries wire.Channel Bool wire.decEq encBool κ r
          (fun n z => (Z n z).lowerWith wire (L n z)))
      (fun κ r => mapRes κ (r.1, if (1 : Fin 2) ∈ C then r.2 else pvwBothHonestQueryOverhead r.2))
      hWithin

end Cslib.Crypto.Protocols.UC
