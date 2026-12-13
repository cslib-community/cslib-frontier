/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Bounds, Composition, Completeness, and Boundaries for String OT

This module equips the unconditional dynamic-SID bit-OT-to-string-OT protocol `stringOTProtocol len`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/Realize.lean`) realizing
`fotFixedLen len` via `stringOTSim len` with explicit concrete security bounds across all four
static corruption patterns (`∅`, `{0}`, `{0, 1}`, `{1}`), honest-run completeness call budgets,
and a corrupted-receiver zero-error impossibility witness:

1. **Exact call budgets (`isBounded_stringOTSim`, `isBounded_stringOTProtocol`):**
   `stringOTSim len` makes at most `8` calls per activation, `(fotFixedLen len).toProtocol` makes
   `0` calls per activation (`fotFixedLen_polyBounded`), and `stringOTProtocol len` makes at most
   `8 * len κ + 3 * κ + 6` calls per activation for an arbitrary length schedule `len`.
2. **Exact `0`-error vs. statistical `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` regimes:**
   Whenever `0 ∈ C ∨ 1 ∉ C` (covering `BothHonest`, `CorruptSender`, and
   `BothCorrupt`), simulation and single/dynamic multi-session composition hold with `0` error.
   Unconditionally across all static corruptions `C` (including `CorruptReceiver` `{1}`), dummy,
   general-adversary (`compSim` call budget `ucCompSimBound 8 (qA κ) = 9 * qA κ + 8`),
   single-session `UC.compose`, and dynamic multi-session `UC.composeDyn` transfers hold with
   explicit `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` and `((b + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` error surfaces.
3. **Call-bounded `Computational.ConcreteWitness` and `ConcreteEmulates`:**
   `Computational.ConcreteProfile.ofCalls`-indexed concrete witnesses and emulation statements
   carrying exact simulator overhead `ucCompSimBound 8 (qA κ)`.
4. **Honest-run completeness non-vacuity & corrupted-receiver `0`-error refutation:**
   `stringOTHonestEnv` achieves success probability `1` in exactly `stringOTCount len κ + 4` queries
   (and fails `stringOTCount len κ + 3`). At `C = {1}` and `len := fun _ => 1`, the `4`-call check
   `stringOTDisjointCheckEnv` and `(9 * κ + 37)`-call recovery test `stringOTDisjointExtractEnv`
   force distinguishing advantage at least `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` against every
   simulator `S`, refuting `0`-error concrete, `EmulatesDummyWithin`, and `RealizesWithin` bounds
   when `C = {1}`.

## Model and scope

All bounds live in this library's statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-only UC port model (`#6043`, `#11047`). Both `ucWithinCalls` and
`Machine.IsBounded` charge `1` per oracle query and private sample along every execution
path. `stringOTSim` is `noncomputable` (sampling from linear fibers and deciding surjectivity
via `Classical.propDecidable`), so no ITM polynomial-time equivalence to `[Canetti2020]` is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTHonestTest`: `(stringOTCount len κ + 4)`-call honest
  completeness distinguisher.
* `Cslib.Crypto.Protocols.UC.disjointCipher`,
  `Cslib.Crypto.Protocols.UC.stringOTRecoverLoop`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointPrefix`: disjoint-seed predicate, interactive
  bit-OT XOR recovery loop, and `4`-call corrupted-receiver prefix.
* `Cslib.Crypto.Protocols.UC.stringOTDisjointCheckEnv`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointCheckTest`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointExtractEnv`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointExtractTest`: `4`-call and `(9 * κ + 37)`-call
  corrupted-receiver witnesses refuting `0`-error simulation at `C = {1}`.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_stringOTSim`,
  `Cslib.Crypto.Protocols.UC.isBounded_stringOTProtocol`: pointwise call-budget bounds.
* `Cslib.Crypto.Protocols.UC.stringOT_exact_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_composeDyn_dummy_indistinguishableWithin`: exact
  `0`-error concrete UC bounds and compositions when `0 ∈ C ∨ 1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.stringOT_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin_of_routerBound`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin`: unconditional concrete
  `Game.IndistinguishableWithin` realization and composition across all static corruptions.
* `Cslib.Crypto.Protocols.UC.stringOT_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.stringOT_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_concreteEmulates`: `Computational.ConcreteWitness` and
  `ConcreteEmulates` packaging.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls_stringOTHonestTest`,
  `Cslib.Crypto.Protocols.UC.not_ucWithinCalls_stringOTHonestTest`,
  `Cslib.Crypto.Protocols.UC.succProbability_stringOTHonestTest_real_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_stringOTHonestTest_ideal_eq_one`: honest completeness
  non-vacuity and query sharpness.
* `Cslib.Crypto.Protocols.UC.exists_corruptReceiver_disjoint_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_indistinguishableWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_realizesWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_concreteEmulates_of_lt`: universal
  `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` lower bound and `0`-error impossibility for `C = {1}`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation context; all concrete
  bounds and separations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.BitString Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped NNReal ENNReal

/-! ### 1. Pointwise concrete call budgets -/

/-- Exact constant per-activation call budget `8` for `stringOTSim len`. -/
theorem isBounded_stringOTSim (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ((stringOTSim len) κ C).IsBounded 8 := by
  simpa only [Polynomial.eval_ofNat] using stringOTSim_polyBounded len κ C

/-- Pointwise per-activation call budget `8 * len κ + 3 * κ + 6` for `stringOTProtocol len`,
holding for an arbitrary length schedule `len : ℕ → ℕ`. -/
theorem isBounded_stringOTProtocol (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTProtocol len κ C).IsBounded (8 * len κ + 3 * κ + 6) := by
  have hhyb : stringOTHybrid (fun _ => len κ) κ C = stringOTHybrid len κ C := rfl
  have hbound : ((stringOTProtocol (fun _ => len κ)) κ C).IsBounded (8 * len κ + 3 * κ + 6) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat] using
      stringOTProtocol_polyBounded (len := fun _ => len κ) (pLen := Polynomial.C (len κ))
        (fun _ => by simp) κ C
  simpa only [stringOTProtocol, composeDyn, hhyb] using hbound

/-! ### 2. Two-regime concrete UC security (`Game.IndistinguishableWithin`) -/

/-- Exact `0`-error dummy concrete realization over any resource predicate restricting
`test.corrupted` to `(0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted` (covering
`C = ∅`, `{0}`, and `{0, 1}`). -/
theorem stringOT_exact_dummy_indistinguishableWithin (len : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      Within (fun _ _ => 0) := by
  intro κ r test htest
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC κ r test htest)
    test.env κ test.aux, Game.advantage_self]

/-- Exact `0`-error general-adversary concrete realization over any `Within` enforcing
`0 ∈ C ∨ 1 ∉ C`, for any adversary `A` of call budget `qA κ` and simulator
`compSim (stringOTSim len) A` of call budget `ucCompSimBound 8 (qA κ) = qA κ * 9 + 8`. -/
theorem stringOT_exact_indistinguishableWithin (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR →
      Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    (∀ κ C, ((compSim (stringOTSim len) A) κ C).IsBounded (ucCompSimBound 8 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (stringOTProtocol len) A)
        (ucGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A))
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A hC
      (stringOT_exact_dummy_indistinguishableWithin len
        (Within := fun _ (_ : Resource) test =>
          (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
        fun _ _ _ h => h)⟩

/-- Exact `0`-error single-session dummy `UC.compose` transfer over any `Within` enforcing
`0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (stringOTProtocol len)))
      (ucGame (UC.compose ρ (fotFixedLen len).toProtocol) (hybridSim (stringOTSim len)))
      Within (fun _ _ => 0) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) hC
    (stringOT_exact_dummy_indistinguishableWithin len
      (Within := fun _ (_ : Resource) test =>
        (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
      fun _ _ _ h => h)

/-- Exact `0`-error single-session general-adversary `UC.compose` transfer over any `Within`
enforcing `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    (∀ κ C, ((compSim (hybridSim (stringOTSim len)) A) κ C).IsBounded
        (ucCompSimBound 9 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ (stringOTProtocol len)) A)
        (ucGame (UC.compose ρ (fotFixedLen len).toProtocol)
          (compSim (hybridSim (stringOTSim len)) A))
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (hybridSim_isBounded_at (isBounded_stringOTSim len κ C)),
    compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A hC
      (stringOT_exact_dummy_indistinguishableWithin len
        (Within := fun _ (_ : Resource) test =>
          (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
        fun _ _ _ h => h)⟩

/-- Exact `0`-error dynamic multi-session (`composeDyn`) dummy transfer over any `Within`
enforcing `StaticDynRouterWithin ρ` and `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_composeDyn_dummy_indistinguishableWithin {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Within : ℕ → ℕ → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    (hWithin : ∀ κ b test, Within κ b test →
      StaticDynRouterWithin ρ κ b test ∧
        ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      Within (fun _ _ => 0) := by
  intro κ b test htest
  obtain ⟨hb, hC⟩ := hWithin κ b test htest
  refine (advantage_composeDyn_le_sum ρ (stringOTProtocol len) (fotFixedLen len).toProtocol
    (stringOTSim len) test.corrupted test.env κ test.aux hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
          (dummyAdversary 2 _ _) (stringOTSim len) test.corrupted
          (dynSessionHopEnv test.corrupted ρ (stringOTProtocol len)
            (fotFixedLen len).toProtocol (stringOTSim len) test.env κ test.aux b j)
          κ test.aux
      ≤ ∑ _j : Fin (b + 1), (0 : ℝ≥0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [advantage, eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC,
          Game.advantage_self]
    _ = 0 := by simp

/-- Unconditional concrete dummy realization within `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static
corruptions `C : Finset (Fin 2)` and arbitrary `(Resource, Within)`. -/
theorem stringOT_dummy_indistinguishableWithin (len : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro κ _ test _
  exact advantage_stringOT_dummy_le len test.corrupted test.env κ test.aux

/-- Unconditional concrete general-adversary realization within `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all
static corruptions `C`, with simulator `compSim (stringOTSim len) A` of call budget
`ucCompSimBound 8 (qA κ) = qA κ * 9 + 8`. -/
theorem stringOT_indistinguishableWithin (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR →
      Prop} :
    (∀ κ C, ((compSim (stringOTSim len) A) κ C).IsBounded (ucCompSimBound 8 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (stringOTProtocol len) A)
        (ucGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A))
        Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))⟩

/-- Unconditional single-session dummy `UC.compose` concrete realization within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (stringOTProtocol len)))
      (ucGame (UC.compose ρ (fotFixedLen len).toProtocol) (hybridSim (stringOTSim len)))
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r)
    (fun _ _ _ _ => trivial)
    (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))

/-- Unconditional single-session general-adversary `UC.compose` concrete realization within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, with simulator `compSim (hybridSim (stringOTSim len)) A` of call budget
`ucCompSimBound 9 (qA κ) = qA κ * 10 + 9`. -/
theorem stringOT_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop} :
    (∀ κ C, ((compSim (hybridSim (stringOTSim len)) A) κ C).IsBounded
        (ucCompSimBound 9 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ (stringOTProtocol len)) A)
        (ucGame (UC.compose ρ (fotFixedLen len).toProtocol)
          (compSim (hybridSim (stringOTSim len)) A))
        Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨fun κ C => (hA κ C).comp (hybridSim_isBounded_at (isBounded_stringOTSim len κ C)),
    compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))⟩

/-- Router-call-bounded concrete dynamic multi-session (`composeDyn`) realization across all static
corruptions, with linear session factor `((b + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_composeDyn_indistinguishableWithin_of_routerBound {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool))) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      (StaticDynRouterWithin ρ)
      (fun κ b => ((b + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn_dummy_of_routerBound
    (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len)
    (stringOT_dummy_indistinguishableWithin len)

/-- Concrete dummy dynamic multi-session (`composeDyn`) realization under `ucWithinCalls`
against an outer hybrid of call budget `qρ κ`. -/
theorem stringOT_composeDyn_indistinguishableWithin_dummy {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {qρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn_dummy
    hρ (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len)
    (stringOT_dummy_indistinguishableWithin len)

/-- Concrete general-adversary dynamic multi-session (`composeDyn`) realization under
`ucWithinCalls` against an outer hybrid of budget `qρ κ` and an adversary of budget `qA κ`. -/
theorem stringOT_composeDyn_indistinguishableWithin {SID In Out NetQ NetR AdvQ AdvR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out
      (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qρ qA : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ (stringOTProtocol len)) A)
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol)
        (compSim (dynHybridSim (stringOTSim len)) A))
      ucWithinCalls
      (fun κ qZ =>
        ((ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn A
    hρ (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len) hA
    (stringOT_dummy_indistinguishableWithin len)

/-! ### 3. Call-bounded `Computational.ConcreteWitness` and `ConcreteEmulates` -/

/-- Unconditional `Computational.ConcreteWitness` for `stringOTProtocol len` realizing
`fotFixedLen len` against any `qA`-bounded adversary `A`, carrying simulator budget
`ucCompSimBound 8 (qA κ)` and error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_concreteWitness (len : ℕ → ℕ) {AdvQ AdvR : Type}
    {qA : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      A (compSim (stringOTSim len) A)
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  refine ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    fun _ _ _ _ _ h => h, fun κ _ C Z draw _ => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim]
  exact advantage_stringOT_dummy_le len C (absorbAdversary C A Z) κ z

/-- Unconditional `Computational.ConcreteEmulates` of `fotFixedLen len` by `stringOTProtocol len`
across all static corruption sets `C : Finset (Fin 2)`. -/
theorem stringOT_concreteEmulates (len : ℕ → ℕ) (qA : ℕ → ℕ) {AdvQ AdvR : Type}
    (corruptPred : Finset (Fin 2) → Prop := fun _ => True) :
    Computational.ConcreteEmulates (Q := AdvQ) (R := AdvR)
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨_, stringOT_concreteWitness len hA⟩

/-- Zero-error `Computational.ConcreteWitness` whenever `corruptPred` enforces `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_concreteWitness (len : ℕ → ℕ) {AdvQ AdvR : Type}
    {qA : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop}
    (hC : ∀ C, corruptPred C → (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      A (compSim (stringOTSim len) A)
      (fun _ qZ => qZ) (fun _ _ => 0) := by
  refine ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    fun _ _ _ _ _ h => h, fun κ _ C Z draw hT => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim,
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC C hT.1), Game.advantage_self]

/-- Zero-error `Computational.ConcreteEmulates` whenever `corruptPred` enforces `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_concreteEmulates (len : ℕ → ℕ) (qA : ℕ → ℕ) {AdvQ AdvR : Type}
    {corruptPred : Finset (Fin 2) → Prop}
    (hC : ∀ C, corruptPred C → (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) :
    Computational.ConcreteEmulates (Q := AdvQ) (R := AdvR)
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ qZ => qZ) (fun _ _ => 0) :=
  fun _ hA => ⟨_, stringOT_exact_concreteWitness len hC hA⟩

/-! ### 4. Honest-run completeness non-vacuity and query sharpness -/

/-- `UCTest` bundling `stringOTHonestEnv len msgs b` with empty corruption set `∅`. -/
@[expose] def stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool)) (b : Bool)
    (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨∅, stringOTHonestEnv len msgs b, z⟩

private theorem stringOTDeliverSubLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (stringOTDeliverSubLoop k) k
  | 0 => OracleComp.IsCostBounded.pure () 0
  | k + 1 =>
    (stringOTDeliverSubLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem stringOTDeliverSubLoop_bind_queryBound {α : Type} :
    ∀ (k : ℕ) (cont : Unit → ProbOracleComp StringOTExecSpec α) {q : ℕ},
      OracleComp.IsQueryBounded (stringOTDeliverSubLoop k >>= cont) q →
      k ≤ q ∧ OracleComp.IsQueryBounded (cont ()) (q - k)
  | 0, cont, _, h => ⟨Nat.zero_le _, by simpa [stringOTDeliverSubLoop] using h⟩
  | k + 1, cont, q, h => by
    change OracleComp.IsQueryBounded
      ((stringOTDeliverSubLoop k >>= fun _ =>
        queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
          (.inr (.sub k (.inr .deliver))) >>= fun _ => pure ()) >>= cont) q at h
    rw [bind_assoc] at h
    obtain ⟨hk, hrest⟩ := stringOTDeliverSubLoop_bind_queryBound k _ h
    rw [bind_assoc, pure_bind] at hrest
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hrest
    exact ⟨by omega, by simpa [Nat.sub_sub] using hcont (.inr (.inr (.inr .ack)))⟩

/-- `stringOTHonestTest len msgs b z` satisfies `ucWithinCalls` at budget
`stringOTCount len κ + 4 = 8 * len κ + 3 * κ + 7`. -/
theorem ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ (stringOTCount len κ + 4) (stringOTHonestTest len msgs b z) := by
  dsimp only [ucWithinCalls, stringOTHonestTest, stringOTHonestEnv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (stringOTDeliverSubLoop_isQueryBounded (stringOTCount len κ)).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- Query-budget sharpness for `stringOTHonestTest`: `stringOTHonestEnv` fails `ucWithinCalls` at
`stringOTCount len κ + 3`. -/
theorem not_ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ¬ ucWithinCalls κ (stringOTCount len κ + 3) (stringOTHonestTest len msgs b z) := by
  intro h
  dsimp only [ucWithinCalls, stringOTHonestTest, stringOTHonestEnv] at h
  obtain ⟨_, h1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  obtain ⟨_, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h1 none)
  obtain ⟨hle, h3⟩ := stringOTDeliverSubLoop_bind_queryBound (stringOTCount len κ) _ (h2 none)
  obtain ⟨_, h4⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h3
  obtain ⟨hlast, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h4 (.inr (.inl (.cipher none))))
  change 1 ≤ stringOTCount len κ + 3 - 1 - 1 - stringOTCount len κ - 1 at hlast
  omega

/-- Honest-run completeness non-vacuity on `stringOTProtocol len`: success probability is `1`. -/
theorem succProbability_stringOTHonestTest_real_eq_one (len : ℕ → ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (ucDummyGame (stringOTProtocol len)
      (stringOTHonestTest len msgs b z) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr
    (eval_exec_stringOTHonestEnv len msgs b κ z)

/-- Honest-run completeness non-vacuity on ideal `(fotFixedLen len, stringOTSim len)`: success
probability is `1`. -/
theorem succProbability_stringOTHonestTest_ideal_eq_one (len : ℕ → ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (ucGame (fotFixedLen len).toProtocol (stringOTSim len)
      (stringOTHonestTest len msgs b z) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr
    ((eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (Or.inr (Finset.notMem_empty 1))
      (stringOTHonestEnv len msgs b) κ z).symm.trans (eval_exec_stringOTHonestEnv len msgs b κ z))

/-! ### 5. Corrupted-receiver (`C = {1}`) zero-error impossibility -/

/-- Check whether `r` carries a wire ciphertext whose `M`-bit hash seeds `seed0` and `seed1` are
both length `M` (with `1`-bit ciphertexts `ct0`, `ct1`) and pointwise disjoint
(`!(seed0[t] && seed1[t])`). -/
@[expose] def disjointCipher (M : ℕ) :
    RoutedNetR (OTOutput (List Bool)) StringOTCompNetR → Bool
  | .inr (.inl (.cipher (some c))) =>
    decide (c.seed0.length = M ∧ c.seed1.length = M ∧ c.ct0.length = 1 ∧ c.ct1.length = 1 ∧
      ∀ t : Fin M, !(c.seed0.getD t.val false && c.seed1.getD t.val false))
  | _ => false

/-- Interactive recovery loop driving sub-OT sessions `0, …, k - 1` under corrupted receiver
`C = {1}` to reconstruct `(m₀, m₁)` whenever `c` satisfies `disjointCipher M`. -/
@[expose] def stringOTRecoverLoop (M : ℕ) (c : StringOTCipher) :
    ℕ → ProbOracleComp StringOTExecSpec (Bool × Bool)
  | 0 => pure (c.ct0.getD 0 false, c.ct1.getD 0 false)
  | k + 1 => do
    let (a0, a1) ← stringOTRecoverLoop M c k
    let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
    let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.sub k (.inl (1, .choose b))))
    let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.sub k (.inr .deliver)))
    let rep ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (.inr (.sub k (.inl (1, .query))))
    let bit : Bool := match rep with
      | .inr (.inr (.inl (some (.delivered bit)))) => bit
      | _ => false
    let u0 :=
      if k = 0 || (1 ≤ k && k ≤ M && c.seed0.getD (k - 1) false) then xor a0 bit else a0
    let u1 :=
      if k = M + 1 || (1 ≤ k && k ≤ M && c.seed1.getD (k - 1) false) then xor a1 bit else a1
    return (u0, u1)

/-- Shared `4`-call corrupted-receiver prefix sampling fresh uniform `(m₀, m₁)`, submitting
`⟨[m₀], [m₁]⟩` to honest sender `0`, and triggering `deliverCipher`. -/
@[expose] noncomputable def stringOTDisjointPrefix :
    ProbOracleComp StringOTExecSpec
      (Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := do
  let m0 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let m1 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let _ ← queryParty (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
    (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    0 (.send ⟨[m0], [m1]⟩)
  let r ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
    (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (.inr (.outer .deliverCipher))
  return (m0, m1, r)

/-- `4`-call environment testing whether `deliverCipher` emits pointwise disjoint `M`-bit seeds
(`M = 3 * κ + 9`, `len = fun _ => 1`). -/
@[expose] noncomputable def stringOTDisjointCheckEnv (κ : ℕ) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ _ => do
  let (_, _, r) ← stringOTDisjointPrefix
  return disjointCipher (3 * κ + 9) r

/-- `UCTest` pairing `C = {1}` with `stringOTDisjointCheckEnv κ`. -/
@[expose] noncomputable def stringOTDisjointCheckTest (κ : ℕ) (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨{1}, stringOTDisjointCheckEnv κ, z⟩

/-- `(9 * κ + 37)`-call environment that checks `disjointCipher (3 * κ + 9) r` and, when
disjoint, reconstructs both bits `(g₀, g₁)` via `stringOTRecoverLoop` and tests
`g₀ = m₀ ∧ g₁ = m₁`. -/
@[expose] noncomputable def stringOTDisjointExtractEnv (κ : ℕ) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ _ => do
  let (m0, m1, r) ← stringOTDisjointPrefix
  match r with
  | .inr (.inl (.cipher (some c))) =>
    if disjointCipher (3 * κ + 9) r then
      let (g0, g1) ← stringOTRecoverLoop (3 * κ + 9) c (3 * κ + 11)
      return decide (g0 = m0 ∧ g1 = m1)
    else return false
  | _ => return false

/-- `UCTest` pairing `C = {1}` with `stringOTDisjointExtractEnv κ`. -/
@[expose] noncomputable def stringOTDisjointExtractTest (κ : ℕ) (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨{1}, stringOTDisjointExtractEnv κ, z⟩

private theorem stringOTRecoverLoop_isQueryBounded (M : ℕ) (c : StringOTCipher) :
    ∀ k, OracleComp.IsQueryBounded (stringOTRecoverLoop M c k) (3 * k)
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 =>
    ((stringOTRecoverLoop_isQueryBounded M c k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- `stringOTDisjointCheckTest` uses at most `4` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointCheckTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 4 (stringOTDisjointCheckTest κ z) := by
  dsimp only [ucWithinCalls, stringOTDisjointCheckTest, stringOTDisjointCheckEnv,
    stringOTDisjointPrefix]
  exact ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
    (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- `stringOTDisjointExtractTest` uses at most `9 * κ + 37` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointExtractTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ (9 * κ + 37) (stringOTDisjointExtractTest κ z) := by
  dsimp only [ucWithinCalls, stringOTDisjointExtractTest, stringOTDisjointExtractEnv,
    stringOTDisjointPrefix]
  refine ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
    (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind (m := 9 * κ + 33) fun r => ?_).mono (by omega)
  rcases r with _ | (rc | _)
  · exact OracleComp.IsCostBounded.pure _ _
  · cases rc with
    | cipher oc =>
      cases oc with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some c =>
        dsimp only
        split_ifs
        · exact ((stringOTRecoverLoop_isQueryBounded (3 * κ + 9) c (3 * κ + 11)).bind_pure).mono
            (by omega)
        · exact OracleComp.IsCostBounded.pure _ _
    | ack => exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-! ### 5a. Real-world `(3 / 4) ^ (3 * κ + 9)` evaluation for `C = {1}` -/

section RealDisjointLowerBound

private theorem closeEval_real_stringOTDisjointPrefix {α : Type} (κ : ℕ)
    (cont : Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp StringOTExecSpec α) :
    Machine.closeEval
      ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
        (stringOTDisjointPrefix >>= cont) ({}, fun _ => {})) =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
      (uniformList (3 * κ + 11)).bind fun r0 =>
      (uniformList (3 * κ + 11)).bind fun r1 =>
      (uniformList (3 * κ + 9)).bind fun seed0 =>
      (uniformList (3 * κ + 9)).bind fun seed1 =>
        let M := 3 * κ + 9
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false 1 M [m0] seed0 r0
            ct1 := maskMsg true 1 M [m1] seed1 r1 }
        let sH : StringOTState :=
          { sender :=
              { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
                masks := some (r0, r1)
                sentCipher := some c } }
        Machine.closeEval
          ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
            (cont (m0, m1, .inr (.inl (.cipher (some c)))))
            (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hM : stringOTHashInput (fun _ => 1) κ = 3 * κ + 9 := by
    simp only [stringOTHashInput]
    omega
  have hN : stringOTCount (fun _ => 1) κ = 3 * κ + 11 := by
    simp only [stringOTCount, stringOTHashInput]
    omega
  dsimp only [stringOTDisjointPrefix]
  simp only [bind_assoc]
  erw [Machine.closeEval_runFrom_sample_bind (M := stringOTRealEager (fun _ => 1) κ {1}),
    ProbComp.eval_uniform]
  congr 1
  funext m0
  erw [Machine.closeEval_runFrom_sample_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  rw [ProbComp.eval_uniform]
  congr 1
  funext m1
  have hsend :
      realStep (fun _ => 1) κ {1} (.inl (0, .send ⟨[m0], [m1]⟩)) ({}, fun _ => {}) =
        (uniformList (3 * κ + 11)).bind fun r0 =>
          (uniformList (3 * κ + 11)).map fun r1 =>
            (none,
              ({ sender :=
                  { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩), masks := some (r0, r1) } },
                sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))) := by
    rw [← hN, realStep_party0_send_of_none (fun _ => 1) κ h0 ⟨[m0], [m1]⟩ rfl]
    dsimp only [uniformList]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hbm {α β γ : Type} (p : PMF α) (f : α → β) (g : β → PMF γ) :
      (p.map f).bind g = p.bind fun a => g (f a) :=
    PMF.bind_map p f g
  erw [Machine.closeEval_runFrom_query_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  change (realStep (fun _ => 1) κ {1} (.inl (0, .send ⟨[m0], [m1]⟩)) ({}, fun _ => {})).bind _ = _
  erw [hsend, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
  erw [hbm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
  erw [Machine.closeEval_runFrom_query_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  change (realStep (fun _ => 1) κ {1} (.inr (.inr (.outer .deliverCipher))) _).bind _ = _
  erw [realStep_outer_deliverCipher_active (len := fun _ => 1) κ h0 rfl rfl rfl]
  have h1mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  have hfit0 : (fitOTMessages 1 ⟨[m0], [m1]⟩).m₀ = [m0] := by simp [fitOTMessages, ofList]
  have hfit1 : (fitOTMessages 1 ⟨[m0], [m1]⟩).m₁ = [m1] := by simp [fitOTMessages, ofList]
  simp only [hM, one_mul, h1mem, not_true_eq_false, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  erw [PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed0 _ => ?_
  erw [hbm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed1 _ => ?_
  erw [pure_bind]
  rw [hfit0, hfit1]
  rfl

private theorem prob_uniformList_disjoint (M : ℕ) :
    ((uniformList M).bind fun s0 =>
      (uniformList M).bind fun s1 =>
        PMF.pure (decide (s0.length = M ∧ s1.length = M ∧
          ∀ t : Fin M, !(s0.getD t.val false && s1.getD t.val false)))) true =
      ((3 : ℝ≥0∞) / 4) ^ M := by
  have hlaw : ((uniformList M).bind fun s0 => (uniformList M).bind fun s1 =>
        PMF.pure (decide (s0.length = M ∧ s1.length = M ∧
          ∀ t : Fin M, !(s0.getD t.val false && s1.getD t.val false)))) =
      (PMF.uniformOfFintype (BitString M × BitString M)).map
        fun p => decide (∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)) := by
    dsimp only [uniformList]
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p0 _ => ?_
    rw [PMF.map_comp]
    dsimp only [Function.comp_def]
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p1 _ => ?_
    dsimp only [Function.comp_def]
    simp only [List.length_ofFn, true_and, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Fin.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    exact congrArg PMF.pure (decide_eq_decide.mpr
      (forall_congr' fun t => by cases p0 t <;> cases p1 t <;> simp))
  rw [hlaw, PMF.map_apply, tsum_fintype]
  have hfilt : (Finset.univ.filter fun p : BitString M × BitString M =>
      true = decide (∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true))).card = 3 ^ M := by
    rw [Finset.filter_congr fun _ _ => eq_comm]
    simpa only [decide_eq_true_eq] using card_disjoint_bitPair M
  simp only [PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [hfilt, ← mul_pow, show (2 * 2 : ℕ) = 4 by norm_num, ENNReal.div_eq_inv_mul]
  push_cast
  rw [mul_pow, ENNReal.inv_pow, mul_comm]

private def partialBit (b : Bool) (M : ℕ) (c : StringOTCipher) (r : List Bool) : ℕ → Bool
  | 0 => (c.ct b).getD 0 false
  | k + 1 =>
    let prev := partialBit b M c r k
    if k = (if b then M + 1 else 0) ||
        (1 ≤ k && k ≤ M && (c.seed b).getD (k - 1) false) then
      xor prev (r.getD k false)
    else prev

private lemma prefixSum_succ_eq (M k : ℕ) (seed r : List Bool) (hk : k + 1 ≤ M) :
    (∑ t : Fin M, if t.val + 1 ≤ k + 1
        then seed.getD t.val false && r.getD (t.val + 1) false else false) =
      (∑ t : Fin M, if t.val + 1 ≤ k
          then seed.getD t.val false && r.getD (t.val + 1) false else false) +
        (seed.getD k false && r.getD (k + 1) false) := by
  let idx : Fin M := ⟨k, by omega⟩
  have hpt : (seed.getD k false && r.getD (k + 1) false) =
      ∑ t : Fin M, if t = idx then seed.getD k false && r.getD (k + 1) false else false := by
    simpa [show (0 : Bool) = false from rfl] using
      (Finset.sum_ite_eq' Finset.univ idx (fun _ => seed.getD k false && r.getD (k + 1) false)).symm
  rw [hpt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hte : t = idx
  · subst hte
    simp [idx, show (0 : Bool) = false from rfl]
  · have hiff : (t.val + 1 ≤ k + 1) ↔ (t.val + 1 ≤ k) := by
      have hne : t.val ≠ k := fun h => hte (Fin.ext h)
      omega
    simp [hte, hiff, show (0 : Bool) = false from rfl]

private theorem partialBit_succ_eq (b : Bool) (M : ℕ) (c : StringOTCipher) (r : List Bool) :
    ∀ k ≤ M + 1, partialBit b M c r (k + 1) =
      xor ((c.ct b).getD 0 false)
        (xor (if b then (if k = M + 1 then r.getD (M + 1) false else false) else r.getD 0 false)
          (∑ t : Fin M, if t.val + 1 ≤ k then
            (c.seed b).getD t.val false && r.getD (t.val + 1) false else false))
  | 0, _ => by
    have hzero : (∑ t : Fin M, if t.val + 1 ≤ 0 then
        (c.seed b).getD t.val false && r.getD (t.val + 1) false else false) = false :=
      Finset.sum_eq_zero fun _ _ => by simp only [Nat.not_add_one_le_zero, ↓reduceIte]; rfl
    rw [partialBit, partialBit, hzero]
    cases b <;> simp
  | k + 1, hk => by
    have ih := partialBit_succ_eq b M c r k (by omega)
    rw [partialBit, ih]
    by_cases htop : k + 1 = M + 1
    · have hkM : k = M := by omega
      subst k
      have hsame : ∀ t : Fin M, (t.val + 1 ≤ M + 1) ↔ (t.val + 1 ≤ M) := fun t => by omega
      cases b
      · simp [show ¬ M + 1 ≤ M by omega, hsame]
      · have hne : ¬ M = M + 1 := by omega
        simp only [decide_true, Bool.true_or, ↓reduceIte, hsame, hne, Bool.false_xor]
        rw [Bool.xor_assoc, Bool.xor_comm _ (r.getD (M + 1) false)]
    · have hle : k + 1 ≤ M := by omega
      have hsplit := prefixSum_succ_eq M k (c.seed b) r hle
      have hne0 : ¬ k + 1 = 0 := by omega
      have hne1 : ¬ k = M + 1 := by omega
      cases b <;>
        simp only [htop, hne1, decide_false, Bool.false_or, ↓reduceIte,
          show 1 ≤ k + 1 by omega, hle, decide_true, Bool.true_and, Nat.add_sub_cancel,
          Bool.false_xor, hsplit] <;>
        cases (c.seed _).getD k false <;> simp [Bool.add_eq_xor]

private theorem partialBit_full_eq (b : Bool) (M : ℕ) (m : Bool) (c : StringOTCipher)
    (r : List Bool) (hct : c.ct b = maskMsg b 1 M [m] (c.seed b) r)
    (hr : r.length = 2 + M) :
    partialBit b M c r (M + 2) = m := by
  rw [show M + 2 = (M + 1) + 1 by omega, partialBit_succ_eq b M c r (M + 1) le_rfl]
  have hmask : maskMsg b 1 M [m] (c.seed b) r =
      List.ofFn (ofList 1 [m] +
        LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
          (ofList (2 * 1 + M) r)) := by
    have hm := maskMsg_ofFn b 1 M [m] (c.seed b) (ofList (2 * 1 + M) r)
    simpa only [BitString.ofFn_ofList (show r.length = 2 * 1 + M by omega)] using hm
  have hct0 : (c.ct b).getD 0 false =
      xor m (xor (if b then r.getD (M + 1) false else r.getD 0 false)
        (∑ t : Fin M, ((c.seed b).getD t.val false && r.getD (t.val + 1) false))) := by
    rw [hct, hmask]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one, ↓reduceDIte,
      Option.getD_some, Pi.add_apply, ofList, Bool.add_eq_xor]
    change xor ([m].getD 0 false)
      (LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
        (ofList (2 * 1 + M) r) 0) = _
    rw [LinearHash.hash, branchMat_dotProduct]
    have hsum : (block (ofList (1 * M) (c.seed b)) 0) ⬝ᵥ
        (fun t : Fin M => ofList (2 * 1 + M) r ⟨1 + t.val, by omega⟩) =
        ∑ t : Fin M, ((c.seed b).getD t.val false && r.getD (t.val + 1) false) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [block, ofList, Bool.mul_eq_and, Nat.add_comm]
    rw [hsum]
    cases b <;> simp [ofList, Bool.add_eq_xor, Nat.add_comm]
  have hsum : (∑ t : Fin M, if t.val + 1 ≤ M + 1
      then (c.seed b).getD t.val false && r.getD (t.val + 1) false else false) =
      ∑ t : Fin M, ((c.seed b).getD t.val false && r.getD (t.val + 1) false) :=
    Finset.sum_congr rfl fun t _ => by simp [show t.val + 1 ≤ M + 1 by omega]
  rw [hct0, hsum]
  cases b <;> simp only [↓reduceIte]
  · cases r.getD 0 false <;>
      cases (∑ t : Fin M, ((c.seed false).getD t.val false && r.getD (t.val + 1) false)) <;>
      cases m <;> rfl
  · cases r.getD (M + 1) false <;>
      cases (∑ t : Fin M, ((c.seed true).getD t.val false && r.getD (t.val + 1) false)) <;>
      cases m <;> rfl

private def recoverSubAfter (M : ℕ) (c : StringOTCipher) (r0 r1 : List Bool) (k sid : ℕ) :
    OTState Bool :=
  if sid < k then
    let b := if sid = 0 then false else if sid ≤ M then c.seed1.getD (sid - 1) false else true
    { senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩
      receiverChoice := some b
      delivered := true }
  else sendSubState r0 r1 (M + 2) (fun _ => {}) sid

private theorem recoverStep_bits_eq (M k : ℕ) (c : StringOTCipher) (r0 r1 : List Bool)
    (hdisj : ∀ t : Fin M, !(c.seed0.getD t.val false && c.seed1.getD t.val false)) :
    let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
    ∀ x : Bool,
      (if k = (if x then M + 1 else 0) ||
          (1 ≤ k && k ≤ M && (c.seed x).getD (k - 1) false) then
        xor (partialBit x M c (if x then r1 else r0) k)
          (if b then r1.getD k false else r0.getD k false)
      else partialBit x M c (if x then r1 else r0) k) =
        partialBit x M c (if x then r1 else r0) (k + 1) := by
  intro b x
  cases x
  · by_cases hcond : (k = 0 || (1 ≤ k && k ≤ M && c.seed0.getD (k - 1) false)) = true
    · have hbit0 : (if b then r1.getD k false else r0.getD k false) = r0.getD k false := by
        by_cases hk0 : k = 0
        · simp [b, hk0]
        · simp only [hk0, decide_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hcond
          have hdj := hdisj ⟨k - 1, by omega⟩
          simp only [hcond.2, Bool.true_and, Bool.not_eq_true'] at hdj
          simp only [b, hk0, ↓reduceIte, hcond.1.2]
          rw [hdj]
          rfl
      rw [partialBit]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hbit0, StringOTCipher.seed]
    · rw [partialBit]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, StringOTCipher.seed]
  · by_cases hcond : (k = M + 1 || (1 ≤ k && k ≤ M && c.seed1.getD (k - 1) false)) = true
    · have hbit1 : (if b then r1.getD k false else r0.getD k false) = r1.getD k false := by
        by_cases hk1 : k = M + 1
        · simp [b, hk1, show ¬ M + 1 ≤ M by omega]
        · simp only [hk1, decide_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hcond
          have hne0 : k ≠ 0 := by omega
          simp only [b, hne0, ↓reduceIte, hcond.1.2]
          rw [hcond.2]
          rfl
      rw [partialBit]
      simp only [hcond, ↓reduceIte, hbit1, StringOTCipher.seed]
    · rw [partialBit]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, StringOTCipher.seed]

private theorem real_stringOTRecoverStep (κ k : ℕ) (c : StringOTCipher) (sH : StringOTState)
    (r0 r1 : List Bool) (hlt : k < 3 * κ + 11)
    (hdisj : ∀ t : Fin (3 * κ + 9), !(c.seed0.getD t.val false && c.seed1.getD t.val false)) :
    let M := 3 * κ + 9
    Machine.closeEval ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
      (do
        let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
        let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
          (.inr (.sub k (.inl (1, .choose b))))
        let _ ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
          (.inr (.sub k (.inr .deliver)))
        let rep ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
          (.inr (.sub k (.inl (1, .query))))
        let bit : Bool := match rep with
          | .inr (.inr (.inl (some (.delivered bit)))) => bit
          | _ => false
        let u0 :=
          if k = 0 || (1 ≤ k && k ≤ M && c.seed0.getD (k - 1) false) then
            xor (partialBit false M c r0 k) bit
          else partialBit false M c r0 k
        let u1 :=
          if k = M + 1 || (1 ≤ k && k ≤ M && c.seed1.getD (k - 1) false) then
            xor (partialBit true M c r1 k) bit
          else partialBit true M c r1 k
        return (u0, u1))
      (sH, recoverSubAfter M c r0 r1 k)) =
      PMF.pure ((partialBit false M c r0 (k + 1), partialBit true M c r1 (k + 1)),
        ((sH, recoverSubAfter M c r0 r1 (k + 1)) :
          (stringOTRealEager (fun _ => 1) κ {1}).State)) := by
  intro M
  let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
  let q0 : StringOTExecQ := .inr (.inr (.sub k (.inl (1, .choose b))))
  let q1 : StringOTExecQ := .inr (.inr (.sub k (.inr .deliver)))
  let q2 : StringOTExecQ := .inr (.inr (.sub k (.inl (1, .query))))
  let bit := if b then r1.getD k false else r0.getD k false
  dsimp only [queryAdv]
  have hsubk : recoverSubAfter M c r0 r1 k k =
      { senderMsgs := some ⟨r0.getD k false, r1.getD k false⟩ } := by
    simp [recoverSubAfter, sendSubState, M, hlt]
  let s1 : StringOTState × (ℕ → OTState Bool) :=
    (sH, Function.update (recoverSubAfter M c r0 r1 k) k
      { senderMsgs := some ⟨r0.getD k false, r1.getD k false⟩, receiverChoice := some b })
  let s2 : StringOTState × (ℕ → OTState Bool) :=
    (sH, Function.update s1.2 k
      { senderMsgs := some ⟨r0.getD k false, r1.getD k false⟩
        receiverChoice := some b, delivered := true })
  have hstep1 : realStep (fun _ => 1) κ {1} q0 (sH, recoverSubAfter M c r0 r1 k) =
      PMF.pure (.inr (.inr (.inl none)), s1) := by
    rw [realStep_sub]
    simp [routedPure, hsubk, fotBoolInput, s1]
  have hstep2 : realStep (fun _ => 1) κ {1} q1 s1 = PMF.pure (.inr (.inr (.inr .ack)), s2) := by
    rw [realStep_sub]
    simp [routedPure, fotBoolBackdoor, s1, s2]
  have hstep3 : realStep (fun _ => 1) κ {1} q2 s2 =
      PMF.pure (.inr (.inr (.inl (some (.delivered bit)))), s2) := by
    rw [realStep_sub]
    simp [routedPure, fotBoolInput, OTState.receiverOutput, OTMessages.select, s2, bit]
  erw [Machine.closeEval_runFrom_query_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  change (realStep (fun _ => 1) κ {1} q0 (sH, recoverSubAfter M c r0 r1 k)).bind _ = _
  erw [hstep1, PMF.pure_bind]
  erw [Machine.closeEval_runFrom_query_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  change (realStep (fun _ => 1) κ {1} q1 s1).bind _ = _
  erw [hstep2, PMF.pure_bind]
  erw [Machine.closeEval_runFrom_query_bind (M := stringOTRealEager (fun _ => 1) κ {1})]
  change (realStep (fun _ => 1) κ {1} q2 s2).bind _ = _
  erw [hstep3, PMF.pure_bind]
  erw [Machine.closeEval_pure]
  dsimp only
  have hu0 := recoverStep_bits_eq M k c r0 r1 hdisj false
  have hu1 := recoverStep_bits_eq M k c r0 r1 hdisj true
  have hs2 : s2 = (sH, recoverSubAfter M c r0 r1 (k + 1)) := Prod.ext rfl (funext fun sid => by
    by_cases hsk : sid = k
    · subst hsk
      simp [s2, s1, recoverSubAfter, b]
    · simp only [s2, s1, Function.update_of_ne hsk, recoverSubAfter]
      by_cases hlt' : sid < k
      · simp [hlt', show sid < k + 1 by omega]
      · simp [hlt', show ¬ sid < k + 1 by omega])
  simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hu1
  erw [hu0, hu1, hs2]
  rfl

private theorem closeEval_real_stringOTRecoverLoop (κ : ℕ) (m0 m1 : Bool)
    (r0 r1 seed0 seed1 : List Bool)
    (hdisj : ∀ t : Fin (3 * κ + 9), !(seed0.getD t.val false && seed1.getD t.val false)) :
    let M := 3 * κ + 9
    let c : StringOTCipher :=
      { seed0, seed1
        ct0 := maskMsg false 1 M [m0] seed0 r0
        ct1 := maskMsg true 1 M [m1] seed1 r1 }
    let sH : StringOTState :=
      { sender :=
          { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
            masks := some (r0, r1)
            sentCipher := some c } }
    ∀ k ≤ M + 2,
      Machine.closeEval
        ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
          (stringOTRecoverLoop M c k) (sH, sendSubState r0 r1 (M + 2) (fun _ => {}))) =
        PMF.pure ((partialBit false M c r0 k, partialBit true M c r1 k),
          ((sH, recoverSubAfter M c r0 r1 k) : (stringOTRealEager (fun _ => 1) κ {1}).State)) := by
  intro M c sH k hk
  induction k with
  | zero =>
    have hsub : recoverSubAfter M c r0 r1 0 = sendSubState r0 r1 (M + 2) (fun _ => {}) :=
      funext fun sid => by simp [recoverSubAfter]
    rw [stringOTRecoverLoop, partialBit, partialBit, hsub]
    erw [Machine.closeEval_pure]
    rfl
  | succ k ih =>
    have ihk := ih (by omega)
    rw [stringOTRecoverLoop]
    erw [Machine.closeEval_runFrom_bind (M := stringOTRealEager (fun _ => 1) κ {1}), ihk,
      PMF.pure_bind]
    exact real_stringOTRecoverStep κ k c sH r0 r1 (by omega) hdisj

private theorem succProbability_stringOTDisjoint_real_eq (κ : ℕ)
    (test : UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (hC : test.corrupted = {1})
    (cont : Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp StringOTExecSpec Bool)
    (henv : test.env κ test.aux = stringOTDisjointPrefix >>= cont)
    (hcont : ∀ (m0 m1 : Bool) (r0 r1 seed0 seed1 : List Bool),
      r0.length = 3 * κ + 11 → r1.length = 3 * κ + 11 →
      seed0.length = 3 * κ + 9 → seed1.length = 3 * κ + 9 →
      let M := 3 * κ + 9
      let c : StringOTCipher :=
        { seed0, seed1
          ct0 := maskMsg false 1 M [m0] seed0 r0
          ct1 := maskMsg true 1 M [m1] seed1 r1 }
      let sH : StringOTState :=
        { sender :=
            { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
              masks := some (r0, r1)
              sentCipher := some c } }
      (Machine.closeEval ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
        (cont (m0, m1, .inr (.inl (.cipher (some c)))))
        (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {})))).map Prod.fst =
        PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
          ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)))) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1)) test κ) =
      ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) := by
  dsimp only [ucDummyGame, ucGame]
  rw [hC, Game.succProbability_eq_iff_apply_true_eq, exec_dummyAdversary,
    eval_run_corruptRouter_stringOTProtocol_eq_eager, Machine.eval_run_eq_bind_closeEval]
  erw [eval_init_stringOTRealEager, PMF.pure_bind, henv, closeEval_real_stringOTDisjointPrefix]
  simp only [PMF.map_bind]
  have hlaw :
      ((PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 =>
        (uniformList (3 * κ + 11)).bind fun r0 =>
        (uniformList (3 * κ + 11)).bind fun r1 =>
        (uniformList (3 * κ + 9)).bind fun seed0 =>
        (uniformList (3 * κ + 9)).bind fun seed1 =>
          let M := 3 * κ + 9
          let c : StringOTCipher :=
            { seed0, seed1
              ct0 := maskMsg false 1 M [m0] seed0 r0
              ct1 := maskMsg true 1 M [m1] seed1 r1 }
          let sH : StringOTState :=
            { sender :=
                { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
                  masks := some (r0, r1)
                  sentCipher := some c } }
          (Machine.closeEval ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
            (cont (m0, m1, .inr (.inl (.cipher (some c)))))
            (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {})))).map Prod.fst) =
      ((uniformList (3 * κ + 9)).bind fun s0 =>
        (uniformList (3 * κ + 9)).bind fun s1 =>
          PMF.pure (decide (s0.length = 3 * κ + 9 ∧ s1.length = 3 * κ + 9 ∧
            ∀ t : Fin (3 * κ + 9), !(s0.getD t.val false && s1.getD t.val false)))) := by
    calc _ = ((PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
          (uniformList (3 * κ + 11)).bind fun r0 =>
          (uniformList (3 * κ + 11)).bind fun r1 =>
          (uniformList (3 * κ + 9)).bind fun seed0 =>
          (uniformList (3 * κ + 9)).bind fun seed1 =>
            PMF.pure (decide (seed0.length = 3 * κ + 9 ∧ seed1.length = 3 * κ + 9 ∧
              ∀ t : Fin (3 * κ + 9), !(seed0.getD t.val false && seed1.getD t.val false)))) :=
          Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
            Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ =>
            Probability.PMF.bind_congr_on_support _ _ _ fun r0 hr0 =>
            Probability.PMF.bind_congr_on_support _ _ _ fun r1 hr1 =>
            Probability.PMF.bind_congr_on_support _ _ _ fun seed0 hs0 =>
            Probability.PMF.bind_congr_on_support _ _ _ fun seed1 hs1 =>
              hcont m0 m1 r0 r1 seed0 seed1
                (length_of_mem_support_uniformList hr0) (length_of_mem_support_uniformList hr1)
                (length_of_mem_support_uniformList hs0) (length_of_mem_support_uniformList hs1)
      _ = _ := by simp only [PMF.bind_const]
  rw [hlaw, prob_uniformList_disjoint, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
  simp

/-- Real-world success probability on `stringOTDisjointCheckTest` equals `(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointCheck_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointCheckTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) := by
  refine succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointCheckTest κ z) rfl
    (fun (_, _, r) => pure (disjointCipher (3 * κ + 9) r))
    (by dsimp only [stringOTDisjointCheckTest, stringOTDisjointCheckEnv])
    fun _ _ _ _ _ _ _ _ _ _ => ?_
  dsimp only
  uc_norm
  simp only [disjointCipher, length_maskMsg, true_and]

private theorem closeEval_stringOTDisjointExtract_inner (κ : ℕ) (m0 m1 : Bool)
    {r0 r1 seed0 seed1 : List Bool} (hr0 : r0.length = 3 * κ + 11) (hr1 : r1.length = 3 * κ + 11)
    (hs0 : seed0.length = 3 * κ + 9) (hs1 : seed1.length = 3 * κ + 9) :
    let M := 3 * κ + 9
    let c : StringOTCipher :=
      { seed0, seed1
        ct0 := maskMsg false 1 M [m0] seed0 r0
        ct1 := maskMsg true 1 M [m1] seed1 r1 }
    let sH : StringOTState :=
      { sender :=
          { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
            masks := some (r0, r1)
            sentCipher := some c } }
    (Machine.closeEval ((stringOTRealEager (fun _ => 1) κ {1}).runFrom
        (if disjointCipher M (.inr (.inl (.cipher (some c)))) then
            stringOTRecoverLoop M c (3 * κ + 11) >>= fun (g0, g1) =>
              pure (decide (g0 = m0 ∧ g1 = m1))
          else pure false)
        (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {})))).map Prod.fst =
      PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
        ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false))) := by
  intro M c sH
  by_cases hdj : ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)
  · have hdisj : disjointCipher M (.inr (.inl (.cipher (some c)))) = true := by
      simp only [disjointCipher, M, c, hs0, hs1, length_maskMsg, decide_eq_true_eq, true_and]
      intro t
      simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using hdj t
    simp only [hdisj, ↓reduceIte]
    erw [PMF.map, Machine.closeEval_runFrom_bind (M := stringOTRealEager (fun _ => 1) κ {1}),
      closeEval_real_stringOTRecoverLoop κ m0 m1 r0 r1 seed0 seed1 hdj (3 * κ + 11) (by omega),
      PMF.pure_bind]
    have hp0 := partialBit_full_eq false M m0 c r0 rfl (by omega)
    have hp1 := partialBit_full_eq true M m1 c r1 rfl (by omega)
    dsimp only [M] at hp0 hp1
    rw [show 3 * κ + 9 + 2 = 3 * κ + 11 by omega] at hp0 hp1
    rw [hp0, hp1]
    have hdj' : ∀ t : Fin (3 * κ + 9), seed0[t.val] = false ∨ seed1[t.val] = false :=
      fun t => by simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using hdj t
    uc_norm
    simp [M, hs0, hs1, hdj']
  · have hndisj : disjointCipher M (.inr (.inl (.cipher (some c)))) = false := by
      simp only [disjointCipher, M, c, hs0, hs1, length_maskMsg, decide_eq_false_iff_not, not_and]
      intro _ _ _ _
      exact hdj
    simp only [hndisj, Bool.false_eq_true, ↓reduceIte]
    uc_norm
    simp only [M, hs0, hs1, true_and]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hdj fun t => by simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using h t

/-- Real-world success probability on `stringOTDisjointExtractTest` equals
`(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointExtract_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointExtractTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) :=
  succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointExtractTest κ z) rfl
    (fun (m0, m1, r) => match r with
      | .inr (.inl (.cipher (some c))) =>
        if disjointCipher (3 * κ + 9) r then
          stringOTRecoverLoop (3 * κ + 9) c (3 * κ + 11) >>= fun (g0, g1) =>
            pure (decide (g0 = m0 ∧ g1 = m1))
        else pure false
      | _ => pure false)
    (by dsimp only [stringOTDisjointExtractTest, stringOTDisjointExtractEnv]; rfl)
    fun m0 m1 r0 r1 seed0 seed1 hr0 hr1 hs0 hs1 =>
      closeEval_stringOTDisjointExtract_inner κ m0 m1 hr0 hr1 hs0 hs1

end RealDisjointLowerBound

/-! ### 5b. Universal ideal-world `≤ 1 / 2 * q_S` bound and `0`-error impossibility (`C = {1}`) -/

section IdealDisjointLowerBound

private def otMatchGuess (m0 m1 : Bool) : Option (Bool × Bool) → Bool
  | some (g0, g1) => decide (g0 = m0 ∧ g1 = m1)
  | none => false

private def mkOT1State (msgs : OTMessages (List Bool)) (ch : Option Bool) (del ab : Bool) :
    (fotFixedLen (fun _ => 1)).State :=
  ({ msgLen := 1
     ot := { senderMsgs := some msgs, receiverChoice := ch, delivered := del, aborted := ab } } :
    FixedLenOTState)

private def withSenderMsgs (msgs : OTMessages (List Bool))
    (sF : (fotFixedLen (fun _ => 1)).State) : (fotFixedLen (fun _ => 1)).State :=
  ({ msgLen := sF.msgLen, ot := { sF.ot with senderMsgs := some msgs } } : FixedLenOTState)

private def idealNetStep (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (s : (fotFixedLen (fun _ => 1)).State) : IdealNetSpec q × (fotFixedLen (fun _ => 1)).State :=
  match q with
  | .inl (i, x) =>
    if i ∈ ({1} : Finset (Fin 2)) then
      let res := fotFixedLenInput i x s
      (.inl res.1, res.2)
    else (.inl none, s)
  | .inr bq =>
    let res := fotFixedLenBackdoor bq s
    (.inr res.1, res.2)

private lemma runWith_idealNetOracle_query_pure
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (sF : (fotFixedLen (fun _ => 1)).State) :
    ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
        (ProbOracleComp.query (spec := IdealNetSpec) q) sF =
      PMF.pure (idealNetStep q sF) := by
  rcases q with ⟨i, x⟩ | bq
  · rw [ProbOracleComp.runWith_query, idealNetOracle_inl]
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · simp [idealNetStep, hi, fotFixedLen, StateT.run, ProbComp.eval_pure]
    · simp [idealNetStep, hi]
  · rw [ProbOracleComp.runWith_query, idealNetOracle_inr]
    simp [idealNetStep, fotFixedLen, StateT.run, ProbComp.eval_pure]

private theorem runWith_idealNetOracle_query_of_selected (b : Bool)
    {msgs msgs' : OTMessages (List Bool)} (hsel : msgs.select b = msgs'.select b)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (sF : (fotFixedLen (fun _ => 1)).State)
    (hmsg : sF.ot.senderMsgs = some msgs) (hch : sF.ot.receiverChoice = some b) :
    (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
        (ProbOracleComp.query (spec := IdealNetSpec) q) sF).map
        (fun x => (x.1, withSenderMsgs msgs' x.2)) =
      ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
        (ProbOracleComp.query (spec := IdealNetSpec) q) (withSenderMsgs msgs' sF) ∧
      ∀ r s₁, (r, s₁) ∈
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            (ProbOracleComp.query (spec := IdealNetSpec) q) sF).support →
        s₁.ot.senderMsgs = some msgs ∧ s₁.ot.receiverChoice = some b := by
  have hstep :
      (idealNetStep q sF).1 = (idealNetStep q (withSenderMsgs msgs' sF)).1 ∧
      withSenderMsgs msgs' (idealNetStep q sF).2 = (idealNetStep q (withSenderMsgs msgs' sF)).2 ∧
      (idealNetStep q sF).2.ot.senderMsgs = some msgs ∧
      (idealNetStep q sF).2.ot.receiverChoice = some b := by
    rcases sF with ⟨ml, ⟨sm, rc, dl, ab⟩⟩
    dsimp only at hmsg hch
    subst sm rc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases q with ⟨i, x⟩ | bq
    · fin_cases i <;> cases x <;>
        simp [idealNetStep, fotFixedLenInput, OTState.receiverOutput, hsel, withSenderMsgs]; rfl
    · cases bq <;> cases ab <;> cases dl <;>
        simp [idealNetStep, fotFixedLenBackdoor, OTState.status, withSenderMsgs]
    · fin_cases i <;> cases x <;>
        simp [idealNetStep, fotFixedLenInput, OTState.receiverOutput, hsel, withSenderMsgs] <;>
        rfl
    · cases bq <;> cases ab <;> cases dl <;>
        simp [idealNetStep, fotFixedLenBackdoor, OTState.status, withSenderMsgs] <;> rfl
    · fin_cases i <;> cases x <;>
        simp [idealNetStep, fotFixedLenInput, OTState.receiverOutput, hsel]
    · cases bq <;> cases ab <;> cases dl <;>
        simp [idealNetStep, fotFixedLenBackdoor, OTState.status]
    · fin_cases i <;> cases x <;>
        simp [idealNetStep, fotFixedLenInput, OTState.receiverOutput, hsel]
    · cases bq <;> cases ab <;> cases dl <;>
        simp [idealNetStep, fotFixedLenBackdoor, OTState.status]
  refine ⟨?_, fun r s₁ hr => ?_⟩
  · rw [runWith_idealNetOracle_query_pure, runWith_idealNetOracle_query_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext hstep.1 hstep.2.1)
  · rw [runWith_idealNetOracle_query_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    exact ⟨hstep.2.2.1, hstep.2.2.2⟩

private theorem runWith_idealNetOracle_eq_of_selected {β : Type} (b : Bool)
    {msgs msgs' : OTMessages (List Bool)} (hsel : msgs.select b = msgs'.select b)
    (prog : ProbOracleComp IdealNetSpec β) (sF : (fotFixedLen (fun _ => 1)).State)
    (hmsg : sF.ot.senderMsgs = some msgs) (hch : sF.ot.receiverChoice = some b) :
    (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) prog sF).map
        (fun x => (x.1, withSenderMsgs msgs' x.2)) =
      ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) prog
        (withSenderMsgs msgs' sF) ∧
      ∀ x sF', (x, sF') ∈
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) prog sF).support →
        sF'.ot.senderMsgs = some msgs ∧ sF'.ot.receiverChoice = some b := by
  induction prog using OracleComp.induction generalizing sF with
  | pure a =>
    refine ⟨by simp [PMF.pure_map], fun x sF' hx => ?_⟩
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    obtain ⟨_, rfl⟩ := hx
    exact ⟨hmsg, hch⟩
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
        PMF.map_bind]
      refine ⟨Probability.PMF.bind_congr_on_support _ _ _ fun c _ => (ih c sF hmsg hch).1,
        fun x sF' hx => ?_⟩
      rw [PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨c, -, hcont⟩
      exact (ih c sF hmsg hch).2 x sF' hcont
    · rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query (spec := IdealNetSpec) q
        from rfl, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
      obtain ⟨hmap, hsup⟩ := runWith_idealNetOracle_query_of_selected b hsel q sF hmsg hch
      constructor
      · rw [← hmap, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
        exact (ih x.1 x.2 (hsup x.1 x.2 hx).1 (hsup x.1 x.2 hx).2).1
      · intro x sF' hx
        rw [PMF.mem_support_bind_iff] at hx
        rcases hx with ⟨⟨a, s₁⟩, ha, hcont⟩
        have hs := hsup a s₁ ha
        exact (ih a s₁ hs.1 hs.2).2 x sF' hcont

private theorem execMachine_noParty_swap {AdvQ AdvR α : Type}
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (b : Bool) {msgs msgs' : OTMessages (List Bool)}
    (hsel : msgs.select b = msgs'.select b)
    (prog : ProbOracleComp
      (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR) α)
    (hnp : OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p)) prog)
    (sS : (S κ {1}).State) (sF : (fotFixedLen (fun _ => 1)).State)
    (hmsg : sF.ot.senderMsgs = some msgs) (hch : sF.ot.receiverChoice = some b) :
    (Machine.closeEval
      ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom prog (sS, sF))).map
        Prod.fst =
      (Machine.closeEval
        ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom prog
          (sS, withSenderMsgs msgs' sF))).map
        Prod.fst := by
  induction prog using OracleComp.induction generalizing sS sF with
  | pure a => uc_norm
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hnp ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hnp
    rcases q with k | q
    · erw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl,
        Machine.closeEval_runFrom_sample_bind
          (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
        Machine.closeEval_runFrom_sample_bind
          (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1})]
      simp only [PMF.map_bind]
      congr 1
      funext c
      exact ih c (hcont c) sS sF hmsg hch
    · rcases q with p | qA
      · exact absurd rfl (hq p)
      · rw [show OracleComp.query (Sum.inr (Sum.inr qA)) =
            ProbOracleComp.query (spec := execSpec _ _ _ _ _) (.inr qA) from rfl]
        erw [Machine.closeEval_runFrom_query_bind
            (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
          Machine.closeEval_runFrom_query_bind
            (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1})]
        simp only [PMF.map_bind]
        erw [closeEval_execMachine_ideal_inr (fotFixedLen (fun _ => 1)) S κ {1} qA sS sF,
          closeEval_execMachine_ideal_inr (fotFixedLen (fun _ => 1)) S κ {1} qA sS
            (withSenderMsgs msgs' sF)]
        obtain ⟨hmap, hsup⟩ := runWith_idealNetOracle_eq_of_selected b hsel
          (((S κ {1}).handle qA).run sS) sF hmsg hch
        conv_rhs => rw [← hmap]
        erw [PMF.bind_map, PMF.bind_map, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
        have hs := hsup x.1 x.2 hx
        exact ih x.1.1 (hcont x.1.1) x.1.2 x.2 hs.1 hs.2

private lemma selected_pair_point_le (b s gd : Bool) (res : Option (Bool × Bool)) :
    ((PMF.uniformOfFintype Bool).bind fun u =>
      PMF.pure (gd && otMatchGuess (if b then u else s) (if b then s else u) res)) true ≤
      (1 / 2 : ℝ≥0∞) * (if gd then 1 else 0) := by
  cases gd with
  | false => simp
  | true =>
    rcases res with _ | ⟨g0, g1⟩
    · simp [otMatchGuess]
    · rw [PMF.bind_apply, tsum_bool]
      cases b <;> cases g0 <;> cases g1 <;> cases s <;>
        simp [otMatchGuess, PMF.uniformOfFintype_apply, PMF.pure_apply]

private theorem selected_pair_ratio_le_half (b : Bool)
    (μ : Bool → PMF (Bool × Option (Bool × Bool))) :
    ((PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
        (μ (if b then m1 else m0)).bind fun (gd, res) =>
          PMF.pure (gd && otMatchGuess m0 m1 res)) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
            (μ (if b then m1 else m0)).map Prod.fst) true := by
  have hswap : ∀ (f : Bool → Bool → PMF Bool),
      ((PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 => f m0 m1) =
      (PMF.uniformOfFintype Bool).bind fun s =>
        (PMF.uniformOfFintype Bool).bind fun u =>
          f (if b then u else s) (if b then s else u) := fun f => by
    cases b
    · rfl
    · rw [PMF.bind_comm]
      rfl
  rw [hswap (fun m0 m1 => (μ (if b then m1 else m0)).bind fun p =>
      PMF.pure (p.1 && otMatchGuess m0 m1 p.2)),
    hswap (fun m0 m1 => (μ (if b then m1 else m0)).map Prod.fst),
    PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s => ?_
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) ((PMF.uniformOfFintype Bool) s), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hb : ∀ a : Bool, (if b then (if b then s else a) else (if b then a else s)) = s :=
    fun _ => by cases b <;> rfl
  have hcomm : ((PMF.uniformOfFintype Bool).bind fun u =>
        (μ s).bind fun p =>
          PMF.pure (p.1 && otMatchGuess (if b then u else s) (if b then s else u) p.2)) true =
      ((μ s).bind fun p =>
        (PMF.uniformOfFintype Bool).bind fun u =>
          PMF.pure (p.1 && otMatchGuess (if b then u else s) (if b then s else u) p.2)) true := by
    congr 1
    pmf_swap
  have hL : (∑ u : Bool, (2 : ℝ≥0∞)⁻¹ * ((μ s).bind fun p =>
        PMF.pure (p.1 && otMatchGuess (if b then u else s) (if b then s else u) p.2)) true) =
      ∑' p : Bool × Option (Bool × Bool), (μ s) p * ((PMF.uniformOfFintype Bool).bind fun u =>
        PMF.pure (p.1 && otMatchGuess (if b then u else s) (if b then s else u) p.2)) true := by
    rw [← PMF.bind_apply]
    simpa only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat] using hcomm
  have hR : (1 / 2 : ℝ≥0∞) * (∑ u : Bool, (2 : ℝ≥0∞)⁻¹ * ((μ s).map Prod.fst) true) =
      ∑' p : Bool × Option (Bool × Bool), (μ s) p * ((1 / 2 : ℝ≥0∞) * (if p.1 then 1 else 0)) := by
    have hm : ((μ s).map Prod.fst) true =
        ∑' p : Bool × Option (Bool × Bool), (μ s) p * (if p.1 then 1 else 0) := by
      rw [PMF.map, PMF.bind_apply]
      refine tsum_congr fun ⟨b1, _⟩ => by cases b1 <;> simp [PMF.pure_apply]
    rw [Fintype.sum_bool, hm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => by ring
  rw [PMF.bind_apply, tsum_fintype, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hb]
  rw [hL, hR]
  exact tsum_le_tsum fun p => mul_le_mul_of_nonneg_left (selected_pair_point_le b s p.1 p.2) bot_le

private lemma idealNetOracle_preChoice_step (del ab : Bool)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (∃ (rep : IdealNetSpec q) (del' ab' : Bool), ∀ m0 m1 : Bool,
      ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
        (ProbOracleComp.query (spec := IdealNetSpec) q) (mkOT1State ⟨[m0], [m1]⟩ none del ab) =
      PMF.pure (rep, mkOT1State ⟨[m0], [m1]⟩ none del' ab')) ∨
    ∃ b : Bool, q = .inl (1, .choose b) := by
  rcases q with ⟨i, xq⟩ | bq
  · fin_cases i
    · exact Or.inl ⟨.inl none, del, ab, fun _ _ => by
        rw [runWith_idealNetOracle_query_pure]; simp [idealNetStep, mkOT1State]⟩
    · cases xq with
      | send _ => exact Or.inl ⟨.inl none, del, ab, fun _ _ => by
          rw [runWith_idealNetOracle_query_pure]
          simp [idealNetStep, fotFixedLenInput, mkOT1State]⟩
      | query => exact Or.inl ⟨.inl (if ab then some OTOutput.aborted else none), del, ab,
          fun _ _ => by
            rw [runWith_idealNetOracle_query_pure]
            cases del <;>
              simp [idealNetStep, fotFixedLenInput, OTState.receiverOutput, mkOT1State]⟩
      | choose b => exact Or.inr ⟨b, rfl⟩
  · cases bq with
    | query => exact Or.inl ⟨.inr (.status ⟨true, false, del, ab⟩), del, ab, fun _ _ => by
        rw [runWith_idealNetOracle_query_pure]
        simp [idealNetStep, fotFixedLenBackdoor, OTState.status, mkOT1State]⟩
    | deliver => exact Or.inl ⟨.inr .ack, del, ab, fun _ _ => by
        rw [runWith_idealNetOracle_query_pure]
        simp [idealNetStep, fotFixedLenBackdoor, mkOT1State]⟩
    | abort => exact Or.inl ⟨.inr .ack, del, if del then ab else true, fun _ _ => by
        rw [runWith_idealNetOracle_query_pure]
        cases del <;> simp [idealNetStep, fotFixedLenBackdoor, mkOT1State]⟩

private theorem ideal_selected_branch_ratio {AdvQ AdvR β : Type}
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (b del ab : Bool) (k : ProbOracleComp IdealNetSpec β) (gd : β → Bool)
    (cont : β → ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
      (Option (Bool × Bool)))
    (hnp : ∀ a, OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p)) (cont a))
    (sS : β → (S κ {1}).State) :
    ((PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
        (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) k
          (mkOT1State ⟨[m0], [m1]⟩ (some b) del ab)).bind fun (a, sF') =>
          (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
            (cont a) (sS a, sF'))).bind fun y =>
            PMF.pure (gd a && otMatchGuess m0 m1 y.1)) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
            (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) k
              (mkOT1State ⟨[m0], [m1]⟩ (some b) del ab)).map
              (fun x => gd x.1)) true := by
  let msgs : Bool → Bool → OTMessages (List Bool) := fun m0 m1 => ⟨[m0], [m1]⟩
  let μ (s : Bool) : PMF (Bool × Option (Bool × Bool)) :=
    (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) k
      (mkOT1State (msgs (if b then false else s) (if b then s else false)) (some b) del ab)).bind
      fun (a, sF') =>
        ((Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol
          S κ {1}).runFrom (cont a) (sS a, sF'))).map fun y => (gd a, y.1))
  have hrel (m0 m1 : Bool) :
      ((ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) k
        (mkOT1State (msgs m0 m1) (some b) del ab)).bind fun (a, sF') =>
        (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol
          S κ {1}).runFrom (cont a) (sS a, sF'))).bind fun y =>
          PMF.pure (gd a && otMatchGuess m0 m1 y.1)) =
        (μ (if b then m1 else m0)).bind (fun p => PMF.pure (p.1 && otMatchGuess m0 m1 p.2)) ∧
      (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) k
        (mkOT1State (msgs m0 m1) (some b) del ab)).map (fun x => gd x.1) =
        (μ (if b then m1 else m0)).map Prod.fst := by
    let m0' := if b then false else (if b then m1 else m0)
    let m1' := if b then (if b then m1 else m0) else false
    have hsel : (msgs m0 m1).select b = (msgs m0' m1').select b := by cases b <;> rfl
    obtain ⟨hmap, hsup⟩ := runWith_idealNetOracle_eq_of_selected b hsel k
      (mkOT1State (msgs m0 m1) (some b) del ab) rfl rfl
    have hmk : withSenderMsgs (msgs m0' m1') (mkOT1State (msgs m0 m1) (some b) del ab) =
        mkOT1State (msgs m0' m1') (some b) del ab := rfl
    rw [hmk] at hmap
    dsimp only [μ]
    constructor
    · rw [PMF.bind_bind, ← hmap, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      have hs := hsup x.1 x.2 hx
      have hsw := execMachine_noParty_swap S κ b hsel (cont x.1) (hnp x.1) (sS x.1) x.2 hs.1 hs.2
      rw [show (fun y => PMF.pure (gd x.1 && otMatchGuess m0 m1 y.1)) =
          (fun y => PMF.pure (gd x.1 && otMatchGuess m0 m1 y)) ∘ Prod.fst from rfl,
        ← PMF.bind_map, hsw, PMF.bind_map]
      simp only [PMF.bind_map]
      rfl
    · rw [PMF.map_bind, ← hmap, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      dsimp only [Function.comp_def]
      erw [PMF.map_comp]
      exact (PMF.map_const _ _).symm
  have hcongr {γ : Type} {f g : Bool → Bool → PMF γ} (h : ∀ m0 m1, f m0 m1 = g m0 m1) :
      ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind fun m1 =>
        f m0 m1) =
        ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind fun m1 =>
          g m0 m1) := by
    simp_rw [h]
  rw [hcongr fun m0 m1 => (hrel m0 m1).1, hcongr fun m0 m1 => (hrel m0 m1).2]
  exact selected_pair_ratio_le_half b μ

private theorem ideal_runWith_preChoice_ratio {AdvQ AdvR β : Type}
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (subprog : ProbOracleComp IdealNetSpec β) (gd : β → Bool)
    (cont : β → ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
      (Option (Bool × Bool)))
    (hnp : ∀ a, OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p)) (cont a))
    (hcont_pre : ∀ a (sS : (S κ {1}).State) (del ab : Bool),
      ((PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 =>
          (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
            (cont a) (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab))).bind
            fun y => PMF.pure (otMatchGuess m0 m1 y.1)) true ≤ (1 / 2 : ℝ≥0∞))
    (sS : β → (S κ {1}).State) (del ab : Bool) :
    ((PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
        (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) subprog
          (mkOT1State ⟨[m0], [m1]⟩ none del ab)).bind fun (a, sF') =>
          (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
            (cont a) (sS a, sF'))).bind fun y =>
            PMF.pure (gd a && otMatchGuess m0 m1 y.1)) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
            (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1}) subprog
              (mkOT1State ⟨[m0], [m1]⟩ none del ab)).map (fun x => gd x.1)) true := by
  induction subprog using OracleComp.induction generalizing del ab with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
    cases gd a
    · simp
    · simp only [Bool.true_and, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
      exact hcont_pre a (sS a) del ab
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with kFin | q
    · rw [show OracleComp.query (Sum.inl kFin) = ProbOracleComp.sample (ProbComp.unifFin kFin)
        from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      pmf_hoist (ProbComp.unifFin kFin).eval
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun c => ?_
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) ((ProbComp.unifFin kFin).eval c), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih c del ab) bot_le
    · have hqrw (m0 m1 : Bool) :
          ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            (OracleComp.query (Sum.inr q) >>= k) (mkOT1State ⟨[m0], [m1]⟩ none del ab) =
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            (ProbOracleComp.query (spec := IdealNetSpec) q)
            (mkOT1State ⟨[m0], [m1]⟩ none del ab)).bind fun x =>
            ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
              (k x.1) x.2 := by
        rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query (spec := IdealNetSpec) q
          from rfl, ProbOracleComp.runWith_bind]
      simp_rw [hqrw]
      rcases idealNetOracle_preChoice_step del ab q with ⟨rep, del', ab', hstep⟩ | ⟨b, rfl⟩
      · simp_rw [hstep, PMF.pure_bind]
        exact ih rep del' ab'
      · have hch (m0 m1 : Bool) :
            ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
              (ProbOracleComp.query (spec := IdealNetSpec) (.inl (1, .choose b)))
              (mkOT1State ⟨[m0], [m1]⟩ none del ab) =
            PMF.pure (.inl none, mkOT1State ⟨[m0], [m1]⟩ (some b) del ab) := by
          rw [runWith_idealNetOracle_query_pure]
          simp [idealNetStep, fotFixedLenInput, mkOT1State]
        simp_rw [hch, PMF.pure_bind]
        exact ideal_selected_branch_ratio S κ b del ab (k (.inl none)) gd cont hnp sS

private theorem ideal_noParty_preChoice_le_half {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ)
    (prog : ProbOracleComp
      (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
      (Option (Bool × Bool)))
    (hnp : OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p)) prog)
    (sS : (S κ {1}).State) (del ab : Bool) :
    ((PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
        (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
          prog (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab))).bind
          fun y => PMF.pure (otMatchGuess m0 m1 y.1)) true ≤ (1 / 2 : ℝ≥0∞) := by
  induction prog using OracleComp.induction generalizing sS del ab with
  | pure res =>
    have hconst (m0 m1 : Bool) :
        (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
          (pure res) (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab))).bind
          (fun y => PMF.pure (otMatchGuess m0 m1 y.1)) =
        PMF.pure (otMatchGuess m0 m1 res) := by uc_norm
    simp_rw [hconst]
    simpa [PMF.bind_const] using selected_pair_ratio_le_half false fun _ => PMF.pure (true, res)
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hnp ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hnp
    rcases q with kFin | q
    · have hsamp (m0 m1 : Bool) :
          Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
            (OracleComp.query (Sum.inl kFin) >>= k) (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab)) =
          (ProbComp.unifFin kFin).eval.bind fun c =>
            Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
              (k c) (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab)) := by
        erw [show OracleComp.query (Sum.inl kFin) = ProbOracleComp.sample (ProbComp.unifFin kFin)
          from rfl, Machine.closeEval_runFrom_sample_bind
            (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1})]
      simp only [hsamp, PMF.bind_bind]
      pmf_hoist (ProbComp.unifFin kFin).eval
      rw [PMF.bind_apply]
      refine (tsum_le_tsum fun c =>
        mul_le_mul_of_nonneg_left (ih c (hcont c) sS del ab) bot_le).trans_eq ?_
      rw [ENNReal.tsum_mul_right, (ProbComp.unifFin kFin).eval.tsum_coe, one_mul]
    · rcases q with p | qA
      · exact absurd rfl (hq p)
      · have hqry (m0 m1 : Bool) :
            Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
              (OracleComp.query (Sum.inr (Sum.inr qA)) >>= k)
              (sS, mkOT1State ⟨[m0], [m1]⟩ none del ab)) =
            (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
              ((S κ {1}).handle qA sS) (mkOT1State ⟨[m0], [m1]⟩ none del ab)).bind
              fun ((r, sS'), sF') =>
                Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol
                  S κ {1}).runFrom (k r) (sS', sF')) := by
          rw [show OracleComp.query (Sum.inr (Sum.inr qA)) =
              ProbOracleComp.query (spec := execSpec _ _ _ _ _) (.inr qA) from rfl]
          erw [Machine.closeEval_runFrom_query_bind
              (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
            closeEval_execMachine_ideal_inr (fotFixedLen (fun _ => 1)) S κ {1} qA sS,
            PMF.bind_map]
          rfl
        simp_rw [hqry, PMF.bind_bind]
        have hr := ideal_runWith_preChoice_ratio S κ ((S κ {1}).handle qA sS)
          (fun _ => true) (fun x => k x.1) (fun x => hcont x.1)
          (fun x sS' d' a' => ih x.1 (hcont x.1) sS' d' a') (fun x => x.2) del ab
        simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_apply, ↓reduceIte,
          mul_one, Bool.true_and] at hr
        exact hr

private noncomputable def stringOTExtractTail (κ : ℕ)
    (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
    ProbOracleComp StringOTExecSpec (Option (Bool × Bool)) :=
  match r with
  | .inr (.inl (.cipher (some c))) =>
    if disjointCipher (3 * κ + 9) r then
      (fun p => some p) <$> stringOTRecoverLoop (3 * κ + 9) c (3 * κ + 11)
    else pure none
  | _ => pure none

private lemma stringOTRecoverLoop_queries_inr (M : ℕ) (c : StringOTCipher) :
    ∀ k, OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p))
      (stringOTRecoverLoop M c k)
  | 0 => OracleComp.QueriesSatisfy.pure _
  | k + 1 =>
    (stringOTRecoverLoop_queries_inr M c k).bind fun _ =>
      (OracleComp.QueriesSatisfy.query (by rintro _ h; cases h)).bind fun _ =>
        (OracleComp.QueriesSatisfy.query (by rintro _ h; cases h)).bind fun _ =>
          (OracleComp.QueriesSatisfy.query (by rintro _ h; cases h)).bind fun _ =>
            OracleComp.QueriesSatisfy.pure _

private lemma stringOTExtractTail_queries_inr (κ : ℕ)
    (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
    OracleComp.QueriesSatisfy (fun q => ∀ p, q ≠ .inr (.inl p)) (stringOTExtractTail κ r) := by
  dsimp only [stringOTExtractTail]
  rcases r with _ | (rc | _)
  · exact OracleComp.QueriesSatisfy.pure _
  · cases rc with
    | cipher oc =>
      cases oc with
      | none => exact OracleComp.QueriesSatisfy.pure _
      | some c =>
        split_ifs
        · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
            (stringOTRecoverLoop_queries_inr (3 * κ + 9) c (3 * κ + 11))
        · exact OracleComp.QueriesSatisfy.pure _
    | ack => exact OracleComp.QueriesSatisfy.pure _
  · exact OracleComp.QueriesSatisfy.pure _

private lemma closeEval_ideal_disjointPrefix_bind (κ : ℕ)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (sS : (S κ {1}).State) {α : Type}
    (cont : Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp StringOTExecSpec α) :
    (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
        (stringOTDisjointPrefix >>= cont)
        (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)))).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 =>
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            ((S κ {1}).handle (.inr (.outer .deliverCipher)) sS)
            (mkOT1State ⟨[m0], [m1]⟩ none false false)).bind fun ((r, sS'), sF') =>
            (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol
              S κ {1}).runFrom (cont (m0, m1, r)) (sS', sF'))).map Prod.fst := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  dsimp only [stringOTDisjointPrefix]
  simp only [bind_assoc]
  erw [Machine.closeEval_runFrom_sample_bind
      (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
    ProbComp.eval_uniform, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => ?_
  erw [Machine.closeEval_runFrom_sample_bind
      (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
    ProbComp.eval_uniform, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ => ?_
  erw [Machine.closeEval_runFrom_query_bind
      (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
    closeEval_execMachine_ideal_inl_of_notMem (fotFixedLen (fun _ => 1)) S κ h0]
  simp only [fotFixedLen, StateT.run, fotFixedLenInput, ↓reduceIte, Option.isNone_none,
    ProbComp.eval_pure]
  erw [PMF.pure_map, PMF.pure_bind]
  simp only [pure_bind]
  erw [Machine.closeEval_runFrom_query_bind
      (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
    closeEval_execMachine_ideal_inr (fotFixedLen (fun _ => 1)) S κ {1}]
  erw [PMF.map_bind, PMF.bind_map]
  rfl

private lemma closeEval_ideal_disjointExtract_eq (κ : ℕ) (z : List Bool)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (sS : (S κ {1}).State) :
    (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
        (stringOTDisjointExtractEnv κ κ z)
        (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)))).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 =>
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            ((S κ {1}).handle (.inr (.outer .deliverCipher)) sS)
            (mkOT1State ⟨[m0], [m1]⟩ none false false)).bind fun ((r, sS'), sF') =>
            (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
              (stringOTExtractTail κ r) (sS', sF'))).bind
              fun y => PMF.pure (disjointCipher (3 * κ + 9) r && otMatchGuess m0 m1 y.1) := by
  have hdef : stringOTDisjointExtractEnv κ κ z =
      (stringOTDisjointPrefix >>= fun x =>
        stringOTExtractTail κ x.2.2 >>= fun res => pure (otMatchGuess x.1 x.2.1 res)) := by
    dsimp only [stringOTDisjointExtractEnv, stringOTExtractTail]
    congr 1
    funext ⟨m0, m1, r⟩
    rcases r with _ | (rc | _) <;> try rfl
    cases rc with
    | ack => rfl
    | cipher oc =>
      cases oc with
      | none => rfl
      | some c =>
        by_cases hds : disjointCipher (3 * κ + 9) (.inr (.inl (.cipher (some c)))) = true
        · simp [hds, otMatchGuess]
        · simp [hds, otMatchGuess]
  rw [hdef, closeEval_ideal_disjointPrefix_bind κ S sS]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  rcases y with ⟨⟨r, sS'⟩, sF'⟩
  dsimp only
  by_cases hds : disjointCipher (3 * κ + 9) r = true
  · rw [PMF.map]
    erw [Machine.closeEval_runFrom_bind
        (M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}),
      PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    erw [Machine.closeEval_pure, PMF.pure_bind]
    simp [hds]
  · have htail : stringOTExtractTail κ r = pure none := by
      dsimp only [stringOTExtractTail]
      rcases r with _ | (rc | _)
      · rfl
      · cases rc with
        | ack => rfl
        | cipher oc => cases oc with | none => rfl | some c => simp [hds]
      · rfl
    rw [htail, pure_bind]
    erw [Machine.closeEval_pure, PMF.pure_map, Machine.closeEval_pure, PMF.pure_bind]
    simp [hds, otMatchGuess]

private theorem ideal_disjoint_point_ratio (κ : ℕ) (z : List Bool)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (sS : (S κ {1}).State) :
    ((Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
        (stringOTDisjointExtractEnv κ κ z)
        (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)))).map Prod.fst) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
          (stringOTDisjointCheckEnv κ κ z)
          (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)))).map Prod.fst) true := by
  have hE := closeEval_ideal_disjointExtract_eq κ z S sS
  have hC : (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
        (stringOTDisjointCheckEnv κ κ z)
        (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)))).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 =>
          (ProbOracleComp.runWith (idealNetOracle (fotFixedLen (fun _ => 1)) {1})
            ((S κ {1}).handle (.inr (.outer .deliverCipher)) sS)
            (mkOT1State ⟨[m0], [m1]⟩ none false false)).map
            fun x => disjointCipher (3 * κ + 9) x.1.1 := by
    dsimp only [stringOTDisjointCheckEnv]
    rw [closeEval_ideal_disjointPrefix_bind κ S sS]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ => ?_
    rw [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    uc_norm
  rw [hE, hC]
  exact ideal_runWith_preChoice_ratio S κ ((S κ {1}).handle (.inr (.outer .deliverCipher)) sS)
    (fun x => disjointCipher (3 * κ + 9) x.1) (fun x => stringOTExtractTail κ x.1)
    (fun x => stringOTExtractTail_queries_inr κ x.1)
    (fun x sS' d' a' =>
      ideal_noParty_preChoice_le_half S κ (stringOTExtractTail κ x.1)
        (stringOTExtractTail_queries_inr κ x.1) sS' d' a')
    (fun x => x.2) false false

/-- For every ideal-world simulator `S` (`C = {1}`), its success probability on
`stringOTDisjointExtractTest` is at most half its success probability on
`stringOTDisjointCheckTest`. -/
theorem succProbability_stringOTDisjointExtract_ideal_le_half_check
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
        (stringOTDisjointExtractTest κ z) κ) : ℝ) ≤
      (1 / 2 : ℝ) *
        Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointCheckTest κ z) κ) := by
  let M := execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}
  have hinit : M.init.eval = ((S κ {1}).init).eval.bind fun sS =>
      PMF.pure (sS, ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State)) := by
    change ((corruptRouter {1} ((fotFixedLen (fun _ => 1)).toProtocol κ {1})).init >>= fun sP =>
        (S κ {1}).init >>= fun sS => pure (sS, sP)).eval = _
    erw [show (corruptRouter {1} ((fotFixedLen (fun _ => 1)).toProtocol κ {1})).init =
        pure ({ msgLen := 1 } : (fotFixedLen (fun _ => 1)).State) from rfl,
      pure_bind, ProbComp.eval_bind]
    rfl
  have henn :
      ((Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointExtractTest κ z) κ) : ℝ≥0) : ℝ≥0∞) ≤
        ((1 / 2 : ℝ≥0) * Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointCheckTest κ z) κ) : ℝ≥0) := by
    dsimp only [ucGame, stringOTDisjointExtractTest, stringOTDisjointCheckTest]
    dsimp only [M] at hinit
    rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat, (Game.succProbability_eq_iff_apply_true_eq.mp rfl).symm,
      (Game.succProbability_eq_iff_apply_true_eq.mp rfl).symm]
    have hfold (env : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :
        (exec (fotFixedLen (fun _ => 1)).toProtocol S {1} env κ z).eval =
          (S κ {1}).init.eval.bind fun sS =>
            (Machine.closeEval ((execMachine (fotFixedLen (fun _ => 1)).toProtocol S κ {1}).runFrom
              (env κ z) (sS, ({ msgLen := 1 } : FixedLenOTState)))).map Prod.fst := by
      simp only [exec, Machine.eval_run_eq_bind_closeEval]
      rw [hinit]
      erw [PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
      erw [PMF.pure_bind]
      rfl
    rw [hfold (stringOTDisjointExtractEnv κ), hfold (stringOTDisjointCheckEnv κ),
      PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun sS => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) (((S κ {1}).init).eval sS), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ideal_disjoint_point_ratio κ z S sS) bot_le
  exact_mod_cast NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp henn)

private lemma real_max_advantage_ge_third {p1 p2 a1 a2 c : ℝ}
    (hp2 : p2 ≤ 1 / 2 * p1) (ha1 : p1 - c ≤ a1) (ha2 : c - p2 ≤ a2) :
    1 / 3 * c ≤ max a1 a2 := by
  have h1 : p1 - c ≤ max a1 a2 := ha1.trans (le_max_left _ _)
  have h2 : c - p2 ≤ max a1 a2 := ha2.trans (le_max_right _ _)
  linarith

/-- Every ideal-world simulator `S` (`C = {1}`) suffers distinguishing advantage at least
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` on at least one of the two explicit tests
`stringOTDisjointCheckTest κ z` (`4` calls) or `stringOTDisjointExtractTest κ z`
(`9 * κ + 37` calls). -/
theorem exists_corruptReceiver_disjoint_advantage_ge
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) ≤
      max
        (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
          (dummyAdversary 2 _ _) S {1} (stringOTDisjointCheckEnv κ) κ z : ℝ)
        (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
          (dummyAdversary 2 _ _) S {1} (stringOTDisjointExtractEnv κ) κ z : ℝ) := by
  have hrc : (Game.succProbability (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) {1}
      (stringOTDisjointCheckEnv κ) κ z).eval : ℝ) = (3 / 4 : ℝ) ^ (3 * κ + 9) := by
    simpa [ucDummyGame, ucGame, stringOTDisjointCheckTest] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (succProbability_stringOTDisjointCheck_real κ z)
  have hre : (Game.succProbability (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) {1}
      (stringOTDisjointExtractEnv κ) κ z).eval : ℝ) = (3 / 4 : ℝ) ^ (3 * κ + 9) := by
    simpa [ucDummyGame, ucGame, stringOTDisjointExtractTest] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (succProbability_stringOTDisjointExtract_real κ z)
  have hideal :
      (Game.succProbability (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
        (stringOTDisjointExtractEnv κ) κ z).eval : ℝ) ≤
        1 / 2 * (Game.succProbability (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
          (stringOTDisjointCheckEnv κ) κ z).eval : ℝ) := by
    have hnn := succProbability_stringOTDisjointExtract_ideal_le_half_check S κ z
    dsimp only [ucGame, stringOTDisjointCheckTest, stringOTDisjointExtractTest] at hnn
    exact hnn
  dsimp only [advantage]
  have ha1 : (Game.succProbability (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
      (stringOTDisjointCheckEnv κ) κ z).eval : ℝ) - (3 / 4 : ℝ) ^ (3 * κ + 9) ≤
      Game.advantage
        (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) {1}
          (stringOTDisjointCheckEnv κ) κ z).eval
        (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
          (stringOTDisjointCheckEnv κ) κ z).eval := by
    rw [Game.coe_advantage, abs_sub_comm, hrc]
    exact le_abs_self _
  have ha2 : (3 / 4 : ℝ) ^ (3 * κ + 9) -
      (Game.succProbability (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
        (stringOTDisjointExtractEnv κ) κ z).eval : ℝ) ≤
      Game.advantage
        (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) {1}
          (stringOTDisjointExtractEnv κ) κ z).eval
        (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
          (stringOTDisjointExtractEnv κ) κ z).eval := by
    rw [Game.coe_advantage, hre]
    exact le_abs_self _
  exact real_max_advantage_ge_third hideal ha1 ha2

/-- No simulator `S` achieves dummy `Game.IndistinguishableWithin ucWithinCalls` at `C = {1}`
with error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` for call budgets `≥ 9 * κ + 37`. -/
theorem not_stringOT_corruptReceiver_indistinguishableWithin_of_lt
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (ε : ℕ → ℕ → ℝ≥0) (κ qZ : ℕ) (hq : 9 * κ + 37 ≤ qZ)
    (hlt : (ε κ qZ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (stringOTProtocol (fun _ => 1)))
        (ucGame (fotFixedLen (fun _ => 1)).toProtocol S)
        ucWithinCalls ε := by
  intro hInd
  have hadv (C : Finset (Fin 2)) (env : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (hw : ucWithinCalls κ qZ ⟨C, env, []⟩) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S C env κ [] : ℝ) ≤ ε κ qZ := by
    have h := NNReal.coe_le_coe.mpr (hInd κ qZ ⟨C, env, []⟩ hw)
    dsimp only [ucDummyGame, ucGame, advantage] at h ⊢
    exact h
  have h1 := hadv {1} (stringOTDisjointCheckEnv κ)
    ((ucWithinCalls_stringOTDisjointCheckTest κ []).mono (by omega))
  have h2 := hadv {1} (stringOTDisjointExtractEnv κ)
    ((ucWithinCalls_stringOTDisjointExtractTest κ []).mono hq)
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

/-- No polynomial `EmulatesDummyWithin` bound achieves error strictly below
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ`.
-/
theorem not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ) (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ EmulatesDummyWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        g ε := by
  rintro ⟨S, _, hadv⟩
  let envAt (e : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :
      Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
    fun κ' z => if κ' = κ then e κ' z else pure false
  have hbound {e : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)} {m : ℕ}
      (hm : m ≤ q.eval κ) (he : ∀ z, OracleComp.IsQueryBounded (e κ z) m) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S {1} e κ [] : ℝ) ≤ ε q κ := by
    have hpoly : (envAt e).PolyBounded q := fun κ' z => by
      by_cases hκ : κ' = κ
      · subst hκ
        simpa only [envAt, ↓reduceIte] using (he z).mono hm
      · simp only [envAt, hκ, ↓reduceIte]
        exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    have hbound' := NNReal.coe_le_coe.mpr (hadv {1} (envAt e) q hpoly κ [])
    dsimp only [advantage, exec] at hbound' ⊢
    have hEnvAt : envAt e κ [] = e κ [] := by simp only [envAt, ↓reduceIte]
    rw [hEnvAt] at hbound'
    exact hbound'
  have h1 := hbound (by omega : 4 ≤ q.eval κ) (ucWithinCalls_stringOTDisjointCheckTest κ)
  have h2 := hbound hq (ucWithinCalls_stringOTDisjointExtractTest κ)
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

/-- `stringOTProtocol (fun _ => 1)` cannot `RealizesWithin` `fotFixedLen (fun _ => 1)` with any
simulator polynomial `g` and error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query
polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ` (`0`-error realization is impossible when
`1 ∈ C`). -/
theorem not_stringOT_corruptReceiver_realizesWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε 1 q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ RealizesWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)) g ε := by
  intro hReal
  obtain ⟨pD, _, hdum⟩ := hReal.emulatesDummyWithin
  exact not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt pD q κ hq hlt hdum

/-- No `Computational.ConcreteEmulates` witness between `Computational.ConcreteProfile.ofCalls`
profiles allowing `C = {1}` can achieve error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)`
whenever `∀ κ', 1 ≤ qA κ'` and `9 * κ + 37 ≤ qZ`. -/
theorem not_stringOT_corruptReceiver_concreteEmulates_of_lt
    {qA qS : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop} (hC1 : corruptPred {1})
    {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} (κ qZ : ℕ) (hqA : ∀ κ', 1 ≤ qA κ') (hqZ : 9 * κ + 37 ≤ qZ)
    (hlt : (ε κ qZ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ Computational.ConcreteEmulates
        (Q := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
        (Computational.ConcreteProfile.ofCalls qA corruptPred)
        (Computational.ConcreteProfile.ofCalls qS corruptPred)
        (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol Φ ε := by
  intro hEm
  let dA : Adversary 2
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
    dummyAdversary 2 _ _
  have hDA : (Computational.ConcreteProfile.ofCalls qA corruptPred).adversary dA := fun κ' C => by
    have hdb : (dA κ' C).IsBounded 1 := by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ' C
    exact hdb.mono (hqA κ')
  obtain ⟨S, w⟩ := hEm dA hDA
  have hbound (env : _)
      (hb : (Computational.ConcreteProfile.ofCalls qA corruptPred).tester κ qZ dA {1}
        env (fun _ => pure [])) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        dA S {1} env κ [] : ℝ) ≤ ε κ qZ := by
    have h := w.bound κ qZ {1} env (fun _ => pure []) hb
    rw [Computational.sampled, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_bind] at h
    exact NNReal.coe_le_coe.mpr h
  have h1 := hbound (stringOTDisjointCheckEnv κ)
    ⟨hC1, fun z _ => (ucWithinCalls_stringOTDisjointCheckTest κ z).mono (by omega)⟩
  have h2 := hbound (stringOTDisjointExtractEnv κ)
    ⟨hC1, fun z _ => (ucWithinCalls_stringOTDisjointExtractTest κ z).mono hqZ⟩
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

end IdealDisjointLowerBound

end Cslib.Crypto.Protocols.UC
