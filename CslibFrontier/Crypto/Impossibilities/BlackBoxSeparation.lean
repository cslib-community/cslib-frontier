/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Framework
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Simon
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFailBound
import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BarakMahmoody
import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Black-Box Separations: Simon (1998) `OWF ↛ CRHF` and ROM Key-Exchange Bridge

This module instantiates the Reingold–Trevisan–Vadhan (`[ReingoldTrevisanVadhan2004]`) black-box
separation framework (`BlackBoxSeparation.Framework`) on two landmark cryptographic separations:

1. **Simon (1998) `OWF ↛ CRHF` (`[Simon1998]`)**: combining both halves proved in
   `BlackBoxSeparation.Simon` (the 1-query `Coll` attack against every `2:1`-shrinking circuit and
   the `(q_f + 3 * q_C * d + 2) / N` adaptive OWF inversion bound relative to `(f, Coll)`), we rule
   out concrete and asymptotic relativizing, semi-black-box, and single-oracle fully black-box
   reductions constructing a `2:1`-shrinking collision-resistant hash function from a one-way
   function (`not_exists_relativizing_owf_to_crhf`, `not_exists_fullyBlackBox_owf_to_crhf`,
   `not_exists_relativizing_owf_to_crhf_asymptotic`,
   `not_exists_fullyBlackBox_owf_to_crhf_asymptotic`).
2. **Random-Oracle Key-Exchange Bridge (`[ImpagliazzoRudich1989]`, `[BarakMahmoody2009]`)**: we
   instantiate `HeavyQuerySpec` directly on top of
   `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement` without duplicating any definitions from
   `RandomOracle/`, and instantiate the RTV framework using `barakMahmoody_seminormal_attack` and
   `rom_owf_secure_of_simon` to rule out relativizing and fully black-box reductions from a
   random-oracle OWF to seminormal key agreement
   (`not_exists_relativizing_owf_to_seminormal_ke_rom`).
3. **Checked Negative Attack & Non-Vacuity Witnesses**: concrete witnesses verify that constant
   functions are inverted with `Game.succProbability = 1` (`constOWF_broken_succProbability_one`),
   concrete `0`-query and `1`-query `2:1`-shrinking hashes `Fin 4 → Fin 2` are broken in 1 `Coll`
   query (`modTwoCircuit_broken_half`, `oracleModTwoCircuit_broken_half`), a concrete 2-turn
   seminormal ROM key-agreement inhabitant (`publicTranscriptFiniteSeminormalROMKA`) is broken in
   `0` queries in `romKeyRecoveryGame` with `Game.succProbability = 1`
   (`publicTranscriptROMKA_broken_zero_queries`), and concrete parameter regimes satisfy every
   separation theorem non-vacuously.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.simonOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonCRHFPrimitive`: concrete RTV primitives relative to
  `(f, Coll)`.
* `Cslib.Crypto.BlackBoxSeparation.SimonOracle`,
  `Cslib.Crypto.BlackBoxSeparation.simonOracleDist`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticCRHFPrimitive`: asymptotic RTV primitives at
  `N n = 2 ^ n`, `M_out n = 2 ^ n * 2 ^ n`.
* `Cslib.Crypto.BlackBoxSeparation.romKeyAgreementToHeavyQuerySpec`,
  `Cslib.Crypto.BlackBoxSeparation.FiniteSeminormalROMKA`,
  `Cslib.Crypto.BlackBoxSeparation.romKeyRecoveryGame`,
  `Cslib.Crypto.BlackBoxSeparation.romOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.romSeminormalKEPrimitive`: bridge instantiating `HeavyQuerySpec`
  and `OraclePrimitive` directly on `ROMKeyAgreement`.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf`: concrete Simon (1998)
  `OWF ↛ CRHF` separation theorems (for unkeyed deterministic `f`-oracle circuits).
* `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf_asymptotic`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_semiBlackBox_owf_to_crhf_asymptotic`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf_asymptotic`: asymptotic
  (`Negligible` / `PolynomiallyBounded`) Simon (1998) `OWF ↛ CRHF` separation theorems.
* `Cslib.Crypto.BlackBoxSeparation.romKeyAgreement_adaptiveQueryLearner_expected_queries_le`,
  `Cslib.Crypto.BlackBoxSeparation.coe_succProbability_romKeyRecoveryGame`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_seminormal_ke_rom`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_seminormal_ke_rom`: ROM
  key-exchange heavy-query bridge and RTV separation theorems.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings texts were not
locally inspected and no paper-internal numbering is claimed:

* [D. R. Simon, *Finding Collisions on a One-Way Street: Can Secure Hash Functions Be Based on
  General Assumptions?*][Simon1998], EUROCRYPT '98, LNCS 1403, 334–345.
* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1–20.
* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.KeyExchange.RandomOracle
open scoped NNReal ENNReal

/-! ### Part 1: Simon (1998) `OWF ↛ CRHF` RTV Separation Instantiation -/

/-- Concrete one-way function primitive relative to Simon's oracle `(f, Coll)` at parameter `N`:
the canonical implementation `()` is the length-doubling oracle function `f : Fin N → Fin (N * N)`
itself, and an adversary is `W`-admissible when its total `simonWeight` is at most `W`. -/
@[expose] noncomputable def simonOWFPrimitive (N : ℕ) [NeZero N] :
    OraclePrimitive (Fin N → Fin (N * N)) :=
  OraclePrimitive.oneSided Unit
    (Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    ℕ
    (fun _ _ => True)
    (fun W A => ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W)
    (fun f _ A => simonInversionGameFor f A)

/-- Concrete `2:1`-shrinking CRHF primitive relative to Simon's oracle `(f, Coll)` at parameter `N`
and circuit depth cap `d_max`: valid implementations are deterministic `f`-oracle circuits
`C : Fin D → Fin R` with `2 * R ≤ D` and `C.depth ≤ d_max`. -/
@[expose] noncomputable def simonCRHFPrimitive (N d_max : ℕ) :
    OraclePrimitive (Fin N → Fin (N * N)) :=
  OraclePrimitive.oneSided (OracleCircuit N (N * N))
    ((C : OracleCircuit N (N * N)) →
      ProbOracleComp (SimonSpec N (N * N)) (Fin C.domSize × Fin C.domSize))
    ℕ
    (fun _ C => 2 * C.codSize ≤ C.domSize ∧ C.depth ≤ d_max)
    (fun W A => ∀ C, C.depth ≤ d_max →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A C) W)
    (fun f C A => simonCollisionGame f C (A C))

/-- **Simon (1998) Concrete Relativizing Separation (`OWF ↛ CRHF`)**: in the oracle-distribution
world `PMF (Fin N → Fin (N * N))` relative to `(f, Coll)`, no relativizing reduction constructs a
`d_max`-depth unkeyed deterministic `f`-oracle `2:1`-shrinking CRHF circuit (querying `f` only, not
`Coll`) from an OWF whenever `loss (3 * d_max) ((mapBudget (3 * d_max) + 2) / N) < 1 / 2`. -/
theorem not_exists_relativizing_owf_to_crhf (N d_max : ℕ) [NeZero N]
    (mapBudget : ℕ → ℕ) (loss : ℕ → ℝ≥0 → ℝ≥0)
    (hlt : loss (3 * d_max) (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) < 1 / 2) :
    ¬ RelativizingReduction (simonOWFPrimitive N).avg (simonCRHFPrimitive N d_max).avg
        mapBudget loss := by
  let μ : PMF (Fin N → Fin (N * N)) := PMF.uniformOfFintype (Fin N → Fin (N * N))
  refine not_relativizingReduction_of_separating_oracle μ (3 * d_max)
    (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) (1 / 2 : ℝ≥0) ()
    (fun _ _ => trivial) ?_ ?_ hlt
  · intro A hA
    exact (OraclePrimitive.avg_oneSided_advantage μ () A).trans_le
      (simon_owf_secure_of_weight A hA)
  · intro C hC
    obtain ⟨f₀, hf₀⟩ := μ.support_nonempty
    obtain ⟨hshrink, hdepth⟩ := hC f₀ hf₀
    refine ⟨fun C' => simonCollBreaker C', fun C' hC' =>
      (weight_bounded_simonCollBreaker C').mono (Nat.mul_le_mul_left 3 hC'), ?_⟩
    have hEq : (simonCRHFPrimitive N d_max).avg.advantage μ C (fun C' => simonCollBreaker C') =
        (simonAvgCollisionGame N (N * N) C (simonCollBreaker C)).succProbability :=
      OraclePrimitive.avg_oneSided_advantage μ C (fun C' => simonCollBreaker C')
    rw [hEq]
    exact simon_coll_breaks_crhf_avg N (N * N) C hshrink

/-- **Simon (1998) Concrete Fully Black-Box Separation (`OWF ↛ CRHF`)**: no single-oracle affine
fully black-box reduction constructs a `d_max`-depth unkeyed deterministic `f`-oracle
`2:1`-shrinking CRHF circuit (querying `f` only, not `Coll`) from an OWF whenever
`c (3 * d_max) * ((mapBudget (3 * d_max) + 2) / N) + err (3 * d_max) < 1 / 2`. -/
theorem not_exists_fullyBlackBox_owf_to_crhf (N d_max : ℕ) [NeZero N]
    (mapBudget : ℕ → ℕ) (c err : ℕ → ℝ≥0)
    (hlt : c (3 * d_max) * (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) +
      err (3 * d_max) < 1 / 2) :
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive N) (simonCRHFPrimitive N d_max)
        mapBudget (fun b x => c b * x + err b)) :=
  fun ⟨R⟩ => not_exists_relativizing_owf_to_crhf N d_max mapBudget
    (fun b x => c b * x + err b) hlt
    (R.toAvgOfOneSided (fun _ _ _ => rfl) (fun _ _ _ => rfl)).toRelativizing

/-! ### Asymptotic Simon (1998) `OWF ↛ CRHF` Separation -/

/-- Family of oracle worlds at security parameter `n`: random length-doubling functions
`f : Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)`. -/
abbrev SimonOracle (n : ℕ) : Type := Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)

/-- Uniform distribution on `SimonOracle n` at each security parameter `n`. -/
noncomputable abbrev simonOracleDist (n : ℕ) : PMF (SimonOracle n) :=
  PMF.uniformOfFintype (SimonOracle n)

/-- Asymptotic OWF primitive relative to Simon's `(f, Coll)` oracle at `N n = 2 ^ n`: admissible
adversary families have polynomially bounded `simonWeight`. -/
@[expose] noncomputable def simonAsymptoticOWFPrimitive :
    AsymptoticOraclePrimitive SimonOracle :=
  AsymptoticOraclePrimitive.oneSided Unit
    ((n : ℕ) → Fin (2 ^ n * 2 ^ n) →
      ProbOracleComp (SimonSpec (2 ^ n) (2 ^ n * 2 ^ n)) (Fin (2 ^ n)))
    (fun _ _ => True)
    (fun A => ∃ W : ℕ → ℕ, PolynomiallyBounded W ∧
      ∀ n y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A n y) (W n))
    (fun w _ A n => simonInversionGameFor (w n) (A n))

/-- Asymptotic `2:1`-shrinking CRHF primitive relative to Simon's `(f, Coll)` oracle at
`N n = 2 ^ n`: valid implementations are arbitrary polynomial-depth `2:1`-shrinking oracle circuit
families `C n : Fin D_n → Fin R_n`, and admissible adversaries have polynomially bounded
`simonWeight` on every polynomial-depth circuit family. -/
@[expose] noncomputable def simonAsymptoticCRHFPrimitive :
    AsymptoticOraclePrimitive SimonOracle :=
  AsymptoticOraclePrimitive.oneSided
    ((n : ℕ) → OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n))
    ((n : ℕ) → (C : OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n)) →
      ProbOracleComp (SimonSpec (2 ^ n) (2 ^ n * 2 ^ n)) (Fin C.domSize × Fin C.domSize))
    (fun _ C => (∀ n, 2 * (C n).codSize ≤ (C n).domSize) ∧
      PolynomiallyBounded (fun n => (C n).depth))
    (fun A => ∀ D : ℕ → ℕ, PolynomiallyBounded D →
      ∃ W : ℕ → ℕ, PolynomiallyBounded W ∧
        ∀ n (C : OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n)), C.depth ≤ D n →
          OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A n C) (W n))
    (fun w C A n => simonCollisionGame (w n) (C n) (A n (C n)))

/-- Relative to `simonOracleDist`, the canonical OWF `()` is asymptotically secure against all
polynomially `simonWeight`-bounded adversaries. -/
theorem simonAsymptoticOWF_secure :
    simonAsymptoticOWFPrimitive.avg.Secure simonOracleDist () := by
  intro A ⟨W, hWpoly, hWbound⟩
  have hpoly2 : PolynomiallyBounded (fun n => W n + 2) := hWpoly.add (.const 2)
  refine negligible_of_le (Cslib.PolynomiallyBounded.negligible_div_two_pow hpoly2) fun n => ?_
  have hgame : simonAsymptoticOWFPrimitive.avg.game1 simonOracleDist () A n =
      simonInversionGame (2 ^ n) (2 ^ n * 2 ^ n) (A n) := by
    change (simonOracleDist n).bind (fun O =>
        simonInversionGameFor (AsymptoticOraclePrimitive.patchOracle simonOracleDist n O n) (A n)) =
      _
    simp only [AsymptoticOraclePrimitive.patchOracle_self]
    rfl
  have hgame2 : simonAsymptoticOWFPrimitive.avg.game2 simonOracleDist () A n = PMF.pure false := by
    change (simonOracleDist n).bind (fun _ => PMF.pure false) = _
    exact PMF.bind_const _ _
  rw [hgame, hgame2, Game.advantage_pure_false]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using simon_owf_secure_of_weight (A n) (hWbound n)

/-- Relative to `simonOracleDist`, every valid polynomial-depth `2:1`-shrinking CRHF family is
asymptotically broken by the 1-query `Coll` breaker `simonCollBreaker`. -/
theorem simonAsymptoticCRHF_broken
    (C : (n : ℕ) → OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n))
    (hC : simonAsymptoticCRHFPrimitive.avg.Valid simonOracleDist C) :
    simonAsymptoticCRHFPrimitive.avg.Broken simonOracleDist C := by
  let w0 : (n : ℕ) → SimonOracle n := fun n => Classical.choose (simonOracleDist n).support_nonempty
  have hw0 : ∀ n, w0 n ∈ (simonOracleDist n).support := fun n =>
    Classical.choose_spec (simonOracleDist n).support_nonempty
  obtain ⟨hshrink, _⟩ := hC w0 hw0
  refine AsymptoticOraclePrimitive.broken_of_const_le (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (fun _ C' => simonCollBreaker C') ?_ fun n => ?_
  · intro D hD
    refine ⟨fun n => 3 * D n, (PolynomiallyBounded.const 3).mul hD, fun n C' hCd =>
      (weight_bounded_simonCollBreaker C').mono (Nat.mul_le_mul_left 3 hCd)⟩
  · have hgame : simonAsymptoticCRHFPrimitive.avg.game1 simonOracleDist C
        (fun _ C' => simonCollBreaker C') n =
        simonAvgCollisionGame (2 ^ n) (2 ^ n * 2 ^ n) (C n) (simonCollBreaker (C n)) := by
      change (simonOracleDist n).bind (fun O =>
          simonCollisionGame (AsymptoticOraclePrimitive.patchOracle simonOracleDist n O n) (C n)
            (simonCollBreaker (C n))) = _
      simp only [AsymptoticOraclePrimitive.patchOracle_self]
      rfl
    have hgame2 : simonAsymptoticCRHFPrimitive.avg.game2 simonOracleDist C
        (fun _ C' => simonCollBreaker C') n = PMF.pure false := by
      change (simonOracleDist n).bind (fun _ => PMF.pure false) = _
      exact PMF.bind_const _ _
    rw [hgame, hgame2, Game.advantage_pure_false]
    exact simon_coll_breaks_crhf_avg (2 ^ n) (2 ^ n * 2 ^ n) (C n) (hshrink n)

/-- **Simon (1998) Asymptotic Relativizing Separation (`OWF ↛ CRHF`)**: in the oracle-distribution
world `PMF (SimonOracle n)` relative to `(f, Coll)`, there exists no asymptotic relativizing
reduction constructing an unkeyed deterministic `f`-oracle `2:1`-shrinking CRHF circuit family
(querying `f` only, not `Coll`) from a one-way function. -/
theorem not_exists_relativizing_owf_to_crhf_asymptotic :
    ¬ AsymptoticRelativizingReduction simonAsymptoticOWFPrimitive.avg
        simonAsymptoticCRHFPrimitive.avg :=
  not_asymptoticRelativizingReduction_of_separating_oracle simonOracleDist ()
    (fun _ _ => trivial) simonAsymptoticOWF_secure simonAsymptoticCRHF_broken

/-- **Simon (1998) Asymptotic Semi-Black-Box Separation (`OWF ↛ CRHF`)**: in the
oracle-distribution world `PMF (SimonOracle n)` relative to `(f, Coll)`, no asymptotic
semi-black-box reduction constructs an unkeyed deterministic `f`-oracle `2:1`-shrinking CRHF
circuit family (querying `f` only, not `Coll`) from a one-way function. -/
theorem not_exists_semiBlackBox_owf_to_crhf_asymptotic :
    ¬ Nonempty (AsymptoticSemiBlackBoxReduction simonAsymptoticOWFPrimitive.avg
        simonAsymptoticCRHFPrimitive.avg) :=
  fun ⟨R⟩ => not_exists_relativizing_owf_to_crhf_asymptotic R.toRelativizing

/-- **Simon (1998) Asymptotic Fully Black-Box Separation (`OWF ↛ CRHF`)**: no single-oracle
asymptotic fully black-box reduction with affine/polynomial advantage loss (`loss n * adv_P + err n`
for polynomially bounded `loss` and negligible `err`) constructs an unkeyed deterministic
`f`-oracle `2:1`-shrinking CRHF circuit family (querying `f` only, not `Coll`) from a one-way
function. -/
theorem not_exists_fullyBlackBox_owf_to_crhf_asymptotic :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction simonAsymptoticOWFPrimitive
        simonAsymptoticCRHFPrimitive) :=
  not_asymptoticFullyBlackBoxReduction_of_separating_distribution
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) simonOracleDist ()
    (fun _ _ => trivial) simonAsymptoticOWF_secure simonAsymptoticCRHF_broken

/-! ### Part 2: Reusable Bridge to `ROMKeyAgreement` (`OWF ↛ KeyExchange` in the ROM) -/

/-- Instantiate the generic `HeavyQuerySpec` template directly on an existing `ROMKeyAgreement`
protocol `P` without duplicating any definitions from `KeyExchange/RandomOracle/`. -/
@[expose] noncomputable def romKeyAgreementToHeavyQuerySpec
    {Query Digest Msg Key : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] [Fintype Msg]
    (P : ROMKeyAgreement Query Digest Msg Key) [Fintype P.StateA] [Fintype P.StateB] :
    HeavyQuerySpec Query Digest
      ((Query → Digest) × (Fin P.rounds → Msg) ×
        P.PartyRun false P.rounds le_rfl × P.PartyRun true P.rounds le_rfl) where
  rounds := P.rounds
  View r := Fin (r.val + 1) → Msg
  oracle x := match x with | (H, _, _, _) => H
  view r x := match x with | (_, T, _, _) => ROMKeyAgreement.truncateTranscript r.isLt T
  view_mono r₁ r₂ hle x₁ x₂ hEq := by
    rcases x₁ with ⟨_, T₁, _, _⟩
    rcases x₂ with ⟨_, T₂, _, _⟩
    funext i
    have hi := congrFun hEq ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hle 1)⟩
    simpa only [ROMKeyAgreement.truncateTranscript] using hi
  targetQueries x := match x with | (_, _, vA, vB) => vA.queries ∪ vB.queries
  totalBudget := P.totalBudget
  card_targetQueries_le x := match x with | (_, _, vA, vB) => P.card_union_queries_le vA vB
  law := P.fullPrefixLaw P.rounds le_rfl

/-- Applying `HeavyQuerySpec.adaptiveQueryLearner_expected_queries_le` to any `ROMKeyAgreement`
recovers the `P.totalBudget / δ` expected-query bound directly from the reusable template. -/
theorem romKeyAgreement_adaptiveQueryLearner_expected_queries_le
    {Query Digest Msg Key : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] [Fintype Msg]
    (P : ROMKeyAgreement Query Digest Msg Key) [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let S := romKeyAgreementToHeavyQuerySpec P
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        P.PartyRun false P.rounds le_rfl × P.PartyRun true P.rounds le_rfl,
      (P.fullPrefixLaw P.rounds le_rfl x).toReal *
        ((cacheDom (S.adaptiveQueryLearner δ x)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ :=
  (romKeyAgreementToHeavyQuerySpec P).adaptiveQueryLearner_expected_queries_le δ hδ

/-- A finite seminormal ROM key-agreement protocol over oracle `Fin N → Fin (N * N)` with honest
query budget at most `q_honest` (and positive) and key-agreement probability at least `α`. -/
structure FiniteSeminormalROMKA (N : ℕ) [NeZero N] (Msg Key : Type) [DecidableEq Key]
    (q_honest : ℕ) (α : ℝ≥0) where
  /-- Underlying interactive ROM key-agreement protocol. -/
  protocol : ROMKeyAgreement (Fin N) (Fin (N * N)) Msg Key
  /-- Finiteness of Alice's local state space. -/
  fintypeA : Fintype protocol.StateA
  /-- Decidable equality on Alice's local state space. -/
  decEqA : DecidableEq protocol.StateA
  /-- Finiteness of Bob's local state space. -/
  fintypeB : Fintype protocol.StateB
  /-- Every turn makes at most one oracle query (`IsSeminormal`). -/
  isSeminormal : protocol.IsSeminormal
  /-- The protocol makes at least one honest oracle query. -/
  budget_pos : 0 < protocol.totalBudget
  /-- Total honest query budget is at most `q_honest`. -/
  budget_le : protocol.totalBudget ≤ q_honest
  /-- Honest agreement probability is at least `α`. -/
  agree_ge : (α : ℝ) ≤ protocol.agreementProb

/-- Key-recovery game for a finite seminormal ROM key-agreement protocol `K` against a
transcript-observing cache-producing eavesdropper `eve`: draws an execution from `fullPrefixLaw`,
runs `eve T` against the oracle to produce a cache `E'`, and accepts with probability
`alicePosteriorKeyProb K.protocol E' T k_B`. -/
@[expose] noncomputable def romKeyRecoveryGame {N q_honest : ℕ} {Msg Key : Type}
    [NeZero N] [DecidableEq Msg] [DecidableEq Key] {α : ℝ≥0}
    (K : FiniteSeminormalROMKA N Msg Key q_honest α)
    (eve : (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N)))) : Game :=
  letI := K.fintypeA
  letI := K.decEqA
  letI := K.fintypeB
  (K.protocol.fullPrefixLaw K.protocol.rounds le_rfl).bind fun x =>
    match x with
    | (H, T, _, vB) =>
      ((ProbComp.eval ((eve T).runLog fun q => pure (H q))).map Prod.fst).bind fun E' =>
        let kB := K.protocol.bobKey vB.lastState (List.ofFn T)
        let p := K.protocol.alicePosteriorKeyProb E' T kB
        PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else 1 - ENNReal.ofReal p) (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr
            (K.protocol.alicePosteriorKeyProb_bounds E' T kB).2))

/-- Exact real-valued expansion of `Game.succProbability (romKeyRecoveryGame K eve)` as an
expectation over `fullPrefixLaw` and the eavesdropper's output cache distribution. -/
theorem coe_succProbability_romKeyRecoveryGame {N q_honest : ℕ} {Msg Key : Type}
    [NeZero N] [Fintype Msg] [DecidableEq Msg] [DecidableEq Key] {α : ℝ≥0}
    (K : FiniteSeminormalROMKA N Msg Key q_honest α)
    (eve : (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N)))) :
    letI := K.fintypeA
    letI := K.decEqA
    letI := K.fintypeB
    (Game.succProbability (romKeyRecoveryGame K eve) : ℝ) =
      ∑ x : (Fin N → Fin (N * N)) × (Fin K.protocol.rounds → Msg) ×
          K.protocol.PartyRun false K.protocol.rounds le_rfl ×
          K.protocol.PartyRun true K.protocol.rounds le_rfl,
        match x with
        | (H, T, _, vB) =>
          (K.protocol.fullPrefixLaw K.protocol.rounds le_rfl x).toReal *
            ∑ E' : ROCache (Fin N) (Fin (N * N)),
              (((ProbComp.eval ((eve T).runLog fun q => pure (H q))).map Prod.fst) E').toReal *
                K.protocol.alicePosteriorKeyProb E' T
                  (K.protocol.bobKey vB.lastState (List.ofFn T)) := by
  let _ := K.fintypeA
  let _ := K.decEqA
  let _ := K.fintypeB
  rw [Game.coe_succProbability, romKeyRecoveryGame, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨H, T, vA, vB⟩
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun E' _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  congr 1
  refine Finset.sum_congr rfl fun E' _ => ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [PMF.ofFintype_apply]
  simp only [↓reduceIte]
  exact ENNReal.toReal_ofReal (K.protocol.alicePosteriorKeyProb_bounds E' T _).1

/-- Plain random-oracle OWF primitive on `f : Fin N → Fin (N * N)` (no `Coll` queries allowed),
viewed over the canonical uniform random-oracle world `Unit`. -/
@[expose] noncomputable def romOWFPrimitive (N : ℕ) [NeZero N] : OraclePrimitive Unit :=
  OraclePrimitive.oneSided Unit
    (Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    ℕ
    (fun _ _ => True)
    (fun q A => ∀ y, IsSimonQueryBounded q 0 0 (A y))
    (fun _ _ A => simonInversionGame N (N * N) A)

/-- Seminormal ROM key-agreement primitive over oracle `Fin N → Fin (N * N)` with honest budget at
most `q_honest` and agreement at least `α`, viewed over the canonical random-oracle world `Unit`. -/
@[expose] noncomputable def romSeminormalKEPrimitive (N : ℕ) [NeZero N]
    (Msg Key : Type) [DecidableEq Msg] [DecidableEq Key]
    (q_honest : ℕ) (α : ℝ≥0) : OraclePrimitive Unit :=
  OraclePrimitive.oneSided (FiniteSeminormalROMKA N Msg Key q_honest α)
    ((K : FiniteSeminormalROMKA N Msg Key q_honest α) →
      (Fin K.protocol.rounds → Msg) →
      ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N))))
    ℕ
    (fun _ _ => True)
    (fun Q eve => ∀ K T, (eve K T).IsQueryBounded Q)
    (fun _ K eve => romKeyRecoveryGame K (eve K))

/-- **Random-Oracle RTV Separation Bridge (`OWF ↛ Seminormal Key Exchange`)**: combining
`rom_owf_secure_of_simon` with `ROMKeyAgreement.barakMahmoody_seminormal_attack` inside the RTV
framework rules out any relativizing reduction from a random-oracle OWF to `α`-agreeing seminormal
key agreement of honest budget `≤ q_honest` whenever
`loss Q_max ((mapBudget Q_max + 2) / N) < α - ε` at `Q_max = ⌈48 * q_honest ^ 2 / ε ^ 2⌉`. -/
theorem not_exists_relativizing_owf_to_seminormal_ke_rom (N q_honest : ℕ) [NeZero N]
    (Msg Key : Type) [Finite Msg] [DecidableEq Msg] [DecidableEq Key]
    (α ε : ℝ≥0) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (mapBudget : ℕ → ℕ) (loss : ℕ → ℝ≥0 → ℝ≥0)
    (hlt : loss (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2))
        (((mapBudget (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2)) + 2 : ℕ) : ℝ≥0) /
          (N : ℝ≥0)) < α - ε) :
    ¬ RelativizingReduction (romOWFPrimitive N)
        (romSeminormalKEPrimitive N Msg Key q_honest α) mapBudget loss := by
  let _ := Fintype.ofFinite Msg
  let Q_max := Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2)
  refine not_relativizingReduction_of_separating_oracle () Q_max
    (((mapBudget Q_max + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) (α - ε) () trivial ?_ ?_ hlt
  · intro A hA
    exact (OraclePrimitive.oneSided_advantage () () A).trans_le
      (rom_owf_secure_of_simon A hA)
  · intro K _
    let eve : (K' : FiniteSeminormalROMKA N Msg Key q_honest α) →
        (Fin K'.protocol.rounds → Msg) →
        ProbOracleComp (ROSpec (Fin N) (Fin (N * N))) (ROCache (Fin N) (Fin (N * N))) :=
      fun K' T =>
        letI := K'.fintypeA
        letI := K'.fintypeB
        let δ := (ε : ℝ) / (12 * (K'.protocol.totalBudget : ℝ))
        K'.protocol.bmTruncatedOracleComp δ T (Nat.ceil (48 * (K'.protocol.totalBudget : ℝ) ^ 2 /
          (ε : ℝ) ^ 2))
    have hadm : (romSeminormalKEPrimitive N Msg Key q_honest α).Admissible Q_max eve := by
      intro K' T
      let _ := K'.fintypeA
      let _ := K'.fintypeB
      have hQle : Nat.ceil (48 * (K'.protocol.totalBudget : ℝ) ^ 2 / (ε : ℝ) ^ 2) ≤ Q_max := by
        refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
        have hb : (K'.protocol.totalBudget : ℝ) ≤ (q_honest : ℝ) := Nat.cast_le.mpr K'.budget_le
        nlinarith [Nat.cast_nonneg (α := ℝ) K'.protocol.totalBudget]
      exact (K'.protocol.bmTruncatedOracleComp_isQueryBounded _ T _).mono hQle
    refine ⟨eve, hadm, ?_⟩
    have hEq : (romSeminormalKEPrimitive N Msg Key q_honest α).advantage () K eve =
        Game.succProbability (romKeyRecoveryGame K (eve K)) :=
      OraclePrimitive.oneSided_advantage () K eve
    have hrec := coe_succProbability_romKeyRecoveryGame K (eve K)
    rw [hEq, ← NNReal.coe_le_coe, hrec]
    let _ := K.fintypeA
    let _ := K.decEqA
    let _ := K.fintypeB
    have hbm := (K.protocol.barakMahmoody_seminormal_attack K.isSeminormal K.budget_pos
      (ε : ℝ) (NNReal.coe_pos.mpr hε0) (NNReal.coe_le_coe.mpr hε1)).2
    have hle : ε ≤ α := le_of_lt (tsub_pos_iff_lt.mp (lt_of_le_of_lt zero_le hlt))
    rw [NNReal.coe_sub hle]
    linarith [K.agree_ge, hbm]

/-- **Random-Oracle Fully Black-Box Separation Bridge (`OWF ↛ Seminormal Key Exchange`)**:
immediate RTV corollary ruling out fully black-box reductions. -/
theorem not_exists_fullyBlackBox_owf_to_seminormal_ke_rom (N q_honest : ℕ) [NeZero N]
    (Msg Key : Type) [Finite Msg] [DecidableEq Msg] [DecidableEq Key]
    (α ε : ℝ≥0) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (mapBudget : ℕ → ℕ) (loss : ℕ → ℝ≥0 → ℝ≥0)
    (hlt : loss (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2))
        (((mapBudget (Nat.ceil (48 * (q_honest : ℝ) ^ 2 / (ε : ℝ) ^ 2)) + 2 : ℕ) : ℝ≥0) /
          (N : ℝ≥0)) < α - ε) :
    ¬ Nonempty (FullyBlackBoxReduction (romOWFPrimitive N)
        (romSeminormalKEPrimitive N Msg Key q_honest α) mapBudget loss) :=
  fun ⟨R⟩ => not_exists_relativizing_owf_to_seminormal_ke_rom N q_honest Msg Key α ε hε0 hε1
    mapBudget loss hlt R.toRelativizing

/-! ### Part 3: Checked Negative Attack Witnesses and Non-Vacuity Witnesses -/

/-- **Negative OWF Attack Witness**: the constant function `f x = 0` is inverted in `0` queries by
the constant inverter `fun _ => pure 0` with `Game.succProbability = 1`. -/
theorem constOWF_broken_succProbability_one (N M_out : ℕ) [NeZero N] [NeZero M_out] :
    Game.succProbability
        (simonInversionGameFor (fun _ : Fin N => (0 : Fin M_out)) (fun _ => pure 0)) = 1 := by
  have hpure : simonInversionGameFor (fun _ : Fin N => (0 : Fin M_out)) (fun _ => pure 0) =
      PMF.pure true := by
    simp only [simonInversionGameFor, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_pure, ProbComp.eval_pure, decide_true, PMF.bind_const]
  rw [hpure, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Concrete `0`-query `2:1`-shrinking hash circuit `Fin 4 → Fin 2` mapping `x ↦ x mod 2`. -/
@[expose] def modTwoCircuit : OracleCircuit 4 16 where
  domSize := 4
  domPos := by decide
  codSize := 2
  depth := 0
  eval x := pure ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
  queryBounded _ := OracleComp.IsCostBounded.pure _ 0

/-- **Negative CRHF Attack Witness**: the concrete `2:1`-shrinking hash `modTwoCircuit` is broken in
1 `Coll` query with exact `Game.succProbability = 1 / 2`. -/
theorem modTwoCircuit_broken_half (f : Fin 4 → Fin 16) :
    Game.succProbability (simonCollisionGame f modTwoCircuit (simonCollBreaker modTwoCircuit)) =
      1 / 2 := by
  rw [← NNReal.coe_inj, Game.coe_succProbability, simon_coll_exact_prob]
  have him : (Finset.univ.image (modTwoCircuit.evalAt f)).card = 2 := by
    have hEq : Finset.univ.image (modTwoCircuit.evalAt f) = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨y.val, lt_trans y.isLt (by decide)⟩, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [him]
  norm_num [modTwoCircuit]

/-- Concrete `1`-query `2:1`-shrinking hash circuit `Fin 4 → Fin 2` mapping `x ↦ f(x) mod 2`. -/
@[expose] def oracleModTwoCircuit : OracleCircuit 4 16 where
  domSize := 4
  domPos := by decide
  codSize := 2
  depth := 1
  eval x := do
    let y ← OracleComp.query x
    pure ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩
  queryBounded _ := OracleComp.IsCostBounded.liftBind _ _ 0 fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- **Negative `1`-Query CRHF Attack Witness**: the oracle-dependent `2:1`-shrinking circuit
`oracleModTwoCircuit` (depth `1`) is broken in 1 `Coll` query with `Game.succProbability ≥ 1 / 2`.
-/
theorem oracleModTwoCircuit_broken_half (f : Fin 4 → Fin 16) :
    1 / 2 ≤ Game.succProbability
      (simonCollisionGame f oracleModTwoCircuit (simonCollBreaker oracleModTwoCircuit)) :=
  simon_coll_breaks_crhf_half f oracleModTwoCircuit (by decide)

/-- Concrete 2-turn seminormal ROM key-agreement protocol over `Fin N → Fin (N * N)`: Alice
queries `0` and broadcasts `H(0) mod 2 == 0`, Bob queries `1 mod N` and broadcasts
`H(1 mod N) mod 2 == 0`, and both parties output the XOR of the two transcript bits. -/
@[expose] def publicTranscriptROMKA (N : ℕ) [NeZero N] :
    ROMKeyAgreement (Fin N) (Fin (N * N)) Bool Bool where
  rounds := 2
  speaker r := r.val == 1
  StateA := Unit
  StateB := Unit
  initA := ()
  initB := ()
  aliceStep _ _ _ := do
    let y ← ProbOracleComp.query (⟨0, NeZero.pos N⟩ : Fin N)
    pure (y.val % 2 == 0, ())
  bobStep _ _ _ := do
    let y ← ProbOracleComp.query (⟨1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
    pure (y.val % 2 == 0, ())
  aliceKey _ T := T.foldl xor false
  bobKey _ T := T.foldl xor false
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ :=
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  bobStep_bounded _ _ _ _ :=
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `publicTranscriptROMKA N` has exact honest agreement probability `1`. -/
theorem publicTranscriptROMKA_agreementProb (N : ℕ) [NeZero N] :
    (publicTranscriptROMKA N).agreementProb = 1 := by
  let _ : Fintype (publicTranscriptROMKA N).StateA := inferInstanceAs (Fintype Unit)
  let _ : Fintype (publicTranscriptROMKA N).StateB := inferInstanceAs (Fintype Unit)
  rw [ROMKeyAgreement.agreementProb_eq_fullPrefixLaw_sum]
  trans ∑ x, ((publicTranscriptROMKA N).fullPrefixLaw (publicTranscriptROMKA N).rounds le_rfl
      x).toReal
  · refine Finset.sum_congr rfl fun ⟨_, T, vA, vB⟩ _ => ?_
    dsimp only
    have heq : (publicTranscriptROMKA N).aliceKey vA.lastState (List.ofFn T) =
        (publicTranscriptROMKA N).bobKey vB.lastState (List.ofFn T) := rfl
    rw [ite_eq_left heq, mul_one]
  · rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ← ENNReal.toReal_one,
      ← ((publicTranscriptROMKA N).fullPrefixLaw (publicTranscriptROMKA N).rounds le_rfl).tsum_coe,
      tsum_fintype]

/-- **Checked Non-Degenerate Inhabitant of `FiniteSeminormalROMKA`**: 2-turn seminormal ROM
key-agreement protocol with `totalBudget = 2` and `agreementProb = 1` for every `N > 0`. -/
@[expose] def publicTranscriptFiniteSeminormalROMKA (N : ℕ) [NeZero N] :
    FiniteSeminormalROMKA N Bool Bool 2 1 where
  protocol := publicTranscriptROMKA N
  fintypeA := inferInstanceAs (Fintype Unit)
  decEqA := inferInstanceAs (DecidableEq Unit)
  fintypeB := inferInstanceAs (Fintype Unit)
  isSeminormal _ := le_rfl
  budget_pos := by
    change 0 < ∑ _ : Fin 2, 1
    simp
  budget_le := by
    change (∑ _ : Fin 2, 1) ≤ 2
    simp
  agree_ge := by
    rw [publicTranscriptROMKA_agreementProb]
    norm_num

/-- **Negative Key-Recovery Attack Witness (`romKeyRecoveryGame`)**: the `0`-query eavesdropper
returning the empty cache breaks `publicTranscriptFiniteSeminormalROMKA N` with
`Game.succProbability = 1` (since the agreed key depends solely on the public transcript). -/
theorem publicTranscriptROMKA_broken_zero_queries (N : ℕ) [NeZero N] :
    (∀ T, ((fun _ : Fin (publicTranscriptROMKA N).rounds → Bool =>
      (pure (fun _ : Fin N => (none : Option (Fin (N * N)))) :
        ProbOracleComp (ROSpec (Fin N) (Fin (N * N)))
          (ROCache (Fin N) (Fin (N * N))))) T).IsQueryBounded 0) ∧
    Game.succProbability
      (romKeyRecoveryGame (publicTranscriptFiniteSeminormalROMKA N)
        (fun _ => pure (fun _ => none))) = 1 := by
  classical
  refine ⟨fun _ => OracleComp.IsCostBounded.pure _ 0, ?_⟩
  let _ := (publicTranscriptFiniteSeminormalROMKA N).fintypeA
  let _ := (publicTranscriptFiniteSeminormalROMKA N).decEqA
  let _ := (publicTranscriptFiniteSeminormalROMKA N).fintypeB
  let P := (publicTranscriptFiniteSeminormalROMKA N).protocol
  let emptyCache : ROCache (Fin N) (Fin (N * N)) := fun _ => none
  rw [← NNReal.coe_inj, NNReal.coe_one, coe_succProbability_romKeyRecoveryGame]
  trans ∑ x, (P.fullPrefixLaw P.rounds le_rfl x).toReal
  · refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    rw [show (ProbComp.eval ((pure emptyCache : ProbOracleComp _ _).runLog
        fun q => pure (H q))).map Prod.fst = PMF.pure emptyCache by simp [ProbOracleComp.runLog],
      Finset.sum_eq_single emptyCache (fun _ _ hne => by simp [PMF.pure_apply, hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    by_cases h0 : P.fullPrefixLaw P.rounds le_rfl (H, T, vA, vB) = 0
    · simp [P, h0]
    · have hexec : P.execPrefix P.rounds le_rfl H (T, vA, vB) ≠ 0 := fun hz => h0 (by
        simp only [ROMKeyAgreement.fullPrefixLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype,
          Prod.mk.injEq]
        exact Finset.sum_eq_zero fun H' _ => by
          by_cases hH : H' = H
          · subst hH
            simp [hz]
          · simp [Ne.symm hH])
      have hnt : P.execPrefix P.rounds le_rfl H (T, vA, vB) ≠ ⊤ := PMF.apply_ne_top _ _
      rw [P.execPrefix_apply] at hexec hnt
      have hag : roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog :=
        by_contra fun hnot => hexec (by simp [hnot])
      simp only [hag, and_self, ↓reduceIte, one_mul] at hexec hnt
      have hwA_pos : 0 < (P.partyRunWeight false P.rounds le_rfl T vA).toReal :=
        ENNReal.toReal_pos (left_ne_zero_of_mul hexec)
          (fun htop => hnt (by rw [htop, ENNReal.top_mul (right_ne_zero_of_mul hexec)]))
      have hmeas_pos : 0 < ((Cslib.RandomOracle.complete
          (Function.const (Fin N) (PMF.uniformOfFintype (Fin (N * N)))) emptyCache).toOuterMeasure
          {H' | roAgreesLog H' vA.allLog}).toReal := by
        let μH := PMF.pi (Function.const (Fin N) (PMF.uniformOfFintype (Fin (N * N))))
        rw [Cslib.RandomOracle.complete_empty]
        refine ENNReal.toReal_pos (fun hz => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply, ← μH.tsum_coe]
          exact tsum_le_tsum fun _ => Set.indicator_le_self' (fun _ _ => zero_le) _))
        refine (show μH H ≠ 0 by
          rw [PMF.pi_apply, Finset.prod_ne_zero_iff]
          exact fun _ _ => by simp [PMF.uniformOfFintype_apply, ENNReal.mul_eq_top])
          (le_antisymm (by
            rw [← hz, PMF.toOuterMeasure_apply]
            exact (Set.indicator_of_mem hag.1 _).symm.trans_le
              (le_tsum ({H' | roAgreesLog H' vA.allLog}.indicator μH) H)) zero_le)
      have hatot_pos : 0 < P.aliceIndepTotal emptyCache T :=
        lt_of_lt_of_le (mul_pos hwA_pos hmeas_pos) (Finset.single_le_sum
          (f := fun v' => P.partyIndepWeight false P.rounds le_rfl emptyCache T v')
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ vA))
      rw [show P.alicePosteriorKeyProb emptyCache T (P.bobKey vB.lastState (List.ofFn T)) = 1 by
        simp only [ROMKeyAgreement.alicePosteriorKeyProb, hatot_pos.ne', ↓reduceIte]
        rw [Finset.sum_congr rfl (fun v' _ => ite_eq_left
            (rfl : P.aliceKey v'.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)))]
        exact div_self hatot_pos.ne', mul_one]
  · rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ← ENNReal.toReal_one,
      ← (P.fullPrefixLaw P.rounds le_rfl).tsum_coe, tsum_fintype]

/-- **Concrete Non-Vacuity Witness (Simon 1998 OWF Bound & RTV Separation)**: at `N = 64`,
`d_max = 2`, `mapBudget = id`, `c = 1`, `err = 0`, the Simon OWF bound is `8 / 64 = 1 / 8 < 1 / 2`,
so `not_exists_fullyBlackBox_owf_to_crhf` fires with strictly non-vacuous hypotheses. -/
private example :
    ((3 * 2 + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0) < 1 / 2 ∧
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive 64) (simonCRHFPrimitive 64 2)
        id (fun _ x => 1 * x + 0)) := by
  have hlt : ((1 : ℝ≥0) * (((id (3 * 2) + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0)) + 0) < 1 / 2 := by
    norm_num
  refine ⟨by norm_num, not_exists_fullyBlackBox_owf_to_crhf 64 2 id (fun _ => 1) (fun _ => 0) hlt⟩

/-- **Concrete Non-Vacuity Witness (ROM Key-Exchange RTV Bridge)**: at `N = 8192`, `q_honest = 2`,
`α = 1`, `ε = 1 / 4`, `Q_max = 3072`, `FiniteSeminormalROMKA 8192 Bool Bool 2 1` is inhabited
(by `publicTranscriptFiniteSeminormalROMKA 8192`) and the OWF bound `3074 / 8192 < 3 / 4 = α - ε`
is strictly non-vacuous, so `not_exists_relativizing_owf_to_seminormal_ke_rom` fires cleanly. -/
private example :
    Nonempty (FiniteSeminormalROMKA 8192 Bool Bool 2 1) ∧
    Nat.ceil (48 * ((2 : ℕ) : ℝ) ^ 2 / ((1 / 4 : ℝ≥0) : ℝ) ^ 2) = 3072 ∧
    ¬ RelativizingReduction (romOWFPrimitive 8192)
        (romSeminormalKEPrimitive 8192 Bool Bool 2 1) id (fun _ x => x) := by
  have hQ : Nat.ceil (48 * ((2 : ℕ) : ℝ) ^ 2 / ((1 / 4 : ℝ≥0) : ℝ) ^ 2) = 3072 := by
    norm_num
  have hle1 : (1 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  refine ⟨⟨publicTranscriptFiniteSeminormalROMKA 8192⟩, hQ,
    not_exists_relativizing_owf_to_seminormal_ke_rom 8192 2 Bool Bool 1 (1 / 4)
      (by positivity) hle1 id (fun _ x => x) ?_⟩
  rw [hQ, ← NNReal.coe_lt_coe, NNReal.coe_sub hle1]
  norm_num

end Cslib.Crypto.BlackBoxSeparation
