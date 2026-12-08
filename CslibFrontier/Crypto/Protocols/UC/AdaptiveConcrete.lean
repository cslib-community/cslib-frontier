/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete `Game.IndistinguishableWithin` security for snapshot adaptive UC

Original library infrastructure equipping this library's snapshot, call-bounded, fixed-`n`-party
adaptive UC port model (`CslibFrontier/Crypto/Protocols/UC/Adaptive.lean`,
`CslibFrontier/Crypto/Protocols/UC/AdaptiveDummyAdversary.lean`, and
`CslibFrontier/Crypto/Protocols/UC/AdaptiveComposition.lean`) with `Game.IndistinguishableWithin`
predicates indexed by `Resource := ℕ` (`AdaptiveEnvWithin`, mirroring `ucWithinCalls` in
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`). Because `Resource := ℕ` is quantified inside
`Game.IndistinguishableWithin`, a single simulator `S_D` (respectively `S`) serves **every**
environment total-call budget `qZ : ℕ`, with explicit distinguishing error surface
`ε : ℕ → ℕ → ℝ≥0`.

## Model and scope

* All definitions and theorems live in `cslib-frontier`'s statistical, unbounded-local-computation,
  snapshot, call-bounded, fixed-`n`-party adaptive UC port model (`CorruptionMode` and
  `PartyMemory`; #6043, #11047). They do not formalize [Canetti2020]'s PPT ITM runtime model, and
  `.nonErasing` histories expose caller-supplied `AdaptiveProtocol.view` snapshots rather than
  enforcing [Canetti2020] §7.1.1's write-once storage or coin-exposure rules.
* Both `AdaptiveEnvWithin` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per
  **external oracle query and private random sample** on every execution path (unlike
  `ProbOracleComp.IsQueryBounded`).
* Reflexivity, monotonicity, transitivity, and dummy-adversary equivalence hold for arbitrary
  `ℕ → ℕ` adversary/simulator call schedules using `ucAbsorbBound` and `ucCompSimBound`.
* Single-session composition (`AdaptiveEmulatesDummyConcrete.compose` and
  `AdaptiveRealizesConcrete.compose_trans`, without `CorruptSync`) and the compatibility bridges
  (`toConcrete`, `toWithin`, `AdaptiveEmulates.of_concrete`) take `Polynomial ℕ` protocol/simulator
  schedules where inherited from `CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition`, while
  keeping the environment call budget `qZ : ℕ` and error surface `ε : ℕ → ℕ → ℝ≥0` arbitrary.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveTest`: concrete adaptive UC distinguisher bundle `(env, aux)`.
* `Cslib.Crypto.Protocols.UC.adaptiveWorld`: `Game` adapter for `adaptiveExec`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEnvWithin`: `Resource := ℕ` total-call budget predicate on
  `AdaptiveTest`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveRealizesConcrete`: concrete `Game.IndistinguishableWithin`
  adaptive emulation and realization predicates where a single simulator serves all `qZ : ℕ`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.mono`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.mono`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.refl`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.refl`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.trans`: monotonicity, reflexivity, and
  transitivity over error surfaces `ε : ℕ → ℕ → ℝ≥0`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.emulatesConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.emulatesDummyConcrete`: concrete adaptive
  dummy-adversary equivalence with zero error loss via `ucAbsorbBound` and `ucCompSimBound`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.compose`,
  `Cslib.Crypto.Protocols.UC.AdaptiveRealizesConcrete.compose_trans`: single-session concrete
  adaptive composition without `CorruptSync`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.toWithin`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.of_concrete`: compatibility bridges with
  `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`, and `AdaptiveEmulates`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.3, 7.1, 7.1.1, and 7.2
  (J. ACM 67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR BackQ BackR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ GQ GR : Type}

/-! ### Game-valued adaptive execution and `Resource := ℕ` call-budget predicate -/

/-- A concrete adaptive UC distinguisher bundle pairing an adaptive environment `env` with an
auxiliary input word `aux : List Bool`. -/
structure AdaptiveTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type 1 where
  /-- Interactive adaptive UC environment `Z`. -/
  env : AdaptiveEnvironment n In Out AdvQ AdvR
  /-- Auxiliary input word passed to `env`. -/
  aux : List Bool

/-- The `Game` experiment induced by running adaptive protocol `P` and adversary `A` under
corruption mode `mode` against `test` at security parameter `κ`. -/
@[expose] noncomputable def adaptiveWorld (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    AdaptiveTest n In Out AdvQ AdvR → ℕ → Game :=
  fun test κ => (adaptiveExec mode P A test.env κ test.aux).eval

/-- Concrete total-call budget predicate on `AdaptiveTest` indexed by `Resource := ℕ`: at security
parameter `κ`, `test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which charges `1`
per external oracle query and `1` per private random sample (unlike `ProbOracleComp.IsQueryBounded`
and mirroring `ucWithinCalls`). -/
@[expose] def AdaptiveEnvWithin (κ qZ : ℕ) (test : AdaptiveTest n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- Pointwise per-activation call budget transfer for `compAdaptiveSim S_D A` along concrete
`ℕ → ℕ` schedules `qD` and `qA`. -/
theorem isBounded_compAdaptiveSim_concrete
    {S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)}
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR}
    {qD qA : ℕ → ℕ}
    (hS : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    ∀ κ, ((compAdaptiveSim S_D A).machine κ).IsBounded (ucCompSimBound (qD κ) (qA κ)) :=
  fun κ => (hA κ).comp (hS κ)

/-- Pointwise total-call budget transfer for `absorbAdaptiveAdversary A Z`. -/
theorem isQueryBounded_absorbAdaptiveAdversary_concrete
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {qA qZ κ : ℕ} {z : List Bool}
    (hA : (A.machine κ).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbAdaptiveAdversary A Z κ z) (ucAbsorbBound qZ qA) :=
  Machine.isQueryBounded_link (Machine.isBounded_liftRight _ hA) hZ

/-! ### Canonical `Game.IndistinguishableWithin` adaptive UC predicates -/

/-- Concrete `Game.IndistinguishableWithin` emulation of `adaptiveDummyAdversary` in the snapshot,
call-bounded adaptive UC port model (#6043, #11047): for every initial corruption schedule `C₀`, a
single dummy simulator `S_D` with per-activation call bound `qD κ` serves every environment
total-call budget `qZ : ℕ` within advantage `ε κ qZ`. -/
@[expose] def AdaptiveEmulatesDummyConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (qD : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
      (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
          (adaptiveWorld mode Q S_D) AdaptiveEnvWithin ε

/-- Concrete `Game.IndistinguishableWithin` adaptive UC emulation in the snapshot, call-bounded
port model (#6043, #11047): for every adversary `A` with per-activation bound `qA κ`, a single
simulator `S` with per-activation bound `qS κ` serves every environment total-call budget `qZ : ℕ`
within advantage `ε κ qZ`. -/
@[expose] def AdaptiveEmulatesConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (qA qS : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR),
    (∀ κ, (A.machine κ).IsBounded (qA κ)) →
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P A) (adaptiveWorld mode Q S) AdaptiveEnvWithin ε

/-- Concrete `Game.IndistinguishableWithin` adaptive UC realization of an ideal functionality `F`
with view-leakage map `reveal`. -/
abbrev AdaptiveRealizesConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View₁)
    (F : IdealFunctionality n In Out BackQ BackR)
    (reveal : (κ : ℕ) → F.State → Fin n → View₂)
    (qA qS : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0) : Prop :=
  AdaptiveEmulatesConcrete mode P (F.toAdaptive reveal) qA qS ε

/-! ### Monotonicity, reflexivity, and transitivity -/

/-- Enlarging the simulator budget or error surface preserves `AdaptiveEmulatesDummyConcrete`. -/
theorem AdaptiveEmulatesDummyConcrete.mono {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD qD' : ℕ → ℕ} {ε ε' : ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyConcrete mode P Q qD ε)
    (hq : ∀ κ, qD κ ≤ qD' κ) (hε : ∀ κ qZ, ε κ qZ ≤ ε' κ qZ) :
    AdaptiveEmulatesDummyConcrete mode P Q qD' ε' := fun C₀ =>
  let ⟨S_D, hSD, hadv⟩ := h C₀
  ⟨S_D, fun κ => (hSD κ).mono (hq κ), hadv.mono hε⟩

/-- Enlarging the simulator budget or error surface preserves `AdaptiveEmulatesConcrete`. -/
theorem AdaptiveEmulatesConcrete.mono {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qA qS qS' : ℕ → ℕ} {ε ε' : ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesConcrete mode P Q qA qS ε)
    (hq : ∀ κ, qS κ ≤ qS' κ) (hε : ∀ κ qZ, ε κ qZ ≤ ε' κ qZ) :
    AdaptiveEmulatesConcrete mode P Q qA qS' ε' := fun AdvQ AdvR A hA =>
  let ⟨S, hS, hadv⟩ := h AdvQ AdvR A hA
  ⟨S, fun κ => (hS κ).mono (hq κ), hadv.mono hε⟩

/-- Every adaptive protocol concretely dummy-emulates itself with zero error. -/
theorem AdaptiveEmulatesDummyConcrete.refl (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) :
    AdaptiveEmulatesDummyConcrete mode P P (fun _ => 1) (fun _ _ => 0) := fun C₀ =>
  ⟨adaptiveDummyAdversary C₀ NetQ NetR,
    fun κ => by
      simpa using adaptiveDummyAdversary_polyBounded (n := n) (In := In) (Out := Out)
        (View := View) C₀ NetQ NetR κ,
    Game.IndistinguishableWithin.refl _ _⟩

/-- Every adaptive protocol concretely emulates itself with zero error (`qS = qA`). -/
theorem AdaptiveEmulatesConcrete.refl (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (qA : ℕ → ℕ) :
    AdaptiveEmulatesConcrete mode P P qA qA (fun _ _ => 0) := fun _ _ A hA =>
  ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩

/-- Concrete adaptive transitivity: concrete error surfaces add pointwise (`ε₁ + ε₂`) through
intermediate simulator budget `qS₁`. -/
theorem AdaptiveEmulatesConcrete.trans {mode : CorruptionMode}
    {P₁ : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {P₂ : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {P₃ : AdaptiveProtocol n In Out NetQ₃ NetR₃ View₃}
    {qA qS₁ qS₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (h₁₂ : AdaptiveEmulatesConcrete mode P₁ P₂ qA qS₁ ε₁)
    (h₂₃ : AdaptiveEmulatesConcrete mode P₂ P₃ qS₁ qS₂ ε₂) :
    AdaptiveEmulatesConcrete mode P₁ P₃ qA qS₂ (fun κ qZ => ε₁ κ qZ + ε₂ κ qZ) := by
  intro AdvQ AdvR A hA
  obtain ⟨S₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A hA
  obtain ⟨S₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ hS₂
  exact ⟨S₃, hS₃, hadv₁₂.trans hadv₂₃⟩

/-! ### Concrete adaptive dummy-adversary equivalence -/

/-- **Concrete adaptive dummy-adversary completeness** in the snapshot, call-bounded port model
(#6043, #11047): dummy-adversary emulation with call schedule `qD` and error surface `ε` implies
`AdaptiveEmulatesConcrete` for any `qA`-bounded adversary with simulator budget
`ucCompSimBound (qD κ) (qA κ)` and shifted error `ε κ (ucAbsorbBound qZ (qA κ))`. -/
theorem AdaptiveEmulatesDummyConcrete.emulatesConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyConcrete mode P Q qD ε) :
    AdaptiveEmulatesConcrete mode P Q qA (fun κ => ucCompSimBound (qD κ) (qA κ))
      (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  intro AdvQ AdvR A hA
  obtain ⟨S_D, hSD, hadv⟩ := h A.initial
  refine ⟨compAdaptiveSim S_D A, isBounded_compAdaptiveSim_concrete hSD hA, ?_⟩
  intro κ qZ test hZ
  change adaptiveAdvantage mode P Q A (compAdaptiveSim S_D A) test.env κ test.aux ≤ _
  rw [adaptiveAdvantage_compAdaptiveSim]
  exact hadv κ (ucAbsorbBound qZ (qA κ)) ⟨absorbAdaptiveAdversary A test.env, test.aux⟩
    (isQueryBounded_absorbAdaptiveAdversary_concrete (hA κ) hZ)

/-- **Concrete adaptive dummy specialization:** `AdaptiveEmulatesConcrete` at `qA = 1` implies
`AdaptiveEmulatesDummyConcrete` with the same simulator budget and error surface. -/
theorem AdaptiveEmulatesConcrete.emulatesDummyConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qS : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesConcrete mode P Q (fun _ => 1) qS ε) :
    AdaptiveEmulatesDummyConcrete mode P Q qS ε := fun C₀ =>
  h _ _ (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) fun κ => by
    simpa using adaptiveDummyAdversary_polyBounded (n := n) (In := In) (Out := Out)
      (View := View₁) C₀ NetQ₁ NetR₁ κ

/-! ### Compatibility bridges with `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`, and
`AdaptiveEmulates` -/

private theorem polyBounded_singleKappa_adaptiveEnv
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {qZ κ : ℕ} {z : List Bool} (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    AdaptiveEnvironment.PolyBounded (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)
      (fun κ' _ => if κ' = κ then Z κ z else pure false) (Polynomial.C qZ) := fun κ' _ => by
  dsimp only
  split_ifs with hκ
  · subst hκ
    simpa using hZ
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- Any `AdaptiveEmulatesDummyWithin` bound yields `AdaptiveEmulatesDummyConcrete` uniformly across
all `qZ : ℕ` by evaluating `ε` at constant polynomials `Polynomial.C qZ`. -/
theorem AdaptiveEmulatesDummyWithin.toConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyWithin mode P Q pD ε) :
    AdaptiveEmulatesDummyConcrete mode P Q (fun κ => pD.eval κ)
      (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  intro C₀
  obtain ⟨S_D, hSD, hadv⟩ := h C₀
  refine ⟨S_D, hSD, fun κ qZ test hZ => ?_⟩
  let Z₀ : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) :=
    fun κ' _ => if κ' = κ then test.env κ test.aux else pure false
  change adaptiveAdvantage mode P Q (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) S_D test.env κ
    test.aux ≤ ε (Polynomial.C qZ) κ
  simpa only [adaptiveAdvantage, adaptiveExec, Z₀, ↓reduceIte] using
    hadv Z₀ (Polynomial.C qZ) (polyBounded_singleKappa_adaptiveEnv hZ) κ test.aux

/-- Any `AdaptiveEmulatesWithin` bound yields `AdaptiveEmulatesConcrete` uniformly across all
`qZ : ℕ` for every adversary schedule `qA` dominated by `pA.eval`. -/
theorem AdaptiveEmulatesWithin.toConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode P Q g ε)
    {qA : ℕ → ℕ} (pA : Polynomial ℕ) (hqA : ∀ κ, qA κ ≤ pA.eval κ) :
    AdaptiveEmulatesConcrete mode P Q qA (fun κ => g.eval (κ + pA.eval κ))
      (fun κ qZ => ε pA (Polynomial.C qZ) κ) := by
  intro AdvQ AdvR A hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA fun κ => (hA κ).mono (hqA κ)
  refine ⟨S, fun κ => (hS κ).mono (hSg κ), fun κ qZ test hZ => ?_⟩
  let Z₀ : AdaptiveEnvironment n In Out AdvQ AdvR :=
    fun κ' _ => if κ' = κ then test.env κ test.aux else pure false
  change adaptiveAdvantage mode P Q A S test.env κ test.aux ≤ ε pA (Polynomial.C qZ) κ
  simpa only [adaptiveAdvantage, adaptiveExec, Z₀, ↓reduceIte] using
    hadv Z₀ (Polynomial.C qZ) (polyBounded_singleKappa_adaptiveEnv hZ) κ test.aux

/-- Converts `AdaptiveEmulatesDummyConcrete` (whose single simulator serves every `qZ : ℕ`) directly
to `AdaptiveEmulatesDummyWithin`. -/
theorem AdaptiveEmulatesDummyConcrete.toWithin {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyConcrete mode P Q (fun κ => pD.eval κ) ε) :
    AdaptiveEmulatesDummyWithin mode P Q pD (fun pZ κ => ε κ (pZ.eval κ)) := fun C₀ =>
  let ⟨S_D, hSD, hadv⟩ := h C₀
  ⟨S_D, hSD, fun Z pZ hZ κ z => hadv κ (pZ.eval κ) ⟨Z, z⟩ (hZ κ z)⟩

/-- Converts `AdaptiveEmulatesDummyConcrete` with a polynomially bounded simulator schedule and
negligible error along every polynomial environment call schedule to asymptotic `AdaptiveEmulates`.
-/
theorem AdaptiveEmulates.of_concrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hpoly : PolynomiallyBounded qD)
    (hneg : ∀ pZ : Polynomial ℕ, Negligible fun κ => ε κ (pZ.eval κ))
    (h : AdaptiveEmulatesDummyConcrete mode P Q qD ε) :
    AdaptiveEmulates mode P Q := by
  rw [adaptiveEmulates_iff_adaptiveEmulatesDummy]
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hpoly
  let pD : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hpD : ∀ κ, qD κ ≤ pD.eval κ := fun κ => by
    simpa [pD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C] using hle κ
  obtain hwithin := (h.mono hpD fun _ _ => le_rfl).toWithin
  exact fun C₀ => let ⟨S_D, hSD, hadv⟩ := hwithin C₀; ⟨S_D, pD, hSD, fun pZ =>
    ⟨fun κ => ε κ (pZ.eval κ), hneg pZ, fun Z hZ κ z => hadv Z pZ hZ κ z⟩⟩

/-! ### Concrete single-session adaptive composition -/

/-- Single-session `Resource := ℕ` adaptive dummy composition without `CorruptSync` in the snapshot,
call-bounded port model (#6043, #11047). Protocol and dummy-simulator bounds `pρ, pD : Polynomial ℕ`
are inherited from `AdaptiveEmulatesDummyWithin.compose`; the environment total-call budget `qZ : ℕ`
and error surface `ε : ℕ → ℕ → ℝ≥0` are arbitrary. -/
theorem AdaptiveEmulatesDummyConcrete.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveEmulatesDummyConcrete mode π φ (fun κ => pD.eval κ) ε) :
    AdaptiveEmulatesDummyConcrete mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (fun κ => pD.eval κ + 1)
      (fun κ qZ => ε κ (pρ.eval κ + 1 + qZ * (pρ.eval κ + 3))) := by
  simpa [eval_absorbAdaptiveCheckPoly] using
    (h.toWithin.compose hρ_view hπ_view hφ_view hρ).toConcrete

/-- Transitive hybrid replacement for `AdaptiveRealizesConcrete` without `CorruptSync` (taking
polynomial bounds `pρ, pD : Polynomial ℕ` as in `AdaptiveEmulatesDummyConcrete.compose`, with
arbitrary adversary budget `qA : ℕ → ℕ`, environment budget `qZ : ℕ`, and error surfaces `ε₁, ε₂`).
-/
theorem AdaptiveRealizesConcrete.compose_trans {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {revealF : (κ : ℕ) → F.State → Fin n → View₂}
    {revealG : (κ : ℕ) → G.State → Fin n → View₃}
    {pρ pD : Polynomial ℕ} {qA qS' : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (hπ : AdaptiveEmulatesDummyConcrete mode π (F.toAdaptive revealF) (fun κ => pD.eval κ) ε₁)
    (hρG : AdaptiveRealizesConcrete mode (composeAdaptive ρ (F.toAdaptive revealF)) G revealG
      (fun κ => ucCompSimBound (pD.eval κ + 1) (qA κ)) qS' ε₂) :
    AdaptiveRealizesConcrete mode (composeAdaptive ρ π) G revealG qA qS'
      (fun κ qZ => ε₁ κ (pρ.eval κ + 1 + ucAbsorbBound qZ (qA κ) * (pρ.eval κ + 3)) +
        ε₂ κ qZ) :=
  (hπ.compose hρ_view hπ_view (.of_erasing rfl) hρ).emulatesConcrete.trans hρG

end Cslib.Crypto.Protocols.UC

end
