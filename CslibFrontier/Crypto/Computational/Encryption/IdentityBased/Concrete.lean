/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security of identity-based encryption

Concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds, zero-loss reductions,
clock-envelope bridges, and certified strict-PPT breaks for
`CslibFrontier.Crypto.Computational.Encryption.IdentityBased`.

## Main definitions

* `Cslib.Crypto.IBE.decryptionErrorGame`: single-run decryption error experiment for typed `IBE`.
* `Cslib.Crypto.Encryption.PrivateIBEWithinQueries`,
  `Cslib.Crypto.Encryption.IBEWithinQueries`,
  `Cslib.Crypto.Encryption.SelectiveIBEWithinQueries`: concrete `(q₁, q₂)` oracle-query budgets
  for private, adaptive-semantic, and selective IBE adversaries.
* `Cslib.Crypto.Encryption.PrivateIBEWithinClock`,
  `Cslib.Crypto.Encryption.IBEWithinClock`,
  `Cslib.Crypto.Encryption.SelectiveIBEWithinClock`: explicit polynomial halting clock envelopes
  `(c, d)` equivalent to `PrivateIBEAdversaryOf.IsPPT`, `IBEAdversaryOf.IsPPT`, and
  `SelectiveIBEAdversaryOf.IsPPT`.
* `Cslib.Crypto.Encryption.unguardedPrivateIBEGameOn`: variant of `privateIBEGameOn` omitting the
  post-execution challenge-identity log check.
* `Cslib.Crypto.Encryption.plaintextRevealSemanticAdv`,
  `Cslib.Crypto.Encryption.plaintextRevealSelectiveAdv`,
  `Cslib.Crypto.Encryption.idRevealPrivateAdv`,
  `Cslib.Crypto.Encryption.keyQuerySemanticAdv`: certified PPT and query-bounded attacks.

## Main results

* `Cslib.Crypto.IBE.succWithin_decryptionErrorGame_of_correct`: `0`-error concrete correctness for
  any `{Within}` from `IBE.Correct`.
* `Cslib.Crypto.Encryption.ibeSemantic_indistinguishableWithin_of_private`,
  `Cslib.Crypto.Encryption.ibeSelective_indistinguishableWithin_of_semantic`,
  `Cslib.Crypto.Encryption.ibeSelective_indistinguishableWithin_of_private`: zero-loss concrete
  transfers over arbitrary `{Within}` and exact `(q₁, q₂)` query budgets.
* `Cslib.Crypto.Encryption.ibePrivateOn_of_indistinguishableWithin_clock`,
  `Cslib.Crypto.Encryption.ibeSemanticOn_of_indistinguishableWithin_clock`,
  `Cslib.Crypto.Encryption.ibeSelectiveOn_of_indistinguishableWithin_clock`: concrete-to-asymptotic
  bridges recovering `IBEPrivateOn`, `IBESemanticOn`, and `IBESelectiveOn`.
* Exact `= 1` certified PPT breaks and arbitrary-`{Within}` refutations for plaintext-revealing
  ciphertexts (`cleartextWordIBE`), identity-revealing privacy leakage (`idTagWordIBE`), unguarded
  challenge key queries, and uncanonical key aliasing (`maskedPadWordIBE`).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-- Constant `1` is not negligible (`¬ Negligible (fun _ => 1)`). -/
private theorem not_negligible_one : ¬ Negligible (fun _ => (1 : ℝ≥0)) := by
  intro hneg
  have h0 := hneg 0
  simp only [pow_zero, one_mul] at h0
  exact one_ne_zero (tendsto_const_nhds_iff.mp h0)

namespace IBE

/-- Concrete single-run decryption-error game for a typed `IBE` scheme: an adversary samples
`(id, m)` and wins iff honest setup, key generation, and encryption yield a decryption mismatch. -/
@[expose] noncomputable def decryptionErrorGame {MPK MSK ID SK M C : Type} [DecidableEq M]
    (E : IBE MPK MSK ID SK M C) (A : ProbComp (ID × M)) : Game :=
  ProbComp.eval do
    let keys ← E.setup
    let p ← A
    let sk ← E.keyGen keys.2 p.1
    let ct ← E.encrypt keys.1 p.1 p.2
    return decide (E.decrypt sk ct ≠ some p.2)

/-- Under `E.Correct`, `decryptionErrorGame` succeeds with probability `0` for every selector `A`.
-/
theorem succProbability_decryptionErrorGame_zero_of_correct {MPK MSK ID SK M C : Type}
    [DecidableEq M] {E : IBE MPK MSK ID SK M C} (hcorr : E.Correct) (A : ProbComp (ID × M)) :
    Game.succProbability (decryptionErrorGame E A) = 0 := by
  have heq : decryptionErrorGame E A = PMF.pure false := by
    unfold decryptionErrorGame
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun p _ => ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun sk hsk => ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    simp [ProbComp.eval_pure, hcorr keys hkeys p.1 p.2 sk hsk ct hct]
  rw [heq]
  simp [Game.succProbability]

/-- Typed `IBE` correctness expressed as an unconditional `0`-error `Game.SuccWithin` bound over
arbitrary resource classes `{Within}`. -/
theorem succWithin_decryptionErrorGame_of_correct {MPK MSK ID SK M C Resource : Type}
    [DecidableEq M] {E : IBE MPK MSK ID SK M C} (hcorr : E.Correct)
    (Within : ℕ → Resource → ProbComp (ID × M) → Prop) :
    Game.SuccWithin (fun A _ => decryptionErrorGame E A) Within (fun _ _ => 0) :=
  fun _ _ A _ => (succProbability_decryptionErrorGame_zero_of_correct hcorr A).le

end IBE

namespace Encryption

open Turing.MultiTapeTM

/-! ### Query-count budgets and exact transfer across IBE reductions -/

/-- Query budget `q = (q₁, q₂)` for a `PrivateIBEAdversaryOf`: stage 1 (`choose`) makes at most
`q.1` key-oracle queries and stage 2 (`guess`) makes at most `q.2`, uniformly over all inputs. -/
@[expose] def PrivateIBEWithinQueries (Msg : Type) (n : ℕ) (q : ℕ × ℕ)
    (A : PrivateIBEAdversaryOf Msg) : Prop :=
  ∀ mpk state ct, (A.choose n mpk).IsQueryBounded q.1 ∧ (A.guess n state ct).IsQueryBounded q.2

/-- Query budget `q = (q₁, q₂)` for an `IBEAdversaryOf` across both stages. -/
@[expose] def IBEWithinQueries (Msg : Type) (n : ℕ) (q : ℕ × ℕ)
    (A : IBEAdversaryOf Msg) : Prop :=
  ∀ mpk state ct, (A.choose n mpk).IsQueryBounded q.1 ∧ (A.guess n state ct).IsQueryBounded q.2

/-- Query budget `q = (q₁, q₂)` for a `SelectiveIBEAdversaryOf` across its two oracle stages. -/
@[expose] def SelectiveIBEWithinQueries (Msg : Type) (n : ℕ) (q : ℕ × ℕ)
    (A : SelectiveIBEAdversaryOf Msg) : Prop :=
  ∀ tState mpk gState ct,
    (A.choose n tState mpk).IsQueryBounded q.1 ∧ (A.guess n gState ct).IsQueryBounded q.2

/-- Componentwise monotonicity of `PrivateIBEWithinQueries`. -/
theorem PrivateIBEWithinQueries.mono {Msg : Type} {n : ℕ} {q q' : ℕ × ℕ}
    {A : PrivateIBEAdversaryOf Msg} (h : PrivateIBEWithinQueries Msg n q A)
    (h1 : q.1 ≤ q'.1) (h2 : q.2 ≤ q'.2) : PrivateIBEWithinQueries Msg n q' A :=
  fun mpk state ct => ⟨(h mpk state ct).1.mono h1, (h mpk state ct).2.mono h2⟩

/-- Componentwise monotonicity of `IBEWithinQueries`. -/
theorem IBEWithinQueries.mono {Msg : Type} {n : ℕ} {q q' : ℕ × ℕ}
    {A : IBEAdversaryOf Msg} (h : IBEWithinQueries Msg n q A)
    (h1 : q.1 ≤ q'.1) (h2 : q.2 ≤ q'.2) : IBEWithinQueries Msg n q' A :=
  fun mpk state ct => ⟨(h mpk state ct).1.mono h1, (h mpk state ct).2.mono h2⟩

/-- Componentwise monotonicity of `SelectiveIBEWithinQueries`. -/
theorem SelectiveIBEWithinQueries.mono {Msg : Type} {n : ℕ} {q q' : ℕ × ℕ}
    {A : SelectiveIBEAdversaryOf Msg} (h : SelectiveIBEWithinQueries Msg n q A)
    (h1 : q.1 ≤ q'.1) (h2 : q.2 ≤ q'.2) : SelectiveIBEWithinQueries Msg n q' A :=
  fun ts mpk gs ct => ⟨(h ts mpk gs ct).1.mono h1, (h ts mpk gs ct).2.mono h2⟩

/-- `IBEAdversaryOf.toPrivate` preserves `(q₁, q₂)` key-oracle query budgets with zero overhead. -/
theorem IBEWithinQueries.toPrivate {Msg : Type} {n : ℕ} {q : ℕ × ℕ}
    {A : IBEAdversaryOf Msg} (h : IBEWithinQueries Msg n q A) :
    PrivateIBEWithinQueries Msg n q A.toPrivate := by
  intro mpk state ct
  refine ⟨?_, (h mpk state ct).2⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h mpk state ct).1

/-- `SelectiveIBEAdversaryOf.toAdaptive` preserves `(q₁, q₂)` key-oracle query budgets with zero
overhead because sampling `target` is a private coin sample. -/
theorem SelectiveIBEWithinQueries.toAdaptive {Msg : Type} {n : ℕ} {q : ℕ × ℕ}
    {A : SelectiveIBEAdversaryOf Msg} (h : SelectiveIBEWithinQueries Msg n q A) :
    IBEWithinQueries Msg n q A.toAdaptive := by
  intro mpk state ct
  refine ⟨?_, (h [] mpk state ct).2⟩
  have hsample : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool) (A.target n)) 0 :=
    ProbOracleComp.isCostBounded_sample (spec := fun _ : Unit × List Bool => List Bool)
      (fun _ => 1) (A.target n)
  have hcont : ∀ t : List Bool × List Bool,
      ProbOracleComp.IsQueryBounded
        (do let c ← A.choose n t.2 mpk; return ((t.1, c.1), c.2)) q.1 :=
    fun t => (h t.2 mpk state ct).1.bind fun c => OracleComp.IsCostBounded.pure ((t.1, c.1), c.2) 0
  simpa [SelectiveIBEAdversaryOf.toAdaptive, ProbOracleComp.IsQueryBounded] using
    hsample.bind hcont

/-- Composed `(q₁, q₂)` query preservation from `SelectiveIBEAdversaryOf` to
`PrivateIBEAdversaryOf`. -/
theorem SelectiveIBEWithinQueries.toPrivate {Msg : Type} {n : ℕ} {q : ℕ × ℕ}
    {A : SelectiveIBEAdversaryOf Msg} (h : SelectiveIBEWithinQueries Msg n q A) :
    PrivateIBEWithinQueries Msg n q A.toAdaptive.toPrivate :=
  h.toAdaptive.toPrivate

/-! ### Explicit polynomial clock envelopes equivalent to `.IsPPT` -/

/-- Helper comparing two polynomial step bounds under `max`. -/
private theorem poly_le_max {c₁ d₁ c₂ d₂ m : ℕ} :
    c₁ * (m + 1) ^ d₁ ≤ max c₁ c₂ * (m + 1) ^ max d₁ d₂ :=
  Nat.mul_le_mul (le_max_left c₁ c₂)
    (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left d₁ d₂))

/-- Helper comparing the second of two polynomial step bounds under `max`. -/
private theorem poly_le_max_right {c₁ d₁ c₂ d₂ m : ℕ} :
    c₂ * (m + 1) ^ d₂ ≤ max c₁ c₂ * (m + 1) ^ max d₁ d₂ :=
  Nat.mul_le_mul (le_max_right c₁ c₂)
    (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right d₁ d₂))

/-- Concrete clock-envelope admissibility for a `PrivateIBEAdversaryOf`: both stages are realized
by halting oracle TMs within `r.1 * (len + 1) ^ r.2` steps. -/
@[expose] def PrivateIBEWithinClock {Msg : Type} (encMsg : Msg ↪ List Bool) (_ : ℕ)
    (r : ℕ × ℕ) (A : PrivateIBEAdversaryOf Msg) : Prop :=
  ComputesOracleInTime (Operation := Unit) (encIBEPairChoice encMsg)
      (fun n m => r.1 * (n + m + 1) ^ r.2) A.choose ∧
    ComputesOracleInTimeOn (Operation := Unit) encGuessInput encBool
      (fun x => r.1 * ((encGuessInput x).length + 1) ^ r.2)
      (fun ⟨n, state, ct⟩ => A.guess n state ct)

/-- Concrete clock-envelope admissibility for an `IBEAdversaryOf`. -/
@[expose] def IBEWithinClock {Msg : Type} (encMsg : Msg ↪ List Bool) (_ : ℕ)
    (r : ℕ × ℕ) (A : IBEAdversaryOf Msg) : Prop :=
  ComputesOracleInTime (Operation := Unit) (encIBEChoice encMsg)
      (fun n m => r.1 * (n + m + 1) ^ r.2) A.choose ∧
    ComputesOracleInTimeOn (Operation := Unit) encGuessInput encBool
      (fun x => r.1 * ((encGuessInput x).length + 1) ^ r.2)
      (fun ⟨n, state, ct⟩ => A.guess n state ct)

/-- Concrete clock-envelope admissibility for a `SelectiveIBEAdversaryOf`. -/
@[expose] def SelectiveIBEWithinClock {Msg : Type} (encMsg : Msg ↪ List Bool) (_ : ℕ)
    (r : ℕ × ℕ) (A : SelectiveIBEAdversaryOf Msg) : Prop :=
  ComputesInTimeOn encUnary (encProd encBits encBits)
      (fun n => r.1 * ((encUnary n).length + 1) ^ r.2) A.target ∧
    ComputesOracleInTimeOn (Operation := Unit) (encProd encUnary (encProd encBits encBits))
      (encChoiceOut encMsg)
      (fun x => r.1 * ((encProd encUnary (encProd encBits encBits) x).length + 1) ^ r.2)
      (fun ⟨n, tState, mpk⟩ => A.choose n tState mpk) ∧
    ComputesOracleInTimeOn (Operation := Unit) encGuessInput encBool
      (fun x => r.1 * ((encGuessInput x).length + 1) ^ r.2)
      (fun ⟨n, gState, ct⟩ => A.guess n gState ct)

/-- Monotonicity of `PrivateIBEWithinClock` in `(c, d)`. -/
theorem PrivateIBEWithinClock.mono {Msg : Type} {encMsg : Msg ↪ List Bool} {n : ℕ}
    {r₁ r₂ : ℕ × ℕ} {A : PrivateIBEAdversaryOf Msg}
    (h : PrivateIBEWithinClock encMsg n r₁ A) (hc : r₁.1 ≤ r₂.1) (hd : r₁.2 ≤ r₂.2) :
    PrivateIBEWithinClock encMsg n r₂ A :=
  ⟨h.1.mono fun a b =>
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos (a + b)) hd),
   h.2.mono fun _ =>
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)⟩

/-- Every clock-enveloped private IBE adversary satisfies `PrivateIBEAdversaryOf.IsPPT`. -/
theorem PrivateIBEWithinClock.isPPT {Msg : Type} {encMsg : Msg ↪ List Bool} {n : ℕ}
    {r : ℕ × ℕ} {A : PrivateIBEAdversaryOf Msg} (h : PrivateIBEWithinClock encMsg n r A) :
    A.IsPPT encMsg where
  choose := h.1.isOraclePPT (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)
  guess := h.2.isOraclePPTOn (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)

/-- Every `PrivateIBEAdversaryOf.IsPPT` adversary admits one uniform clock envelope `(c, d)` across
all security parameters `n`. -/
theorem PrivateIBEAdversaryOf.IsPPT.exists_withinClock {Msg : Type} {encMsg : Msg ↪ List Bool}
    {A : PrivateIBEAdversaryOf Msg} (hA : A.IsPPT encMsg) :
    ∃ r : ℕ × ℕ, ∀ n, PrivateIBEWithinClock encMsg n r A := by
  obtain ⟨t₁, ht₁, hcomp₁⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hA.choose
  obtain ⟨t₂, ht₂, hcomp₂⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.guess
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  refine ⟨(max c₁ c₂, max d₁ d₂), fun _ => ⟨?_, ?_⟩⟩
  · exact hcomp₁.mono fun n m => (hle₁ (n, m)).trans poly_le_max
  · exact hcomp₂.mono fun x => (hle₂ x).trans poly_le_max_right

/-- Equivalence between `PrivateIBEAdversaryOf.IsPPT` and existence of a clock envelope. -/
theorem privateIBE_isPPT_iff_exists_withinClock {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : PrivateIBEAdversaryOf Msg) :
    A.IsPPT encMsg ↔ ∃ r : ℕ × ℕ, ∀ n, PrivateIBEWithinClock encMsg n r A :=
  ⟨fun h => h.exists_withinClock, fun ⟨_, h⟩ => (h 0).isPPT⟩

/-- Every clock-enveloped adaptive IBE adversary satisfies `IBEAdversaryOf.IsPPT`. -/
theorem IBEWithinClock.isPPT {Msg : Type} {encMsg : Msg ↪ List Bool} {n : ℕ}
    {r : ℕ × ℕ} {A : IBEAdversaryOf Msg} (h : IBEWithinClock encMsg n r A) :
    A.IsPPT encMsg where
  choose := h.1.isOraclePPT (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)
  guess := h.2.isOraclePPTOn (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)

/-- Every `IBEAdversaryOf.IsPPT` adversary admits one uniform clock envelope `(c, d)`. -/
theorem IBEAdversaryOf.IsPPT.exists_withinClock {Msg : Type} {encMsg : Msg ↪ List Bool}
    {A : IBEAdversaryOf Msg} (hA : A.IsPPT encMsg) :
    ∃ r : ℕ × ℕ, ∀ n, IBEWithinClock encMsg n r A := by
  obtain ⟨t₁, ht₁, hcomp₁⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hA.choose
  obtain ⟨t₂, ht₂, hcomp₂⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.guess
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  refine ⟨(max c₁ c₂, max d₁ d₂), fun _ => ⟨?_, ?_⟩⟩
  · exact hcomp₁.mono fun n m => (hle₁ (n, m)).trans poly_le_max
  · exact hcomp₂.mono fun x => (hle₂ x).trans poly_le_max_right

/-- Every clock-enveloped selective IBE adversary satisfies `SelectiveIBEAdversaryOf.IsPPT`. -/
theorem SelectiveIBEWithinClock.isPPT {Msg : Type} {encMsg : Msg ↪ List Bool} {n : ℕ}
    {r : ℕ × ℕ} {A : SelectiveIBEAdversaryOf Msg} (h : SelectiveIBEWithinClock encMsg n r A) :
    A.IsPPT encMsg where
  target := h.1.isPPTOn (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)
  choose := h.2.1.isOraclePPTOn (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)
  guess := h.2.2.isOraclePPTOn (PolyBounded.of_forall_le r.1 r.2 fun _ => le_rfl)

/-- Every `SelectiveIBEAdversaryOf.IsPPT` adversary admits one uniform clock envelope `(c, d)`. -/
theorem SelectiveIBEAdversaryOf.IsPPT.exists_withinClock {Msg : Type} {encMsg : Msg ↪ List Bool}
    {A : SelectiveIBEAdversaryOf Msg} (hA : A.IsPPT encMsg) :
    ∃ r : ℕ × ℕ, ∀ n, SelectiveIBEWithinClock encMsg n r A := by
  obtain ⟨t₀, ht₀, hcomp₀⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.target
  obtain ⟨t₁, ht₁, hcomp₁⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.choose
  obtain ⟨t₂, ht₂, hcomp₂⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.guess
  obtain ⟨c₀, d₀, hle₀⟩ := ht₀.exists_le
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  let c := max c₀ (max c₁ c₂)
  let d := max d₀ (max d₁ d₂)
  refine ⟨(c, d), fun _ => ⟨?_, ?_, ?_⟩⟩
  · exact hcomp₀.mono fun x => (hle₀ x).trans poly_le_max
  · exact hcomp₁.mono fun x => (hle₁ x).trans
      (Nat.mul_le_mul (le_trans (le_max_left c₁ c₂) (le_max_right c₀ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left d₁ d₂) (le_max_right d₀ _))))
  · exact hcomp₂.mono fun x => (hle₂ x).trans
      (Nat.mul_le_mul (le_trans (le_max_right c₁ c₂) (le_max_right c₀ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right d₁ d₂) (le_max_right d₀ _))))

/-! ### Zero-loss concrete IBE reductions and asymptotic lifts -/

/-- **Concrete private-to-semantic transfer** over arbitrary resource classes `{WithinP, WithinS}`:
since `A.toPrivate` evaluates identically in `privateIBEGameOn`, any resource mapping sending
`WithinS` to `WithinP` transfers `Game.IndistinguishableWithin` with `loss = 1` and `err = 0`. -/
theorem ibeSemantic_indistinguishableWithin_of_private {Msg RP RS : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {WithinP : ℕ → RP → PrivateIBEAdversaryOf Msg → Prop}
    {WithinS : ℕ → RS → IBEAdversaryOf Msg → Prop}
    {ε : ℕ → RP → ℝ≥0} (mapR : ℕ → RS → RP)
    (hpriv : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n)) WithinP ε)
    (hmap : ∀ n r A, WithinS n r A → WithinP n (mapR n r) A.toPrivate) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n))
      WithinS (fun n r => ε n (mapR n r)) := by
  simpa using hpriv.of_reduction IBEAdversaryOf.toPrivate mapR
    (fun _ _ => 1) (fun _ _ => 0) hmap (fun _ _ _ _ => by simp)

/-- **Concrete query-bounded private-to-semantic transfer:** exact `(q₁, q₂)` transfer with zero
query or error loss. -/
theorem ibeSemantic_queries_of_private {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hpriv : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n))
      (PrivateIBEWithinQueries Msg) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n))
      (IBEWithinQueries Msg) ε :=
  ibeSemantic_indistinguishableWithin_of_private (fun _ r => r) hpriv
    fun _ _ _ hA => hA.toPrivate

/-- **Concrete semantic-to-selective transfer** over arbitrary resource classes
`{WithinS, WithinSel}`. -/
theorem ibeSelective_indistinguishableWithin_of_semantic {Msg RS RSel : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {WithinS : ℕ → RS → IBEAdversaryOf Msg → Prop}
    {WithinSel : ℕ → RSel → SelectiveIBEAdversaryOf Msg → Prop}
    {ε : ℕ → RS → ℝ≥0} (mapR : ℕ → RSel → RS)
    (hsem : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n)) WithinS ε)
    (hmap : ∀ n r A, WithinSel n r A → WithinS n (mapR n r) A.toAdaptive) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      WithinSel (fun n r => ε n (mapR n r)) := by
  simpa using hsem.of_reduction SelectiveIBEAdversaryOf.toAdaptive mapR
    (fun _ _ => 1) (fun _ _ => 0) hmap (fun _ _ _ _ => by simp)

/-- **Concrete query-bounded semantic-to-selective transfer:** exact `(q₁, q₂)` transfer with zero
query or error loss. -/
theorem ibeSelective_queries_of_semantic {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hsem : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n))
      (IBEWithinQueries Msg) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      (SelectiveIBEWithinQueries Msg) ε :=
  ibeSelective_indistinguishableWithin_of_semantic (fun _ r => r) hsem
    fun _ _ _ hA => hA.toAdaptive

/-- **Direct concrete private-to-selective transfer** over arbitrary `{WithinP, WithinSel}` and
`(q₁, q₂)` specialization. -/
theorem ibeSelective_indistinguishableWithin_of_private {Msg RP RSel : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {WithinP : ℕ → RP → PrivateIBEAdversaryOf Msg → Prop}
    {WithinSel : ℕ → RSel → SelectiveIBEAdversaryOf Msg → Prop}
    {ε : ℕ → RP → ℝ≥0} (mapR : ℕ → RSel → RP)
    (hpriv : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n)) WithinP ε)
    (hmap : ∀ n r A, WithinSel n r A → WithinP n (mapR n r) A.toAdaptive.toPrivate) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      WithinSel (fun n r => ε n (mapR n r)) := by
  simpa using hpriv.of_reduction
    (fun A : SelectiveIBEAdversaryOf Msg => A.toAdaptive.toPrivate) mapR
    (fun _ _ => 1) (fun _ _ => 0) hmap (fun _ _ _ _ => by simp)

/-- Concrete query-bounded private-to-selective transfer. -/
theorem ibeSelective_queries_of_private {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hpriv : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n))
      (PrivateIBEWithinQueries Msg) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      (SelectiveIBEWithinQueries Msg) ε :=
  ibeSelective_indistinguishableWithin_of_private (fun _ r => r) hpriv
    fun _ _ _ hA => hA.toPrivate

/-- Equivalence between `Game.IndistinguishableWithin` on `A.toAdaptive.toPrivate` and the
target-first formulation of Attack Game 15.7 (`eval_privateIBEGameOn_toAdaptive`). -/
theorem ibeSelective_indistinguishableWithin_iff_game15_7 {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → SelectiveIBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0} :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      Within ε ↔
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval do
        let t ← A.target n
        let keys ← (E n).setup
        let out₁ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ibeKeyOracle E n keys.2)) (A.choose n t.2 keys.1)).run []
        match out₁.1 with
        | ((m₀, m₁), state) =>
          if valid n keys.1 (t.1, m₀) (t.1, m₁) then do
            let ct ← (E n).encrypt keys.1 t.1 m₀
            let out₂ ← (OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (ibeKeyOracle E n keys.2)) (A.guess n state ct)).run out₁.2
            return out₂.1 && !(out₂.2.contains t.1)
          else
            return false)
      (fun A n => ProbComp.eval do
        let t ← A.target n
        let keys ← (E n).setup
        let out₁ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ibeKeyOracle E n keys.2)) (A.choose n t.2 keys.1)).run []
        match out₁.1 with
        | ((m₀, m₁), state) =>
          if valid n keys.1 (t.1, m₀) (t.1, m₁) then do
            let ct ← (E n).encrypt keys.1 t.1 m₁
            let out₂ ← (OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (ibeKeyOracle E n keys.2)) (A.guess n state ct)).run out₁.2
            return out₂.1 && !(out₂.2.contains t.1)
          else
            return false)
      Within ε := by
  constructor <;> intro h n r A hw <;> have h0 := h n r A hw
  · simpa only [eval_privateIBEGameOn_toAdaptive, Bool.false_eq_true, eq_self_iff_true,
      ite_false, ite_true] using h0
  · simpa only [eval_privateIBEGameOn_toAdaptive, Bool.false_eq_true, eq_self_iff_true,
      ite_false, ite_true] using h0

/-- General concrete-to-asymptotic lift to `IBEPrivateOn` over any resource class covering
`PrivateIBEAdversaryOf.IsPPT`. -/
theorem ibePrivateOn_of_indistinguishableWithin {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → PrivateIBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n)) Within ε)
    (PolyR : (ℕ → Resource) → Prop)
    (hsched : ∀ A, A.IsPPT encMsg → ∃ r : ℕ → Resource, PolyR r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyR r → Negligible fun n => ε n (r n)) :
    IBEPrivateOn valid encMsg E :=
  h.indistinguishable PolyR hsched hneg

/-- General concrete-to-asymptotic lift to `IBESemanticOn`. -/
theorem ibeSemanticOn_of_indistinguishableWithin {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → IBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n)) Within ε)
    (PolyR : (ℕ → Resource) → Prop)
    (hsched : ∀ A, A.IsPPT encMsg → ∃ r : ℕ → Resource, PolyR r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyR r → Negligible fun n => ε n (r n)) :
    IBESemanticOn valid encMsg E :=
  h.indistinguishable PolyR hsched hneg

/-- General concrete-to-asymptotic lift to `IBESelectiveOn`. -/
theorem ibeSelectiveOn_of_indistinguishableWithin {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → SelectiveIBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n)) Within ε)
    (PolyR : (ℕ → Resource) → Prop)
    (hsched : ∀ A, A.IsPPT encMsg → ∃ r : ℕ → Resource, PolyR r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyR r → Negligible fun n => ε n (r n)) :
    IBESelectiveOn valid encMsg E :=
  h.indistinguishable PolyR hsched hneg

/-- Concrete-to-asymptotic lift from `PrivateIBEWithinClock` to `IBEPrivateOn`. -/
theorem ibePrivateOn_of_indistinguishableWithin_clock {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n))
      (PrivateIBEWithinClock encMsg) ε)
    (hneg : ∀ r : ℕ × ℕ, Negligible fun n => ε n r) :
    IBEPrivateOn valid encMsg E :=
  ibePrivateOn_of_indistinguishableWithin h (fun r => ∃ r₀, r = fun _ => r₀)
    (fun _ hA => let ⟨r₀, hr⟩ := hA.exists_withinClock; ⟨fun _ => r₀, ⟨r₀, rfl⟩, hr⟩)
    (fun _ ⟨r₀, hr⟩ => by simpa [hr] using hneg r₀)

/-- Concrete-to-asymptotic lift from `IBEWithinClock` to `IBESemanticOn`. -/
theorem ibeSemanticOn_of_indistinguishableWithin_clock {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n))
      (IBEWithinClock encMsg) ε)
    (hneg : ∀ r : ℕ × ℕ, Negligible fun n => ε n r) :
    IBESemanticOn valid encMsg E :=
  ibeSemanticOn_of_indistinguishableWithin h (fun r => ∃ r₀, r = fun _ => r₀)
    (fun _ hA => let ⟨r₀, hr⟩ := hA.exists_withinClock; ⟨fun _ => r₀, ⟨r₀, rfl⟩, hr⟩)
    (fun _ ⟨r₀, hr⟩ => by simpa [hr] using hneg r₀)

/-- Concrete-to-asymptotic lift from `SelectiveIBEWithinClock` to `IBESelectiveOn`. -/
theorem ibeSelectiveOn_of_indistinguishableWithin_clock {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      (SelectiveIBEWithinClock encMsg) ε)
    (hneg : ∀ r : ℕ × ℕ, Negligible fun n => ε n r) :
    IBESelectiveOn valid encMsg E :=
  ibeSelectiveOn_of_indistinguishableWithin h (fun r => ∃ r₀, r = fun _ => r₀)
    (fun _ hA => let ⟨r₀, hr⟩ := hA.exists_withinClock; ⟨fun _ => r₀, ⟨r₀, rfl⟩, hr⟩)
    (fun _ ⟨r₀, hr⟩ => by simpa [hr] using hneg r₀)

/-! ### Certified strict-PPT plaintext-revealing, identity-revealing, and key-oracle breaks -/

/-- Helper evaluating `privateIBEGameOn` for a `0`-query pure adversary producing deterministic
`((id₀, m₀), (id₁, m₁), state)` and deterministic guess predicate `pred ct`. -/
private theorem eval_privateIBEGameOn_pure_pred {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (id₀ id₁ : List Bool) (m₀ m₁ : Msg) (state : List Bool)
    (pred : List Bool → Bool) (bit : Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (id₀, m₀) (id₁, m₁) = true)
    (hout : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (if bit then id₁ else id₀)
        (if bit then m₁ else m₀))).support, pred ct = bit) :
    ProbComp.eval (privateIBEGameOn valid E
      { choose := fun _ _ => pure (((id₀, m₀), (id₁, m₁)), state)
        guess := fun _ _ ct => pure (pred ct) } bit n) = PMF.pure bit := by
  unfold privateIBEGameOn
  rw [ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, hvalid keys hkeys, ↓reduceIte, List.contains_nil, Bool.not_false, Bool.and_true]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp [hout keys hkeys ct hct]

/-- Helper refuting `Game.IndistinguishableWithin` over arbitrary `{Within}` from an explicit
adversary witnessing `advantage ≥ 1`. -/
private theorem not_indistinguishableWithin_of_witness {Adversary Resource : Type}
    {game0 game1 : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (A : Adversary) (n : ℕ) (r : Resource)
    (hw : Within n r A) (hadv : Game.advantage (game0 A n) (game1 A n) = 1)
    (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin game0 game1 Within ε := by
  intro h
  have hle := h n r A hw
  rw [hadv] at hle
  exact not_lt_of_ge hle hlt

/-- Zero-query adaptive semantic-security adversary deciding between `m₀` and `m₁` via a public
ciphertext predicate `pred`. -/
def plaintextRevealSemanticAdv {Msg : Type} (targetId : List Bool) (m₀ m₁ : Msg)
    (pred : List Bool → Bool) : IBEAdversaryOf Msg where
  choose _ _ := pure ((targetId, m₀, m₁), [])
  guess _ _ ct := pure (pred ct)

/-- `plaintextRevealSemanticAdv` makes `(0, 0)` key-oracle queries. -/
theorem ibeWithinQueries_plaintextRevealSemanticAdv {Msg : Type}
    (targetId : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool) (n : ℕ) :
    IBEWithinQueries Msg n (0, 0) (plaintextRevealSemanticAdv targetId m₀ m₁ pred) :=
  fun _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `plaintextRevealSemanticAdv` is uniform strict oracle PPT whenever `pred` is
`ComputableInPolyTime`. -/
theorem isPPT_plaintextRevealSemanticAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    (targetId : List Bool) (m₀ m₁ : Msg) {pred : List Bool → Bool}
    (hpred : ComputableInPolyTime pred encBits encBool) :
    (plaintextRevealSemanticAdv targetId m₀ m₁ pred).IsPPT encMsg where
  choose := (ComputableInPolyTime.const ((targetId, m₀, m₁), [])).isOraclePPTOn
  guess := (hpred.comp (by polytime : ComputableInPolyTime
    (fun x : ℕ × List Bool × List Bool => x.2.2) encGuessInput encBits)).isOraclePPTOn

/-- When `pred` separates ciphertexts of `m₀` from ciphertexts of `m₁` under `targetId`,
`plaintextRevealSemanticAdv` achieves exact advantage `1` in Attack Game 15.5. -/
theorem advantage_plaintextRevealSemanticAdv {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support, pred ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support, pred ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate true n)) = 1 := by
  have heq : ∀ bit : Bool,
      ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate bit n) = PMF.pure bit := by
    intro bit
    have hmap : ((fun c : (List Bool × Msg × Msg) × List Bool =>
        (((c.1.1, c.1.2.1), (c.1.1, c.1.2.2)), c.2)) <$>
        (pure ((targetId, m₀, m₁), []) :
          WordOracleComp Unit ((List Bool × Msg × Msg) × List Bool))) =
        pure (((targetId, m₀), (targetId, m₁)), []) := rfl
    change ProbComp.eval (privateIBEGameOn valid E
      { choose := fun _ _ => (((fun c : (List Bool × Msg × Msg) × List Bool =>
          (((c.1.1, c.1.2.1), (c.1.1, c.1.2.2)), c.2)) <$> pure ((targetId, m₀, m₁), []))),
        guess := fun _ _ ct => pure (pred ct) } bit n) = PMF.pure bit
    simp only [hmap]
    refine eval_privateIBEGameOn_pure_pred valid E targetId targetId m₀ m₁ [] pred bit n hvalid ?_
    intro keys hkeys ct hct
    cases bit
    · exact h0 keys hkeys ct hct
    · exact h1 keys hkeys ct hct
  rw [heq false, heq true]
  simp [Game.advantage_pure_false_left, Game.succProbability]

/-- Arbitrary-`{Within}` concrete refutation of adaptive semantic security from a distinguishing
ciphertext predicate `pred`. -/
theorem not_ibeSemantic_indistinguishableWithin_plaintextReveal {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → IBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (targetId : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool) (n : ℕ) (r : Resource)
    (hw : Within n r (plaintextRevealSemanticAdv targetId m₀ m₁ pred)) (hlt : ε n r < 1)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support, pred ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support, pred ct = true) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false k))
      (fun A k => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true k)) Within ε :=
  not_indistinguishableWithin_of_witness (plaintextRevealSemanticAdv targetId m₀ m₁ pred) n r hw
    (advantage_plaintextRevealSemanticAdv valid E targetId m₀ m₁ pred n hvalid h0 h1) hlt

/-- Asymptotic refutation of `IBESemanticOn` (and hence `IBEPrivateOn`) when `pred` separates
ciphertexts of `m₀` from `m₁` at all `n`. -/
theorem not_ibeSemanticOn_plaintextReveal {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    (targetId : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool)
    (hpred : ComputableInPolyTime pred encBits encBool)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support, pred ct = false)
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support, pred ct = true) :
    ¬ IBESemanticOn valid encMsg E := by
  intro hsem
  have hneg := hsem (plaintextRevealSemanticAdv targetId m₀ m₁ pred)
    (isPPT_plaintextRevealSemanticAdv encMsg targetId m₀ m₁ hpred)
  have hconst : ∀ n, Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate true n)) = 1 :=
    fun n => advantage_plaintextRevealSemanticAdv valid E targetId m₀ m₁ pred n
      (hvalid n) (h0 n) (h1 n)
  exact not_negligible_one (hneg.congr hconst)

/-- Zero-query selective adversary deciding between `m₀` and `m₁` via `pred`. -/
def plaintextRevealSelectiveAdv {Msg : Type} (targetId : List Bool) (m₀ m₁ : Msg)
    (pred : List Bool → Bool) : SelectiveIBEAdversaryOf Msg where
  target _ := pure (targetId, [])
  choose _ _ _ := pure ((m₀, m₁), [])
  guess _ _ ct := pure (pred ct)

/-- `plaintextRevealSelectiveAdv` is uniform strict oracle PPT whenever `pred` is
`ComputableInPolyTime`. -/
theorem isPPT_plaintextRevealSelectiveAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    (targetId : List Bool) (m₀ m₁ : Msg) {pred : List Bool → Bool}
    (hpred : ComputableInPolyTime pred encBits encBool) :
    (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).IsPPT encMsg where
  target := (ComputableInPolyTime.const (targetId, [])).isPPTOn
  choose := (ComputableInPolyTime.const ((m₀, m₁), [])).isOraclePPTOn
  guess := (hpred.comp (by polytime : ComputableInPolyTime
    (fun x : ℕ × List Bool × List Bool => x.2.2) encGuessInput encBits)).isOraclePPTOn

/-- `plaintextRevealSelectiveAdv` has the same execution law as `plaintextRevealSemanticAdv` and
thus achieves exact advantage `1`, refuting `IBESelectiveOn`. -/
theorem not_ibeSelectiveOn_plaintextReveal {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    (targetId : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool)
    (hpred : ComputableInPolyTime pred encBits encBool)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support, pred ct = false)
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support, pred ct = true) :
    ¬ IBESelectiveOn valid encMsg E := by
  intro hsel
  have hneg := hsel (plaintextRevealSelectiveAdv targetId m₀ m₁ pred)
    (isPPT_plaintextRevealSelectiveAdv encMsg targetId m₀ m₁ hpred)
  have hconst : ∀ n, Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate true n)) = 1 := by
    intro n
    have heq : ∀ bit : Bool,
        ProbComp.eval (privateIBEGameOn valid E
          (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate bit n) =
          ProbComp.eval (privateIBEGameOn valid E
            (plaintextRevealSemanticAdv targetId m₀ m₁ pred).toPrivate bit n) := by
      intro bit
      rw [eval_privateIBEGameOn_toAdaptive, privateIBEGameOn_toPrivate]
      simp [plaintextRevealSelectiveAdv, plaintextRevealSemanticAdv]
    rw [heq false, heq true]
    exact advantage_plaintextRevealSemanticAdv valid E targetId m₀ m₁ pred n
      (hvalid n) (h0 n) (h1 n)
  exact not_negligible_one (hneg.congr hconst)

/-- Concrete plaintext-revealing `WordIBE Bool`: ciphertext `[m]` exposes the bit directly. -/
@[expose] def cleartextWordIBE : WordIBE Bool := fun _ =>
  { setup := pure ([], [])
    keyGen := fun _ id => pure id
    encrypt := fun _ _ m => pure [m]
    decrypt := fun _ ct => ct.head? }

/-- `cleartextWordIBE` is correct (`IBE.Correct`). -/
theorem ibeCorrect_cleartextWordIBE (n : ℕ) : (cleartextWordIBE n).Correct := by
  intro keys _ id m sk _ ct hct
  simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  rfl

/-- Concrete advantage-`1` PPT break on `cleartextWordIBE` over any admissible `valid` containing
`targetId`. -/
theorem advantage_cleartextWordIBE_plaintextReveal
    (valid : ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool) (targetId : List Bool)
    (n : ℕ) (hvalid : valid n [] (targetId, false) (targetId, true) = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid cleartextWordIBE
        (plaintextRevealSemanticAdv targetId false true (fun ct => ct.headD false)).toPrivate
          false n))
      (ProbComp.eval (privateIBEGameOn valid cleartextWordIBE
        (plaintextRevealSemanticAdv targetId false true (fun ct => ct.headD false)).toPrivate
          true n)) = 1 := by
  refine advantage_plaintextRevealSemanticAdv valid cleartextWordIBE targetId false true
    (fun ct => ct.headD false) n ?_ ?_ ?_
  · intro keys hkeys
    simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    exact hvalid
  · intro keys hkeys ct hct
    simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hct
    subst hct
    rfl
  · intro keys hkeys ct hct
    simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hct
    subst hct
    rfl

/-- Zero-query private-IBE adversary distinguishing two distinct identities `(id₀, id₁)` via `pred`.
-/
def idRevealPrivateAdv {Msg : Type} (id₀ id₁ : List Bool) (m₀ m₁ : Msg)
    (pred : List Bool → Bool) : PrivateIBEAdversaryOf Msg where
  choose _ _ := pure (((id₀, m₀), (id₁, m₁)), [])
  guess _ _ ct := pure (pred ct)

/-- `idRevealPrivateAdv` makes `(0, 0)` oracle queries and is certified `IsPPT`. -/
theorem privateIBEWithinQueries_idRevealPrivateAdv {Msg : Type}
    (id₀ id₁ : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool) (n : ℕ) :
    PrivateIBEWithinQueries Msg n (0, 0) (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) :=
  fun _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `idRevealPrivateAdv` is uniform strict oracle PPT whenever `pred` is `ComputableInPolyTime`.
-/
theorem isPPT_idRevealPrivateAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    (id₀ id₁ : List Bool) (m₀ m₁ : Msg) {pred : List Bool → Bool}
    (hpred : ComputableInPolyTime pred encBits encBool) :
    (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred).IsPPT encMsg where
  choose := (ComputableInPolyTime.const (((id₀, m₀), (id₁, m₁)), [])).isOraclePPTOn
  guess := (hpred.comp (by polytime : ComputableInPolyTime
    (fun x : ℕ × List Bool × List Bool => x.2.2) encGuessInput encBits)).isOraclePPTOn

/-- When `pred` separates ciphertexts for `id₀` vs `id₁`, `idRevealPrivateAdv` achieves exact
advantage `1` in `privateIBEGameOn`. -/
theorem advantage_idRevealPrivateAdv {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (id₀ id₁ : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (id₀, m₀) (id₁, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 id₀ m₀)).support, pred ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 id₁ m₁)).support, pred ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) false n))
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) true n)) =
      1 := by
  have heq : ∀ bit : Bool,
      ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) bit n) =
        PMF.pure bit := by
    intro bit
    refine eval_privateIBEGameOn_pure_pred valid E id₀ id₁ m₀ m₁ [] pred bit n hvalid ?_
    intro keys hkeys ct hct
    cases bit
    · exact h0 keys hkeys ct hct
    · exact h1 keys hkeys ct hct
  rw [heq false, heq true]
  simp [Game.advantage_pure_false_left, Game.succProbability]

/-- Concrete separation between privacy and semantic security: `idTagWordIBE` ignores the message
and outputs `[id.headD false]`, so every semantic-security adversary has exact `0` advantage
over arbitrary `{Within}` while `idRevealPrivateAdv` breaks privacy with exact advantage `1`. -/
@[expose] def idTagWordIBE : WordIBE Bool := fun _ =>
  { setup := pure ([], [])
    keyGen := fun _ _ => pure []
    encrypt := fun _ id _ => pure [id.headD false]
    decrypt := fun _ _ => none }

/-- `idTagWordIBE` is `0`-error semantically secure over arbitrary `{Within}` (hence satisfies
`IBESemanticOn` and `IBESelectiveOn`). -/
theorem ibeSemantic_indistinguishableWithin_idTagWordIBE {Resource : Type}
    (valid : ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool)
    (Within : ℕ → Resource → IBEAdversaryOf Bool → Prop) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid idTagWordIBE A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid idTagWordIBE A.toPrivate true n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  have heq : privateIBEGameOn valid idTagWordIBE A.toPrivate false n =
      privateIBEGameOn valid idTagWordIBE A.toPrivate true n := by
    simp only [privateIBEGameOn_toPrivate, idTagWordIBE, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  rw [heq]
  simp [Game.advantage]

/-- `idTagWordIBE` is NOT private against `idRevealPrivateAdv` over any `{Within}` admitting it
with `ε n r < 1`. -/
theorem not_ibePrivate_indistinguishableWithin_idTagWordIBE {Resource : Type}
    (valid : ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool)
    {Within : ℕ → Resource → PrivateIBEAdversaryOf Bool → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hw : Within n r (idRevealPrivateAdv [false] [true] false false (fun ct => ct.headD false)))
    (hlt : ε n r < 1) (hvalid : valid n [] ([false], false) ([true], false) = true) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (privateIBEGameOn valid idTagWordIBE A false k))
      (fun A k => ProbComp.eval (privateIBEGameOn valid idTagWordIBE A true k)) Within ε := by
  refine not_indistinguishableWithin_of_witness
    (idRevealPrivateAdv [false] [true] false false (fun ct => ct.headD false)) n r hw ?_ hlt
  refine advantage_idRevealPrivateAdv valid idTagWordIBE [false] [true] false false
    (fun ct => ct.headD false) n ?_ ?_ ?_
  · intro keys hkeys
    simp only [idTagWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    exact hvalid
  · intro keys _ ct hct
    simp only [idTagWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl
  · intro keys _ ct hct
    simp only [idTagWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- Unguarded variant of `privateIBEGameOn` that omits the post-execution check forbidding the
challenge identities from appearing in the key-oracle query log. -/
@[expose] noncomputable def unguardedPrivateIBEGameOn {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (adversary : PrivateIBEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp Bool := do
  let keys ← (E n).setup
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (ibeKeyOracle E n keys.2))
    (adversary.choose n keys.1)).run []
  match out₁.1 with
  | (((id₀, m₀), (id₁, m₁)), state) =>
    if valid n keys.1 (id₀, m₀) (id₁, m₁) then
      let ct ← (E n).encrypt keys.1 (if bit then id₁ else id₀) (if bit then m₁ else m₀)
      let out₂ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ibeKeyOracle E n keys.2))
        (adversary.guess n state ct)).run out₁.2
      return out₂.1
    else
      return false

/-- Generic `(1, 0)`-query adversary that queries the key oracle on `queryId`, stores the prefix
of length `keyLen n` in `state`, submits `(targetId, m₀, m₁)`, and runs `pred state ct`. -/
def keyQuerySemanticAdv {Msg : Type} (targetId queryId : List Bool) (m₀ m₁ : Msg)
    (keyLen : ℕ → ℕ) (pred : List Bool → List Bool → Bool) : IBEAdversaryOf Msg where
  choose n _ :=
    (fun sk => ((targetId, m₀, m₁), sk)) <$>
      (List.take (keyLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), queryId))
  guess _ state ct := pure (pred state ct)

/-- `keyQuerySemanticAdv` makes `(1, 0)` key-oracle queries. -/
theorem ibeWithinQueries_keyQuerySemanticAdv {Msg : Type} (targetId queryId : List Bool)
    (m₀ m₁ : Msg) (keyLen : ℕ → ℕ) (pred : List Bool → List Bool → Bool) (n : ℕ) :
    IBEWithinQueries Msg n (1, 0) (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred) := by
  intro _ _ _
  refine ⟨?_, OracleComp.IsCostBounded.pure _ 0⟩
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), queryId)) 1 :=
    ProbOracleComp.isCostBounded_query (fun _ => 1) ((), queryId)
  have hmap : ProbOracleComp.IsQueryBounded
      (List.take (keyLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), queryId)) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hq
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hmap

/-- `keyQuerySemanticAdv` is uniform strict oracle PPT whenever `keyLen` and `pred` are
`ComputableInPolyTime`. -/
theorem isPPT_keyQuerySemanticAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    (targetId queryId : List Bool) (m₀ m₁ : Msg) {keyLen : ℕ → ℕ}
    {pred : List Bool → List Bool → Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun p : List Bool × List Bool => pred p.1 p.2)
      (encProd encBits encBits) encBool) :
    (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).IsPPT encMsg where
  choose := by
    have hq := IsOraclePPTOn.query_take (Operation := Unit) (input := encProd encUnary encBits) ()
      (ComputableInPolyTime.const queryId)
      (hkeyLen.comp (by polytime : ComputableInPolyTime
        (fun x : ℕ × List Bool => x.1) (encProd encUnary encBits) encUnary))
    exact hq.map (by polytime : ComputableInPolyTime
      (fun s : List Bool => ((targetId, m₀, m₁), s)) encBits _)
  guess := (hpred.comp (by polytime : ComputableInPolyTime
    (fun x : ℕ × List Bool × List Bool => (x.2.1, x.2.2))
    encGuessInput (encProd encBits encBits))).isOraclePPTOn

/-- Helper evaluating a single `ibeKeyOracle` mapped query from empty log. -/
private theorem eval_oneQuery_run {Msg α : Type} (E : WordIBE Msg) (n : ℕ) (msk : List Bool)
    (queryId : List Bool) (f : List Bool → α) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ibeKeyOracle E n msk))
      (f <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), queryId))).run []) =
      (ProbComp.eval ((E n).keyGen msk queryId)).bind fun sk => PMF.pure (f sk, [queryId]) := by
  simp only [ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
    run_ibeKeyOracle, StateT.run_map, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

/-- In the real log-checked experiment `privateIBEGameOn`, querying `queryId = targetId` yields
exact `0` advantage (returns `false` in both experiments). -/
theorem advantage_privateIBEGameOn_challengeKeyQuery_zero {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId : List Bool) (m₀ m₁ : Msg) (keyLen : ℕ → ℕ)
    (pred : List Bool → List Bool → Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate true n)) = 0 := by
  have hfalse : ∀ bit : Bool,
      ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate bit n) =
        PMF.pure false := by
    intro bit
    unfold privateIBEGameOn IBEAdversaryOf.toPrivate keyQuerySemanticAdv
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys _ => ?_
    rw [ProbComp.eval_bind]
    simp only [Functor.map_map]
    rw [eval_oneQuery_run, PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun sk _ => ?_
    rw [PMF.pure_bind]
    by_cases hv : valid n keys.1 (targetId, m₀) (targetId, m₁) = true
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun ct _ => ?_
      simp [OracleComp.interpret_pure, StateT.run_pure]
    · simp [hv]
  rw [hfalse false, hfalse true]
  simp [Game.advantage]

/-- Helper evaluating `1`-query `keyQuerySemanticAdv` (`queryId` vs `targetId`, guarded by
`checkLog`). -/
private theorem eval_keyQuerySemanticAdv_aux {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId queryId : List Bool) (m₀ m₁ : Msg) (keyLen : ℕ → ℕ)
    (pred : List Bool → List Bool → Bool) (checkLog bit : Bool) (n : ℕ)
    (hlog : checkLog = false ∨ (checkLog = true ∧ queryId ≠ targetId))
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (hpred : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 queryId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId (if bit then m₁ else m₀))).support,
        pred (List.take (keyLen n) sk) ct = bit) :
    (if checkLog then
      ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate bit n)
     else
      ProbComp.eval (unguardedPrivateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate bit n)) =
      PMF.pure bit := by
  rcases hlog with rfl | ⟨rfl, hne⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold unguardedPrivateIBEGameOn IBEAdversaryOf.toPrivate keyQuerySemanticAdv
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    rw [ProbComp.eval_bind]
    simp only [Functor.map_map]
    rw [eval_oneQuery_run, PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun sk hsk => ?_
    rw [PMF.pure_bind]
    simp only [hvalid keys hkeys, ↓reduceIte, ite_self, ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    simp [OracleComp.interpret_pure, StateT.run_pure, hpred keys hkeys sk hsk ct hct]
  · simp only [↓reduceIte]
    unfold privateIBEGameOn IBEAdversaryOf.toPrivate keyQuerySemanticAdv
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    rw [ProbComp.eval_bind]
    simp only [Functor.map_map]
    rw [eval_oneQuery_run, PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun sk hsk => ?_
    rw [PMF.pure_bind]
    simp only [hvalid keys hkeys, ↓reduceIte, ite_self, ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    simp [OracleComp.interpret_pure, StateT.run_pure, hne.symm, hpred keys hkeys sk hsk ct hct]

/-- In `unguardedPrivateIBEGameOn` (when querying the challenge identity's secret key is permitted),
`keyQuerySemanticAdv` achieves exact advantage `1` with `1` query whenever `pred` decrypts. -/
theorem advantage_unguardedPrivateIBEGameOn_challengeKeyQuery_eq_one {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId : List Bool) (m₀ m₁ : Msg) (keyLen : ℕ → ℕ)
    (pred : List Bool → List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 targetId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support,
        pred (List.take (keyLen n) sk) ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 targetId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support,
        pred (List.take (keyLen n) sk) ct = true) :
    Game.advantage
      (ProbComp.eval (unguardedPrivateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (unguardedPrivateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate true n)) = 1 := by
  have heq : ∀ bit : Bool,
      ProbComp.eval (unguardedPrivateIBEGameOn valid E
        (keyQuerySemanticAdv targetId targetId m₀ m₁ keyLen pred).toPrivate bit n) =
        PMF.pure bit := fun bit => by
    have h := eval_keyQuerySemanticAdv_aux valid E targetId targetId m₀ m₁ keyLen pred
      false bit n (Or.inl rfl) hvalid
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h fun keys hkeys sk hsk ct hct => by
      cases bit
      · exact h0 keys hkeys sk hsk ct hct
      · exact h1 keys hkeys sk hsk ct hct
  rw [heq false, heq true]
  simp [Game.advantage_pure_false_left, Game.succProbability]

/-- In the **real** log-checked `privateIBEGameOn`, if a distinct word `aliasId ≠ targetId` returns
a key enabling `pred` to distinguish `m₀` from `m₁` under `targetId` (e.g., canonicalization bug),
`keyQuerySemanticAdv` makes `(1, 0)` queries, is `IsPPT`, and achieves exact advantage `1`. -/
theorem advantage_privateIBEGameOn_aliasKeyQuery_eq_one {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId aliasId : List Bool) (hne : aliasId ≠ targetId)
    (m₀ m₁ : Msg) (keyLen : ℕ → ℕ) (pred : List Bool → List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support,
        pred (List.take (keyLen n) sk) ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support,
        pred (List.take (keyLen n) sk) ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred).toPrivate true n)) = 1 := by
  have heq : ∀ bit : Bool,
      ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred).toPrivate bit n) =
        PMF.pure bit := fun bit => by
    have h := eval_keyQuerySemanticAdv_aux valid E targetId aliasId m₀ m₁ keyLen pred
      true bit n (Or.inr ⟨rfl, hne⟩) hvalid
    simp only [↓reduceIte] at h
    exact h fun keys hkeys sk hsk ct hct => by
      cases bit
      · exact h0 keys hkeys sk hsk ct hct
      · exact h1 keys hkeys sk hsk ct hct
  rw [heq false, heq true]
  simp [Game.advantage_pure_false_left, Game.succProbability]

/-- Arbitrary-`{Within}` concrete refutation of real `privateIBEGameOn` (and `IBESemanticOn` /
`IBEPrivateOn`) via key-aliasing query `aliasId ≠ targetId`. -/
theorem not_ibeSemantic_indistinguishableWithin_aliasKey {Msg Resource : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {Within : ℕ → Resource → IBEAdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (targetId aliasId : List Bool) (hne : aliasId ≠ targetId) (m₀ m₁ : Msg)
    (keyLen : ℕ → ℕ) (pred : List Bool → List Bool → Bool) (n : ℕ) (r : Resource)
    (hw : Within n r (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred)) (hlt : ε n r < 1)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support,
        pred (List.take (keyLen n) sk) ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support,
        pred (List.take (keyLen n) sk) ct = true) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false k))
      (fun A k => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true k)) Within ε :=
  not_indistinguishableWithin_of_witness (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred)
    n r hw (advantage_privateIBEGameOn_aliasKeyQuery_eq_one valid E targetId aliasId hne
      m₀ m₁ keyLen pred n hvalid h0 h1) hlt

/-- Asymptotic refutation of `IBESemanticOn` when an alias identity `aliasId ≠ targetId` yields a
key that distinguishes `m₀` from `m₁`. -/
theorem not_ibeSemanticOn_aliasKey {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    (targetId aliasId : List Bool) (hne : aliasId ≠ targetId) (m₀ m₁ : Msg)
    (keyLen : ℕ → ℕ) (pred : List Bool → List Bool → Bool)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun p : List Bool × List Bool => pred p.1 p.2)
      (encProd encBits encBits) encBool)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId, m₀) (targetId, m₁) = true)
    (h0 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₀)).support,
        pred (List.take (keyLen n) sk) ct = false)
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 aliasId)).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 targetId m₁)).support,
        pred (List.take (keyLen n) sk) ct = true) :
    ¬ IBESemanticOn valid encMsg E := by
  intro hsem
  have hneg := hsem (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred)
    (isPPT_keyQuerySemanticAdv encMsg targetId aliasId m₀ m₁ hkeyLen hpred)
  have hconst : ∀ n, Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId aliasId m₀ m₁ keyLen pred).toPrivate true n)) = 1 :=
    fun n => advantage_privateIBEGameOn_aliasKeyQuery_eq_one valid E targetId aliasId hne
      m₀ m₁ keyLen pred n (hvalid n) (h0 n) (h1 n)
  exact not_negligible_one (hneg.congr hconst)

/-- Asymptotic refutation of `IBEPrivateOn` via `idRevealPrivateAdv`. -/
theorem not_ibePrivateOn_idReveal {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    (id₀ id₁ : List Bool) (m₀ m₁ : Msg) (pred : List Bool → Bool)
    (hpred : ComputableInPolyTime pred encBits encBool)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (id₀, m₀) (id₁, m₁) = true)
    (h0 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 id₀ m₀)).support, pred ct = false)
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 id₁ m₁)).support, pred ct = true) :
    ¬ IBEPrivateOn valid encMsg E := by
  intro hpriv
  have hneg := hpriv (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred)
    (isPPT_idRevealPrivateAdv encMsg id₀ id₁ m₀ m₁ hpred)
  have hconst : ∀ n, Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) false n))
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) true n)) =
      1 := fun n =>
    advantage_idRevealPrivateAdv valid E id₀ id₁ m₀ m₁ pred n (hvalid n) (h0 n) (h1 n)
  exact not_negligible_one (hneg.congr hconst)

/-- Concrete `IBE.Correct` masked-pad `WordIBE Bool` whose `keyGen` ignores the queried identity:
`privateIBEGameOn` assigns `0` advantage to `keyQuerySemanticAdv` when querying `targetId`, while
`unguardedPrivateIBEGameOn` assigns advantage `1` and querying a distinct `aliasId` breaks real
`privateIBEGameOn` with exact advantage `1`. -/
@[expose] def maskedPadWordIBE : WordIBE Bool := fun _ =>
  { setup := pure ([true], [true])
    keyGen := fun msk _ => pure msk
    encrypt := fun mpk _ m => pure [xor (mpk.headD false) m]
    decrypt := fun sk ct => some (xor (sk.headD false) (ct.headD false)) }

/-- `maskedPadWordIBE` is correct (`IBE.Correct`). -/
theorem ibeCorrect_maskedPadWordIBE (n : ℕ) : (maskedPadWordIBE n).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
  subst hkeys hsk hct
  cases m <;> rfl

/-- In `unguardedPrivateIBEGameOn`, querying `targetId`'s own key gives exact advantage `1` on
`maskedPadWordIBE`. -/
theorem advantage_unguarded_maskedPadWordIBE_eq_one
    (valid : ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool) (targetId : List Bool)
    (n : ℕ) (hvalid : valid n [true] (targetId, false) (targetId, true) = true) :
    Game.advantage
      (ProbComp.eval (unguardedPrivateIBEGameOn valid maskedPadWordIBE
        (keyQuerySemanticAdv targetId targetId false true (fun _ => 1)
          (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate false n))
      (ProbComp.eval (unguardedPrivateIBEGameOn valid maskedPadWordIBE
        (keyQuerySemanticAdv targetId targetId false true (fun _ => 1)
          (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate true n)) = 1 := by
  refine advantage_unguardedPrivateIBEGameOn_challengeKeyQuery_eq_one valid maskedPadWordIBE
    targetId false true (fun _ => 1) (fun sk ct => xor (sk.headD false) (ct.headD false)) n
    ?_ ?_ ?_
  · intro keys hkeys
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    exact hvalid
  · intro keys hkeys sk hsk ct hct
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    rfl
  · intro keys hkeys sk hsk ct hct
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    rfl

/-- In the real `privateIBEGameOn`, querying an alias identity `aliasId ≠ targetId` breaks
`maskedPadWordIBE` with exact advantage `1` (while querying `targetId` gives `0` advantage). -/
theorem advantage_alias_maskedPadWordIBE_eq_one
    (valid : ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool)
    (targetId aliasId : List Bool) (hne : aliasId ≠ targetId) (n : ℕ)
    (hvalid : valid n [true] (targetId, false) (targetId, true) = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid maskedPadWordIBE
        (keyQuerySemanticAdv targetId aliasId false true (fun _ => 1)
          (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid maskedPadWordIBE
        (keyQuerySemanticAdv targetId aliasId false true (fun _ => 1)
          (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate true n)) = 1 := by
  refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one valid maskedPadWordIBE targetId aliasId hne
    false true (fun _ => 1) (fun sk ct => xor (sk.headD false) (ct.headD false)) n ?_ ?_ ?_
  · intro keys hkeys
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    exact hvalid
  · intro keys hkeys sk hsk ct hct
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    rfl
  · intro keys hkeys sk hsk ct hct
    simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    rfl

end Encryption

end Cslib.Crypto
