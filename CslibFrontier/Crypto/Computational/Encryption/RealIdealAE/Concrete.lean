/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security of real-or-ideal authenticated encryption

Concrete query-bounded and PPT+query-bounded equivalences between real-or-ideal authenticated
encryption (`aeRealGame` vs `aeIdealGame`) and the combination of chosen-ciphertext security
(`ccaGame`) and ciphertext integrity (`ciGame`), together with backward concrete transfers to
`INDCPA`, `CiphertextIntegrity`, `INDCCA`, and `AuthenticatedEncryption`, exact lossless
(`εCCA + εCI`) bounds when at most `1` decryption query is issued, asymptotic recovery, and
certified `1`-query forgery and plaintext-check attacks.

## Main definitions

* `Cslib.Crypto.AEWithinQueries`: separate encryption (`r.1`) and decryption (`r.2`) oracle
  query budgets for `CCAAdversary`.
* `Cslib.Crypto.AEWithinPPTQueries`: combines `IsOraclePPT encBool` with `AEWithinQueries`.
* `Cslib.Crypto.aeForgeAdversary`: `1`-decryption-query distinguisher testing ciphertext
  validity.
* `Cslib.Crypto.aeEncryptCheckAdversary`: `1`-encryption-query distinguisher testing a predicate
  on a bounded ciphertext prefix.

## Main results

* `Cslib.Crypto.aeWithinQueries_aeToCCAAdversary`,
  `Cslib.Crypto.aeWithinQueries_cpaToAEAdversary`,
  `Cslib.Crypto.aeWithinQueries_ciToAEAdversary`: exact encryption/decryption query preservation.
* `Cslib.Crypto.realIdealAE_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries_le_one`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_pptQueries`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_pptQueries_le_one`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_isPPT_queries`: concrete forward transfers.
* `Cslib.Crypto.cpa_indistinguishableWithin_queries`,
  `Cslib.Crypto.ci_succWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries_le_one`: concrete backward transfers.
* `Cslib.Crypto.realIdealAE_of_concrete`,
  `Cslib.Crypto.realIdealAE_consequences_of_concrete`: asymptotic recovery in both directions.
* `Cslib.Crypto.not_realIdealAE_indistinguishableWithin_of_forge`,
  `Cslib.Crypto.not_realIdealAE_indistinguishableWithin_of_encryptCheck`: arbitrary-resource
  `1`-query refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1–9.4 (printed pp. 360–369).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Resource classes and monotonicity -/

/-- Separate encryption-query (`r.1`) and decryption-query (`r.2`) budgets for a `CCAAdversary` on
empty auxiliary input at security parameter `n`. -/
@[expose] def AEWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  SymmetricCipher.IsEncryptionQueryBounded (adversary n []) r.1 ∧
    SymmetricCipher.IsDecryptionQueryBounded (adversary n []) r.2

/-- Resource monotonicity for `AEWithinQueries`. -/
theorem AEWithinQueries.mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} (hqe : r₁.1 ≤ r₂.1)
    (hqd : r₁.2 ≤ r₂.2) {adversary : CCAAdversary}
    (h : AEWithinQueries n r₁ adversary) :
    AEWithinQueries n r₂ adversary :=
  ⟨h.1.mono hqe, h.2.mono hqd⟩

/-- Uniform strict oracle PPT admissibility paired with separate `(Qe, Qd)` encryption and
decryption query budgets. -/
@[expose] def AEWithinPPTQueries (n : ℕ) (r : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  IsOraclePPT encBool adversary ∧ AEWithinQueries n r adversary

/-- Resource monotonicity for `AEWithinPPTQueries`. -/
theorem AEWithinPPTQueries.mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} (hqe : r₁.1 ≤ r₂.1)
    (hqd : r₁.2 ≤ r₂.2) {adversary : CCAAdversary}
    (h : AEWithinPPTQueries n r₁ adversary) :
    AEWithinPPTQueries n r₂ adversary :=
  ⟨h.1, h.2.mono hqe hqd⟩

/-! ### Query-budget and PPT preservation for reductions -/

private theorem isCostBounded_zero {Query α : Type} {spec : OracleSpec Query}
    (program : ProbOracleComp spec α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ : Query => 0) program 0 := by
  induction program with
  | pure a => exact .pure a 0
  | liftBind q cont ih =>
    cases q <;> exact (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨le_rfl, fun a => ih a⟩

/-- `aeToCCAAdversary` preserves encryption-query budgets. -/
theorem isEncryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qe : ℕ} (aux : List Bool)
    (hq : SymmetricCipher.IsEncryptionQueryBounded (adversary n []) Qe) :
    SymmetricCipher.IsEncryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n aux) Qe := by
  dsimp only [SymmetricCipher.aeToCCAAdversary, SymmetricCipher.IsEncryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := Qe) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  refine ProbOracleComp.IsCostBounded.run_interpret
    (cost' := fun req : Bool × List Bool => if req.1 = true then 0 else 1)
    (cost := fun req : Bool × List Bool => if req.1 = true then 0 else 1) (fun req _ => ?_) hq ()
  dsimp only [SymmetricCipher.aeToCCAHandler, StateT.run]
  split_ifs with hdec
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp

/-- `aeToCCAAdversary` preserves decryption-query budgets. -/
theorem isDecryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qd : ℕ} (aux : List Bool)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) Qd) :
    SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n aux) Qd := by
  dsimp only [SymmetricCipher.aeToCCAAdversary, SymmetricCipher.IsDecryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := Qd) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  refine ProbOracleComp.IsCostBounded.run_interpret
    (cost' := fun req : Bool × List Bool => if req.1 = true then 1 else 0)
    (cost := fun req : Bool × List Bool => if req.1 = true then 1 else 0) (fun req _ => ?_) hq ()
  dsimp only [SymmetricCipher.aeToCCAHandler, StateT.run]
  split_ifs with hdec
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp

/-- `aeToCCAAdversary` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : CCAAdversary} {n : ℕ} {r : ℕ × ℕ}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
  ⟨isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.1,
    isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.2⟩

/-- `cpaToAEAdversary` makes at most `Qe` encryption queries when `adversary` makes at most
`Qe` CPA queries. -/
theorem isEncryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (aux : List Bool)
    (hq : (adversary n []).IsQueryBounded Qe) :
    SymmetricCipher.IsEncryptionQueryBounded
      (SymmetricCipher.cpaToAEAdversary ctBound bit adversary n aux) Qe := by
  dsimp only [SymmetricCipher.cpaToAEAdversary, SymmetricCipher.IsEncryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := Qe) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun req _ => ?_) hq ()
  dsimp only [SymmetricCipher.cpaToAEHandler, StateT.run]
  by_cases hcond : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hcond, ↓reduceIte]
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ 1

/-- `cpaToAEAdversary` issues `0` decryption queries. -/
theorem isDecryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.cpaToAEAdversary ctBound bit adversary n aux) 0 := by
  dsimp only [SymmetricCipher.cpaToAEAdversary, SymmetricCipher.IsDecryptionQueryBounded]
  refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => .pure _ 0
  refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 0) (fun req _ => ?_)
    (isCostBounded_zero (adversary n [])) ()
  dsimp only [SymmetricCipher.cpaToAEHandler, StateT.run]
  by_cases hcond : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hcond, ↓reduceIte]
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ 0

/-- `cpaToAEAdversary` satisfies `AEWithinQueries n (Qe, 0)` whenever `adversary` makes at most
`Qe` CPA queries. -/
theorem aeWithinQueries_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 0) (SymmetricCipher.cpaToAEAdversary ctBound bit adversary) :=
  ⟨isEncryptionQueryBounded_cpaToAEAdversary ctBound bit [] hq,
    isDecryptionQueryBounded_cpaToAEAdversary ctBound bit adversary n []⟩

/-- `ciToAEAdversary` makes at most `Qe` encryption queries when `adversary` makes at most `Qe`
CI encryption queries. -/
theorem isEncryptionQueryBounded_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (aux : List Bool)
    (hq : (adversary n []).IsQueryBounded Qe) :
    SymmetricCipher.IsEncryptionQueryBounded
      (SymmetricCipher.ciToAEAdversary ctBound adversary n aux) Qe := by
  dsimp only [SymmetricCipher.ciToAEAdversary, SymmetricCipher.IsEncryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := Qe) (m := 0) ?_ fun out => ?_).mono (by omega)
  · refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun req _ => ?_) hq ()
    dsimp only [SymmetricCipher.ciToAEHandler, StateT.run]
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => .pure _ 0
    rw [OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp

/-- `ciToAEAdversary` issues at most `1` decryption query. -/
theorem isDecryptionQueryBounded_ciToAEAdversary (ctBound : ℕ → ℕ)
    (adversary : CIAdversary) (n : ℕ) (aux : List Bool) :
    SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.ciToAEAdversary ctBound adversary n aux) 1 := by
  dsimp only [SymmetricCipher.ciToAEAdversary, SymmetricCipher.IsDecryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 1) ?_ fun out => ?_).mono (by omega)
  · refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 0) (fun req _ => ?_)
      (isCostBounded_zero (adversary n [])) ()
    dsimp only [SymmetricCipher.ciToAEHandler, StateT.run]
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0).mono
      (by omega)
    rw [OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp

/-- `ciToAEAdversary` satisfies `AEWithinQueries n (Qe, 1)` whenever `adversary` makes at most `Qe`
CI encryption queries. -/
theorem aeWithinQueries_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 1) (SymmetricCipher.ciToAEAdversary ctBound adversary) :=
  ⟨isEncryptionQueryBounded_ciToAEAdversary ctBound [] hq,
    isDecryptionQueryBounded_ciToAEAdversary ctBound adversary n []⟩

attribute [local fun_prop]
  SymmetricCipher.encCCAToCIState_rem_polyTime
  SymmetricCipher.encCCAToCIState_hasCaptured_polyTime
  SymmetricCipher.encCCAToCIState_candidate_polyTime
  SymmetricCipher.encCCAToCIState_mk_polyTime

/-- Fixed-index `ccaToCIAtIndexAdversary` preserves `IsOraclePPT encBits`. -/
theorem isOraclePPT_ccaToCIAtIndexAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) (j : ℕ) (bit : Bool)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBits (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adversary) := by
  have hrun : IsOraclePPTOn (encProd encUnary encBits)
      (encProd encBool SymmetricCipher.encCCAToCIState)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (SymmetricCipher.ccaToCIHandler caller.1 (ctBound caller.1) bit))
          (adversary caller.1 [])).run (ProbOracleComp.PlantedState.init j [])) := by
    apply IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth hadversary
      (operationEncoding := encBool)
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (initial := fun _ : ℕ × List Bool => ProbOracleComp.PlantedState.init j ([] : List Bool))
      (growth := fun _ query => query.length + 4)
      (by polytime) (by cases bit <;> ppt [SymmetricCipher.ccaToCIHandler])
      (by dsimp only [ProbOracleComp.PlantedState.init]; fun_prop)
      (fun _ _ => True) (fun _ => trivial)
      (PolyBounded.of_forall_le 4 1 fun ⟨_, w⟩ => by
        simp only [length_encProd, encBits_apply, pow_one]; lia)
    intro caller request state _ result hresult
    supp_cases hresult [SymmetricCipher.ccaToCIHandler] with
      ⟨-, rfl, rfl⟩ |
        ⟨-, ⟨-, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ |
          ⟨-, ⟨-, _, ⟨-, -, rfl⟩, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩⟩
    · exact ⟨trivial, Nat.le_add_right _ _⟩
    · exact ⟨trivial, by enc_len [SymmetricCipher.encCCAToCIState_apply,
        SymmetricCipher.encCCAToCIStateFields]⟩
    · exact ⟨trivial, by enc_len [SymmetricCipher.encCCAToCIState_apply,
        SymmetricCipher.encCCAToCIStateFields]⟩
    · exact ⟨trivial, Nat.le_add_right _ _⟩
    · exact ⟨trivial, Nat.le_add_right _ _⟩
  ppt [SymmetricCipher.ccaToCIAtIndexAdversary]

/-! ### Exact `Qd ≤ 1` and concrete forward transfers (`INDCCA + CI → RealIdealAE`) -/

/-- When the lifted adversary makes at most `1` decryption query at parameter `n`, the real/ideal
advantage is bounded directly by the CCA advantage plus a single CI winning probability (avoiding
the `dyadicSize 0 = 2` index-sampling overhead). -/
theorem advantage_aeRealGame_aeIdealGame_le_of_le_one (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n []) 1)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ ct,
      ((encOption encBits) (E.decrypt n k ct)).length ≤ decBound n ct) :
    (Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
        (ProbComp.eval (E.aeIdealGame adversary n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
          false n))
        (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
          true n)) : ℝ) +
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 true
          (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)) n)) : ℝ) := by
  have hsum := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 1)
    (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) true n hq hctBound
  simp only [Finset.range_one, Finset.sum_singleton] at hsum
  have hreal := E.eval_ccaGame_aeToCCAAdversary ctBound decBound adversary n hctBound hdecBound
  have hideal := E.eval_ccaRejectGame_aeToCCAAdversary ctBound decBound adversary n hctBound
  rw [← hreal, ← hideal]
  game_trans
    [ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
      true n)]
    using [le_rfl, hsum]

/-- Generic concrete forward transfer from `INDCCA` and `CiphertextIntegrity` to `RealIdealAE`
over arbitrary resource classes `CCAWithin`, `CIWithin`, `AEWithin`. -/
theorem realIdealAE_indistinguishableWithin_of_reduction_le
    {ResourceCCA ResourceCI ResourceAE : Type*}
    {CCAWithin : ℕ → ResourceCCA → CCAAdversary → Prop}
    {CIWithin : ℕ → ResourceCI → CIAdversary → Prop}
    {AEWithin : ℕ → ResourceAE → CCAAdversary → Prop}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ ct,
      ((encOption encBits) (E.decrypt n k ct)).length ≤ decBound n ct)
    {εCCA : ℕ → ResourceCCA → ℝ≥0} {εCI : ℕ → ResourceCI → ℝ≥0}
    {εAE : ℕ → ResourceAE → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      CCAWithin εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      CIWithin εCI)
    (Qd : ℕ → ResourceAE → ℕ)
    (toCCAResource : ℕ → ResourceAE → ResourceCCA)
    (toCIResource : ℕ → ResourceAE → ResourceCI)
    (hQd : ∀ n r adversary, AEWithin n r adversary →
      SymmetricCipher.IsDecryptionQueryBounded
        (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n []) (Qd n r))
    (hWithinCCA : ∀ n r adversary, AEWithin n r adversary →
      CCAWithin n (toCCAResource n r) (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary))
    (hWithinCI : ∀ n r adversary, AEWithin n r adversary →
      CIWithin n (toCIResource n r) (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r)
        true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)))
    (hEps : ∀ n r, εCCA n (toCCAResource n r) +
      (dyadicSize (Qd n r - 1) : ℝ≥0) * εCI n (toCIResource n r) ≤ εAE n r) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithin εAE := by
  intro n r adversary hadv
  have hle := E.advantage_aeRealGame_aeIdealGame_le ctBound (fun m => Qd m r) decBound adversary n
    (hQd n r adversary hadv) (hctBound n) (hdecBound n)
  have hcca : (Game.advantage
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        false n))
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        true n)) : ℝ) ≤ εCCA n (toCCAResource n r) :=
    mod_cast hCCA n (toCCAResource n r) _ (hWithinCCA n r adversary hadv)
  have hci : (Game.succProbability (ProbComp.eval (E.ciGame
      (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r) true
        (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)) n)) : ℝ) ≤
      εCI n (toCIResource n r) :=
    mod_cast hCI n (toCIResource n r) _ (hWithinCI n r adversary hadv)
  have hmul : (dyadicSize (Qd n r - 1) : ℝ) *
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r) true
          (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)) n)) : ℝ) ≤
      (dyadicSize (Qd n r - 1) : ℝ) * (εCI n (toCIResource n r) : ℝ) :=
    mul_le_mul_of_nonneg_left hci (Nat.cast_nonneg _)
  have htotal : (Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
      (ProbComp.eval (E.aeIdealGame adversary n)) : ℝ) ≤
      (εCCA n (toCCAResource n r) : ℝ) +
        (dyadicSize (Qd n r - 1) : ℝ) * (εCI n (toCIResource n r) : ℝ) :=
    hle.trans (add_le_add hcca hmul)
  exact_mod_cast htotal.trans (by exact_mod_cast hEps n r)

/-- Concrete `(Qe, Qd)` forward transfer from `INDCCA` and `CiphertextIntegrity` to `RealIdealAE`.
A `(Qe, Qd)` real/ideal adversary reduces to a `(Qe, Qd)` CCA adversary and a `Qe`-query CI
adversary with factor `dyadicSize (Qd - 1)` on the CI error. -/
theorem realIdealAE_indistinguishableWithin_queries
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries (fun n r => εCCA n r + dyadicSize (r.2 - 1) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  refine realIdealAE_indistinguishableWithin_of_reduction_le E ctBound decBound hctBound hdecBound
    hCCA hCI (fun _ r => r.2) (fun _ r => r) (fun _ r => r.1)
    (fun _ _ _ hadv => isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (fun _ _ _ hadv => aeWithinQueries_aeToCCAAdversary ctBound decBound hadv)
    (fun n r adversary hadv =>
      SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
        (fun _ => r.2) true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
        (isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.1))
    fun _ _ => le_rfl

/-- Lossless `Qd ≤ 1` specialization of `realIdealAE_indistinguishableWithin_queries` without the
`dyadicSize 0 = 2` overhead. -/
theorem realIdealAE_indistinguishableWithin_queries_le_one
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary)
      (fun n q => εCCA n (q, 1) + εCI n q) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n q adversary hadv
  have hqd := isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound (adversary := adversary)
    (n := n) (Qd := 1) [] hadv.2
  have hle := advantage_aeRealGame_aeIdealGame_le_of_le_one E ctBound decBound adversary n hqd
    (hctBound n) (hdecBound n)
  have hcca : (Game.advantage
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        false n))
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        true n)) : ℝ) ≤ εCCA n (q, 1) :=
    mod_cast hCCA n (q, 1) _ (aeWithinQueries_aeToCCAAdversary ctBound decBound hadv)
  have hci : (Game.succProbability (ProbComp.eval (E.ciGame
      (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 true
        (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)) n)) : ℝ) ≤ εCI n q := by
    refine mod_cast hCI n q _ ?_
    exact SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
      ctBound 0 true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
      (isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.1)
  exact_mod_cast hle.trans (add_le_add hcca hci)

/-- Concrete `(PPT, Qe, Qd)` forward transfer from `INDCCA` and `CiphertextIntegrity` to
`RealIdealAE`. -/
theorem realIdealAE_indistinguishableWithin_pptQueries
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinPPTQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n q adversary => IsOraclePPT encBits adversary ∧ Game.WithinQueries n q adversary) εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinPPTQueries (fun n r => εCCA n r + dyadicSize (r.2 - 1) * εCI n r.1) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecPoly, hdecBound⟩ := E.exists_decryption_length_bound
  refine realIdealAE_indistinguishableWithin_of_reduction_le E ctBound decBound hctBound hdecBound
    hCCA hCI (fun _ r => r.2) (fun _ r => r) (fun _ r => r.1)
    (fun _ _ _ hadv => isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2.2)
    (fun _ _ _ hadv => ⟨SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1,
      aeWithinQueries_aeToCCAAdversary ctBound decBound hadv.2⟩)
    (fun n r adversary hadv => by
      have hppt : IsOraclePPT encBool
          (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
        SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1
      have hQdPoly : ComputableInPolyTime (fun _ : ℕ => r.2) encUnary encUnary :=
        ComputableInPolyTime.const r.2
      exact ⟨SymmetricCipher.isOraclePPT_ccaToCIAdversary hctPoly hQdPoly true hppt,
        SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
          (fun _ => r.2) true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
          (isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2.1)⟩)
    fun _ _ => le_rfl

/-- Lossless `Qd ≤ 1` specialization of `realIdealAE_indistinguishableWithin_pptQueries` without
the `dyadicSize 0 = 2` overhead. -/
theorem realIdealAE_indistinguishableWithin_pptQueries_le_one
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinPPTQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n q adversary => IsOraclePPT encBits adversary ∧ Game.WithinQueries n q adversary) εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun n q adversary => AEWithinPPTQueries n (q, 1) adversary)
      (fun n q => εCCA n (q, 1) + εCI n q) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecPoly, hdecBound⟩ := E.exists_decryption_length_bound
  intro n q adversary hadv
  have hqd := isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound (adversary := adversary)
    (n := n) (Qd := 1) [] hadv.2.2
  have hle := advantage_aeRealGame_aeIdealGame_le_of_le_one E ctBound decBound adversary n hqd
    (hctBound n) (hdecBound n)
  have hcca : (Game.advantage
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        false n))
      (ProbComp.eval (E.ccaGame (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)
        true n)) : ℝ) ≤ εCCA n (q, 1) :=
    mod_cast hCCA n (q, 1) _ ⟨SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1,
      aeWithinQueries_aeToCCAAdversary ctBound decBound hadv.2⟩
  have hci : (Game.succProbability (ProbComp.eval (E.ciGame
      (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 true
        (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary)) n)) : ℝ) ≤ εCI n q := by
    refine mod_cast hCI n q _ ⟨?_, ?_⟩
    · exact isOraclePPT_ccaToCIAtIndexAdversary hctPoly 0 true
        (SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1)
    · exact SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
        ctBound 0 true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
        (isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2.1)
  exact_mod_cast hle.trans (add_le_add hcca hci)

/-- Forward concrete `IsOraclePPT` transfer when `INDCCA` and `CiphertextIntegrity` each hold
for all `IsOraclePPT` adversaries (tracking only the decryption-query budget `qd` needed to sample
the guessed decryption index). -/
theorem realIdealAE_indistinguishableWithin_isPPT_queries
    {ResourceCCA ResourceCI : Type*}
    (E : SymmetricCipher) {εCCA : ℕ → ResourceCCA → ℝ≥0} {εCI : ℕ → ResourceCI → ℝ≥0}
    (rCCA : ResourceCCA) (rCI : ResourceCI)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      (fun _ _ => IsOraclePPT encBool) εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun _ _ => IsOraclePPT encBits) εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun n qd adversary => IsOraclePPT encBool adversary ∧
        SymmetricCipher.IsDecryptionQueryBounded (adversary n []) qd)
      (fun n qd => εCCA n rCCA + dyadicSize (qd - 1) * εCI n rCI) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecPoly, hdecBound⟩ := E.exists_decryption_length_bound
  refine realIdealAE_indistinguishableWithin_of_reduction_le E ctBound decBound hctBound hdecBound
    hCCA hCI (fun _ qd => qd) (fun _ _ => rCCA) (fun _ _ => rCI)
    (fun _ _ _ hadv => isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (fun _ _ _ hadv => SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1)
    (fun _ qd _ hadv =>
      SymmetricCipher.isOraclePPT_ccaToCIAdversary hctPoly (ComputableInPolyTime.const qd) true
        (SymmetricCipher.isOraclePPT_aeToCCAAdversary hctPoly hdecPoly hadv.1))
    fun _ _ => le_rfl

/-! ### Backward concrete transfers (`RealIdealAE → INDCPA, CI, INDCCA, AE`) -/

/-- Generic concrete reduction from `RealIdealAE` (`Game.IndistinguishableWithin`) to `INDCPA`
over arbitrary resource classes `AEWithin`, `CPAWithin`. -/
theorem cpa_indistinguishableWithin_of_realIdealAE_le
    {ResourceAE ResourceCPA : Type*}
    {AEWithin : ℕ → ResourceAE → CCAAdversary → Prop}
    {CPAWithin : ℕ → ResourceCPA → OracleDistinguisher → Prop}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {εAE : ℕ → ResourceAE → ℝ≥0} {εCPA : ℕ → ResourceCPA → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithin εAE)
    (toAEResource : ℕ → ResourceCPA → ResourceAE)
    (hWithin : ∀ n r adversary (bit : Bool), CPAWithin n r adversary →
      AEWithin n (toAEResource n r) (SymmetricCipher.cpaToAEAdversary ctBound bit adversary))
    (hEps : ∀ n r, 2 * εAE n (toAEResource n r) ≤ εCPA n r) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      CPAWithin εCPA := by
  intro n r adversary hadv
  have hle := E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)
  have h0 := hAE n (toAEResource n r) _ (hWithin n r adversary false hadv)
  have h1 := hAE n (toAEResource n r) _ (hWithin n r adversary true hadv)
  calc
    Game.advantage (ProbComp.eval (E.cpaGame adversary false n))
        (ProbComp.eval (E.cpaGame adversary true n))
      ≤ εAE n (toAEResource n r) + εAE n (toAEResource n r) := hle.trans (add_le_add h0 h1)
    _ = 2 * εAE n (toAEResource n r) := (two_mul _).symm
    _ ≤ εCPA n r := hEps n r

/-- Concrete query-bounded `RealIdealAE → INDCPA` transfer (`(q, 0)` AE queries, `2 * εAE` loss). -/
theorem cpa_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      Game.WithinQueries (fun n q => 2 * εAE n (q, 0)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact cpa_indistinguishableWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ q => (q, 0))
    (fun _ _ _ bit hq => aeWithinQueries_cpaToAEAdversary ctBound bit hq) fun _ _ => le_rfl

/-- Concrete `(PPT, q)` `RealIdealAE → INDCPA` transfer (`2 * εAE n (q, 0)` loss). -/
theorem cpa_indistinguishableWithin_pptQueries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinPPTQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      (fun n q => 2 * εAE n (q, 0)) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact cpa_indistinguishableWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ q => (q, 0))
    (fun _ _ _ bit hadv => ⟨SymmetricCipher.isOraclePPT_cpaToAEAdversary hctPoly bit hadv.1,
      aeWithinQueries_cpaToAEAdversary ctBound bit hadv.2⟩)
    fun _ _ => le_rfl

/-- Concrete `IsOraclePPT` `RealIdealAE → INDCPA` transfer. -/
theorem cpa_indistinguishableWithin_isPPT
    {Resource : Type*} (E : SymmetricCipher) {εAE : ℕ → Resource → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun _ _ => IsOraclePPT encBool) εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      (fun _ _ => IsOraclePPT encBool) (fun n r => 2 * εAE n r) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact cpa_indistinguishableWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ r => r)
    (fun _ _ _ bit hadv => SymmetricCipher.isOraclePPT_cpaToAEAdversary hctPoly bit hadv)
    fun _ _ => le_rfl

/-- Generic concrete reduction from `RealIdealAE` to `CiphertextIntegrity` (`Game.SuccWithin`)
over arbitrary resource classes `AEWithin`, `CIWithin`. -/
theorem ci_succWithin_of_realIdealAE_le
    {ResourceAE ResourceCI : Type*}
    {AEWithin : ℕ → ResourceAE → CCAAdversary → Prop}
    {CIWithin : ℕ → ResourceCI → CIAdversary → Prop}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {εAE : ℕ → ResourceAE → ℝ≥0} {εCI : ℕ → ResourceCI → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithin εAE)
    (toAEResource : ℕ → ResourceCI → ResourceAE)
    (hWithin : ∀ n r adversary, CIWithin n r adversary →
      AEWithin n (toAEResource n r) (SymmetricCipher.ciToAEAdversary ctBound adversary))
    (hEps : ∀ n r, εAE n (toAEResource n r) ≤ εCI n r) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      CIWithin εCI := by
  intro n r adversary hadv
  rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)]
  exact (hAE n (toAEResource n r) _ (hWithin n r adversary hadv)).trans (hEps n r)

/-- Concrete query-bounded `RealIdealAE → CiphertextIntegrity` transfer (`(q, 1)` AE queries). -/
theorem ci_succWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries (fun n q => εAE n (q, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact ci_succWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ q => (q, 1))
    (fun _ _ _ hq => aeWithinQueries_ciToAEAdversary ctBound hq) fun _ _ => le_rfl

/-- Concrete `(PPT, q)` `RealIdealAE → CiphertextIntegrity` transfer (`(q, 1)` AE queries). -/
theorem ci_succWithin_pptQueries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinPPTQueries εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n q adversary => IsOraclePPT encBits adversary ∧ Game.WithinQueries n q adversary)
      (fun n q => εAE n (q, 1)) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact ci_succWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ q => (q, 1))
    (fun _ _ _ hadv => ⟨SymmetricCipher.isOraclePPT_ciToAEAdversary hctPoly hadv.1,
      aeWithinQueries_ciToAEAdversary ctBound hadv.2⟩)
    fun _ _ => le_rfl

/-- Concrete `IsOraclePPT` `RealIdealAE → CiphertextIntegrity` transfer. -/
theorem ci_succWithin_isPPT
    {Resource : Type*} (E : SymmetricCipher) {εAE : ℕ → Resource → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun _ _ => IsOraclePPT encBool) εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun _ _ => IsOraclePPT encBits) εAE := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact ci_succWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ r => r)
    (fun _ _ _ hadv => SymmetricCipher.isOraclePPT_ciToAEAdversary hctPoly hadv)
    fun _ _ => le_rfl

/-- Generic concrete backward transfer from `RealIdealAE` to `INDCCA` over arbitrary resource
classes `AEWithin`, `CCAWithin`. -/
theorem cca_indistinguishableWithin_of_realIdealAE_le
    {ResourceAE ResourceCCA : Type*}
    {AEWithin : ℕ → ResourceAE → CCAAdversary → Prop}
    {CCAWithin : ℕ → ResourceCCA → CCAAdversary → Prop}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {εAE : ℕ → ResourceAE → ℝ≥0} {εCCA : ℕ → ResourceCCA → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithin εAE)
    (Qd : ℕ → ResourceCCA → ℕ)
    (toAEForCPA toAEForCI : ℕ → ResourceCCA → ResourceAE)
    (hQd : ∀ n r adversary, CCAWithin n r adversary →
      SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n r))
    (hWithinCPA : ∀ n r adversary (bit : Bool), CCAWithin n r adversary →
      AEWithin n (toAEForCPA n r)
        (SymmetricCipher.cpaToAEAdversary ctBound bit
          (SymmetricCipher.ccaToCPAAdversary ctBound adversary)))
    (hWithinCI : ∀ n r adversary (bit : Bool), CCAWithin n r adversary →
      AEWithin n (toAEForCI n r)
        (SymmetricCipher.ciToAEAdversary ctBound
          (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r) bit adversary)))
    (hEps : ∀ n r, 2 * εAE n (toAEForCPA n r) +
      2 * (dyadicSize (Qd n r - 1) : ℝ≥0) * εAE n (toAEForCI n r) ≤ εCCA n r) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      CCAWithin εCCA := by
  intro n r adversary hadv
  have hle := E.advantage_ccaGame_le ctBound (fun m => Qd m r) adversary n
    (hQd n r adversary hadv) (hctBound n)
  have hcpa := E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound
    (SymmetricCipher.ccaToCPAAdversary ctBound adversary) n (hctBound n)
  have hcpa0 := hAE n (toAEForCPA n r) _ (hWithinCPA n r adversary false hadv)
  have hcpa1 := hAE n (toAEForCPA n r) _ (hWithinCPA n r adversary true hadv)
  have hcpaLe : (Game.advantage
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
      (ProbComp.eval
        (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) : ℝ) ≤
      2 * (εAE n (toAEForCPA n r) : ℝ) := by
    exact_mod_cast hcpa.trans ((add_le_add hcpa0 hcpa1).trans_eq (two_mul _).symm)
  have hci : ∀ bit : Bool, (Game.succProbability (ProbComp.eval (E.ciGame
      (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r) bit adversary) n)) : ℝ) ≤
      εAE n (toAEForCI n r) := fun bit => by
    rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound _ n (hctBound n)]
    exact mod_cast hAE n (toAEForCI n r) _ (hWithinCI n r adversary bit hadv)
  have hmul : ∀ bit : Bool, (dyadicSize (Qd n r - 1) : ℝ) *
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAdversary ctBound (fun m => Qd m r) bit adversary) n)) : ℝ) ≤
      (dyadicSize (Qd n r - 1) : ℝ) * (εAE n (toAEForCI n r) : ℝ) := fun bit =>
    mul_le_mul_of_nonneg_left (hci bit) (Nat.cast_nonneg _)
  have htotal : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      2 * (εAE n (toAEForCPA n r) : ℝ) +
        2 * (dyadicSize (Qd n r - 1) : ℝ) * (εAE n (toAEForCI n r) : ℝ) :=
    hle.trans ((add_le_add (add_le_add (hmul false) hcpaLe) (hmul true)).trans_eq (by ring))
  exact_mod_cast htotal.trans (by exact_mod_cast hEps n r)

/-- Concrete query-bounded `RealIdealAE → INDCCA` transfer. -/
theorem cca_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries
      (fun n r => 2 * εAE n (r.1, 0) + 2 * dyadicSize (r.2 - 1) * εAE n (r.1, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  refine cca_indistinguishableWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ r => r.2)
    (fun _ r => (r.1, 0)) (fun _ r => (r.1, 1))
    (fun _ _ _ hadv => hadv.2)
    (fun n r adversary bit hadv =>
      aeWithinQueries_cpaToAEAdversary ctBound bit
        (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
          adversary n [] hadv.1))
    (fun n r adversary bit hadv =>
      aeWithinQueries_ciToAEAdversary ctBound
        (SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
          (fun _ => r.2) bit adversary n [] hadv.1))
    fun _ _ => le_rfl

/-- Concrete `(PPT, Qe, Qd)` `RealIdealAE → INDCCA` transfer. -/
theorem cca_indistinguishableWithin_pptQueries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinPPTQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinPPTQueries
      (fun n r => 2 * εAE n (r.1, 0) + 2 * dyadicSize (r.2 - 1) * εAE n (r.1, 1)) := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  refine cca_indistinguishableWithin_of_realIdealAE_le E ctBound hctBound hAE (fun _ r => r.2)
    (fun _ r => (r.1, 0)) (fun _ r => (r.1, 1))
    (fun _ _ _ hadv => hadv.2.2)
    (fun n r adversary bit hadv =>
      ⟨SymmetricCipher.isOraclePPT_cpaToAEAdversary hctPoly bit
          (SymmetricCipher.isOraclePPT_ccaToCPAAdversary hctPoly hadv.1),
        aeWithinQueries_cpaToAEAdversary ctBound bit
          (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
            adversary n [] hadv.2.1)⟩)
    (fun n r adversary bit hadv =>
      ⟨SymmetricCipher.isOraclePPT_ciToAEAdversary hctPoly
          (SymmetricCipher.isOraclePPT_ccaToCIAdversary hctPoly
            (ComputableInPolyTime.const r.2) bit hadv.1),
        aeWithinQueries_ciToAEAdversary ctBound
          (SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
            (fun _ => r.2) bit adversary n [] hadv.2.1)⟩)
    fun _ _ => le_rfl

/-- Lossless `Qd ≤ 1` specialization of `cca_indistinguishableWithin_queries` without the
`dyadicSize 0 = 2` factor on the CI advantage. -/
theorem cca_indistinguishableWithin_queries_le_one
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary)
      (fun n q => 2 * εAE n (q, 0) + 2 * εAE n (q, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hadv
  have hfalse := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 1)
    adversary false n hadv.2 (hctBound n)
  have htrue := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 1)
    adversary true n hadv.2 (hctBound n)
  simp only [Finset.range_one, Finset.sum_singleton] at hfalse htrue
  have hcpa := E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound
    (SymmetricCipher.ccaToCPAAdversary ctBound adversary) n (hctBound n)
  have hcpaEq := fun bit => E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n (hctBound n)
  have htri : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 false adversary) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) :
        ℝ) +
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 true adversary) n)) : ℝ) := by
    game_trans
      [ProbComp.eval (E.ccaRejectGame adversary false n),
       ProbComp.eval (E.ccaRejectGame adversary true n)]
      using [hfalse, by rw [← hcpaEq false, ← hcpaEq true], htrue]
  have hcpaBound : (Game.advantage
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) :
      ℝ) ≤ 2 * (εAE n (q, 0) : ℝ) := by
    have h0 := hAE n (q, 0) _ (aeWithinQueries_cpaToAEAdversary ctBound false
      (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
        adversary n [] hadv.1))
    have h1 := hAE n (q, 0) _ (aeWithinQueries_cpaToAEAdversary ctBound true
      (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
        adversary n [] hadv.1))
    exact_mod_cast hcpa.trans ((add_le_add h0 h1).trans_eq (two_mul _).symm)
  have hciBound : ∀ bit : Bool, (Game.succProbability (ProbComp.eval (E.ciGame
      (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 bit adversary) n)) : ℝ) ≤
      (εAE n (q, 1) : ℝ) := fun bit => by
    rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound _ n (hctBound n)]
    exact mod_cast hAE n (q, 1) _ (aeWithinQueries_ciToAEAdversary ctBound
      (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound
        0 bit adversary n [] hadv.1))
  have hsumLe := add_le_add (add_le_add (hciBound false) hcpaBound) (hciBound true)
  have hco : (↑(εAE n (q, 1)) + 2 * ↑(εAE n (q, 0)) + ↑(εAE n (q, 1)) : ℝ) =
      ↑(2 * εAE n (q, 0) + 2 * εAE n (q, 1)) := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  exact_mod_cast htri.trans (hsumLe.trans_eq hco)

/-! ### Asymptotic recovery -/

private theorem dyadicSize_sub_one_le (q : ℕ) : dyadicSize (q - 1) ≤ 2 * q + 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num [dyadicSize]
  · exact (Probability.dyadicSize_le (q - 1)).trans (by omega)

/-- Recover asymptotic `RealIdealAE` from concrete `(PPT, qe, qd)` `INDCCA` and concrete
`(PPT, qe)` `CiphertextIntegrity` whenever polynomially bounded query counts yield negligible
errors. -/
theorem realIdealAE_of_concrete
    (E : SymmetricCipher) (εCCA : ℕ → ℕ × ℕ → ℝ≥0) (εCI : ℕ → ℕ → ℝ≥0)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinPPTQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n q adversary => IsOraclePPT encBits adversary ∧ Game.WithinQueries n q adversary) εCI)
    (hNegCCA : ∀ Qe Qd : ℕ → ℕ, PolyBounded id Qe → PolyBounded id Qd →
      Negligible fun n => εCCA n (Qe n, Qd n))
    (hNegCI : ∀ Qe : ℕ → ℕ, PolyBounded id Qe → Negligible fun n => εCI n (Qe n)) :
    E.RealIdealAE := by
  have hae := realIdealAE_indistinguishableWithin_pptQueries E hCCA hCI
  intro adversary hadv
  obtain ⟨t, ht, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hadv
  have ht0 : PolyBounded id (fun n => t n 0) := by
    obtain ⟨c, d, hle⟩ := ht.exists_le
    exact PolyBounded.of_forall_le c d fun n => by simpa using hle (n, 0)
  have hwithin : ∀ n, AEWithinPPTQueries n (t n 0, t n 0) adversary := fun n =>
    ⟨hadv,
      (hcomp.isQueryBounded n []).of_le fun q => by
        cases q with
        | inl _ => simp
        | inr req => simp only [Sum.elim_inr]; split_ifs <;> omega,
      (hcomp.isQueryBounded n []).of_le fun q => by
        cases q with
        | inl _ => simp
        | inr req => simp only [Sum.elim_inr]; split_ifs <;> omega⟩
  have hbound : ∀ n,
      Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
        (ProbComp.eval (E.aeIdealGame adversary n)) ≤
        εCCA n (t n 0, t n 0) + dyadicSize (t n 0 - 1) * εCI n (t n 0) :=
    fun n => hae n (t n 0, t n 0) adversary (hwithin n)
  have _hpolyT : PolynomiallyBounded (fun n => t n 0) := ht0.polynomiallyBounded
  have hdyad : PolynomiallyBounded (fun n => dyadicSize (t n 0 - 1)) :=
    PolynomiallyBounded.mono_of_le (by fun_prop : PolynomiallyBounded fun n => 2 * t n 0 + 2)
      fun n => dyadicSize_sub_one_le (t n 0)
  have hneg1 := hNegCCA (fun n => t n 0) (fun n => t n 0) ht0 ht0
  have hneg2 := (hNegCI (fun n => t n 0) ht0).polynomiallyBounded_mul hdyad
  have hnegSum : Negligible fun n =>
      εCCA n (t n 0, t n 0) + dyadicSize (t n 0 - 1) * εCI n (t n 0) :=
    hneg1.add hneg2
  negligible using fun n => hbound n

/-- Recover asymptotic `INDCPA`, `CiphertextIntegrity`, `INDCCA`, and `AuthenticatedEncryption`
directly from concrete `(PPT, qe, qd)` `RealIdealAE` whenever polynomially bounded query counts
yield negligible error. -/
theorem realIdealAE_consequences_of_concrete
    (E : SymmetricCipher) (εAE : ℕ → ℕ × ℕ → ℝ≥0)
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinPPTQueries εAE)
    (hNeg : ∀ Qe Qd : ℕ → ℕ, PolyBounded id Qe → PolyBounded id Qd →
      Negligible fun n => εAE n (Qe n, Qd n)) :
    E.INDCPA ∧ E.CiphertextIntegrity ∧ E.INDCCA ∧ E.AuthenticatedEncryption := by
  have hre : E.RealIdealAE := by
    intro adversary hadv
    obtain ⟨t, ht, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hadv
    have ht0 : PolyBounded id (fun n => t n 0) := by
      obtain ⟨c, d, hle⟩ := ht.exists_le
      exact PolyBounded.of_forall_le c d fun n => by simpa using hle (n, 0)
    have hbound : ∀ n,
        Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
          (ProbComp.eval (E.aeIdealGame adversary n)) ≤ εAE n (t n 0, t n 0) := fun n =>
      hAE n (t n 0, t n 0) adversary
        ⟨hadv,
          (hcomp.isQueryBounded n []).of_le fun q => by
            cases q with
            | inl _ => simp
            | inr req => simp only [Sum.elim_inr]; split_ifs <;> omega,
          (hcomp.isQueryBounded n []).of_le fun q => by
            cases q with
            | inl _ => simp
            | inr req => simp only [Sum.elim_inr]; split_ifs <;> omega⟩
    have hneg := hNeg (fun n => t n 0) (fun n => t n 0) ht0 ht0
    negligible using fun n => hbound n
  have hae := hre.authenticatedEncryption
  exact ⟨hae.1, hae.2, hre.indcca, hae⟩

/-! ### Certified `1`-query attacks on `RealIdealAE` -/

/-- `1`-decryption-query distinguisher querying `(true, forge n)` and returning whether the
decryption oracle accepted (`[true]` tag in `encOption encBits`). -/
@[expose] def aeForgeAdversary (forge : ℕ → List Bool) : CCAAdversary :=
  fun n _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query (true, forge n)
    pure (reply == [true])

/-- `aeForgeAdversary forge` issues `0` encryption queries. -/
theorem isEncryptionQueryBounded_aeForgeAdversary (forge : ℕ → List Bool) (n : ℕ) :
    SymmetricCipher.IsEncryptionQueryBounded (aeForgeAdversary forge n []) 0 := by
  dsimp only [aeForgeAdversary, SymmetricCipher.IsEncryptionQueryBounded]
  refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => .pure _ 0
  rw [OracleComp.isCostBounded_map_iff]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
  simp

/-- `aeForgeAdversary forge` issues at most `1` decryption query. -/
theorem isDecryptionQueryBounded_aeForgeAdversary (forge : ℕ → List Bool) (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded (aeForgeAdversary forge n []) 1 := by
  dsimp only [aeForgeAdversary, SymmetricCipher.IsDecryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  rw [OracleComp.isCostBounded_map_iff]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
  simp

/-- `aeForgeAdversary forge` is uniform strict oracle PPT whenever `forge` is computable in
polynomial time. -/
theorem isOraclePPT_aeForgeAdversary {forge : ℕ → List Bool}
    (hforge : ComputableInPolyTime forge encUnary encBits) :
    IsOraclePPT encBool (aeForgeAdversary forge) := by
  ppt [aeForgeAdversary]

private theorem take_one_encOption_eq_singleton_true_iff (x : Option (List Bool)) :
    (List.take 1 (encOption encBits x) == [true]) = x.isSome := by
  cases x <;> simp [encOption_none, encOption_some]

/-- When `forge n` decrypts to `some _` for every key in the support of `E.keyGen n`,
`aeForgeAdversary forge` achieves exact `RealIdealAE` advantage `1`. -/
theorem advantage_aeRealGame_aeForgeAdversary_eq_one (E : SymmetricCipher)
    (forge : ℕ → List Bool) (n : ℕ)
    (hdec : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, (E.decrypt n k (forge n)).isSome = true) :
    Game.advantage (ProbComp.eval (E.aeRealGame (aeForgeAdversary forge) n))
      (ProbComp.eval (E.aeIdealGame (aeForgeAdversary forge) n)) = 1 := by
  have hideal : ProbComp.eval (E.aeIdealGame (aeForgeAdversary forge) n) = PMF.pure false := by
    simp only [SymmetricCipher.aeIdealGame, aeForgeAdversary, runWith_norm, pmf_norm]
    rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp [SymmetricCipher.aeIdealOracle]
  have hreal : ProbComp.eval (E.aeRealGame (aeForgeAdversary forge) n) = PMF.pure true := by
    simp only [SymmetricCipher.aeRealGame, aeForgeAdversary, runWith_norm, pmf_norm]
    rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    simp [SymmetricCipher.aeRealOracle, take_one_encOption_eq_singleton_true_iff, hdec k hk]
  rw [hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Any resource class `Within` admitting `aeForgeAdversary forge` at a parameter `n` where
`forge n` decrypts under all keys in `E.keyGen n` is refuted below error `1`. -/
theorem not_realIdealAE_indistinguishableWithin_of_forge
    {Resource : Type*} {Within : ℕ → Resource → CCAAdversary → Prop}
    (E : SymmetricCipher) (forge : ℕ → List Bool) (r : Resource) (n : ℕ)
    (hdec : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, (E.decrypt n k (forge n)).isSome = true)
    (hAdmit : Within n r (aeForgeAdversary forge))
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (E.aeIdealGame adversary m))
      Within ε := by
  intro h
  have hle := h n r (aeForgeAdversary forge) hAdmit
  rw [advantage_aeRealGame_aeForgeAdversary_eq_one E forge n hdec] at hle
  exact not_lt_of_ge hle hEps

/-- Specialization of `not_realIdealAE_indistinguishableWithin_of_forge` to `AEWithinQueries`
whenever `1 ≤ r.2`. -/
theorem not_realIdealAE_indistinguishableWithin_queries_of_forge
    (E : SymmetricCipher) (forge : ℕ → List Bool) (r : ℕ × ℕ) (n : ℕ) (hqd : 1 ≤ r.2)
    (hdec : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, (E.decrypt n k (forge n)).isSome = true)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (E.aeIdealGame adversary m))
      AEWithinQueries ε :=
  not_realIdealAE_indistinguishableWithin_of_forge E forge r n hdec
    (AEWithinQueries.mono (r₁ := (0, 1)) (Nat.zero_le _) hqd
      ⟨isEncryptionQueryBounded_aeForgeAdversary forge n,
        isDecryptionQueryBounded_aeForgeAdversary forge n⟩) hEps

/-- `1`-encryption-query distinguisher querying `(false, msg n)`, truncating to `replyLen n` bits,
and returning `check n reply`. -/
@[expose] def aeEncryptCheckAdversary (replyLen : ℕ → ℕ) (msg : ℕ → List Bool)
    (check : ℕ → List Bool → Bool) : CCAAdversary :=
  fun n _ => do
    let reply ← List.take (replyLen n) <$> ProbOracleComp.query (false, msg n)
    pure (check n reply)

/-- `aeEncryptCheckAdversary` issues at most `1` encryption query. -/
theorem isEncryptionQueryBounded_aeEncryptCheckAdversary (replyLen : ℕ → ℕ) (msg : ℕ → List Bool)
    (check : ℕ → List Bool → Bool) (n : ℕ) :
    SymmetricCipher.IsEncryptionQueryBounded
      (aeEncryptCheckAdversary replyLen msg check n []) 1 := by
  dsimp only [aeEncryptCheckAdversary, SymmetricCipher.IsEncryptionQueryBounded]
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  rw [OracleComp.isCostBounded_map_iff]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
  simp

/-- `aeEncryptCheckAdversary` issues `0` decryption queries. -/
theorem isDecryptionQueryBounded_aeEncryptCheckAdversary (replyLen : ℕ → ℕ) (msg : ℕ → List Bool)
    (check : ℕ → List Bool → Bool) (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded
      (aeEncryptCheckAdversary replyLen msg check n []) 0 := by
  dsimp only [aeEncryptCheckAdversary, SymmetricCipher.IsDecryptionQueryBounded]
  refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => .pure _ 0
  rw [OracleComp.isCostBounded_map_iff]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
  simp

/-- `aeEncryptCheckAdversary` is uniform strict oracle PPT whenever `replyLen`, `msg`, and
`check` are computable in polynomial time. -/
theorem isOraclePPT_aeEncryptCheckAdversary {replyLen : ℕ → ℕ} {msg : ℕ → List Bool}
    {check : ℕ → List Bool → Bool}
    (hreply : ComputableInPolyTime replyLen encUnary encUnary)
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (hcheck : ComputableInPolyTime (fun p : ℕ × List Bool => check p.1 p.2)
      (encProd encUnary encBits) encBool) :
    IsOraclePPT encBool (aeEncryptCheckAdversary replyLen msg check) := by
  ppt [aeEncryptCheckAdversary]

/-- When `(msg n).length = n` and `check n (ct.take (replyLen n))` separates every ciphertext of
`msg n` (`true`) from every ciphertext of `List.replicate n false` (`false`),
`aeEncryptCheckAdversary` achieves exact `RealIdealAE` advantage `1`. -/
theorem advantage_aeRealGame_aeEncryptCheckAdversary_eq_one (E : SymmetricCipher)
    (replyLen : ℕ → ℕ) (msg : ℕ → List Bool) (check : ℕ → List Bool → Bool) (n : ℕ)
    (hmsgLen : (msg n).length = n)
    (htrue : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (msg n))).support,
        check n (ct.take (replyLen n)) = true)
    (hfalse : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n false))).support,
        check n (ct.take (replyLen n)) = false) :
    Game.advantage (ProbComp.eval (E.aeRealGame (aeEncryptCheckAdversary replyLen msg check) n))
      (ProbComp.eval (E.aeIdealGame (aeEncryptCheckAdversary replyLen msg check) n)) = 1 := by
  have hreal : ProbComp.eval (E.aeRealGame (aeEncryptCheckAdversary replyLen msg check) n) =
      PMF.pure true := by
    simp only [SymmetricCipher.aeRealGame, aeEncryptCheckAdversary, runWith_norm, pmf_norm]
    rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    simp only [SymmetricCipher.aeRealOracle, Bool.false_eq_true, ↓reduceIte, hmsgLen,
      beq_self_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    rw [← PMF.bind_const (ProbComp.eval (E.encrypt n k (msg n))) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    simp [htrue k hk ct hct]
  have hideal : ProbComp.eval (E.aeIdealGame (aeEncryptCheckAdversary replyLen msg check) n) =
      PMF.pure false := by
    simp only [SymmetricCipher.aeIdealGame, aeEncryptCheckAdversary, runWith_norm, pmf_norm]
    rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    simp only [SymmetricCipher.aeIdealOracle, Bool.false_eq_true, ↓reduceIte, hmsgLen,
      beq_self_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    rw [← PMF.bind_const (ProbComp.eval (E.encrypt n k (List.replicate n false))) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    simp [hfalse k hk ct hct]
  rw [hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Any resource class `Within` admitting `aeEncryptCheckAdversary replyLen msg check` under the
separation conditions of `advantage_aeRealGame_aeEncryptCheckAdversary_eq_one` is refuted below
error `1`. -/
theorem not_realIdealAE_indistinguishableWithin_of_encryptCheck
    {Resource : Type*} {Within : ℕ → Resource → CCAAdversary → Prop}
    (E : SymmetricCipher) (replyLen : ℕ → ℕ) (msg : ℕ → List Bool)
    (check : ℕ → List Bool → Bool) (r : Resource) (n : ℕ) (hmsgLen : (msg n).length = n)
    (htrue : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (msg n))).support,
        check n (ct.take (replyLen n)) = true)
    (hfalse : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n false))).support,
        check n (ct.take (replyLen n)) = false)
    (hAdmit : Within n r (aeEncryptCheckAdversary replyLen msg check))
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (E.aeIdealGame adversary m))
      Within ε := by
  intro h
  have hle := h n r (aeEncryptCheckAdversary replyLen msg check) hAdmit
  rw [advantage_aeRealGame_aeEncryptCheckAdversary_eq_one E replyLen msg check n hmsgLen htrue
    hfalse] at hle
  exact not_lt_of_ge hle hEps

/-- Specialization of `not_realIdealAE_indistinguishableWithin_of_encryptCheck` to
`AEWithinQueries` whenever `1 ≤ r.1`. -/
theorem not_realIdealAE_indistinguishableWithin_queries_of_encryptCheck
    (E : SymmetricCipher) (replyLen : ℕ → ℕ) (msg : ℕ → List Bool)
    (check : ℕ → List Bool → Bool) (r : ℕ × ℕ) (n : ℕ) (hqe : 1 ≤ r.1)
    (hmsgLen : (msg n).length = n)
    (htrue : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (msg n))).support,
        check n (ct.take (replyLen n)) = true)
    (hfalse : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n false))).support,
        check n (ct.take (replyLen n)) = false)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (E.aeIdealGame adversary m))
      AEWithinQueries ε :=
  not_realIdealAE_indistinguishableWithin_of_encryptCheck E replyLen msg check r n hmsgLen
    htrue hfalse
    (AEWithinQueries.mono (r₁ := (1, 0)) hqe (Nat.zero_le _)
      ⟨isEncryptionQueryBounded_aeEncryptCheckAdversary replyLen msg check n,
        isDecryptionQueryBounded_aeEncryptCheckAdversary replyLen msg check n⟩) hEps

end Cslib.Crypto
