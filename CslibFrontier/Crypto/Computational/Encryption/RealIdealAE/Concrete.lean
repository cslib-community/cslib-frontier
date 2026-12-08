/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Tactic.GameHop

/-!
# Query-bounded concrete security of real-or-ideal authenticated encryption

Query-bounded concrete counterparts of the equivalence between real-or-ideal authenticated
encryption (`aeRealGame` vs `aeIdealGame`) and chosen-ciphertext security (`ccaGame`) plus
ciphertext integrity (`ciGame`) in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`.

Every transfer is stated over explicit encryption/decryption query budgets (`AEWithinQueries`,
`Game.WithinQueries`), and the query counts of all reductions are proved here
(`aeWithinQueries_aeToCCAAdversary`, `aeWithinQueries_cpaToAEAdversary`,
`aeWithinQueries_ciToAEAdversary`), so no statement takes a hypothesis about a constructed
reduction. The bounds are information-theoretic transfers: they are meaningful whenever the source
bounds are, e.g. for one-time or query-bounded constructions.

## Main definitions

* `Cslib.Crypto.AEWithinQueries`: separate encryption (`r.1`) and decryption (`r.2`) query
  budgets for `CCAAdversary`.

## Main results

* `Cslib.Crypto.aeWithinQueries_aeToCCAAdversary`,
  `Cslib.Crypto.aeWithinQueries_cpaToAEAdversary`,
  `Cslib.Crypto.aeWithinQueries_ciToAEAdversary`: query preservation of the three reductions.
* `Cslib.Crypto.advantage_aeRealGame_aeIdealGame_le_of_le_one`: with at most one decryption
  query, the real/ideal advantage is at most the CCA advantage plus one CI success probability.
* `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries_le_one`: `INDCCA` and
  `CiphertextIntegrity` bounds give real/ideal bounds.
* `Cslib.Crypto.cpa_indistinguishableWithin_queries`, `Cslib.Crypto.ci_succWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries_le_one`: real/ideal bounds give `INDCPA`,
  `CiphertextIntegrity`, and `INDCCA` bounds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1
  (Definitions 5.2–5.4 and Theorem 5.5, pp. 151–153).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1 and 9.2.2–9.2.3 (printed pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Separate encryption-query (`r.1`) and decryption-query (`r.2`) budgets for a `CCAAdversary` on
empty auxiliary input at security parameter `n`. -/
@[expose] def AEWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  SymmetricCipher.IsEncryptionQueryBounded (adversary n []) r.1 ∧
    SymmetricCipher.IsDecryptionQueryBounded (adversary n []) r.2

/-! ### Query preservation of the reductions -/

/-- `aeToCCAAdversary` forwards encryption and decryption requests channel by channel, so it
preserves every cost that depends only on the channel. -/
private theorem isCostBounded_aeToCCAAdversary (c : Bool → ℕ) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Q : ℕ} (aux : List Bool)
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (adversary n []) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n aux) Q := by
  dsimp only [SymmetricCipher.aeToCCAAdversary]
  refine (OracleComp.IsCostBounded.bind (n := Q) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  refine ProbOracleComp.IsCostBounded.run_interpret
    (cost' := fun req : Bool × List Bool => c req.1)
    (cost := fun req : Bool × List Bool => c req.1) (fun req _ => ?_) hq ()
  dsimp only [SymmetricCipher.aeToCCAHandler, StateT.run]
  split_ifs with hdec
  all_goals
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp [hdec]

/-- `aeToCCAAdversary` preserves encryption-query budgets. -/
theorem isEncryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qe : ℕ} (aux : List Bool)
    (hq : SymmetricCipher.IsEncryptionQueryBounded (adversary n []) Qe) :
    SymmetricCipher.IsEncryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n aux) Qe :=
  isCostBounded_aeToCCAAdversary (fun b => if b then 0 else 1) ctBound decBound aux hq

/-- `aeToCCAAdversary` preserves decryption-query budgets. -/
theorem isDecryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qd : ℕ} (aux : List Bool)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) Qd) :
    SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n aux) Qd :=
  isCostBounded_aeToCCAAdversary (fun b => if b then 1 else 0) ctBound decBound aux hq

/-- `aeToCCAAdversary` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : CCAAdversary} {n : ℕ} {r : ℕ × ℕ}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
  ⟨isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.1,
    isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.2⟩

/-- `cpaToAEAdversary` answers each CPA request with at most one encryption request, so a cost
`c` per channel is bounded by `c false` per CPA query. -/
private theorem isCostBounded_cpaToAEAdversary (c : Bool → ℕ) (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Q : ℕ} (aux : List Bool)
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ : Unit × List Bool => c false)
      (adversary n []) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (SymmetricCipher.cpaToAEAdversary ctBound bit adversary n aux) Q := by
  dsimp only [SymmetricCipher.cpaToAEAdversary]
  refine (OracleComp.IsCostBounded.bind (n := Q) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
  refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => c false) (fun req _ => ?_)
    hq ()
  dsimp only [SymmetricCipher.cpaToAEHandler, StateT.run]
  by_cases hcond : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hcond, ↓reduceIte]
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ _

/-- `cpaToAEAdversary` makes at most `Qe` encryption queries when `adversary` makes at most
`Qe` CPA queries. -/
theorem isEncryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (aux : List Bool)
    (hq : (adversary n []).IsQueryBounded Qe) :
    SymmetricCipher.IsEncryptionQueryBounded
      (SymmetricCipher.cpaToAEAdversary ctBound bit adversary n aux) Qe :=
  isCostBounded_cpaToAEAdversary (fun b => if b then 0 else 1) ctBound bit aux hq

/-- `cpaToAEAdversary` issues `0` decryption queries. -/
theorem isDecryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.cpaToAEAdversary ctBound bit adversary n aux) 0 :=
  isCostBounded_cpaToAEAdversary (fun b => if b then 1 else 0) ctBound bit aux
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _)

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
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _) ()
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

/-- When the lifted adversary makes at most `1` decryption query at parameter `n`, the real/ideal
advantage is bounded directly by the CCA advantage plus a single CI winning probability (avoiding
the `dyadicSize 0 = 2` index-sampling overhead). -/
theorem advantage_aeRealGame_aeIdealGame_le_of_le_one (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded
      (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary n []) 1)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ ct,
      ((encSilentOption encBits) (E.decrypt n k ct)).length ≤ decBound n ct) :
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

private theorem realIdealAE_indistinguishableWithin_of_reduction_le
    {ResourceCCA ResourceCI ResourceAE : Type*}
    {CCAWithin : ℕ → ResourceCCA → CCAAdversary → Prop}
    {CIWithin : ℕ → ResourceCI → CIAdversary → Prop}
    {AEWithin : ℕ → ResourceAE → CCAAdversary → Prop}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ ct,
      ((encSilentOption encBits) (E.decrypt n k ct)).length ≤ decBound n ct)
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

private theorem cpa_indistinguishableWithin_of_reduction_le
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
  exact cpa_indistinguishableWithin_of_reduction_le E ctBound hctBound hAE (fun _ q => (q, 0))
    (fun _ _ _ bit hq => aeWithinQueries_cpaToAEAdversary ctBound bit hq) fun _ _ => le_rfl

private theorem ci_succWithin_of_reduction_le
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
  exact ci_succWithin_of_reduction_le E ctBound hctBound hAE (fun _ q => (q, 1))
    (fun _ _ _ hq => aeWithinQueries_ciToAEAdversary ctBound hq) fun _ _ => le_rfl

private theorem cca_indistinguishableWithin_of_reduction_le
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
  refine cca_indistinguishableWithin_of_reduction_le E ctBound hctBound hAE (fun _ r => r.2)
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
  have hcpaEq := fun bit => E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n (hctBound n)
  have hcpa := cpa_indistinguishableWithin_queries E hAE n q
    (SymmetricCipher.ccaToCPAAdversary ctBound adversary)
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
      adversary n [] hadv.1)
  have hci := fun bit => ci_succWithin_queries E hAE n q
    (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 bit adversary)
    (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound
      0 bit adversary n [] hadv.1)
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
  have hfin : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      ((2 * εAE n (q, 0) + 2 * εAE n (q, 1) : ℝ≥0) : ℝ) := by
    refine htri.trans ((add_le_add (add_le_add (NNReal.coe_le_coe.mpr (hci false))
      (NNReal.coe_le_coe.mpr hcpa)) (NNReal.coe_le_coe.mpr (hci true))).trans_eq ?_)
    push_cast
    ring
  exact_mod_cast hfin

end Cslib.Crypto
