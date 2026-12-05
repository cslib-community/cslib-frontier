/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.ECB
public import CslibFrontier.Crypto.Game.Concrete
import all CslibFrontier.Crypto.Computational.Encryption.ECB
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security and attacks for ECB block-cipher encryption

Concrete query-bounded and uniform-PPT security reductions from pseudorandomness of a block
cipher (`prpRealGame` vs `prpIdealGame`) to one-time DEM indistinguishability of ECB mode
(`demKeyGameOn (E.ecbValid ℓ)` and single-block `demKeyGameOn (E.ecbAdmissible (fun _ => 1))`),
together with exact PRP query-budget tracking for `ecbToPrpDistinguisher`, asymptotic recovery,
and arbitrary-resource concrete two-block attacks via `ecbTwoBlockAdversary`.

Note: `import all` on `CslibFrontier.Crypto.Computational.Encryption.ECB` is used solely in
private proof terms (`isQueryBounded_ecbToPrpDistinguisher`) to inspect `ecbToPrpDistinguisher`,
which is unexposed in `ECB.lean`, while keeping `ECB.lean` unmodified.

## Main definitions

* `Cslib.Crypto.BlockCipher.ECBWithinPPT`: uniform strict PPT admissibility for one-time DEM
  word adversaries (`Encryption.AdversaryOf.IsPPT encBits`), indexed by a trivial `Unit`
  resource.

## Main results

* `Cslib.Crypto.BlockCipher.isQueryBounded_ecbToPrpDistinguisher`,
  `Cslib.Crypto.BlockCipher.isQueryBounded_ecbToPrpDistinguisher_one`: `E.ecbToPrpDistinguisher ℓ A`
  issues at most `ℓ n` PRP queries (at most `1` when `ℓ := fun _ => 1`) for every adversary `A`.
* `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_queries`,
  `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_pptQueries`,
  `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_isPPT`: concrete PRP-to-ECB security on
  distinct-block messages `E.ecbValid ℓ` with factor `2` advantage loss.
* `Cslib.Crypto.BlockCipher.ecb_oneBlock_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.BlockCipher.ecb_oneBlock_indistinguishableWithin_queries`,
  `Cslib.Crypto.BlockCipher.ecb_oneBlock_indistinguishableWithin_pptQueries`,
  `Cslib.Crypto.BlockCipher.ecb_oneBlock_indistinguishableWithin_isPPT`: single-block
  (`E.ecbAdmissible (fun _ => 1)`) concrete transfers using at most `1` PRP query.
* `Cslib.Crypto.BlockCipher.PRP.ecb_oneBlock_demOneTimeKeyINDCPAOn_of_concrete`: asymptotic
  recovery of single-block `DEMOneTimeKeyINDCPAOn` from `1`-query concrete PRP security.
* `Cslib.Crypto.BlockCipher.not_ecb_indistinguishableWithin_of_twoBlock`,
  `Cslib.Crypto.BlockCipher.not_ecb_indistinguishableWithin_ppt`: certified uniform-PPT
  two-block ECB break via `E.ecbTwoBlockAdversary` whenever `2 ≤ ℓ n` and `1 ≤ E.blockLen n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.1 (printed pp. 187–188) and Exercise 5.10.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace BlockCipher

/-! ### Resource class -/

/-- Uniform strict PPT admissibility for word-level one-time DEM adversaries against ECB mode. -/
@[expose] def ECBWithinPPT (_n : ℕ) (_r : Unit) (A : Encryption.AdversaryOf (List Bool)) : Prop :=
  Encryption.AdversaryOf.IsPPT encBits A

/-! ### Query-budget tracking for the PRP reduction -/

private theorem isQueryBounded_mapM_query {D : Type} (xs : List D) :
    (List.mapM (fun x : D => ProbOracleComp.query (spec := fun _ : D => D) x) xs).IsQueryBounded
      xs.length := by
  induction xs with
  | nil => simp only [List.mapM_nil, List.length_nil]; exact .pure _ 0
  | cons x xs ih =>
    simp only [List.mapM_cons, List.length_cons]
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := xs.length)
      (ProbOracleComp.IsQueryBounded.query x) fun _ => ?_).mono (by omega)
    exact (OracleComp.IsCostBounded.bind (n := xs.length) (m := 0) ih fun _ =>
      .pure _ 0).mono (by omega)

/-- Regardless of the underlying DEM adversary `A`, the PRP distinguisher
`E.ecbToPrpDistinguisher ℓ A` makes at most `ℓ n` PRP queries at security parameter `n`. -/
theorem isQueryBounded_ecbToPrpDistinguisher (E : BlockCipher) (ℓ : ℕ → ℕ)
    (A : Encryption.AdversaryOf (List Bool)) (n : ℕ) (aux : List Bool) :
    (E.ecbToPrpDistinguisher ℓ A n aux).IsQueryBounded (ℓ n) := by
  dsimp only [ecbToPrpDistinguisher]
  refine ProbOracleComp.IsQueryBounded.simulate (fun x =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)) ?_
  dsimp only [ECB.reduction]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := ℓ n)
    (ProbOracleComp.IsQueryBounded.sample _) fun b => ?_).mono (by omega)
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := ℓ n)
    (ProbOracleComp.IsQueryBounded.sample _) fun p => ?_).mono (by omega)
  by_cases hadm : ECB.distinctAdmissible (ℓ n) p.1.msg₀ p.1.msg₁ = true
  · simp only [hadm, ↓reduceIte]
    have hadm' := hadm
    simp only [ECB.distinctAdmissible, decide_eq_true_eq] at hadm'
    have hselLen : (p.1.select b).length ≤ ℓ n := by
      rcases p with ⟨⟨m₀, m₁⟩, _⟩
      simp only [MessagePair.select]
      cases b <;> [exact hadm'.2.1; exact hadm'.1 ▸ hadm'.2.1]
    refine (OracleComp.IsCostBounded.bind (n := (p.1.select b).length) (m := 0)
      (isQueryBounded_mapM_query _) fun _ => ?_).mono hselLen
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.sample _)
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ (ℓ n)

/-- Specialization of `isQueryBounded_ecbToPrpDistinguisher` to single-block ECB (`ℓ = fun _ => 1`):
`E.ecbToPrpDistinguisher (fun _ => 1) A` makes at most `1` PRP query. -/
theorem isQueryBounded_ecbToPrpDistinguisher_one (E : BlockCipher)
    (A : Encryption.AdversaryOf (List Bool)) (n : ℕ) (aux : List Bool) :
    (E.ecbToPrpDistinguisher (fun _ => 1) A n aux).IsQueryBounded 1 :=
  E.isQueryBounded_ecbToPrpDistinguisher (fun _ => 1) A n aux

/-! ### Concrete security reductions (distinct-block `ecbValid ℓ`) -/

/-- Generic concrete PRP-to-ECB transfer over arbitrary resource classes `PRPWithin`, `ECBWithin`
for `E.ecbValid ℓ` with factor `2` advantage loss and additive error `0`. -/
theorem ecb_indistinguishableWithin_of_reduction_le
    {Resource TargetResource : Type*}
    {PRPWithin : ℕ → Resource → OracleDistinguisher → Prop}
    {ECBWithin : ℕ → TargetResource → Encryption.AdversaryOf (List Bool) → Prop}
    (E : BlockCipher) (ℓ : ℕ → ℕ)
    {εPRP : ℕ → Resource → ℝ≥0} {εECB : ℕ → TargetResource → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      PRPWithin εPRP)
    (toPRPResource : ℕ → TargetResource → Resource)
    (hWithin : ∀ n r A, ECBWithin n r A →
      PRPWithin n (toPRPResource n r) (E.ecbToPrpDistinguisher ℓ A))
    (hEps : ∀ n r, 2 * εPRP n (toPRPResource n r) ≤ εECB n r) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A true n))
      ECBWithin εECB := by
  have hred := hPRP.of_reduction (E.ecbToPrpDistinguisher ℓ) toPRPResource
    (fun _ _ => 2) (fun _ _ => 0) hWithin fun n _ A _ => by
      rw [E.advantage_demKeyGameOn_ecbEncrypt ℓ A n]
      simp
  exact hred.mono fun n r => by simpa using hEps n r

/-- Unconditional query-bounded PRP-to-ECB transfer: every DEM adversary `A` achieves at most
`2 * εPRP n (ℓ n)` advantage against an `ℓ n`-query-secure PRP. -/
theorem ecb_indistinguishableWithin_queries
    (E : BlockCipher) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      Game.WithinQueries εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) :=
  E.ecb_indistinguishableWithin_of_reduction_le ℓ hPRP (fun n _ => ℓ n)
    (fun n _ A _ => E.isQueryBounded_ecbToPrpDistinguisher ℓ A n [])
    fun _ _ => le_rfl

/-- Concrete `(PPT, q)` PRP-to-ECB transfer for `E.ecbValid ℓ`: when `ℓ` is computable in
polynomial time, every strict-PPT DEM adversary loses at most `2 * εPRP n (ℓ n)` against a
`(PPT, ℓ n)`-query-secure PRP. -/
theorem ecb_indistinguishableWithin_pptQueries
    (E : BlockCipher) (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A true n))
      ECBWithinPPT (fun n _ => 2 * εPRP n (ℓ n)) :=
  E.ecb_indistinguishableWithin_of_reduction_le ℓ hPRP (fun n _ => ℓ n)
    (fun n _ A hA => ⟨E.isOraclePPT_ecbToPrpDistinguisher hℓ hA,
      E.isQueryBounded_ecbToPrpDistinguisher ℓ A n []⟩)
    fun _ _ => le_rfl

/-- Concrete `IsOraclePPT` PRP-to-ECB transfer for `E.ecbValid ℓ` under an arbitrary resource
parameterization of the PRP error. -/
theorem ecb_indistinguishableWithin_isPPT
    {Resource : Type*} (E : BlockCipher) (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {εPRP : ℕ → Resource → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun _ _ => IsOraclePPT encBool) εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Resource) A => Encryption.AdversaryOf.IsPPT encBits A)
      (fun n r => 2 * εPRP n r) :=
  E.ecb_indistinguishableWithin_of_reduction_le ℓ hPRP (fun _ r => r)
    (fun _ _ _ hA => E.isOraclePPT_ecbToPrpDistinguisher hℓ hA)
    fun _ _ => le_rfl

/-! ### Single-block concrete security (`ecbAdmissible (fun _ => 1)`) -/

private theorem demKeyGameOn_ecbAdmissible_one_eq_valid (E : BlockCipher)
    (A : Encryption.AdversaryOf (List Bool)) (b : Bool) (n : ℕ) :
    Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1)) E.keyLen E.ecbEncrypt A b n =
      Encryption.demKeyGameOn (E.ecbValid (fun _ => 1)) E.keyLen E.ecbEncrypt A b n := by
  have hvalid : E.ecbValid (fun _ => 1) n = E.ecbAdmissible (fun _ => 1) n := by
    funext pk m₀ m₁
    exact E.ecbValid_eq_ecbAdmissible_of_le_one le_rfl pk m₀ m₁
  simp [Encryption.demKeyGameOn, hvalid]

/-- Generic concrete `1`-query PRP-to-ECB transfer on single-block messages
`E.ecbAdmissible (fun _ => 1)`. -/
theorem ecb_oneBlock_indistinguishableWithin_of_reduction_le
    {Resource TargetResource : Type*}
    {PRPWithin : ℕ → Resource → OracleDistinguisher → Prop}
    {ECBWithin : ℕ → TargetResource → Encryption.AdversaryOf (List Bool) → Prop}
    (E : BlockCipher)
    {εPRP : ℕ → Resource → ℝ≥0} {εECB : ℕ → TargetResource → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      PRPWithin εPRP)
    (toPRPResource : ℕ → TargetResource → Resource)
    (hWithin : ∀ n r A, ECBWithin n r A →
      PRPWithin n (toPRPResource n r) (E.ecbToPrpDistinguisher (fun _ => 1) A))
    (hEps : ∀ n r, 2 * εPRP n (toPRPResource n r) ≤ εECB n r) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A true n))
      ECBWithin εECB := by
  have h := E.ecb_indistinguishableWithin_of_reduction_le (fun _ => 1) hPRP toPRPResource hWithin
    hEps
  intro n r A hA
  simpa only [demKeyGameOn_ecbAdmissible_one_eq_valid] using h n r A hA

/-- Unconditional `1`-query PRP-to-ECB transfer for single-block messages
`E.ecbAdmissible (fun _ => 1)`. -/
theorem ecb_oneBlock_indistinguishableWithin_queries
    (E : BlockCipher) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      Game.WithinQueries εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n 1) :=
  E.ecb_oneBlock_indistinguishableWithin_of_reduction_le hPRP (fun _ _ => 1)
    (fun n _ A _ => E.isQueryBounded_ecbToPrpDistinguisher_one A n [])
    fun _ _ => le_rfl

/-- Concrete `(PPT, 1)` PRP-to-ECB transfer for single-block messages
`E.ecbAdmissible (fun _ => 1)`. -/
theorem ecb_oneBlock_indistinguishableWithin_pptQueries
    (E : BlockCipher) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A true n))
      ECBWithinPPT (fun n _ => 2 * εPRP n 1) :=
  E.ecb_oneBlock_indistinguishableWithin_of_reduction_le hPRP (fun _ _ => 1)
    (fun n _ A hA => ⟨E.isOraclePPT_ecbToPrpDistinguisher (ComputableInPolyTime.const 1) hA,
      E.isQueryBounded_ecbToPrpDistinguisher_one A n []⟩)
    fun _ _ => le_rfl

/-- Concrete `IsOraclePPT` PRP-to-ECB transfer for single-block messages
`E.ecbAdmissible (fun _ => 1)`. -/
theorem ecb_oneBlock_indistinguishableWithin_isPPT
    {Resource : Type*} (E : BlockCipher) {εPRP : ℕ → Resource → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun _ _ => IsOraclePPT encBool) εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible (fun _ => 1))
        E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Resource) A => Encryption.AdversaryOf.IsPPT encBits A)
      (fun n r => 2 * εPRP n r) :=
  E.ecb_oneBlock_indistinguishableWithin_of_reduction_le hPRP (fun _ r => r)
    (fun _ _ _ hA => E.isOraclePPT_ecbToPrpDistinguisher (ComputableInPolyTime.const 1) hA)
    fun _ _ => le_rfl

/-! ### Asymptotic recovery -/

/-- Recover asymptotic distinct-block `DEMOneTimeKeyINDCPAOn` security of `E.ecbEncrypt` directly
from concrete `(PPT, q)` PRP security whenever `εPRP n (ℓ n)` is negligible. -/
theorem PRP.ecb_demOneTimeKeyINDCPAOn_of_concrete
    (E : BlockCipher) (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (εPRP : ℕ → ℕ → ℝ≥0)
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRP)
    (hNeg : Negligible fun n => εPRP n (ℓ n)) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbValid ℓ) encBits E.keyLen E.ecbEncrypt := by
  have hecb := E.ecb_indistinguishableWithin_pptQueries ℓ hℓ hPRP
  intro A hA
  have hnegBound : Negligible fun n => 2 * εPRP n (ℓ n) := Negligible.const_mul hNeg 2
  negligible using fun n => hecb n () A hA

/-- Recover asymptotic single-block `DEMOneTimeKeyINDCPAOn` security of `E.ecbEncrypt` directly
from `1`-query concrete `(PPT, 1)` PRP security whenever `εPRP n 1` is negligible. -/
theorem PRP.ecb_oneBlock_demOneTimeKeyINDCPAOn_of_concrete
    (E : BlockCipher) (εPRP : ℕ → ℕ → ℝ≥0)
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRP)
    (hNeg : Negligible fun n => εPRP n 1) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbAdmissible (fun _ => 1)) encBits E.keyLen
      E.ecbEncrypt := by
  have hecb := E.ecb_oneBlock_indistinguishableWithin_pptQueries hPRP
  intro A hA
  have hnegBound : Negligible fun n => 2 * εPRP n 1 := Negligible.const_mul hNeg 2
  negligible using fun n => hecb n () A hA

/-! ### Concrete two-block refutation -/

/-- Any resource class `Within` admitting `E.ecbTwoBlockAdversary` at a parameter `n` with
`2 ≤ ℓ n` and `1 ≤ E.blockLen n` fails to satisfy `Game.IndistinguishableWithin` below error
`1`. -/
theorem not_ecb_indistinguishableWithin_of_twoBlock
    {Resource : Type*} {Within : ℕ → Resource → Encryption.AdversaryOf (List Bool) → Prop}
    (E : BlockCipher) (ℓ : ℕ → ℕ) (r : Resource) (n : ℕ)
    (hℓ : 2 ≤ ℓ n) (hw : 1 ≤ E.blockLen n)
    (hAdmit : Within n r E.ecbTwoBlockAdversary)
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A true m))
      Within ε := by
  intro h
  have hle := h n r E.ecbTwoBlockAdversary hAdmit
  rw [E.advantage_demKeyGameOn_ecbTwoBlockAdversary hℓ hw] at hle
  exact not_lt_of_ge hle hEps

/-- Specialization of `not_ecb_indistinguishableWithin_of_twoBlock` to uniform strict PPT
adversaries (`ECBWithinPPT`). -/
theorem not_ecb_indistinguishableWithin_ppt
    (E : BlockCipher) (ℓ : ℕ → ℕ) (n : ℕ)
    (hℓ : 2 ≤ ℓ n) (hw : 1 ≤ E.blockLen n)
    {ε : ℕ → Unit → ℝ≥0} (hEps : ε n () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A true m))
      ECBWithinPPT ε :=
  E.not_ecb_indistinguishableWithin_of_twoBlock ℓ () n hℓ hw E.isPPT_ecbTwoBlockAdversary hEps

end BlockCipher

end Cslib.Crypto
