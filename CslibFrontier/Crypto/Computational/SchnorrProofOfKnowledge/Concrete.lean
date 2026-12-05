/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security and Attacks for Schnorr Proof of Knowledge

Resource-indexed concrete security transfers (`Game.SuccWithin`), concrete-to-asymptotic bridges,
and sharp challenge-guessing / witness-knowing attacks for
`CslibFrontier/Crypto/Computational/SchnorrProofOfKnowledge.lean`:

1. **Concrete extraction and PoK transfers**: `succWithin_schnorrAcceptGame_of_extraction` and
   `succWithin_schnorrBindAcceptGame_of_extraction` transfer `Game.SuccWithin` bounds from
   `schnorrExtractGame` (respectively `schnorrBindExtractGame`) via the certified rewinding
   extractor `schnorrKnowledgeExtractor` (`isPPTOn_schnorrKnowledgeExtractor`,
   `le_add_sqrt_schnorrExtractionGame`). `succWithin_schnorrPoKGame_of_discreteLog` transfers
   `Game.SuccWithin` from `discreteLogGame` via the certified solver `schnorrPoKToDLogSolver`
   (`isPPTOn_schnorrPoKToDLogSolver`, `succProbability_schnorrPoKGame_le`).
2. **Concrete-to-asymptotic bridges**: `DLogWithinPoly` and `PoKWithinPoly` capture concrete
   polynomial-step halting realizations via `ComputesInTimeOn`, bridging concrete `Game.SuccWithin`
   guarantees to `DiscreteLog` (`discreteLog_of_succWithin_dLogWithinPoly`) and to asymptotic
   Schnorr PoK negligibility (`negligible_schnorrPoKGame_of_succWithin_pokWithinPoly`).
3. **Sharp challenge-guessing and witness attacks**: the strict PPT prover `schnorrZeroGuessProver`
   achieves exact acceptance probability `(F.order d : ℝ≥0)⁻¹` on every non-identity statement
   `u ≠ 0` (`succProbability_schnorrAcceptGame_zeroGuess`) and at least `(M : ℝ≥0)⁻¹` in
   `schnorrPoKGame` (`inv_le_succProbability_schnorrPoKGame_zeroGuess`), refuting `Game.SuccWithin`
   strictly below those thresholds over arbitrary `{Within}`; `dlogZeroGuesser` gives the matching
   `(M : ℝ≥0)⁻¹` sharpness attack on `discreteLogGame`, and `schnorrWitnessProver` achieves `1`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.nnrealSqrt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrAcceptGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrExtractGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrBindAcceptGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrBindExtractGame`: concrete Schnorr acceptance and
  extraction games.
* `Cslib.Crypto.PrimeOrderGroupFamily.DLogWithinPoly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.PoKWithinPoly`: polynomial halting-step resource
  predicates for discrete-logarithm solvers and malicious Schnorr provers.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrZeroGuessProver`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWitnessProver`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlogZeroGuesser`: explicit cheating, honest, and
  discrete-logarithm guessing adversaries.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_schnorrAcceptGame_of_extraction`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_schnorrBindAcceptGame_of_extraction`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_schnorrPoKGame_of_discreteLog`: concrete
  `Game.SuccWithin` soundness transfers through certified reductions.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_succWithin_dLogWithinPoly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.negligible_schnorrPoKGame_of_succWithin_pokWithinPoly`:
  concrete-to-asymptotic bridges via `Game.SuccWithin.indistinguishable_pure_false`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_schnorrZeroGuessProver`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrAcceptGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrPoKGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_discreteLogGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrAcceptGame_witness`: sharp `(order d)⁻¹`
  cheating attacks and `1`-probability witness-knowing attack over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

section Helpers

/-- Nonnegative real square root of an `ℝ≥0` budget. -/
@[expose] noncomputable def nnrealSqrt (x : ℝ≥0) : ℝ≥0 :=
  ⟨√(x : ℝ), Real.sqrt_nonneg _⟩

@[simp] theorem coe_nnrealSqrt (x : ℝ≥0) : (nnrealSqrt x : ℝ) = √(x : ℝ) := rfl

private theorem nnreal_le_add_sqrt_of_real {a b : ℝ≥0} {m : ℕ} {n : ℕ} {ε : ℝ≥0}
    (hb : b ≤ ε) (hreal : (a : ℝ) ≤ 1 / m + 2 / 2 ^ n + √(b : ℝ)) :
    a ≤ (m : ℝ≥0)⁻¹ + 2 / 2 ^ n + nnrealSqrt ε := by
  rw [← NNReal.coe_le_coe]
  have hsqrt : √(b : ℝ) ≤ √(ε : ℝ) := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hb)
  push_cast
  have hbound : (a : ℝ) ≤ (m : ℝ)⁻¹ + 2 / (2 : ℝ) ^ n + √(ε : ℝ) := by
    calc (a : ℝ) ≤ 1 / m + 2 / 2 ^ n + √(b : ℝ) := hreal
      _ ≤ (m : ℝ)⁻¹ + 2 / (2 : ℝ) ^ n + √(ε : ℝ) := by
          rw [one_div]
          exact add_le_add_right hsqrt _
  exact hbound

private theorem inv_nnreal_eq_toNNReal (k : ℕ) :
    (k : ℝ≥0)⁻¹ = ((k : ℝ≥0∞)⁻¹).toNNReal := by
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem inv_le_succProbability_bind {α : Type*} (setup : PMF α) (k : α → Game)
    {M : ℕ} (hk : ∀ a ∈ setup.support, (M : ℝ≥0∞)⁻¹ ≤ k a true) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (setup.bind k) := by
  have htrue : (M : ℝ≥0∞)⁻¹ ≤ (setup.bind k) true := by
    rw [PMF.bind_apply]
    calc (M : ℝ≥0∞)⁻¹ = ∑' a : α, setup a * (M : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := tsum_le_tsum fun a => by
          by_cases ha : a ∈ setup.support
          · exact mul_le_mul_of_nonneg_left (hk a ha) zero_le
          · have h0 : setup a = 0 := (PMF.apply_eq_zero_iff _ _).2 ha
            simp [h0]
  rw [inv_nnreal_eq_toNNReal]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) htrue

end Helpers

section Games

variable (F : PrimeOrderGroupFamily)

/-- Concrete honest-verifier acceptance game for Schnorr's protocol on fixed `(d, u)`. -/
@[expose] noncomputable def schnorrAcceptGame (d : F.Desc) (u : F.Carrier d)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game :=
  acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) u
    (PMF.uniformOfFintype (ZMod (F.order d)))

/-- Concrete discrete-logarithm extraction game for a word extractor on fixed `(d, u)`. -/
@[expose] noncomputable def schnorrExtractGame (d : F.Desc) (u : F.Carrier d)
    (E : (ℕ × F.Desc) × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
    (fun i α u => α • F.generator i.2 = u) E (n, d) u

/-- Concrete honest-verifier acceptance game averaged over statement law `μ`. -/
@[expose] noncomputable def schnorrBindAcceptGame (d : F.Desc) (μ : PMF (F.Carrier d))
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game :=
  μ.bind fun u => F.schnorrAcceptGame d u A n

/-- Concrete extraction game averaged over statement law `μ`. -/
@[expose] noncomputable def schnorrBindExtractGame (d : F.Desc) (μ : PMF (F.Carrier d))
    (E : (ℕ × F.Desc) × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  μ.bind fun u => F.schnorrExtractGame d u E n

end Games

section ConcreteTransfers

variable (F : PrimeOrderGroupFamily)

/-- **Concrete per-statement extraction transfer**: `Game.SuccWithin` for the certified extractor
`F.schnorrKnowledgeExtractor` bounds `Game.SuccWithin` for `F.schnorrAcceptGame d u` via
`le_add_sqrt_schnorrExtractionGame`. -/
theorem succWithin_schnorrAcceptGame_of_extraction
    {ResourceExt ResourcePoK : Type*}
    {ExtWithin : ℕ → ResourceExt → ((ℕ × F.Desc) × List Bool → ProbComp (List Bool)) → Prop}
    {PoKWithin : ℕ → ResourcePoK → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → ResourceExt → ℝ≥0}
    (d : F.Desc) (u : F.Carrier d)
    (hext : Game.SuccWithin (F.schnorrExtractGame d u) ExtWithin ε)
    (mapRes : ℕ → ResourcePoK → ResourceExt)
    (hwithin : ∀ n r A, PoKWithin n r A →
      ExtWithin n (mapRes n r) (F.schnorrKnowledgeExtractor A)) :
    Game.SuccWithin (F.schnorrAcceptGame d u) PoKWithin
      (fun n r => (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n + nnrealSqrt (ε n (mapRes n r))) := by
  intro n r A hA
  exact nnreal_le_add_sqrt_of_real
    (hext n (mapRes n r) (F.schnorrKnowledgeExtractor A) (hwithin n r A hA))
    (F.le_add_sqrt_schnorrExtractionGame A n d u)

/-- **Concrete average-statement extraction transfer**: `Game.SuccWithin` for
`F.schnorrKnowledgeExtractor` over `μ` bounds `Game.SuccWithin` for `F.schnorrBindAcceptGame d μ`
via `le_add_sqrt_bind_schnorrExtractionGame`. -/
theorem succWithin_schnorrBindAcceptGame_of_extraction
    {ResourceExt ResourcePoK : Type*}
    {ExtWithin : ℕ → ResourceExt → ((ℕ × F.Desc) × List Bool → ProbComp (List Bool)) → Prop}
    {PoKWithin : ℕ → ResourcePoK → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → ResourceExt → ℝ≥0}
    (d : F.Desc) (μ : PMF (F.Carrier d))
    (hext : Game.SuccWithin (F.schnorrBindExtractGame d μ) ExtWithin ε)
    (mapRes : ℕ → ResourcePoK → ResourceExt)
    (hwithin : ∀ n r A, PoKWithin n r A →
      ExtWithin n (mapRes n r) (F.schnorrKnowledgeExtractor A)) :
    Game.SuccWithin (F.schnorrBindAcceptGame d μ) PoKWithin
      (fun n r => (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n + nnrealSqrt (ε n (mapRes n r))) := by
  intro n r A hA
  exact nnreal_le_add_sqrt_of_real
    (hext n (mapRes n r) (F.schnorrKnowledgeExtractor A) (hwithin n r A hA))
    (F.le_add_sqrt_bind_schnorrExtractionGame A n d μ)

/-- **Concrete average-key PoK transfer from discrete logarithm**: `Game.SuccWithin` for
`F.discreteLogGame setup` bounds `Game.SuccWithin` for `F.schnorrPoKGame setup` via the
certified reduction `F.schnorrPoKToDLogSolver`. -/
theorem succWithin_schnorrPoKGame_of_discreteLog
    {ResourceDL ResourcePoK : Type*}
    {DLWithin : ℕ → ResourceDL → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {PoKWithin : ℕ → ResourcePoK → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → ResourceDL → ℝ≥0}
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hDL : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε)
    (mapRes : ℕ → ResourcePoK → ResourceDL)
    (hwithin : ∀ n r A, PoKWithin n r A →
      DLWithin n (mapRes n r) (F.schnorrPoKToDLogSolver A)) :
    Game.SuccWithin (F.schnorrPoKGame setup) PoKWithin
      (fun n r => (m n : ℝ≥0)⁻¹ + 2 / 2 ^ n + nnrealSqrt (ε n (mapRes n r))) := by
  intro n r A hA
  exact nnreal_le_add_sqrt_of_real
    (hDL n (mapRes n r) (F.schnorrPoKToDLogSolver A) (hwithin n r A hA))
    (F.succProbability_schnorrPoKGame_le setup A n (m n) (hm0 n) (hm n))

end ConcreteTransfers

section AsymptoticBridges

variable (F : PrimeOrderGroupFamily)

/-- Concrete polynomial halting-step resource predicate for discrete-logarithm adversaries: a
uniform halting machine computes `adv` within `cd.1 * (|input| + 1) ^ cd.2` steps. -/
@[expose] def DLogWithinPoly (_n : ℕ) (cd : ℕ × ℕ)
    (adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  ComputesInTimeOn (encProd encUnary (encProd F.encDesc encBits)) encBits
    (fun input => cd.1 * ((encProd encUnary (encProd F.encDesc encBits) input).length + 1) ^ cd.2)
    (fun input => adv input.1 input.2)

/-- Concrete polynomial halting-step resource predicate for two-stage malicious Schnorr provers:
`commit` and `respond` halt within `(r.1.1, r.1.2)` and `(r.2.1, r.2.2)` polynomial budgets. -/
@[expose] def PoKWithinPoly (_n : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ))
    (A : MaliciousProver (ℕ × F.Desc)) : Prop :=
  let (r₁, r₂) := r
  let (c₁, d₁) := r₁
  let (c₂, d₂) := r₂
  ComputesInTimeOn (encProd (encProd encUnary F.encDesc) encBits) (encProd encBits encBits)
    (fun p =>
      c₁ * ((encProd (encProd encUnary F.encDesc) encBits p).length + 1) ^ d₁)
    (fun p => A.commit p.1 p.2) ∧
  ComputesInTimeOn (encProd (encProd encUnary F.encDesc) (encProd encBits encBits)) encBits
    (fun p =>
      c₂ * ((encProd (encProd encUnary F.encDesc) (encProd encBits encBits) p).length + 1) ^ d₂)
    (fun p =>
      let (nd, ac) := p
      let (a, c) := ac
      A.respond nd a c)

variable {F}

private theorem exists_dLogWithinPoly_of_isPPTOn
    {adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hadv : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => adv input.1 input.2)) :
    ∃ r : ℕ → ℕ × ℕ, (∀ n, r n = r 0) ∧ ∀ n, DLogWithinPoly F n (r n) adv := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadv
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨fun _ => (c, d), fun _ => rfl, fun _ => hcomp.mono hle⟩

private theorem exists_pokWithinPoly_of_isPPT {A : MaliciousProver (ℕ × F.Desc)}
    (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    ∃ r : ℕ → (ℕ × ℕ) × (ℕ × ℕ), (∀ n, r n = r 0) ∧ ∀ n, PoKWithinPoly F n (r n) A := by
  obtain ⟨t₁, ht₁, hcomp₁⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.commit
  obtain ⟨t₂, ht₂, hcomp₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.respond
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  exact ⟨fun _ => ((c₁, d₁), (c₂, d₂)), fun _ => rfl,
    fun _ => ⟨hcomp₁.mono hle₁, hcomp₂.mono hle₂⟩⟩

variable (F)

/-- **Concrete-to-asymptotic discrete-logarithm bridge**: any `Game.SuccWithin` bound under
`DLogWithinPoly` whose error is negligible along every constant `(c, d)` schedule implies
`F.DiscreteLog setup`. -/
theorem discreteLog_of_succWithin_dLogWithinPoly {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.SuccWithin (F.discreteLogGame setup) (DLogWithinPoly F) ε)
    (hneg : ∀ cd : ℕ × ℕ, Negligible fun n => ε n cd) :
    F.DiscreteLog setup := by
  have hind := Game.SuccWithin.indistinguishable_pure_false
    (Admissible := fun adv =>
      IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
        (fun input => adv input.1 input.2))
    (fun r : ℕ → ℕ × ℕ => ∀ n, r n = r 0) h
    (fun _ hadv => exists_dLogWithinPoly_of_isPPTOn hadv)
    (fun r hr => by simpa only [hr] using hneg (r 0))
  exact fun adv hadv => Game.Indistinguishable.negligible_succProbability hind adv hadv

/-- **Concrete-to-asymptotic Schnorr PoK bridge**: any `Game.SuccWithin` bound on
`F.schnorrPoKGame setup` under `PoKWithinPoly` with negligible error along constant schedules
implies asymptotic PoK security against every uniform strict PPT prover. -/
theorem negligible_schnorrPoKGame_of_succWithin_pokWithinPoly {setup : ℕ → PMF F.Desc}
    {ε : ℕ → (ℕ × ℕ) × (ℕ × ℕ) → ℝ≥0}
    (h : Game.SuccWithin (F.schnorrPoKGame setup) (PoKWithinPoly F) ε)
    (hneg : ∀ r : (ℕ × ℕ) × (ℕ × ℕ), Negligible fun n => ε n r)
    {A : MaliciousProver (ℕ × F.Desc)} (hA : A.IsPPT (encProd encUnary F.encDesc)) :
    Negligible fun n => Game.succProbability (F.schnorrPoKGame setup A n) := by
  have hind := Game.SuccWithin.indistinguishable_pure_false
    (Admissible := MaliciousProver.IsPPT (encProd encUnary F.encDesc))
    (fun r : ℕ → (ℕ × ℕ) × (ℕ × ℕ) => ∀ n, r n = r 0) h
    (fun _ hadm => exists_pokWithinPoly_of_isPPT hadm)
    (fun r hr => by simpa only [hr] using hneg (r 0))
  exact Game.Indistinguishable.negligible_succProbability hind A hA

end AsymptoticBridges

section Attacks

variable (F : PrimeOrderGroupFamily)

/-- Challenge-guessing cheating prover for Schnorr's protocol guessing challenge `0`: commit to
`F.generator d` (`1 • g`) with empty state and always answer with `1`. -/
@[expose] noncomputable def schnorrZeroGuessProver : MaliciousProver (ℕ × F.Desc) where
  commit i _ := pure (F.encode i.2 (F.generator i.2), [])
  respond _ _ _ := pure (encNat 1)

/-- `F.schnorrZeroGuessProver` is uniform strict PPT in `(n, d)` and words. -/
theorem isPPT_schnorrZeroGuessProver :
    F.schnorrZeroGuessProver.IsPPT (encProd encUnary F.encDesc) where
  commit := by
    have hcomp : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool => (F.encode p.1.2 (F.generator p.1.2), ([] : List Bool)))
        (encProd (encProd encUnary F.encDesc) encBits) (encProd encBits encBits) := by
      have hd : ComputableInPolyTime
          (fun p : (ℕ × F.Desc) × List Bool => p.1.2)
          (encProd (encProd encUnary F.encDesc) encBits) F.encDesc := by fun_prop
      exact (F.computableInPolyTime_encode_generator hd).prod (ComputableInPolyTime.const [])
    exact hcomp.isPPTOn
  respond := by
    have hcomp : ComputableInPolyTime
        (fun _ : (ℕ × F.Desc) × List Bool × List Bool => encNat 1)
        (encProd (encProd encUnary F.encDesc) (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.const _
    exact hcomp.isPPTOn

private theorem encScalar_one (d : F.Desc) : F.encScalar d 1 = encNat 1 := by
  simp [encScalar, ZMod.val_one]

private theorem acceptsWord_zeroGuess_iff {i : ℕ × F.Desc} {u : F.Carrier i.2} (hu : u ≠ 0)
    (c : ZMod (F.order i.2)) :
    AcceptsWord F.schnorrFamily F.schnorrEncoding i u
      (F.encode i.2 (F.generator i.2)) c (encNat 1) ↔ c = 0 := by
  constructor
  · rintro ⟨t', z', ht', hz', hacc⟩
    have ht_eq : t' = F.generator i.2 := F.encode_injective i.2 ht'
    have hz_eq : z' = (1 : ZMod (F.order i.2)) :=
      (F.encScalar i.2).injective (hz'.trans (F.encScalar_one i.2).symm)
    subst ht_eq hz_eq
    have hmul : (1 : ZMod (F.order i.2)) • F.generator i.2 = F.generator i.2 + c • u := by
      simpa [schnorrFamily, schnorr_accepts_iff] using hacc
    have hcu : c • u = 0 := by
      rw [one_smul, eq_comm, add_eq_left] at hmul
      exact hmul
    rcases eq_or_ne c 0 with rfl | hc
    · rfl
    · exfalso
      have hzero : u = 0 := by
        simpa [hc] using congrArg (c⁻¹ • ·) hcu
      exact hu hzero
  · rintro rfl
    refine ⟨F.generator i.2, 1, rfl, F.encScalar_one i.2, ?_⟩
    simp [schnorrFamily, schnorr_accepts_iff]

/-- On any non-identity statement `u ≠ 0`, `F.schnorrZeroGuessProver` achieves exact acceptance
probability `(F.order d : ℝ≥0)⁻¹`. -/
theorem succProbability_schnorrAcceptGame_zeroGuess (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0)
    (n : ℕ) :
    Game.succProbability (F.schnorrAcceptGame d u F.schnorrZeroGuessProver n) =
      (F.order d : ℝ≥0)⁻¹ := by
  classical
  have hgame :
      F.schnorrAcceptGame d u F.schnorrZeroGuessProver n =
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => decide (c = 0) := by
    simp only [schnorrAcceptGame, acceptanceGame, schnorrZeroGuessProver,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun c => ?_)
    exact congrArg PMF.pure (decide_eq_decide.mpr (F.acceptsWord_zeroGuess_iff (i := (n, d)) hu c))
  rw [hgame, Game.succProbability, PMF.map_apply,
    tsum_eq_single (0 : ZMod (F.order d)) fun c hc => by simp [hc],
    inv_nnreal_eq_toNNReal]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Sharp `1 / q` cheating-prover refutation on fixed `u ≠ 0`**: over any `Within` admitting
`F.schnorrZeroGuessProver`, `F.schnorrAcceptGame d u` fails every concrete bound below
`(F.order d : ℝ≥0)⁻¹`. -/
theorem not_succWithin_schnorrAcceptGame {Resource : Type*}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0)
    {n : ℕ} {res : Resource}
    (hA : Within n res F.schnorrZeroGuessProver)
    (hε : ε n res < (F.order d : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (F.schnorrAcceptGame d u) Within ε := by
  intro hsucc
  have hle := hsucc n res F.schnorrZeroGuessProver hA
  rw [F.succProbability_schnorrAcceptGame_zeroGuess d hu n] at hle
  exact not_lt_of_ge hle hε

private theorem inv_le_acceptance_zeroGuess_of_le (n : ℕ) {d : F.Desc} {M : ℕ} (hM : F.order d ≤ M)
    (u : F.Carrier d) :
    (M : ℝ≥0∞)⁻¹ ≤
      (acceptanceGame F.schnorrFamily F.schnorrEncoding F.schnorrZeroGuessProver (n, d) u
        (PMF.uniformOfFintype (ZMod (F.order d)))) true := by
  classical
  have hacc0 :
      AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u
        (F.encode d (F.generator d)) 0 (encNat 1) :=
    ⟨F.generator d, 1, rfl, F.encScalar_one d, by simp [schnorrFamily, schnorr_accepts_iff]⟩
  simp only [acceptanceGame, schnorrZeroGuessProver, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  have hsingle :
      (PMF.uniformOfFintype (ZMod (F.order d))) (0 : ZMod (F.order d)) *
          PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u
            (F.encode d (F.generator d)) 0 (encNat 1))) true =
        (F.order d : ℝ≥0∞)⁻¹ := by
    rw [decide_eq_true hacc0, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, ZMod.card]
  have hle_sum :
      (PMF.uniformOfFintype (ZMod (F.order d))) (0 : ZMod (F.order d)) *
          PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u
            (F.encode d (F.generator d)) 0 (encNat 1))) true ≤
        ∑' c, (PMF.uniformOfFintype (ZMod (F.order d))) c *
          PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u
            (F.encode d (F.generator d)) c (encNat 1))) true :=
    le_tsum (fun c =>
      (PMF.uniformOfFintype (ZMod (F.order d))) c *
        PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) u
          (F.encode d (F.generator d)) c (encNat 1))) true) (0 : ZMod (F.order d))
  calc (M : ℝ≥0∞)⁻¹ ≤ (F.order d : ℝ≥0∞)⁻¹ := by gcongr
    _ = _ := hsingle.symm
    _ ≤ _ := hle_sum

/-- Across any setup producing groups of order at most `M`, `F.schnorrZeroGuessProver` wins
`F.schnorrPoKGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_schnorrPoKGame_zeroGuess (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.schnorrPoKGame setup F.schnorrZeroGuessProver n) := by
  simp only [schnorrPoKGame, PMF.monad_bind_eq_bind]
  refine inv_le_succProbability_bind (setup n) _ fun d hd => ?_
  rw [PMF.bind_apply]
  calc (M : ℝ≥0∞)⁻¹ = ∑' _ : ZMod (F.order d),
        (PMF.uniformOfFintype (ZMod (F.order d))) _ * (M : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun α =>
        mul_le_mul_of_nonneg_left (F.inv_le_acceptance_zeroGuess_of_le n (hM d hd) _) zero_le

/-- **Sharp `1 / q` cheating-prover refutation on `schnorrPoKGame`**: over any `Within` admitting
`F.schnorrZeroGuessProver`, `F.schnorrPoKGame setup` fails every concrete bound below `(M : ℝ≥0)⁻¹`.
-/
theorem not_succWithin_schnorrPoKGame {Resource : Type*}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M)
    {res : Resource} (hA : Within n res F.schnorrZeroGuessProver)
    (hε : ε n res < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (F.schnorrPoKGame setup) Within ε := by
  intro hsucc
  have hle := (F.inv_le_succProbability_schnorrPoKGame_zeroGuess setup hM).trans
    (hsucc n res F.schnorrZeroGuessProver hA)
  exact not_lt_of_ge hle hε

/-- Honest witness-knowing prover for Schnorr's protocol given witness family `α₀`. -/
@[expose] def schnorrWitnessProver (α₀ : ∀ d : F.Desc, ZMod (F.order d)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i _ := pure (F.encode i.2 (0 : F.Carrier i.2), [])
  respond i _ cWord := pure (encNat (((ofBits cWord : ZMod (F.order i.2)) * α₀ i.2).val))

/-- Given the true discrete logarithm `α₀ d` of `α₀ d • F.generator d`, `schnorrWitnessProver α₀`
is accepted with probability `1`. -/
theorem succProbability_schnorrAcceptGame_witness (α₀ : ∀ d : F.Desc, ZMod (F.order d))
    (d : F.Desc) (n : ℕ) :
    Game.succProbability
        (F.schnorrAcceptGame d (α₀ d • F.generator d) (F.schnorrWitnessProver α₀) n) = 1 := by
  classical
  have hgame :
      F.schnorrAcceptGame d (α₀ d • F.generator d) (F.schnorrWitnessProver α₀) n =
        PMF.pure true := by
    simp only [schnorrAcceptGame, acceptanceGame, schnorrWitnessProver,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hconst :
        (fun c : ZMod (F.order d) =>
          PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d)
            (α₀ d • F.generator d) (F.encode d 0) c
            (encNat ((ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) *
              α₀ d).val)))) =
          fun _ => PMF.pure true := by
      funext c
      have hchal : (ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) = c := by
        simp [schnorrEncoding, encScalar, encNat_apply, ofBits_bits]
      have hacc : AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) (α₀ d • F.generator d)
          (F.encode d 0) c
          (encNat ((ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) *
            α₀ d).val) := by
        refine ⟨0, c * α₀ d, rfl, ?_, ?_⟩
        · rw [hchal]
          rfl
        · simp [schnorrFamily, schnorr_accepts_iff, mul_smul]
      rw [decide_eq_true hacc]
    rw [hconst, PMF.bind_const]
  rw [hgame, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Honest `= 1` prover refutation**: over any `Within` admitting `F.schnorrWitnessProver α₀`,
`F.schnorrAcceptGame d (α₀ d • F.generator d)` fails every bound `< 1`. -/
theorem not_succWithin_schnorrAcceptGame_witness {Resource : Type*}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (α₀ : ∀ d : F.Desc, ZMod (F.order d)) (d : F.Desc)
    {n : ℕ} {res : Resource} (hA : Within n res (F.schnorrWitnessProver α₀))
    (hε : ε n res < 1) :
    ¬ Game.SuccWithin (F.schnorrAcceptGame d (α₀ d • F.generator d)) Within ε := by
  intro hsucc
  have hle := hsucc n res (F.schnorrWitnessProver α₀) hA
  rw [F.succProbability_schnorrAcceptGame_witness α₀ d n] at hle
  exact not_lt_of_ge hle hε

/-- Constant discrete-logarithm guesser outputting `[]` (representing `0 : ZMod q`). -/
@[expose] def dlogZeroGuesser (_ : ℕ) (_ : F.Desc × List Bool) : ProbComp (List Bool) :=
  pure []

/-- `F.dlogZeroGuesser` is uniform strict PPT. -/
theorem isPPTOn_dlogZeroGuesser :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dlogZeroGuesser input.1 input.2) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- Across any setup producing groups of order at most `M`, `F.dlogZeroGuesser` wins
`F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹` (and exact `(F.order d : ℝ≥0)⁻¹`
on point setup `PMF.pure d`). -/
theorem inv_le_succProbability_discreteLogGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) := by
  classical
  simp only [discreteLogGame, dlogZeroGuesser, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  refine inv_le_succProbability_bind (setup n) _ fun d hd => ?_
  have hnil : (ofBits [] : ZMod (F.order d)) = 0 := Nat.cast_zero
  rw [hnil, PMF.bind_apply, tsum_eq_single (0 : ZMod (F.order d))
    fun α hα => by simp [Ne.symm hα]]
  simpa [PMF.uniformOfFintype_apply, ZMod.card] using
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))

/-- **Sharp `1 / q` discrete-logarithm guessing refutation**: over any `Within` admitting
`F.dlogZeroGuesser`, `F.discreteLogGame setup` fails every concrete bound below `(M : ℝ≥0)⁻¹`. -/
theorem not_succWithin_discreteLogGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M)
    {res : Resource} (hA : Within n res F.dlogZeroGuesser)
    (hε : ε n res < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (F.discreteLogGame setup) Within ε := by
  intro hsucc
  have hle := (F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hM).trans
    (hsucc n res F.dlogZeroGuesser hA)
  exact not_lt_of_ge hle hε

end Attacks

end Cslib.Crypto.PrimeOrderGroupFamily
