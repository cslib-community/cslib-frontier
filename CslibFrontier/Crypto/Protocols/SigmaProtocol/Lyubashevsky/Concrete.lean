/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.ProofOfKnowledge
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Extraction
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Failure
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Simulation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.RandomOracle
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Concrete Security Bounds, Tight Guessing Attacks, and Signing Availability for Lyubashevsky

Packages Lyubashevsky's lattice identification, proof-of-knowledge extraction, aborting
Fiat–Shamir signing, visible ROM simulation, and homogeneous SIS forking results into finite-budget
`Game.SuccWithin` and `Game.IndistinguishableWithin` statements, paired with unconditional
`1 / 2 ^ k` zero-witness guessing attacks and exponential signing-failure bounds.

## Model and scope (`#5285`, `#11120`, `#5293`)

* `WithinLyubashevskyProverTime` charges both stages of a `MaliciousProver LyubashevskyParams`
  under explicit halting fair-coin step schedules (`ComputesInTimeOn`).
* `succWithin_lyubashevskyAcceptance_of_extraction_le`,
  `succWithin_lyubashevskyDirectAttack_of_reduction_le`, and
  `succProbability_lyubashevskyFork_le_sis_add` are **conditional concrete step helpers** (`#5285`,
  `#11120`): the direct-attack bound corresponds to `[BonehShoup2023]`, eq. (19.18) (a step toward
  Theorem 19.14, `#5293`, without certifying relaxed-to-homogeneous SIS efficiency across keys).
* `inv_two_pow_le_succProbability_acceptanceGame_guessing`,
  `not_succWithin_lyubashevskyAcceptance_of_guessing`,
  `inv_two_pow_le_succProbability_directAttack`,
  `lyubashevskySignBounded_apply_none_le`, `isQueryBounded_lyubashevskyROMSignature`, and
  `indistinguishableWithin_lyubashevskySignAttempts_le_one` are **unconditional** finite bounds.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyAcceptanceGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyExtractionGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyDirectGame`: packaged proof-of-knowledge,
  extraction, and direct-impersonation `Game` experiments.
* `Cslib.Crypto.Protocols.SigmaProtocol.WithinLyubashevskyProverTime`: explicit halting step-budget
  predicate for two-stage `MaliciousProver`s.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyGuessingProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyDirectGuessingImpersonator`: zero-witness
  impersonators committing `0` and answering `0`.
* `Cslib.Crypto.Protocols.SigmaProtocol.WithinLyubashevskyContQueries`: query-budget predicate for
  `K ≤ 1` visible ROM simulation continuations.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_lyubashevskyAcceptance_le_add_sqrt`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_lyubashevskyAcceptance_of_extraction_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_lyubashevskyDirectAttack_of_reduction_le`:
  concrete extraction and direct-attack bounds.
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPT_lyubashevskyGuessingProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.exists_withinLyubashevskyProverTime_guessing`,
  `Cslib.Crypto.Protocols.SigmaProtocol.inv_two_pow_le_succProbability_acceptanceGame_guessing`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_lyubashevskyAcceptance_of_guessing`,
  `Cslib.Crypto.Protocols.SigmaProtocol.inv_two_pow_le_succProbability_directAttack`: sharp
  `1 / 2 ^ k` guessing lower bounds and `Game.SuccWithin` refutations.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBounded_apply_none_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirAbort_sign_fixedHash_none_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.isQueryBounded_lyubashevskyROMSignature`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_lyubashevskySignAttempts_le_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_lyubashevskyFork_le_sis_add`: bounded
  abort decay, ROM query budgets, `K ≤ 1` simulation indistinguishability, and fork-to-SIS transfer.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 19.6, eq. (19.18) and Theorem 19.14.
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009]
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012]
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Turing.MultiTapeTM OracleComp ROMSignature
open scoped ENNReal NNReal _root_.Matrix

/-! ### Concrete proof-of-knowledge bounds and tight guessing attack -/

section ProofOfKnowledge

/-- Packaged honest-verifier acceptance `Game` for `lyubashevskyFamily p` on statement `y`. -/
@[expose] noncomputable def lyubashevskyAcceptanceGame (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (A : MaliciousProver LyubashevskyParams) (_ : ℕ) : Game :=
  acceptanceGame lyubashevskyFamily lyubashevskyEncoding A p y
    (PMF.uniformOfFintype (BitString p.k))

/-- Packaged relaxed-SIS extraction `Game` for `lyubashevskyFamily p` on statement `y`. -/
@[expose] noncomputable def lyubashevskyExtractionGame (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (E : LyubashevskyParams × List Bool → ProbComp (List Bool)) (_ : ℕ) : Game :=
  extractionGame lyubashevskyEncoding encLyubashevskyExtracted
    (fun p u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (p.γ - p.β)) 1) u)
    E p y

/-- Halting fair-coin step-budget predicate for both stages of a `MaliciousProver` over
`LyubashevskyParams`, indexed by encoded input lengths `(r.1, r.2)`. -/
@[expose] def WithinLyubashevskyProverTime (_ : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : MaliciousProver LyubashevskyParams) : Prop :=
  ComputesInTimeOn (encProd encLyubashevskyParams encBits) (encProd encBits encBits)
    (fun q => r.1 (encProd encLyubashevskyParams encBits q).length)
    (fun q => A.commit q.1 q.2) ∧
  ComputesInTimeOn (encProd encLyubashevskyParams (encProd encBits encBits)) encBits
    (fun q => r.2 (encProd encLyubashevskyParams (encProd encBits encBits) q).length)
    (fun (p, st, c) => A.respond p st c)

/-- Every `WithinLyubashevskyProverTime` prover with polynomially bounded stage schedules is
uniform strict PPT. -/
theorem withinLyubashevskyProverTime_isPPT {n : ℕ} {r : (ℕ → ℕ) × (ℕ → ℕ)}
    (hr1 : PolynomiallyBounded r.1) (hr2 : PolynomiallyBounded r.2)
    {A : MaliciousProver LyubashevskyParams} (hA : WithinLyubashevskyProverTime n r A) :
    A.IsPPT encLyubashevskyParams :=
  ⟨hA.1.isPPTOn (.of_polynomiallyBounded _ hr1),
    hA.2.isPPTOn (.of_polynomiallyBounded _ hr2)⟩

/-- Explicit `ε ≤ 1 / 2 ^ p.k + √ε'` concrete knowledge-extraction inequality for
`lyubashevskyAcceptanceGame` from `le_add_sqrt_extractionGame`. -/
theorem succProbability_lyubashevskyAcceptance_le_add_sqrt (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (A : MaliciousProver LyubashevskyParams) (n : ℕ) :
    (Game.succProbability (lyubashevskyAcceptanceGame p y A n) : ℝ) ≤
      1 / 2 ^ p.k +
        √(Game.succProbability
          (lyubashevskyExtractionGame p y (lyubashevskyKnowledgeExtractor A) n)) := by
  have hclose : CloseTo (PMF.uniformOfFintype (BitString p.k))
      (ProbComp.eval (lyubashevskySampleChallenge p)) (0 : ℝ≥0) := by
    rw [lyubashevskySampleChallenge, ProbComp.eval_uniform]
    exact CloseTo.refl _
  have h := le_add_sqrt_extractionGame efficientSpecialSoundness_lyubashevsky.specialSoundness
    extractorRealizedBy_lyubashevskyExtractorAdapter A p y
    (sampleChallenge := lyubashevskySampleChallenge) hclose
  simpa only [lyubashevskyAcceptanceGame, lyubashevskyExtractionGame,
    lyubashevskyKnowledgeExtractor, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_zero, mul_zero, add_zero] using h

/-- Conditional concrete extraction step helper (`#5285`, `#11120`): if
`lyubashevskyKnowledgeExtractor A` has relaxed-SIS extraction probability at most `εExtract n r`
for every `WithinLyubashevskyProverTime n r` prover `A`, then `lyubashevskyAcceptanceGame p y`
satisfies `Game.SuccWithin` with bound `Real.toNNReal (1 / 2 ^ p.k + √(εExtract n r))`. -/
theorem succWithin_lyubashevskyAcceptance_of_extraction_le (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (εExtract : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0)
    (hextract : ∀ n r (A : MaliciousProver LyubashevskyParams),
      WithinLyubashevskyProverTime n r A →
      Game.succProbability
        (lyubashevskyExtractionGame p y (lyubashevskyKnowledgeExtractor A) n) ≤ εExtract n r) :
    Game.SuccWithin (lyubashevskyAcceptanceGame p y) WithinLyubashevskyProverTime
      (fun n r => Real.toNNReal (1 / 2 ^ p.k + √(εExtract n r))) := by
  intro n r A hA
  have hle := (succProbability_lyubashevskyAcceptance_le_add_sqrt p y A n).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hextract n r A hA))))
  simpa using Real.toNNReal_le_toNNReal hle

/-- Zero-witness cheating prover that commits to `0` and outputs response `0` for any statement,
passing verification whenever the challenge equals `fun _ => false`. -/
def lyubashevskyGuessingProver : MaliciousProver LyubashevskyParams where
  commit p _ := pure (lyubashevskyEncoding.commitment p 0, [])
  respond p _ _ := pure (lyubashevskyEncoding.response p (some 0))

private theorem commitment_zero_eq_replicate (p : LyubashevskyParams) :
    lyubashevskyEncoding.commitment p 0 = encList encIntBin (List.replicate p.n (0 : ℤ)) := by
  change (encList encIntBin)
    (List.ofFn fun i : Fin p.n => ((0 : Fin p.n → ZMod p.q) i).cast) = _
  simp only [Pi.zero_apply, ZMod.cast_zero, List.ofFn_const]

private theorem response_zero_eq_replicate (p : LyubashevskyParams) :
    lyubashevskyEncoding.response p (some 0) =
      encSilentOption (encList encIntBin) (some (List.replicate p.m (0 : ℤ))) := by
  change (encSilentOption (encList encIntBin))
    (Option.map List.ofFn (some (fun _ : Fin p.m => (0 : ℤ)))) = _
  rw [Option.map_some, List.ofFn_const]

/-- `lyubashevskyGuessingProver` is uniformly strict PPT in `encLyubashevskyParams`. -/
theorem isPPT_lyubashevskyGuessingProver :
    lyubashevskyGuessingProver.IsPPT encLyubashevskyParams := by
  refine ⟨?_, ?_⟩
  · have hfn : (fun inp : LyubashevskyParams × List Bool =>
        (pure (lyubashevskyEncoding.commitment inp.1 0, ([] : List Bool)) :
          ProbComp (List Bool × List Bool))) =
        fun inp => pure (encList encIntBin (List.replicate inp.1.n (0 : ℤ)), ([] : List Bool)) :=
      funext fun inp => congrArg pure (Prod.ext (commitment_zero_eq_replicate inp.1) rfl)
    have hcomp : ComputableInPolyTime
        (fun inp : LyubashevskyParams × List Bool =>
          (encList encIntBin (List.replicate inp.1.n (0 : ℤ)), ([] : List Bool)))
        (encProd encLyubashevskyParams encBits) (encProd encBits encBits) := by
      have hn : ComputableInPolyTime (fun inp : LyubashevskyParams × List Bool => inp.1.n)
          (encProd encLyubashevskyParams encBits) encUnary := by fun_prop
      have h0 : ComputableInPolyTime (fun _ : LyubashevskyParams × List Bool => (0 : ℤ))
          (encProd encLyubashevskyParams encBits) encIntBin := ComputableInPolyTime.const _
      exact (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.replicate hn h0)).prod
        (ComputableInPolyTime.const [])
    dsimp only [lyubashevskyGuessingProver]
    rw [hfn]
    exact hcomp.isPPTOn
  · have hfn : (fun inp : LyubashevskyParams × List Bool × List Bool =>
        (pure (lyubashevskyEncoding.response inp.1 (some 0)) : ProbComp (List Bool))) =
        fun inp => pure (encSilentOption (encList encIntBin)
          (some (List.replicate inp.1.m (0 : ℤ)))) :=
      funext fun inp => congrArg pure (response_zero_eq_replicate inp.1)
    have hcomp : ComputableInPolyTime
        (fun inp : LyubashevskyParams × List Bool × List Bool =>
          encSilentOption (encList encIntBin) (some (List.replicate inp.1.m (0 : ℤ))))
        (encProd encLyubashevskyParams (encProd encBits encBits)) encBits := by
      have hm :
          ComputableInPolyTime (fun inp : LyubashevskyParams × List Bool × List Bool => inp.1.m)
            (encProd encLyubashevskyParams (encProd encBits encBits)) encUnary := by fun_prop
      have h0 : ComputableInPolyTime
          (fun _ : LyubashevskyParams × List Bool × List Bool => (0 : ℤ))
          (encProd encLyubashevskyParams (encProd encBits encBits)) encIntBin :=
        ComputableInPolyTime.const _
      exact ComputableInPolyTime.encoding_comp
        ((ComputableInPolyTime.optionSome (encList encIntBin)).comp
          (ComputableInPolyTime.replicate hm h0))
    dsimp only [lyubashevskyGuessingProver]
    rw [hfn]
    exact hcomp.isPPTOn

/-- `lyubashevskyGuessingProver` admits polynomially bounded halting stage step schedules under
`WithinLyubashevskyProverTime`. -/
theorem exists_withinLyubashevskyProverTime_guessing :
    ∃ r₀ : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded r₀.1 ∧ PolynomiallyBounded r₀.2 ∧
      ∀ n, WithinLyubashevskyProverTime n r₀ lyubashevskyGuessingProver := by
  obtain ⟨t₁, ht₁, hcomp₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_lyubashevskyGuessingProver.commit
  obtain ⟨t₂, ht₂, hcomp₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_lyubashevskyGuessingProver.respond
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  refine ⟨(fun m => c₁ * (m + 1) ^ d₁, fun m => c₂ * (m + 1) ^ d₂),
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
    (PolynomiallyBounded.const c₂).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₂),
    fun _ => ⟨hcomp₁.mono hle₁, hcomp₂.mono hle₂⟩⟩

private theorem accepts_zero_false (n m k q γ β : ℕ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) :
    (lyubashevsky n m k q γ β).Accepts y 0 (fun _ => false) (some 0) := by
  rw [lyubashevsky_accepts_some_iff]
  refine ⟨zero_mem_intBox (γ - β), ?_⟩
  have hchal :
      (Int.cast ∘ lyubashevskyChallenge (fun _ : Fin k => false) : Fin k → ZMod q) = 0 := by
    funext i; simp [lyubashevskyChallenge]
  simp [hchal]

private theorem map_uniform_decide_ge_inv_card {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] {a₀ : α} (ha₀ : P a₀) :
    ((Fintype.card α : ℝ≥0)⁻¹) ≤
      Game.succProbability ((PMF.uniformOfFintype α).map fun a => decide (P a)) := by
  have hle : ((Fintype.card α : ℝ≥0∞)⁻¹) ≤
      ((PMF.uniformOfFintype α).map fun a => decide (P a)) true := by
    rw [PMF.map_apply, tsum_fintype]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a₀))
    simp [ha₀, PMF.uniformOfFintype_apply]
  refine le_trans ?_ (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle)
  simp

/-- **Sharp `1 / 2 ^ p.k` knowledge-error lower bound**: `lyubashevskyGuessingProver` succeeds in
`lyubashevskyAcceptanceGame p y` with probability at least `(2 ^ p.k : ℝ≥0)⁻¹` for every
parameter `p` and statement `y`. -/
theorem inv_two_pow_le_succProbability_acceptanceGame_guessing (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (n : ℕ) :
    ((2 ^ p.k : ℝ≥0)⁻¹) ≤
      Game.succProbability (lyubashevskyAcceptanceGame p y lyubashevskyGuessingProver n) := by
  have heq : lyubashevskyAcceptanceGame p y lyubashevskyGuessingProver n =
      (PMF.uniformOfFintype (BitString p.k)).map (fun c =>
        @decide (AcceptsWord lyubashevskyFamily lyubashevskyEncoding p y
          (lyubashevskyEncoding.commitment p 0) c (lyubashevskyEncoding.response p (some 0)))
          (Classical.propDecidable _)) := by
    simp only [lyubashevskyAcceptanceGame, acceptanceGame, lyubashevskyGuessingProver,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.map, Function.comp_def]
  rw [heq]
  have hacc : AcceptsWord lyubashevskyFamily lyubashevskyEncoding p y
      (lyubashevskyEncoding.commitment p 0) (fun _ => false)
      (lyubashevskyEncoding.response p (some 0)) :=
    ⟨0, some 0, rfl, rfl, accepts_zero_false p.n p.m p.k p.q p.γ p.β y⟩
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    @map_uniform_decide_ge_inv_card (BitString p.k) _ _
      (fun c => AcceptsWord lyubashevskyFamily lyubashevskyEncoding p y
        (lyubashevskyEncoding.commitment p 0) c (lyubashevskyEncoding.response p (some 0)))
      (fun _ => Classical.propDecidable _) (fun _ => false) hacc

/-- **Tightness of the `1 / 2 ^ p.k` extraction error**: `lyubashevskyGuessingProver` refutes any
`Game.SuccWithin` bound strictly below `(2 ^ p.k : ℝ≥0)⁻¹` at its certified polynomial halting
schedule `r₀`. -/
theorem not_succWithin_lyubashevskyAcceptance_of_guessing (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    {n₀ : ℕ} :
    ∃ r₀ : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded r₀.1 ∧ PolynomiallyBounded r₀.2 ∧
      ∀ {ε : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0}, ε n₀ r₀ < (2 ^ p.k : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (lyubashevskyAcceptanceGame p y) WithinLyubashevskyProverTime ε := by
  obtain ⟨r₀, hr1, hr2, hwithin⟩ := exists_withinLyubashevskyProverTime_guessing
  refine ⟨r₀, hr1, hr2, fun {ε} hε hsucc => ?_⟩
  have hle := inv_two_pow_le_succProbability_acceptanceGame_guessing p y n₀
  exact not_lt_of_ge (hle.trans (hsucc n₀ r₀ lyubashevskyGuessingProver (hwithin n₀))) hε

end ProofOfKnowledge

/-!
### Direct impersonation attack bounds (`BonehShoup2023`, eq. (19.18) step toward Theorem 19.14)
-/

section DirectAttack

/-- Direct impersonation `Game` for `lyubashevsky n m k q γ β` under key generator `keyGen`. -/
@[expose] noncomputable def lyubashevskyDirectGame (n m k q γ β : ℕ)
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))))
    (A : Impersonator
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ))) (_ : ℕ) : Game :=
  (lyubashevsky n m k q γ β).directAttack keyGen A

/-- Zero-witness direct impersonator committing `0` and always answering `some 0`. -/
noncomputable def lyubashevskyDirectGuessingImpersonator (n m k q : ℕ) :
    Impersonator
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) where
  State := Unit
  commit _ := PMF.pure (0, ())
  respond _ _ := PMF.pure (some 0)

/-- Conditional concrete direct-attack step helper (`#5285`, `#11120`, `#5293`), packaging
`lyubashevsky_succProbability_directAttack_le` into `Game.SuccWithin` relative to relaxed-SIS
extraction probability `εExtract n r` on `Impersonator.rewind`. -/
theorem succWithin_lyubashevskyDirectAttack_of_reduction_le {Resource : Type*}
    (n m k q γ β : ℕ)
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))))
    (Within : ℕ → Resource → Impersonator
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) → Prop)
    (εExtract : ℕ → Resource → ℝ≥0)
    (hextract : ∀ κ r A, Within κ r A →
      Game.succProbability (oneWayGame (keyGen.map fun key => ((0 : Fin m ⊕ Fin k → ℤ), key.2))
        (fun u y => SIS.IsSolution (Matrix.fromCols y.1 y.2) (max (2 * (γ - β)) 1) u)
        (A.rewind (lyubashevskyExtract n m k q))) ≤ εExtract κ r) :
    Game.SuccWithin (lyubashevskyDirectGame n m k q γ β keyGen) Within
      (fun κ r => Real.toNNReal (1 / 2 ^ k + √(εExtract κ r))) := by
  intro κ r A hA
  have hle := (lyubashevsky_succProbability_directAttack_le keyGen A).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hextract κ r A hA))))
  simpa [lyubashevskyDirectGame] using Real.toNNReal_le_toNNReal hle

/-- **Sharp `1 / 2 ^ k` direct-attack lower bound**: `lyubashevskyDirectGuessingImpersonator` wins
`lyubashevskyDirectGame` with probability at least `(2 ^ k : ℝ≥0)⁻¹` for every `keyGen`. -/
theorem inv_two_pow_le_succProbability_directAttack (n m k q γ β : ℕ)
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)))) (κ : ℕ) :
    ((2 ^ k : ℝ≥0)⁻¹) ≤
      Game.succProbability (lyubashevskyDirectGame n m k q γ β keyGen
        (lyubashevskyDirectGuessingImpersonator n m k q) κ) := by
  have heq : lyubashevskyDirectGame n m k q γ β keyGen
      (lyubashevskyDirectGuessingImpersonator n m k q) κ =
      keyGen.bind fun key => (PMF.uniformOfFintype (BitString k)).map fun c =>
        (lyubashevsky n m k q γ β).verify key.2 0 c (some 0) := by
    simp only [lyubashevskyDirectGame, directAttack, lyubashevskyDirectGuessingImpersonator,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  have hpt (key : Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))) :
      ((2 ^ k : ℝ≥0∞)⁻¹) ≤
        ((PMF.uniformOfFintype (BitString k)).map fun c =>
          (lyubashevsky n m k q γ β).verify key.2 0 c (some 0)) true := by
    have hsub := @map_uniform_decide_ge_inv_card (BitString k) _ _
      (fun c => (lyubashevsky n m k q γ β).verify key.2 0 c (some 0) = true)
      (fun _ => Classical.propDecidable _) (fun _ => false)
      (by simpa [Accepts] using accepts_zero_false n m k q γ β key.2)
    have hcoe := ENNReal.coe_le_coe.mpr hsub
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hcoe
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcoe
  have hbind : ((2 ^ k : ℝ≥0∞)⁻¹) ≤
      (lyubashevskyDirectGame n m k q γ β keyGen
        (lyubashevskyDirectGuessingImpersonator n m k q) κ) true := by
    rw [heq, PMF.bind_apply]
    calc ((2 ^ k : ℝ≥0∞)⁻¹) = ∑' key, keyGen key * ((2 ^ k : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' key, keyGen key * ((PMF.uniformOfFintype (BitString k)).map fun c =>
            (lyubashevsky n m k q γ β).verify key.2 0 c (some 0)) true :=
          tsum_le_tsum fun key => mul_le_mul_of_nonneg_left (hpt key) zero_le
  have hcoe_eq : ((2 ^ k : ℝ≥0∞)⁻¹) = (((2 ^ k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcoe_eq] at hbind
  simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hbind

end DirectAttack

/-! ### Bounded aborting signing availability, ROM simulation, and fork-to-SIS transfer -/

section SigningAndForking

/-- **Exponential bounded-signing abort bound**: across `K` independent signing attempts under any
commitment-dependent deterministic hash `h`, `lyubashevskySignBounded` aborts with probability at
most `(4 * m * β / (2 * γ + 1)) ^ K` whenever `2 * β ≤ γ`, `k * η ≤ β`, and `|S i j| ≤ η`. -/
theorem lyubashevskySignBounded_apply_none_le {n m k q γ β η : ℕ} {M : Type}
    (hβ : 2 * β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (h : M × (Fin n → ZMod q) → BitString k) (K : ℕ) (msg : M) :
    lyubashevskySignBounded n m k q γ β h K S y msg none ≤
      (4 * m * β / (2 * γ + 1 : ℝ≥0∞)) ^ K := by
  rw [lyubashevskySignBounded_apply_none]
  exact pow_le_pow_left' (lyubashevskySignAttempt_none_le hβ hη hS y h msg) K

/-- Every branch of `lyubashevskyROMSignature M n m k q η γ β K` makes at most `K` hash calls per
signing invocation. -/
theorem isQueryBounded_lyubashevskyROMSignature (M : Type) (n m k q η γ β K : ℕ) [NeZero q]
    (sk : Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)))
    (msg : M) (coins : (lyubashevskyROMSignature M n m k q η γ β K).SignCoins) :
    ((lyubashevskyROMSignature M n m k q η γ β K).sign sk msg coins).IsQueryBounded K :=
  fiatShamirAbortSign_queryBound (lyubashevsky n m k q γ β) sk msg K coins

/-- Fixed-hash abort bound for `lyubashevskyROMSignature`: averaging the shared-RO `K`-attempt
signer against any deterministic hash `h` aborts with probability at most
`(4 * m * β / (2 * γ + 1)) ^ K`. -/
theorem fiatShamirAbort_sign_fixedHash_none_le {M : Type} {n m k q η γ β K : ℕ} [NeZero q]
    (hβ : 2 * β ≤ γ) (hη : k * η ≤ β)
    {S : Matrix (Fin m) (Fin k) ℤ} (hS : ∀ i j, |S i j| ≤ η)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
    (h : M × (Fin n → ZMod q) → BitString k) (msg : M) :
    let scheme := lyubashevskyROMSignature M n m k q η γ β K
    (((scheme.signCoins (S, y) msg).bind fun coins =>
      OracleComp.interpret (fun pt => PMF.pure (h pt)) (scheme.sign (S, y) msg coins)) none) ≤
      (4 * m * β / (2 * γ + 1 : ℝ≥0∞)) ^ K := by
  dsimp only [lyubashevskyROMSignature]
  rw [fiatShamirAbort_sign_fixedHash]
  exact lyubashevskySignBounded_apply_none_le hβ hη hS y h K msg

/-- Query-budget admissibility predicate for Boolean continuations in `K`-attempt visible signing
simulation
(`CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky/Signature/Simulation.lean`). -/
@[expose] def WithinLyubashevskyContQueries {Ω M : Type} (n m q : ℕ)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω) (k : ℕ)
    (_ R : ℕ)
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) Bool) : Prop :=
  ∀ A h sig, h ∈ (H A).support → (cont A h sig).IsQueryBounded R

/-- Packaged Boolean `Game` running the `K`-attempt programmed hybrid followed by continuation
`cont`. -/
@[expose] noncomputable def lyubashevskySignAttemptsProgGame {Ω M : Type} [DecidableEq M]
    (n m k q γ β K : ℕ) [NeZero q] (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) Bool) (_ : ℕ) : Game :=
  (lyubashevskySignAttemptsVisibleProg n m k q γ β K H S T msg cache cont).map
    fun (_, _, b) => b

/-- Packaged Boolean `Game` running the `K`-attempt secret-free simulator followed by continuation
`cont`. -/
@[expose] noncomputable def lyubashevskySignAttemptsSimGame {Ω M : Type} [DecidableEq M]
    (n m k q γ β K : ℕ) [NeZero q] (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) Bool) (_ : ℕ) : Game :=
  (lyubashevskySignAttemptsVisibleSim n m k q γ β K H T msg cache cont).map
    fun (_, _, b) => b

/-- **Concrete `Game.IndistinguishableWithin` simulation bound for `K ≤ 1`**: under any `R`-query
continuation `cont`, distinguishing `lyubashevskySignAttemptsProgGame` from the secret-free
`lyubashevskySignAttemptsSimGame` succeeds with advantage at most
`∑ j ∈ Finset.range K, ((R + K - 1 - j) / q^n + √(q^n / (2γ+1)^m) / 2)`. -/
theorem indistinguishableWithin_lyubashevskySignAttempts_le_one {Ω M : Type} [DecidableEq M]
    (n m k q η γ β K : ℕ) [Fact q.Prime] (hγ : 2 * γ < q) (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hK : K ≤ 1) (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k)) :
    Game.IndistinguishableWithin
      (lyubashevskySignAttemptsProgGame n m k q γ β K H S T msg cache)
      (lyubashevskySignAttemptsSimGame n m k q γ β K H T msg cache)
      (WithinLyubashevskyContQueries n m q H k)
      (fun _ R =>
        (∑ j ∈ Finset.range K, ((R + K - 1 - j : ℝ≥0∞) / (q : ℝ≥0∞) ^ n +
          ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2))).toNNReal) := by
  intro _ R cont hcont
  have hclose := closeTo_lyubashevskySignAttempts_simulate_le_one n m k q η γ β K R hγ hβ hη hK
    H S T hvalid msg cache cont hcont
  have hadv := Game.coe_advantage_map_le_of_closeTo hclose (fun (_, _, b) => b)
  have hne : ∑ j ∈ Finset.range K, ((R + K - 1 - j : ℝ≥0∞) / (q : ℝ≥0∞) ^ n +
      ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2)) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_lt_top (by simp)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)))
    · simp
  refine ENNReal.coe_le_coe.mp (hadv.trans_eq ?_)
  exact (ENNReal.coe_toNNReal hne).symm

/-- Conditional concrete fork-to-SIS step helper (`#5285`, `#11120`): bounds the accepting-fork
probability of any public-key-only randomized kernel on `lyubashevsky n m k q γ β` by the
kernel's actual homogeneous-SIS extraction probability `εSIS` plus the finite secret-prediction
loss `k * q ^ n / (2 * η + 1) ^ m`. -/
theorem succProbability_lyubashevskyFork_le_sis_add {n m k q η γ β : ℕ} [NeZero q]
    {Ω : Type} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (kernel : Matrix (Fin n) (Fin k) (ZMod q) → PMF Ω)
    (w : Ω → Fin n → ZMod q) (c c' : Ω → BitString k) (z z' : Ω → Fin m → ℤ)
    {εSIS : ℝ≥0}
    (hsis : Game.succProbability ((do
        let cols ← PMF.iid (PMF.uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k
        let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
        let out ← kernel (A * S.map Int.cast)
        return (S, out)).map fun ((S, out) : Matrix (Fin m) (Fin k) ℤ × Ω) =>
          decide (SIS.IsSolution A (2 * (γ - β) + k * η)
            (z out - z' out - S *ᵥ (lyubashevskyChallenge (c out) -
              lyubashevskyChallenge (c' out))))) ≤ εSIS) :
    Game.succProbability ((do
        let cols ← PMF.iid (PMF.uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k
        let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
        let out ← kernel (A * S.map Int.cast)
        return (S, out)).map fun ((S, out) : Matrix (Fin m) (Fin k) ℤ × Ω) =>
          decide (c out ≠ c' out ∧
            (lyubashevsky n m k q γ β).Accepts
              (A, A * S.map Int.cast) (w out) (c out) (some (z out)) ∧
            (lyubashevsky n m k q γ β).Accepts (A, A * S.map Int.cast)
              (w out) (c' out) (some (z' out)))) ≤
      εSIS + (k * (q : ℝ≥0) ^ n / (2 * η + 1) ^ m : ℝ≥0) := by
  have hfork := lyubashevsky_fork_success_le_sis_add (η := η) (γ := γ) (β := β)
    A kernel w c c' z z'
  have hsis_coe : ((do
        let cols ← PMF.iid (PMF.uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) k
        let S : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => cols j i
        let out ← kernel (A * S.map Int.cast)
        return (S, out)).map fun ((S, out) : Matrix (Fin m) (Fin k) ℤ × Ω) =>
          decide (SIS.IsSolution A (2 * (γ - β) + k * η)
            (z out - z' out - S *ᵥ (lyubashevskyChallenge (c out) -
              lyubashevskyChallenge (c' out))))) true ≤ (εSIS : ℝ≥0∞) := by
    simpa only [Game.coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr hsis
  have hloss : (k * (q : ℝ≥0∞) ^ n / (2 * η + 1) ^ m) =
      ((k * (q : ℝ≥0) ^ n / (2 * η + 1) ^ m : ℝ≥0) : ℝ≥0∞) := by
    symm
    rw [ENNReal.coe_div (pow_ne_zero _ (by positivity))]
    push_cast
    rfl
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, ← hloss]
  exact hfork.trans (add_le_add hsis_coe le_rfl)

end SigningAndForking

end Cslib.Crypto.Protocols.SigmaProtocol
