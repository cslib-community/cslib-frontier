/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Simulation
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete guessing lower bounds and ROM signing simulation for Lyubashevsky's protocol

Concrete adversary-agnostic lower bounds and query-bounded ROM simulation theorems for
Lyubashevsky's lattice identification protocol and Fiat–Shamir-with-aborts signatures
(`CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky/Efficient.lean` and
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky/Signature/Simulation.lean`):

1. **Sharp `1 / 2 ^ p.k` guessing soundness lower bounds (`ProofOfKnowledge`, `DirectAttack`):**
   - `lyubashevskyGuessingProver` is a zero-witness uniform strict PPT prover
     (`isPPT_lyubashevskyGuessingProver`) achieving acceptance probability at least `(2 ^ p.k)⁻¹` in
     `wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding p y` whenever the rejection box is
     non-empty (`p.β ≤ p.γ`; `inv_two_pow_le_succProbability_lyubashevskyAcceptance_guessing`),
     refuting asymptotic PPT soundness for challenge-bounded parameter families `(p n, y n)`
     satisfying `(p n).β ≤ (p n).γ` (`not_forall_ppt_negligible_lyubashevskyWordAcceptanceGame`)
     and any `Game.SuccWithin` bound strictly below `(2 ^ p.k)⁻¹` over an arbitrary
     `{Resource : Type*}` and `{Within}` admitting it
     (`not_succWithin_lyubashevskyAcceptance_of_guessing`).
   - `lyubashevskyDirectGuessingImpersonator` establishes the corresponding `β ≤ γ` lower bound
     `(2 ^ k)⁻¹` (`inv_two_pow_le_succProbability_lyubashevskyDirectAttack`) and arbitrary
     `{Within}` refutation (`not_succWithin_lyubashevskyDirectAttack_of_guessing`) for
     `(lyubashevsky n m k q γ β).directAttack`.
2. **Concrete query-bounded `K ≤ 1` ROM signing simulation (`ROMSimulation`):**
   - `WithinLyubashevskyContQueries` constrains the oracle continuation query count `R` (a purely
     statistical/query bound unaffected by `#5285`).
   - `indistinguishableWithin_lyubashevskySignAttempts_le_one` packages
     `closeTo_lyubashevskySignAttempts_simulate_le_one` into `Game.IndistinguishableWithin` between
     `lyubashevskySignAttemptsProgGame` and `lyubashevskySignAttemptsSimGame` (leaving `K ≥ 2` and
     honest memoizing signing `Sign → Prog` to
     `CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky/Signature/Simulation.lean`).
     No halting-time `Within` predicate is defined here, as computational step bounds without
     encoded machine size collapse under `Game.SuccWithin` (`#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyGuessingProver`: certified zero-witness PPT
  malicious prover for `lyubashevskyFamily`.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyDirectGuessingImpersonator`: zero-witness
  direct impersonator.
* `Cslib.Crypto.Protocols.SigmaProtocol.WithinLyubashevskyContQueries`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsProgGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsSimGame`: query-bounded ROM
  continuation predicate and programmed-hybrid and simulated signing games.

## Main results

* `isPPT_lyubashevskyGuessingProver`: uniform strict-PPT certificate for
  `lyubashevskyGuessingProver`.
* `inv_two_pow_le_succProbability_lyubashevskyAcceptance_guessing`,
  `not_succWithin_lyubashevskyAcceptance_of_guessing`,
  `not_forall_ppt_negligible_lyubashevskyWordAcceptanceGame`: sharp `(2 ^ p.k)⁻¹` word-acceptance
  lower bound, arbitrary-`{Within}` refutation, and asymptotic PPT refutation for challenge-bounded
  parameter families.
* `inv_two_pow_le_succProbability_lyubashevskyDirectAttack`,
  `not_succWithin_lyubashevskyDirectAttack_of_guessing`: `(2 ^ k)⁻¹` direct-attack lower bound and
  arbitrary-`{Within}` refutation under `β ≤ γ`.
* `indistinguishableWithin_lyubashevskySignAttempts_le_one`: concrete
  `Game.IndistinguishableWithin` bound for `K ≤ 1` signing simulation.

## References

* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009]
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012]
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal _root_.Matrix

/-! ### Guessing soundness lower bounds (`wordAcceptanceGame`) -/

section ProofOfKnowledge

/-- Zero-witness guessing prover for `lyubashevskyFamily`: commits `0` and always responds `some 0`,
passing verification whenever the challenge equals `fun _ => false`. -/
@[expose] def lyubashevskyGuessingProver : MaliciousProver LyubashevskyParams where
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

private theorem accepts_zero_false (n m k q γ β : ℕ) (hβ : β ≤ γ)
    (y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) :
    (lyubashevsky n m k q γ β).Accepts y 0 (fun _ => false) (some 0) := by
  rw [lyubashevsky_accepts_some_iff]
  have hsub : (0 : ℤ) ≤ ((γ - β : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hβ]
    exact sub_nonneg.mpr (Nat.cast_le.mpr hβ)
  refine ⟨mem_intBox.mpr fun _ => by simpa only [Pi.zero_apply, abs_zero] using hsub, ?_⟩
  have hchal :
      (Int.cast ∘ lyubashevskyChallenge (fun _ : Fin k => false) : Fin k → ZMod q) = 0 := by
    funext i
    simp [lyubashevskyChallenge]
  simp [hchal]

/-- **Sharp `1 / 2 ^ p.k` knowledge-error lower bound**: `lyubashevskyGuessingProver` succeeds in
`wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding p y` with probability at least
`(2 ^ p.k : ℝ≥0)⁻¹` whenever `p.β ≤ p.γ`. -/
theorem inv_two_pow_le_succProbability_lyubashevskyAcceptance_guessing (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (hβ : p.β ≤ p.γ) (n : ℕ) :
    ((2 ^ p.k : ℝ≥0)⁻¹) ≤
      Game.succProbability
        (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding p y
          lyubashevskyGuessingProver n) := by
  classical
  have hacc : AcceptsWord lyubashevskyFamily lyubashevskyEncoding p y
      (lyubashevskyEncoding.commitment p 0) (fun _ => false)
      (lyubashevskyEncoding.response p (some 0)) :=
    ⟨0, some 0, rfl, rfl, accepts_zero_false p.n p.m p.k p.q p.γ p.β hβ y⟩
  have hle : ((Fintype.card (BitString p.k) : ℝ≥0∞)⁻¹) ≤
      (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding p y
        lyubashevskyGuessingProver n) true := by
    rw [wordAcceptanceGame, acceptanceGame, lyubashevskyGuessingProver]
    simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (fun _ : Fin p.k => false))
    simp [hacc, Probability.PMF.uniformOfFintype_apply]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- **Tightness of the `1 / 2 ^ p.k` extraction error**: whenever `p.β ≤ p.γ`,
`lyubashevskyGuessingProver` refutes any `Game.SuccWithin` bound strictly below `(2 ^ p.k : ℝ≥0)⁻¹`
over an arbitrary `{Within}` admitting `lyubashevskyGuessingProver` at `(n₀, r)`. -/
theorem not_succWithin_lyubashevskyAcceptance_of_guessing {Resource : Type*}
    (p : LyubashevskyParams)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (hβ : p.β ≤ p.γ)
    {Within : ℕ → Resource → MaliciousProver LyubashevskyParams → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r : Resource}
    (hA : Within n₀ r lyubashevskyGuessingProver)
    (hlt : ε n₀ r < (2 ^ p.k : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding p y)
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r lyubashevskyGuessingProver hA
    (hlt.trans_le (inv_two_pow_le_succProbability_lyubashevskyAcceptance_guessing p y hβ n₀))

/-- **Asymptotic PPT soundness refutation for challenge-bounded parameter families**: for any
parameter family `p : ℕ → LyubashevskyParams` and statement family `y` whose rejection box stays
non-empty with bounded challenge length `(p n).β ≤ (p n).γ ∧ (p n).k ≤ B` infinitely often
(`∃ B, ∃ᶠ n in Filter.atTop, (p n).β ≤ (p n).γ ∧ (p n).k ≤ B`), `lyubashevskyGuessingProver`
achieves acceptance probability at least `(2 ^ B : ℝ≥0)⁻¹ > 0` infinitely often in
`wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding`, refuting negligible acceptance
error. -/
theorem not_forall_ppt_negligible_lyubashevskyWordAcceptanceGame
    (p : ℕ → LyubashevskyParams)
    (y : ∀ n, Matrix (Fin (p n).n) (Fin (p n).m) (ZMod (p n).q) ×
      Matrix (Fin (p n).n) (Fin (p n).k) (ZMod (p n).q))
    (hB : ∃ B : ℕ, ∃ᶠ n in Filter.atTop, (p n).β ≤ (p n).γ ∧ (p n).k ≤ B) :
    ¬ ∀ A : MaliciousProver LyubashevskyParams, A.IsPPT encLyubashevskyParams →
      Negligible fun n => Game.succProbability
        (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding (p n) (y n) A n) := by
  intro hsec
  obtain ⟨B, hB⟩ := hB
  have hneg := hsec lyubashevskyGuessingProver isPPT_lyubashevskyGuessingProver
  refine not_negligible_of_frequently_ge (inv_ne_zero (pow_ne_zero B two_ne_zero)) ?_ hneg
  refine hB.mono fun n ⟨hβ, hk⟩ => le_trans ?_
    (inv_two_pow_le_succProbability_lyubashevskyAcceptance_guessing (p n) (y n) hβ n)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

end ProofOfKnowledge

/-! ### Direct impersonation guessing lower bounds (`BonehShoup2023`, Attack Game 18.1) -/

section DirectAttack

/-- Zero-witness direct impersonator committing `0` and always answering `some 0`. -/
@[expose] noncomputable def lyubashevskyDirectGuessingImpersonator (n m k q : ℕ) :
    Impersonator
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) where
  State := Unit
  commit _ := PMF.pure (0, ())
  respond _ _ := PMF.pure (some 0)

/-- **Sharp `1 / 2 ^ k` direct-attack lower bound**: `lyubashevskyDirectGuessingImpersonator` wins
`(lyubashevsky n m k q γ β).directAttack keyGen` with probability at least `(2 ^ k : ℝ≥0)⁻¹`
whenever `β ≤ γ`. -/
theorem inv_two_pow_le_succProbability_lyubashevskyDirectAttack (n m k q γ β : ℕ)
    (hβ : β ≤ γ)
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)))) :
    ((2 ^ k : ℝ≥0)⁻¹) ≤
      Game.succProbability ((lyubashevsky n m k q γ β).directAttack keyGen
        (lyubashevskyDirectGuessingImpersonator n m k q)) := by
  have hbind : ((2 ^ k : ℝ≥0∞)⁻¹) ≤
      ((lyubashevsky n m k q γ β).directAttack keyGen
        (lyubashevskyDirectGuessingImpersonator n m k q)) true := by
    simp only [SigmaProtocol.directAttack, lyubashevskyDirectGuessingImpersonator,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.le_bind_apply_on_support _ fun key _ => ?_
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (fun _ : Fin k => false))
    have hver : (lyubashevsky n m k q γ β).verify key.2 0 (fun _ => false) (some 0) = true := by
      simpa [SigmaProtocol.Accepts] using accepts_zero_false n m k q γ β hβ key.2
    simp [hver, Probability.PMF.uniformOfFintype_apply]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simpa using hbind

/-- **Concrete `Game.SuccWithin` refutation for direct impersonation**: whenever `β ≤ γ`,
`lyubashevskyDirectGuessingImpersonator` refutes any `< (2 ^ k : ℝ≥0)⁻¹` bound over any
`{Within}` admitting it at `(n₀, r)`. -/
theorem not_succWithin_lyubashevskyDirectAttack_of_guessing {Resource : Type*}
    (n m k q γ β : ℕ) (hβ : β ≤ γ)
    (keyGen : PMF (Matrix (Fin m) (Fin k) ℤ ×
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))))
    {Within : ℕ → Resource →
      Impersonator
        (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
        (Fin n → ZMod q) (BitString k) (Option (Fin m → ℤ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r : Resource}
    (hA : Within n₀ r (lyubashevskyDirectGuessingImpersonator n m k q))
    (hlt : ε n₀ r < (2 ^ k : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A _ => (lyubashevsky n m k q γ β).directAttack keyGen A)
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r (lyubashevskyDirectGuessingImpersonator n m k q) hA
    (hlt.trans_le (inv_two_pow_le_succProbability_lyubashevskyDirectAttack n m k q γ β hβ keyGen))

end DirectAttack

/-! ### Query-bounded ROM signing simulation (`K ≤ 1`) -/

section ROMSimulation

/-- Query-budget admissibility predicate for Boolean continuations in `K`-attempt visible signing
simulation
(`CslibFrontier/Crypto/Protocols/SigmaProtocol/Lyubashevsky/Signature/Simulation.lean`). -/
@[expose] def WithinLyubashevskyContQueries {Ω M : Type} (n m k q : ℕ)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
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
      (WithinLyubashevskyContQueries n m k q H)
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

end ROMSimulation

end Cslib.Crypto.Protocols.SigmaProtocol
