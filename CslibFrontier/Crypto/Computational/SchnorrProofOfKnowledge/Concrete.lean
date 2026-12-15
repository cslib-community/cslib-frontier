/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Acceptance Game and Attacks for Schnorr Proof of Knowledge

Single-instance acceptance experiment and sharp challenge-guessing / witness-knowing attacks for
`CslibFrontier/Crypto/Computational/SchnorrProofOfKnowledge.lean`:

* `schnorrAcceptGame` specializes `acceptanceGame` for `F.schnorrFamily` against the uniform
  verifier challenge `PMF.uniformOfFintype (ZMod (F.order d))`.
* The strict PPT prover `schnorrZeroGuessProver` achieves exact acceptance probability
  `(F.order d : ℝ≥0)⁻¹` on every non-identity statement `u ≠ 0`
  (`succProbability_schnorrAcceptGame_zeroGuess`) and at least `(M : ℝ≥0)⁻¹` in `schnorrPoKGame`
  whenever every group in `(setup n).support` has order at most `M`
  (`inv_le_succProbability_schnorrPoKGame_zeroGuess`).
* `schnorrWitnessProver α₀` achieves exact acceptance probability `1` on `α₀ d • F.generator d`
  (`succProbability_schnorrAcceptGame_witness`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrAcceptGame`: concrete honest-verifier acceptance
  game on fixed `(d, u)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrZeroGuessProver`: uniform strict PPT challenge-guessing
  prover for `0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWitnessProver`: deterministic zero-nonce
  witness-knowing prover.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_schnorrZeroGuessProver`: uniform strict PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrAcceptGame_zeroGuess`: exact
  `(F.order d : ℝ≥0)⁻¹` cheating acceptance probability on `u ≠ 0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_schnorrPoKGame_zeroGuess`:
  `(M : ℝ≥0)⁻¹` lower bound on `schnorrPoKGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrAcceptGame_witness`: exact `1`
  acceptance probability for witness-knowing provers.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Concrete honest-verifier acceptance game for Schnorr's protocol on fixed `(d, u)`. -/
@[expose] noncomputable def schnorrAcceptGame (d : F.Desc) (u : F.Carrier d)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game :=
  acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) u
    (PMF.uniformOfFintype (ZMod (F.order d)))

/-- Challenge-guessing cheating prover for Schnorr's protocol guessing challenge `0`: commit to
`F.generator d` (`1 • g`) with empty state and always answer with `1`. -/
@[expose] def schnorrZeroGuessProver : MaliciousProver (ℕ × F.Desc) where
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
  respond :=
    (ComputableInPolyTime.const (α := (ℕ × F.Desc) × List Bool × List Bool)
      (encNat 1)).isPPTOn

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
      have hzero : u = 0 := by simpa [hc] using congrArg (c⁻¹ • ·) hcu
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
    tsum_eq_single (0 : ZMod (F.order d)) fun c hc => by simp [hc]]
  simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv]

/-- Across any setup producing groups of order at most `M`, `F.schnorrZeroGuessProver` wins
`F.schnorrPoKGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_schnorrPoKGame_zeroGuess (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.schnorrPoKGame setup F.schnorrZeroGuessProver n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [schnorrPoKGame, PMF.monad_bind_eq_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd =>
    Probability.PMF.le_bind_apply_on_support _ fun α _ => ?_
  have hacc0 :
      AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) (α • F.generator d)
        (F.encode d (F.generator d)) 0 (encNat 1) :=
    ⟨F.generator d, 1, rfl, F.encScalar_one d, by simp [schnorrFamily, schnorr_accepts_iff]⟩
  have hword :
      (F.order d : ℝ≥0)⁻¹ ≤
        Game.succProbability
          (acceptanceGame F.schnorrFamily F.schnorrEncoding F.schnorrZeroGuessProver (n, d)
            (α • F.generator d) (PMF.uniformOfFintype (ZMod (F.order d)))) := by
    simpa only [ZMod.card] using
      inv_card_le_succProbability_acceptanceGame_of_word (P := F.schnorrFamily)
        (enc := F.schnorrEncoding) F.schnorrZeroGuessProver (i := (n, d))
        (y := α • F.generator d) (c₀ := (0 : ZMod (F.order d)))
        (show F.schnorrZeroGuessProver.commit (n, d)
            (F.schnorrEncoding.statement (n, d) (α • F.generator d)) =
          pure (F.encode d (F.generator d), []) from rfl)
        (show F.schnorrZeroGuessProver.respond (n, d) []
            (F.schnorrEncoding.challenge (n, d) 0) = pure (encNat 1) from rfl) hacc0
  refine (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))).trans ?_
  simpa [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)] using
    (ENNReal.coe_le_coe.mpr hword).trans_eq (Game.coe_succProbability_ennreal _)

/-- Deterministic zero-nonce witness-knowing prover for Schnorr's protocol given witness family
`α₀` (committing deterministically to `0`). -/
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

end Cslib.Crypto.PrimeOrderGroupFamily
