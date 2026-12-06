/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.DLEQVRF

/-!
# Tests for DLEQ-Based Verifiable Random Functions

Concrete `decide` checks, generator-bijection non-vacuity checks, soundness-theorem instantiations,
and negative boundary counterexamples for `Cslib.Crypto.Protocols.DLEQVRF`:

1. **Concrete Chaum–Pedersen DLEQ completeness, false-output unprovability, and generator
   bijection (`ZMod 7` and `ZMod 11`):** verifies the Fiat–Shamir prover-verifier response
   equations, checks via `decide` that a wrong output `γ' ≠ sk • u` allows no witness when `g ≠ 0`,
   and exhibits `Function.Bijective (fun c : ZMod 7 => c • (3 : ZMod 7))` for the DDH hypotheses.
2. **Negative `g = 0` boundary (`ZMod 7`):** shows that when `g = 0` and `u = 0` commitment
   unpredictability fails (`1` mass at `(0, 0) > 7⁻¹`), and when `g = 0` even for `u = 4 ≠ 0`
   distinct outputs `0` and `2` both allow valid Chaum–Pedersen forks.
3. **Non-cyclic module boundary (`ZMod 7 × ZMod 7`):** with `g = (1, 0) ≠ 0`, scalar multiplication
   `r ↦ r • g` is injective yet `pk = (0, 1)` lies outside `⟨g⟩` (`∀ sk : ZMod 7, sk • g ≠ pk`),
   witnessing why fixed honest-key (`pk = sk • g`) bounds do not cover arbitrary `pk : G` in a
   general `[Module (ZMod q) G]`.
4. **Concrete ROM honest-key wrong-output soundness instantiations (`ZMod 7`):** instantiates
   `dleqVRF_honestKey_wrongOutput_soundness_rom_le` (`Qro = 1`, bound `2 / 7`) and
   `dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le` (`Qp = 1, Qro = 1`, bound `4 / 7`).
-/

namespace CslibFrontierTests.Crypto.Protocols.DLEQVRF

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.DLEQVRF
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

public section

/-- Concrete `ZMod 7` and `ZMod 11` prover-verifier completeness equations, absence of any witness
for a tampered output `γ' ≠ sk • u`, and bijectivity of `c ↦ c • 3` over `ZMod 7`. -/
theorem zmod7_and_zmod11_dleq_equations_and_soundness_decide :
    let ι7 := (Equiv.refl (ZMod 7)).toEmbedding
    let ι11 := (Equiv.refl (ZMod 11)).toEmbedding
    (chaumPedersen ι7 (3 : ZMod 7)).Accepts
        ((4 : ZMod 7), (5 : ZMod 7) • (3 : ZMod 7), (5 : ZMod 7) • (4 : ZMod 7))
        ((4 : ZMod 7) • (3 : ZMod 7), (4 : ZMod 7) • (4 : ZMod 7)) 2
        ((4 : ZMod 7) + (2 : ZMod 7) • (5 : ZMod 7)) ∧
      ¬ (∃ α : ZMod 7, α • (3 : ZMod 7) = (5 : ZMod 7) • (3 : ZMod 7) ∧ α • (4 : ZMod 7) = 2) ∧
      (chaumPedersen ι11 (2 : ZMod 11)).Accepts
        ((5 : ZMod 11), (7 : ZMod 11) • (2 : ZMod 11), (7 : ZMod 11) • (5 : ZMod 11))
        ((6 : ZMod 11) • (2 : ZMod 11), (6 : ZMod 11) • (5 : ZMod 11)) 4
        ((6 : ZMod 11) + (4 : ZMod 11) • (7 : ZMod 11)) ∧
      ¬ (∃ α : ZMod 11,
        α • (2 : ZMod 11) = (7 : ZMod 11) • (2 : ZMod 11) ∧ α • (5 : ZMod 11) = 3) ∧
      Function.Bijective (fun c : ZMod 7 => c • (3 : ZMod 7)) := by
  exact ⟨by decide, by decide, by decide, by decide,
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by revert a b h; decide, rfl⟩⟩

/-- Negative `g = 0` boundary over `ZMod 7`: at `g = 0, u = 0`, commitment unpredictability fails
(`1` mass at `(0, 0) > 7⁻¹`), and even at `u = 4 ≠ 0`, `g = 0` lets distinct outputs `0` and `2`
both allow valid Chaum–Pedersen forks. -/
theorem negative_g_zero_breaks_unpredictability_and_uniqueness :
    ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 ∧
      ¬ ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).UnpredictableCommitments
        (fun β (u, v, w) => β • (0 : ZMod 7) = v ∧ β • u = w) (7 : ℝ≥0)⁻¹) ∧
      (((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 1 0) ∧
       ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 1 4)) := by
  have hmass :
      ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 := by
    simpa [chaumPedersen, linear, PMF.map_comp, Function.comp_def,
      PMF.uniformOfFintype_apply] using ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨hmass, fun hunpred => ?_, by decide⟩
  have hle := hunpred (5 : ZMod 7) (0, 0, 0) ⟨rfl, rfl⟩ (0, 0)
  rw [hmass] at hle
  norm_num at hle

/-- Non-cyclic module boundary over `G = ZMod 7 × ZMod 7`: with `g = (1, 0) ≠ 0`, scalar
multiplication `r ↦ r • g` is injective yet `pk = (0, 1)` lies outside `⟨g⟩`
(`∀ sk : ZMod 7, sk • g ≠ pk`), witnessing why fixed honest-key (`pk = sk • g`) bounds do not
cover arbitrary public keys `pk : G` in a general `[Module (ZMod q) G]`. -/
theorem noncyclic_module_malicious_pk_outside_span :
    let g : ZMod 7 × ZMod 7 := (1, 0)
    let pk : ZMod 7 × ZMod 7 := (0, 1)
    g ≠ 0 ∧
      Function.Injective (fun r : ZMod 7 => r • g) ∧
      (∀ sk : ZMod 7, sk • g ≠ pk) := by
  refine ⟨by decide, fun a b h => ?_, by decide⟩
  simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst h

/-- Concrete 1-hash-query `ZMod 7` prover used to instantiate
`dleqVRF_honestKey_wrongOutput_soundness_rom_le`. -/
@[expose] noncomputable def zmod7WrongOutputProver :
    NIZKProver (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  prove y _ := do
    let c ← OracleComp.query
      (spec := NIZKHashSpec (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7)) (y, (0, 0))
    return ((0, 0), c)

/-- Concrete instantiation of `dleqVRF_honestKey_wrongOutput_soundness_rom_le` over `ZMod 7`
(`g = 3`, `sk = 5`, `u = 4`, wrong output `γ = 2 ≠ 5 • 4`, `Qro = 1`): success probability is at
most `2 / 7`. -/
theorem zmod7_honestKey_wrongOutput_soundness_bound :
    (Game.succProbability
      (fiatShamirNIZKPokGame
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
        zmod7WrongOutputProver (4, (5 : ZMod 7) • (3 : ZMod 7), 2)) : ℝ) ≤ 2 / 7 := by
  have hg : (3 : ZMod 7) ≠ 0 := by decide
  have hγ : (2 : ZMod 7) ≠ (5 : ZMod 7) • (4 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := dleqVRF_honestKey_wrongOutput_soundness_rom_le (q := 7)
    (ι := (Equiv.refl (ZMod 7)).toEmbedding) (g := (3 : ZMod 7))
    hg (5 : ZMod 7) (4 : ZMod 7) (2 : ZMod 7) hγ
    zmod7WrongOutputProver (Qro := 1) (fun _ => .liftBind _ _ 0 fun _ => .pure _ 0)
  norm_num [ZMod.card] at h
  exact h

/-- Concrete adaptive `(Qp = 1, Qro = 1)` `ZMod 7` prover querying one honest proof on `u' = 1`
and one random-oracle hash before outputting a candidate proof for the wrong output `γ* = 2` on
`u* = 4`. -/
@[expose] noncomputable def zmod7AdaptiveWrongOutputProver :
    NIZKSimProver (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ := do
    let _ ← OracleComp.query
      (spec := NIZKDistinguisherSpec (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        (ZMod 7) (ZMod 7))
      (.inl (5, (1, (5 : ZMod 7) • (3 : ZMod 7), (5 : ZMod 7) • (1 : ZMod 7))))
    let c ← OracleComp.query
      (spec := NIZKDistinguisherSpec (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7)
        (ZMod 7) (ZMod 7))
      (.inr ((4, (5 : ZMod 7) • (3 : ZMod 7), 2), (0, 0)))
    return ((4, (5 : ZMod 7) • (3 : ZMod 7), 2), ((0, 0), c))

/-- Concrete instantiation of `dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le` over
`ZMod 7` (`g = 3`, `sk = 5`, `Qp = 1`, `Qro = 1`): success probability on wrong outputs is at most
`4 / 7`. -/
theorem zmod7_adaptive_honestKey_wrongOutput_soundness_bound :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun (u, v, w) => decide (v = (5 : ZMod 7) • (3 : ZMod 7) ∧ w ≠ (5 : ZMod 7) • u))
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (3 : ZMod 7))
        (fun α (u, v, w) => decide (α • (3 : ZMod 7) = v ∧ α • u = w))
        zmod7AdaptiveWrongOutputProver) : ℝ) ≤ 4 / 7 := by
  have hg : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcall : zmod7AdaptiveWrongOutputProver.CallBounded 1 1 := fun _ =>
    ⟨.liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0,
     .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩
  have h := dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le (q := 7)
    (ι := (Equiv.refl (ZMod 7)).toEmbedding) (g := (3 : ZMod 7))
    hg (5 : ZMod 7) hcall
  norm_num [ZMod.card] at h
  exact h

end

end CslibFrontierTests.Crypto.Protocols.DLEQVRF
