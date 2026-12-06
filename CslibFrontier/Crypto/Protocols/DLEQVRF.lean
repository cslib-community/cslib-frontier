/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Init
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF

/-!
# DLEQ-Based Verifiable Random Functions (Fiat–Shamir ROM & DDH Pseudorandomness)

This module instantiates a Diffie–Hellman equality (`DLEQ`) verifiable random function on top of
`SigmaProtocol.chaumPedersen` and the Fiat–Shamir compiler `SigmaProtocol.FiatShamirNIZK` over an
additive `ZMod q`-module `G`.

Given a public generator `g : G`, secret key `sk : ZMod q`, public key `pk = sk • g`, and input
group element `u : G` (representing an input hash `H(x) ∈ G`), the pre-output is `γ = sk • u` and
the non-interactive proof is produced by `fiatShamirNIZKProve (chaumPedersen ι g)` for the
statement `(u, pk, γ)`.

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFPreRealExperiment`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFPreRandomExperiment`: random-input DLEQ-VRF pre-output
  pseudorandomness experiments given `pk = sk • g` (`(pk, u, sk • u)` vs `(pk, u, γ)`).
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRealGame`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRandomGame`: single-challenge, random-input, non-adaptive
  DLEQ-VRF pseudorandomness games in the lazy random-oracle model (no evaluation oracle on other
  inputs and no pre-challenge random-oracle queries) with honest vs simulated Chaum–Pedersen
  Fiat–Shamir proofs.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFToDDH`: explicit `ProbComp` DDH distinguisher simulating
  the Fiat–Shamir proof and lazy random oracle without knowledge of `sk`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.chaumPedersen_unpredictableCommitments`: commitments of
  `chaumPedersen ι g` are `q⁻¹`-unpredictable whenever `q ≠ 0` and `r ↦ r • g` is injective.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_fiatShamirNIZK_complete`: perfect completeness of
  non-interactive Chaum–Pedersen DLEQ-VRF proofs in the lazy random-oracle model.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le`: concrete
  single-group step toward [BonehShoup2023], Theorem 20.3 (uncertified simulator; `#5293`):
  adaptive multi-theorem NIZK zero-knowledge bound `Qp * (Qp + Qro) / q`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_uniqueness_rom_le`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_adaptive_uniqueness_rom_le`: single-statement (`≤ (Qro
  + 1) / |C|`) and adaptive multi-proof (`≤ Qp * (Qp + Qro) / q + (Qro + 1) / |C|`) ROM VRF
  uniqueness bounds forbidding accepted proofs on wrong outputs `γ ≠ sk • u`.
* `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage`,
  `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFRealGame_randomGame_eq_ddhAdvantage`: exact
  pre-output and single-challenge, random-input, non-adaptive programmable-ROM VRF pseudorandomness
  reductions to `ddhAdvantage` (`dleqVRFToDDH`).

## Scope

* DDH pre-output and single-challenge full-proof identities hold for `[NeZero q]` with
  `c ↦ c • g` bijective; commitment unpredictability and NIZK zero-knowledge require `[NeZero q]`
  and injectivity of `r ↦ r • g`; ROM uniqueness bounds assume prime `q` (`[Fact q.Prime]`) and
  `g ≠ 0`. Asymptotic PPT family statements over `PrimeOrderGroupFamily`, adaptive VRF evaluation
  oracles or pre-challenge random-oracle queries, and random-oracle modeling of input-to-group
  hashing (`x ↦ H(x)`) are out of scope.
* Concrete bounds for one group without `IsPPT` / `IsOraclePPT` computational efficiency
  certificates for `dleqVRFToDDH`, simulators, or forking extractors (`#5293`).

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5, 19.5.2, and 20.3.3–20.3.5.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986].
* [M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* Mathematical background context for DLEQ-based VRFs: D. Chaum and T. P. Pedersen, CRYPTO 1992,
  and S. Goldberg, L. Reyzin, D. Papadopoulos, and J. Včelák, RFC 9381 (2023) (no section/theorem
  locators or `CslibFrontierResults/` entries are claimed here).
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

section FiatShamirVRF

variable {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  {ι : C ↪ ZMod q} {g : G}

/-- Commitment unpredictability of `SigmaProtocol.chaumPedersen`: whenever `[NeZero q]` and
`r ↦ r • g` is injective, commitments are `q⁻¹`-unpredictable across all statements. -/
theorem chaumPedersen_unpredictableCommitments [NeZero q]
    (hg : Function.Injective fun r : ZMod q => r • g) :
    (chaumPedersen ι g).UnpredictableCommitments
      (fun β (u, v, w) => β • g = v ∧ β • u = w) (q : ℝ≥0)⁻¹ := by
  have hlin := linear_unpredictableCommitments_of_injective
    (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst))
    Prod.snd ι fun _ _ _ a b hab => hg (congrArg Prod.fst hab)
  dsimp only [chaumPedersen]
  simpa only [ZMod.card] using
    hlin.mono (fun _ s h => by
      rcases s with ⟨u, v, w⟩
      exact Prod.ext h.left h.right) le_rfl

/-- Perfect completeness of non-interactive Chaum–Pedersen DLEQ-VRF proofs in the lazy
random-oracle model. -/
theorem dleqVRF_fiatShamirNIZK_complete [NeZero q] [Fintype C] [Nonempty C]
    (sk : ZMod q) (u : G) (cache : List (((G × G × G) × (G × G)) × C)) :
    (do
      let coins ← (chaumPedersen ι g).commit sk (u, sk • g, sk • u)
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKProve (chaumPedersen ι g) sk (u, sk • g, sk • u) coins)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, sk • u) prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete (chaumPedersen_complete (ι := ι) (g := g)) ⟨rfl, rfl⟩ cache

/-- Concrete single-group step toward [BonehShoup2023], Theorem 20.3 (not the cited result; the
simulator has no efficiency claim, `#5293`): adaptive multi-theorem NIZK zero-knowledge bound
`Qp * (Qp + Qro) / q` for Chaum–Pedersen Fiat–Shamir proofs when `[NeZero q]` and `r ↦ r • g` is
injective. -/
theorem dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le [NeZero q] [Fintype C] [Nonempty C]
    (hg : Function.Injective fun r : ZMod q => r • g)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q)) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (chaumPedersen ι g)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) D) : ℝ) ≤
      Qp * (Qp + Qro) / q := by
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
    div_eq_mul_inv] using NNReal.coe_le_coe.mpr
      (advantage_fiatShamirNIZKRealGame_simGame_le
        (fun α (u, v, w) hv => by simpa only [decide_eq_true_eq] using hv)
        (chaumPedersen_specialHVZK (ι := ι) (g := g))
        (chaumPedersen_unpredictableCommitments (ι := ι) hg) hD)

/-- Single-statement VRF uniqueness in the random-oracle model: for `pk = sk • g` (`g ≠ 0`), any
cheating prover making at most `Qro` hash calls convinces `fiatShamirNIZKVerify` on a wrong
output `γ ≠ sk • u` with probability at most `(Qro + 1) / |C|`. -/
theorem dleqVRF_uniqueness_rom_le [Fact q.Prime] [Fintype C] [Nonempty C]
    (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u)
    (A : NIZKProver (G × G × G) (G × G) C (ZMod q)) {Qro : ℕ}
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove (u, sk • g, γ) s) Qro) :
    (Game.succProbability
      (fiatShamirNIZKPokGame (chaumPedersen ι g) A (u, sk • g, γ)) : ℝ) ≤
      (Qro + 1) / Fintype.card C := by
  refine succProbability_fiatShamirNIZKPokGame_le_of_false
    (chaumPedersen_specialSoundness (ι := ι) (g := g)) ?_ A hQro
  rintro α ⟨hpk, hα⟩
  exact hγ (hα.symm.trans (congrArg (· • u) (smul_left_injective (ZMod q) hg hpk)))

/-- Adaptive multi-proof VRF uniqueness in the programmable random-oracle model: even after seeing
up to `Qp` real proofs on arbitrary valid witness-statement pairs `(α, (u', v', w'))`, a
`(Qp, Qro)`-bounded adversary outputs an unqueried accepted proof for `(u*, sk • g, γ*)` with
`γ* ≠ sk • u*` (when `g ≠ 0`, any logged valid pair with `v = sk • g` already has `w = sk • u`)
with probability at most `Qp * (Qp + Qro) / q + (Qro + 1) / |C|`. -/
theorem dleqVRF_adaptive_uniqueness_rom_le [Fact q.Prime] [Fintype C] [Nonempty C]
    (hg : g ≠ 0) (sk : ZMod q)
    {A : NIZKSimProver (ZMod q) (G × G × G) (G × G) C (ZMod q)} {Qp Qro : ℕ}
    (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun (u, v, w) => decide (v = sk • g ∧ w ≠ sk • u))
        (chaumPedersen ι g)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) A) : ℝ) ≤
      Qp * (Qp + Qro) / q + (Qro + 1) / Fintype.card C := by
  have hbound := succProbability_fiatShamirNIZKRealExtGameOn_le_of_false
    (R_honest := fun α (u, v, w) => α • g = v ∧ α • u = w)
    (valid := fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
    (admissible := fun (u, v, w) => decide (v = sk • g ∧ w ≠ sk • u))
    (fun α (u, v, w) hv => of_decide_eq_true hv)
    (chaumPedersen_specialSoundness (ι := ι) (g := g))
    (chaumPedersen_specialHVZK (ι := ι) (g := g))
    (chaumPedersen_unpredictableCommitments (ι := ι) (smul_left_injective (ZMod q) hg))
    (linearSimCoinSource (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
    (fun (u, v, w) hadm α ⟨hpk, hα⟩ => by
      obtain ⟨h1, h2⟩ := of_decide_eq_true hadm
      exact h2 (hα.symm.trans (congrArg (· • u)
        (smul_left_injective (ZMod q) hg (hpk.trans h1)))))
    hA
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
    div_eq_mul_inv] using hbound

end FiatShamirVRF

section DDHPseudorandomness

variable {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Pre-output real DLEQ-VRF experiment: draw `sk ← $ᵗ ZMod q` and `u ← $ᵗ G`, and run `D` on
`(sk • g, u, sk • u)`. -/
@[expose] noncomputable def dleqVRFPreRealExperiment [NeZero q] [Fintype G]
    (g : G) (D : G → G → G → ProbComp Bool) : Experiment := do
  let sk ← $ᵗ ZMod q
  let u ← $ᵗ G
  D (sk • g) u (sk • u)

/-- Pre-output random DLEQ-VRF experiment: draw `sk ← $ᵗ ZMod q` and independent `u, γ ← $ᵗ G`,
and run `D` on `(sk • g, u, γ)`. -/
@[expose] noncomputable def dleqVRFPreRandomExperiment [NeZero q] [Fintype G]
    (g : G) (D : G → G → G → ProbComp Bool) : Experiment := do
  let sk ← $ᵗ ZMod q
  let u ← $ᵗ G
  let γ ← $ᵗ G
  D (sk • g) u γ

/-- Pre-output DLEQ-VRF pseudorandomness given `pk = sk • g` equals the DDH advantage of `D`
whenever `c ↦ c • g` is a bijection `ZMod q → G`. -/
theorem advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage [NeZero q] [Fintype G]
    {g : G} (hg : Function.Bijective fun c : ZMod q => c • g) (D : G → G → G → ProbComp Bool) :
    Experiment.advantage (dleqVRFPreRealExperiment (q := q) g D)
      (dleqVRFPreRandomExperiment (q := q) g D) = ddhAdvantage q g D := by
  have hreal : ProbComp.eval (dleqVRFPreRealExperiment (q := q) g D) =
      ProbComp.eval (ddhRealExperiment q g D) := by
    simp only [dleqVRFPreRealExperiment, ddhRealExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk => ?_)
    rw [← uniformOfFintype_bind_smul hg]
    simp only [smul_smul]
  have hrand : ProbComp.eval (dleqVRFPreRandomExperiment (q := q) g D) =
      ProbComp.eval (ddhRandomExperiment q g D) := by
    simp only [dleqVRFPreRandomExperiment, ddhRandomExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk => ?_)
    rw [← uniformOfFintype_bind_smul hg]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun b => ?_)
    rw [← uniformOfFintype_bind_smul hg]
  simp only [Experiment.advantage, ddhAdvantage, hreal, hrand]

variable [DecidableEq G]

/-- Single-challenge, random-input, non-adaptive ROM DLEQ-VRF real game (no evaluation oracle on
other inputs and no pre-challenge random-oracle queries): draw `sk ← $ᵗ ZMod q` and `u ← $ᵗ G`,
produce the honest Chaum–Pedersen Fiat–Shamir proof on `(u, sk • g, sk • u)` against the lazy
random oracle `ROMSignature.oracle C`, and run `D` on `(sk • g, u, sk • u, pf)`. -/
@[expose] noncomputable def dleqVRFRealGame [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) : Game := do
  let sk ← PMF.uniformOfFintype (ZMod q)
  let u ← PMF.uniformOfFintype G
  let coins ← (chaumPedersen ι g).commit sk (u, sk • g, sk • u)
  let (pf, cache) ← (OracleComp.interpret (ROMSignature.oracle C)
    (fiatShamirNIZKProve (chaumPedersen ι g) sk (u, sk • g, sk • u) coins)).run []
  let (b, _) ← (OracleComp.interpret (ROMSignature.oracle C) (D (sk • g) u (sk • u) pf)).run cache
  return b

/-- Single-challenge, random-input, non-adaptive ROM DLEQ-VRF ideal random game: draw
`sk ← $ᵗ ZMod q` and independent `u, γ ← $ᵗ G`, produce a witness-free simulated proof via
`nizkSimProve` programming the lazy random oracle, and run `D` on `(sk • g, u, γ, pf)`. -/
@[expose] noncomputable def dleqVRFRandomGame [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) : Game := do
  let sk ← PMF.uniformOfFintype (ZMod q)
  let u ← PMF.uniformOfFintype G
  let γ ← PMF.uniformOfFintype G
  let (pf, cache) ← nizkSimProve
    (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
    (u, sk • g, γ) []
  let (b, _) ← (OracleComp.interpret (ROMSignature.oracle C) (D (sk • g) u γ pf)).run cache
  return b

/-- Explicit `ProbComp` DDH distinguisher built from a ROM distinguisher `D` (uncertified reduction;
`#5293`): given `(pk, u, γ)`, sample `(c, z)` to simulate a Chaum–Pedersen Fiat–Shamir proof
`(t, z)`, seed the lazy random-oracle cache with `((u, pk, γ), t) ↦ c`, and run `D pk u γ (t, z)`
using `Cslib.memoize` over `$ᵗ C`. -/
@[expose] noncomputable def dleqVRFToDDH [NeZero q] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool)
    (pk u γ : G) : ProbComp Bool := do
  let c ← $ᵗ C
  let z ← $ᵗ ZMod q
  let t := (z • g - ι c • pk, z • u - ι c • γ)
  let (b, _) ← (OracleComp.interpret (Cslib.memoize fun _ => ($ᵗ C : ProbComp C))
    (D pk u γ (t, z))).run [(((u, pk, γ), t), c)]
  return b

private theorem eval_dleqVRFToDDH [NeZero q] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool)
    (pk u γ : G) :
    ProbComp.eval (dleqVRFToDDH (q := q) ι g D pk u γ) =
      (PMF.uniformOfFintype C).bind fun c =>
        (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι (u, pk, γ) c).bind fun pf =>
          ((OracleComp.interpret (ROMSignature.oracle C) (D pk u γ pf)).run
            [(((u, pk, γ), pf.1), c)]).bind fun res => PMF.pure res.1 := by
  simp only [dleqVRFToDDH, linearSimulate, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.toSpanSingleton_apply, Prod.mk_sub_mk, Prod.smul_mk, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun c =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun z => ?_))
  have heval :
      ProbComp.eval ((OracleComp.interpret (Cslib.memoize fun _ => ($ᵗ C : ProbComp C))
        (D pk u γ ((z • g - ι c • pk, z • u - ι c • γ), z))).run
        [(((u, pk, γ), (z • g - ι c • pk, z • u - ι c • γ)), c)]) =
      (OracleComp.interpret (ROMSignature.oracle C)
        (D pk u γ ((z • g - ι c • pk, z • u - ι c • γ), z))).run
        [(((u, pk, γ), (z • g - ι c • pk, z • u - ι c • γ)), c)] := by
    rw [OracleComp.map_run_interpret ProbComp.isMonadHom_eval]
    simp only [ProbComp.eval_memoize, ProbComp.eval_uniform]
    rfl
  exact congrArg (PMF.bind · _) heval

/-- **Single-challenge, random-input, non-adaptive DLEQ-VRF pseudorandomness under DDH** (concrete
single-group reduction lemma without an `IsPPT` or `IsOraclePPT` witness for `dleqVRFToDDH`,
`#5293`; no VRF evaluation oracle on other inputs and no pre-challenge random-oracle queries):
whenever `[NeZero q]` and `c ↦ c • g` is bijective, the advantage of any `OracleComp` distinguisher
`D` between `dleqVRFRealGame` and `dleqVRFRandomGame` equals
`ddhAdvantage q g (dleqVRFToDDH ι g D)`. -/
theorem advantage_dleqVRFRealGame_randomGame_eq_ddhAdvantage [NeZero q] [Fintype G] [Fintype C]
    [Nonempty C] (ι : C ↪ ZMod q) {g : G}
    (hg : Function.Bijective fun c : ZMod q => c • g)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    Game.advantage (dleqVRFRealGame (q := q) ι g D) (dleqVRFRandomGame (q := q) ι g D) =
      ddhAdvantage q g (dleqVRFToDDH (q := q) ι g D) := by
  have hreal : dleqVRFRealGame (q := q) ι g D =
      ProbComp.eval (dleqVRFPreRealExperiment (q := q) g (dleqVRFToDDH (q := q) ι g D)) := by
    simp only [dleqVRFRealGame, dleqVRFPreRealExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      fiatShamirNIZKProve, OracleComp.interpret_map, OracleComp.interpret_query,
      StateT.run_map, PMF.monad_map_eq_map, ROMSignature.oracle]
    simp only [StateT.run, Cslib.memoize_of_none _ _ [] rfl, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk =>
      congrArg (PMF.bind (PMF.uniformOfFintype G)) (funext fun u => ?_))
    rw [PMF.bind_comm, eval_dleqVRFToDDH]
    refine congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun c => ?_)
    rw [(chaumPedersen_specialHVZK (ι := ι) (g := g)).transcript_eq sk (u, sk • g, sk • u)
      ⟨rfl, rfl⟩ c, SigmaProtocol.transcript, PMF.bind_map]
    rfl
  have hrand : dleqVRFRandomGame (q := q) ι g D =
      ProbComp.eval (dleqVRFPreRandomExperiment (q := q) g (dleqVRFToDDH (q := q) ι g D)) := by
    simp only [dleqVRFRandomGame, dleqVRFPreRandomExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      nizkSimProve, PMF.bind_bind, PMF.pure_bind, eval_dleqVRFToDDH]
  rw [hreal, hrand]
  exact advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage hg (dleqVRFToDDH (q := q) ι g D)

end DDHPseudorandomness

end Cslib.Crypto.Protocols.DLEQVRF
