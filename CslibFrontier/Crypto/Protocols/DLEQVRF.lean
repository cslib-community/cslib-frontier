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
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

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
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRandomGame`: random-input DLEQ-VRF pseudorandomness
  games in the lazy random-oracle model with real vs simulated non-interactive Fiat–Shamir proofs.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFToDDH`: explicit `ProbComp` DDH reduction simulating the
  Fiat–Shamir proof and lazy random oracle without knowledge of `sk`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.chaumPedersen_unpredictableCommitments`: commitments of
  `chaumPedersen ι g` are `q⁻¹`-unpredictable whenever `q` is prime and `g ≠ 0`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_fiatShamirNIZK_complete`: perfect completeness of
  non-interactive Chaum–Pedersen DLEQ-VRF proofs in the lazy random-oracle model.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le`: adaptive
  multi-theorem NIZK zero-knowledge bound `Qp * (Qp + Qro) / q` for Chaum–Pedersen proofs.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_uniqueness_rom_le`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_adaptive_uniqueness_rom_le`: single-statement (`≤ (Qro
  + 1) / |C|`) and adaptive multi-proof (`≤ Qp * (Qp + Qro) / q + (Qro + 1) / |C|`) ROM VRF
  uniqueness bounds forbidding accepted proofs on wrong outputs `γ ≠ sk • u`.
* `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage`,
  `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFRealGame_randomGame_le`: pre-output and
  full-proof programmable-ROM VRF pseudorandomness reductions to `ddhAdvantage`.

## Scope

* Security theorems hold for fixed finite prime-order groups `G` (`[Fact q.Prime]`, `Fintype.card G
  = q`, `g ≠ 0`); asymptotic PPT family statements over `PrimeOrderGroupFamily` and random-oracle
  modeling of input-to-group hashing (`x ↦ H(x)`) are out of scope.
* This module states concrete bounds for one group without computational efficiency claims for the
  forking extractors or simulators (`#5293`).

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

/-- Commitment unpredictability of `SigmaProtocol.chaumPedersen`: when `q` is prime and `g ≠ 0`,
commitments are `q⁻¹`-unpredictable across all statements. -/
theorem chaumPedersen_unpredictableCommitments [Fact q.Prime] (hg : g ≠ 0) :
    (chaumPedersen ι g).UnpredictableCommitments
      (fun β (u, v, w) => β • g = v ∧ β • u = w) (q : ℝ≥0)⁻¹ := by
  have hlin := linear_unpredictableCommitments_of_injective
    (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst))
    Prod.snd ι fun _ _ _ a b hab => smul_left_injective (ZMod q) hg (congrArg Prod.fst hab)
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

/-- Adaptive multi-theorem NIZK zero-knowledge bound `Qp * (Qp + Qro) / q` for Chaum–Pedersen
Fiat–Shamir proofs in the programmable random-oracle model when `g ≠ 0`. -/
theorem dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le [Fact q.Prime] [Fintype C] [Nonempty C]
    (hg : g ≠ 0)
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
up to `Qp` real proofs under `pk = sk • g`, a `(Qp, Qro)`-bounded adversary outputs an accepted
proof for any `(u*, sk • g, γ*)` with `γ* ≠ sk • u*` with probability at most
`Qp * (Qp + Qro) / q + (Qro + 1) / |C|`. -/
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
    (chaumPedersen_unpredictableCommitments (ι := ι) hg)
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

private noncomputable def oracleProb {Query : Type} (C : Type) [DecidableEq Query]
    [Fintype C] [Nonempty C] (qry : Query) : StateT (List (Query × C)) ProbComp C := fun cache =>
  match cache.lookup qry with
  | some c => pure (c, cache)
  | none => do
    let c ← $ᵗ C
    pure (c, (qry, c) :: cache)

private theorem eval_interpret_oracleProb {Query : Type} (C : Type) [DecidableEq Query]
    [Fintype C] [Nonempty C] {α : Type} (prog : OracleComp (fun _ : Query => C) α)
    (cache : List (Query × C)) :
    ProbComp.eval ((OracleComp.interpret (oracleProb C) prog).run cache) =
      (OracleComp.interpret (ROMSignature.oracle C) prog).run cache := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a => simp [ProbComp.eval_pure, StateT.run_pure]
  | query_bind qry cont ih =>
    change ProbComp.eval (((oracleProb C qry).run cache) >>= fun res =>
        (OracleComp.interpret (oracleProb C) (cont res.fst)).run res.snd) =
      ((ROMSignature.oracle C qry).run cache) >>= fun res =>
        (OracleComp.interpret (ROMSignature.oracle C) (cont res.fst)).run res.snd
    cases hlook : cache.lookup qry with
    | some c =>
      have hp : (oracleProb C qry).run cache = pure (c, cache) := by
        simp [StateT.run, oracleProb, hlook]
      have hm : (ROMSignature.oracle C qry).run cache = PMF.pure (c, cache) := by
        simpa only [ROMSignature.oracle, StateT.run, PMF.monad_pure_eq_pure] using
          memoize_of_some (fun _ => PMF.uniformOfFintype C) qry cache c hlook
      rw [hp, hm]
      simp only [pure_bind, PMF.monad_bind_eq_bind, PMF.pure_bind]
      exact ih c cache
    | none =>
      have hp : (oracleProb C qry).run cache =
          (fun c => (c, (qry, c) :: cache)) <$> $ᵗ C := by
        simp [StateT.run, oracleProb, hlook]
      have hm : (ROMSignature.oracle C qry).run cache =
          (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, (qry, c) :: cache) :=
        ROMSignature.run_oracle_of_lookup_eq_none hlook
      rw [hp, hm]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind (PMF.uniformOfFintype C))
        (funext fun c => ih c ((qry, c) :: cache))

private def dleqVRFDistProgram (g : G) (sk : ZMod q) (u : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    OracleComp (NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q)) Bool := do
  match ← OracleComp.query (Sum.inl (sk, (u, sk • g, sk • u))) with
  | none => return false
  | some pf => OracleComp.liftRight (D (sk • g) u (sk • u) pf)

private theorem isCostBounded_liftRight_left {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {α : Type} (p : OracleComp spec₂ α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ι₁ => 1) (fun _ : ι₂ => 0))
      (OracleComp.liftRight (spec₁ := spec₁) p) 0 := by
  induction p using OracleComp.induction with
  | pure a => exact .pure a 0
  | query_bind qry cont ih =>
    rw [OracleComp.liftRight_freeMBind, OracleComp.liftRight_query]
    have h := OracleComp.IsCostBounded.liftBind (spec := spec₁ ⊕ₒ spec₂) (Sum.inr qry)
      (fun a => OracleComp.liftRight (cont a)) 0 ih
    simpa only [PFunctor.FreeM.bind_eq_bind, Nat.zero_add, Sum.elim_inr] using h

private theorem isCostBounded_liftRight_right {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {α : Type} {p : OracleComp spec₂ α} {n : ℕ}
    (hp : OracleComp.IsQueryBounded p n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ι₁ => 0) (fun _ : ι₂ => 1))
      (OracleComp.liftRight (spec₁ := spec₁) p) n := by
  induction hp with
  | pure a n => exact .pure a n
  | liftBind qry cont n _ ih =>
    rw [OracleComp.liftRight_bind, OracleComp.liftRight_query]
    exact OracleComp.IsCostBounded.liftBind (Sum.inr qry) _ n ih

private theorem nizkCallBounded_dleqVRFDistProgram (g : G) (sk : ZMod q) (u : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool)
    {Qro : ℕ} (hD : ∀ pk u γ pf, OracleComp.IsQueryBounded (D pk u γ pf) Qro) :
    NIZKCallBounded (dleqVRFDistProgram (q := q) g sk u D) 1 Qro := by
  unfold dleqVRFDistProgram
  constructor
  · have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q))
          (Sum.inl (sk, (u, sk • g, sk • u)))) 1 :=
      OracleComp.IsCostBounded.query _
    have hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q))
            (Sum.inl (sk, (u, sk • g, sk • u))) >>= fun
          | none => pure false
          | some pf => OracleComp.liftRight (D (sk • g) u (sk • u) pf))
        (1 + 0) :=
      hq.bind fun
        | none => .pure false 0
        | some pf => isCostBounded_liftRight_left _
    exact hb.mono (by omega)
  · have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q))
          (Sum.inl (sk, (u, sk • g, sk • u)))) 0 :=
      OracleComp.IsCostBounded.query _
    have hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (OracleComp.query (spec := NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q))
            (Sum.inl (sk, (u, sk • g, sk • u))) >>= fun
          | none => pure false
          | some pf => OracleComp.liftRight (D (sk • g) u (sk • u) pf))
        (0 + Qro) :=
      hq.bind fun
        | none => .pure false Qro
        | some pf => isCostBounded_liftRight_right (hD (sk • g) u (sk • u) pf)
    exact hb.mono (by omega)

variable [DecidableEq G]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem interpret_nizkHandler_liftRight [Fintype C] [Nonempty C]
    (h : (qry : (ZMod q × (G × G × G)) ⊕ ((G × G × G) × (G × G))) →
      StateT (List (((G × G × G) × (G × G)) × C)) PMF
        (NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q) qry))
    (hr : ∀ yt, h (.inr yt) = ROMSignature.oracle C yt) {α : Type}
    (prog : OracleComp (NIZKHashSpec (G × G × G) (G × G) C) α)
    (cache : List (((G × G × G) × (G × G)) × C)) :
    (OracleComp.interpret h (OracleComp.liftRight prog)).run cache =
      (OracleComp.interpret (ROMSignature.oracle C) prog).run cache := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a => rfl
  | query_bind yt cont ih =>
    change (OracleComp.interpret h (OracleComp.liftRight
        (OracleComp.query yt >>= cont))).run cache =
      (OracleComp.interpret (ROMSignature.oracle C)
        (OracleComp.query yt >>= cont)).run cache
    simp only [OracleComp.liftRight_bind, OracleComp.liftRight_query, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind, hr]
    exact congrArg (PMF.bind ((ROMSignature.oracle C yt).run cache))
      (funext fun res => ih res.fst res.snd)

/-- Full ROM DLEQ-VRF real game: draw `sk ← $ᵗ ZMod q` and `u ← $ᵗ G`, produce the honest
non-interactive Chaum–Pedersen Fiat–Shamir proof on `(u, sk • g, sk • u)` against the lazy random
oracle `oracle C`, and run distinguisher `D` on `(sk • g, u, sk • u, pf)` with the same oracle. -/
noncomputable def dleqVRFRealGame [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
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

/-- Full ROM DLEQ-VRF ideal random game: draw `sk ← $ᵗ ZMod q` and independent `u, γ ← $ᵗ G`,
produce a witness-free simulated proof via `nizkSimProve` programming the lazy random oracle, and
run distinguisher `D` on `(sk • g, u, γ, pf)`. -/
noncomputable def dleqVRFRandomGame [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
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

/-- Explicit `ProbComp` DDH distinguisher built from a ROM distinguisher `D`: given `(pk, u, γ)`,
sample `(c, z)` to simulate a Chaum–Pedersen Fiat–Shamir proof `(t, z)`, seed the lazy random
oracle cache with `((u, pk, γ), t) ↦ c`, and run `D pk u γ (t, z)` using `$ᵗ C`. -/
noncomputable def dleqVRFToDDH [NeZero q] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool)
    (pk u γ : G) : ProbComp Bool := do
  let c ← $ᵗ C
  let z ← $ᵗ ZMod q
  let t := (z • g - ι c • pk, z • u - ι c • γ)
  let (b, _) ← (OracleComp.interpret (oracleProb C) (D pk u γ (t, z))).run
    [(((u, pk, γ), t), c)]
  return b

private theorem dleqVRFRealGame_eq [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    dleqVRFRealGame (q := q) ι g D =
      (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
        (PMF.uniformOfFintype G).bind fun u =>
          fiatShamirNIZKRealGame (chaumPedersen ι g)
            (fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
            (dleqVRFDistProgram g sk u D) := by
  simp only [dleqVRFRealGame, fiatShamirNIZKRealGame, dleqVRFDistProgram, OracleComp.interpret_bind,
    OracleComp.interpret_query, StateT.run_bind, nizkRealHandler, and_self, decide_true,
    ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  dsimp only [StateT.run]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk =>
    congrArg (PMF.bind (PMF.uniformOfFintype G)) (funext fun u =>
      congrArg (PMF.bind ((chaumPedersen ι g).commit sk (u, sk • g, sk • u)))
        (funext fun coins => congrArg (PMF.bind _) (funext fun res => ?_))))
  have hint := interpret_nizkHandler_liftRight
    (nizkRealHandler (chaumPedersen ι g)
      fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
    (fun _ => rfl) (D (sk • g) u (sk • u) res.fst) res.snd
  exact congrArg (PMF.bind · _) hint.symm

private theorem simGame_eq_dleqVRFToDDH [NeZero q] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G) (sk : ZMod q) (u : G)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    fiatShamirNIZKSimGame
        (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
        (dleqVRFDistProgram g sk u D) =
      ProbComp.eval (dleqVRFToDDH (q := q) ι g D (sk • g) u (sk • u)) := by
  simp only [fiatShamirNIZKSimGame, dleqVRFDistProgram, OracleComp.interpret_bind,
    OracleComp.interpret_query, StateT.run_bind, nizkSimHandler, and_self, decide_true,
    ↓reduceIte, nizkSimProve, linearSimulate, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.toSpanSingleton_apply, Prod.mk_sub_mk, Prod.smul_mk, dleqVRFToDDH,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  dsimp only [StateT.run]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun c =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun z => ?_))
  have hint := interpret_nizkHandler_liftRight
    (nizkSimHandler
      (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
        (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
      fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
    (fun _ => rfl)
    (D (sk • g) u (sk • u) ((z • g - ι c • sk • g, z • u - ι c • sk • u), z))
    [(((u, sk • g, sk • u), (z • g - ι c • sk • g, z • u - ι c • sk • u)), c)]
  exact congrArg (PMF.bind · _) (hint.trans (eval_interpret_oracleProb C _ _).symm)

private theorem dleqVRFSimReal_eq_ddhReal [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) {g : G} (hg : Function.Bijective fun c : ZMod q => c • g)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun sk =>
      (PMF.uniformOfFintype G).bind fun u =>
        ProbComp.eval (dleqVRFToDDH (q := q) ι g D (sk • g) u (sk • u))) =
      ProbComp.eval (ddhRealExperiment q g (dleqVRFToDDH (q := q) ι g D)) := by
  simp only [ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk => ?_)
  rw [← uniformOfFintype_bind_smul hg]
  simp only [smul_smul]

private theorem dleqVRFRandomGame_eq_ddhRandom [NeZero q] [Fintype G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) {g : G} (hg : Function.Bijective fun c : ZMod q => c • g)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool) :
    dleqVRFRandomGame (q := q) ι g D =
      ProbComp.eval (ddhRandomExperiment q g (dleqVRFToDDH (q := q) ι g D)) := by
  have h1 : dleqVRFRandomGame (q := q) ι g D =
      (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
        (PMF.uniformOfFintype G).bind fun u =>
          (PMF.uniformOfFintype G).bind fun γ =>
            ProbComp.eval (dleqVRFToDDH (q := q) ι g D (sk • g) u γ) := by
    simp only [dleqVRFRandomGame, nizkSimProve, linearSimulate, LinearMap.prod_apply,
      dleqVRFToDDH, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk =>
      congrArg (PMF.bind (PMF.uniformOfFintype G)) (funext fun u =>
        congrArg (PMF.bind (PMF.uniformOfFintype G)) (funext fun γ =>
          congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun ch =>
            congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun z => ?_)))))
    rw [← eval_interpret_oracleProb C]
    rfl
  rw [h1]
  simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk => ?_)
  rw [← uniformOfFintype_bind_smul hg]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun b => ?_)
  rw [← uniformOfFintype_bind_smul hg]

/-- **Programmable-ROM DLEQ-VRF pseudorandomness under DDH**: over any prime-order group `G`
(`Fintype.card G = q`, `g ≠ 0`), any distinguisher `D` making at most `Qro` hash calls separates
`dleqVRFRealGame` (with real `(pk, u, sk • u)` and real Fiat–Shamir proof) from
`dleqVRFRandomGame` (with random `γ` and simulated proof) by at most
`(1 + Qro) / q + ddhAdvantage q g (dleqVRFToDDH ι g D)`. -/
theorem advantage_dleqVRFRealGame_randomGame_le [Fact q.Prime] [Fintype G] [Fintype C] [Nonempty C]
    (hcard : Fintype.card G = q) (ι : C ↪ ZMod q) {g : G} (hg : g ≠ 0)
    (D : G → G → G → ((G × G) × ZMod q) →
      OracleComp (NIZKHashSpec (G × G × G) (G × G) C) Bool)
    {Qro : ℕ} (hD : ∀ pk u γ pf, OracleComp.IsQueryBounded (D pk u γ pf) Qro) :
    (Game.advantage (dleqVRFRealGame (q := q) ι g D)
      (dleqVRFRandomGame (q := q) ι g D) : ℝ) ≤
      (1 + Qro) / q + ddhAdvantage q g (dleqVRFToDDH (q := q) ι g D) := by
  have hgBij : Function.Bijective fun c : ZMod q => c • g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => smul_left_injective (ZMod q) hg h, by rw [ZMod.card, hcard]⟩
  let simReal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
    (PMF.uniformOfFintype G).bind fun u =>
      fiatShamirNIZKSimGame
        (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w))
        (dleqVRFDistProgram g sk u D)
  have hzk : (Game.advantage (dleqVRFRealGame (q := q) ι g D) simReal : ℝ) ≤ (1 + Qro) / q := by
    rw [dleqVRFRealGame_eq]
    refine Game.advantage_bind_le _ _ _ fun sk => Game.advantage_bind_le _ _ _ fun u => ?_
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
      dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le (ι := ι) hg
        (nizkCallBounded_dleqVRFDistProgram g sk u D hD)
  have hddh : (Game.advantage simReal (dleqVRFRandomGame (q := q) ι g D) : ℝ) =
      ddhAdvantage q g (dleqVRFToDDH (q := q) ι g D) := by
    have hsim : simReal = ProbComp.eval (ddhRealExperiment q g (dleqVRFToDDH (q := q) ι g D)) := by
      rw [← dleqVRFSimReal_eq_ddhReal ι hgBij D]
      exact congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun sk =>
        congrArg (PMF.bind (PMF.uniformOfFintype G)) (funext fun u =>
          simGame_eq_dleqVRFToDDH ι g sk u D))
    rw [hsim, dleqVRFRandomGame_eq_ddhRandom ι hgBij D, ddhAdvantage, Experiment.advantage]
  exact le_trans (NNReal.coe_le_coe.mpr (Game.advantage_triangle
    (dleqVRFRealGame (q := q) ι g D) simReal (dleqVRFRandomGame (q := q) ι g D)))
    (add_le_add hzk hddh.le)

end DDHPseudorandomness

end Cslib.Crypto.Protocols.DLEQVRF
