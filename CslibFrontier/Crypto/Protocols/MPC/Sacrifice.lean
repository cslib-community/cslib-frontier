/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Init
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Algebra.Field.ZMod

/-!
# Beaver Multiplication Triple Sacrificing over Prime Fields

This module formalizes **Beaver multiplication triple sacrificing** — checking whether a candidate
multiplication triple `(a, b, c)` satisfies `a * b = c` by sacrificing an auxiliary triple
`(f, g, h)` against a random public challenge `t ← $ᵗ ZMod q` (from
[DamgardPastroSmartZakarias2012]; in Damgård's author-uploaded full version, §2, Figure 1,
Multiply step 1, printed p. 5, with Appendix A.3, p. 24 giving the single-challenge probability
assuming correct shares; see [BonehShoup2023], Chapter 23 for general background on Beaver triples,
noting that §23.2.4 there uses Protocol 23.5 polynomial interpolation, already formalized in
`CslibFrontier.Crypto.Protocols.MPC.ProductRelation`, rather than SPDZ triple sacrificing).

## Scope

This module is an intermediate building block toward `#5829` covering:
1. Standalone non-interactive soundness games (`sacrificeCheckGame`, `sacrificeBatchCheckGame`) in
   which the candidate triple `(a, b, c)` and auxiliary triple(s) `(f, g, h)` are fixed
   deterministically before the uniform challenge `t` is drawn (no interactive protocol, dishonest
   opening, or `MACCheck` composition).
2. For parallel checks, while the note after Multiply step 1 in Damgård's author-uploaded full
   version allows one challenge to be shared across parallel sacrifices, `sacrificeBatchCheckGame`
   draws `k` **independent** uniform challenges `t : Fin k → ZMod q`, which is the scope of its
   exact `(q⁻¹) ^ k` power bound.
3. Exact simulation (`eval_sacrificeTranscriptGame_eq_sim`) of the **public summed transcript**
   `((ρ, σ), τ)` for a fixed valid triple `(a, b, c)` and fixed challenge `t` under ideal uniform
   `(f, g)`, rather than `m`-party corrupt-coalition views.
4. Prime fields `ZMod q` (for probabilistic results) rather than general extension fields `𝔽_{p^k}`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Sacrifice.rho`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.tau`: masked opening difference `ρ = t * a - f` and check
  expression `τ = t * c - h - (b - g) * f - ρ * g - ρ * (b - g)`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeCheckGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeBatchCheckGame`: single-challenge and `k`-fold
  independent-challenge parallel sacrificing soundness games in `ProbComp Bool`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeOpeningGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptSim`: public opened-pair experiment,
  real public transcript experiment, and input-independent simulator.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.localSacrificeTau`: `m`-party local additive share
  computation of `τ` given candidate `c`-share and sacrificed `Beaver.TripleShare`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeTau`: `m`-party SPDZ `AuthShare` linear
  computation of `⟨τ⟩`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq`: master defect identity
  `τ = t * (c - a * b) - (h - f * g)`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq_zero_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq_zero_iff`: honest vanishing of `τ` and
  characterization of the unique accepting challenge `t = (h - f * g) * (c - a * b)⁻¹` over
  `ZMod q` when `a * b ≠ c`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeCheckGame_eq_pure_true_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeCheckGame_true_eq_inv_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.probability_sacrificeCheckGame_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeBatchCheckGame_eq_pure_true_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.probability_sacrificeBatchCheckGame_of_invalid`:
  completeness (`PMF.pure true`) and exact soundness (`q⁻¹` and `(q⁻¹) ^ k`) for single and
  `k`-fold independent-challenge sacrificing.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeOpeningGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeTranscriptGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeTranscriptSim`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeTranscriptGame_eq_sim`: exact evaluation and
  simulation of the public opened transcript `((ρ, σ), τ)` by `sacrificeTranscriptSim`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sum_localSacrificeTau_eq`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.secret_authSacrificeTau_eq`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.valid_authSacrificeTau`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.valShares_authSacrificeTau_eq_localSacrificeTau`:
  `m`-party reconstruction, SPDZ MAC-invariant preservation, and coordinatewise agreement.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012] (locators above refer to Damgård's
  author-uploaded full version: §2, Figure 1, Multiply step 1, p. 5; Appendix A.3, p. 24).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 23
  (general Beaver-triple background).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Sacrifice

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### Algebraic sacrificing expressions and master defect identity -/

/-- Masked first-coordinate difference `ρ = t * a - f` combining candidate coordinate `a` with
sacrificed coordinate `f` under challenge `t`. -/
@[expose] def rho {R : Type} [Sub R] [Mul R] (t a f : R) : R :=
  t * a - f

/-- Sacrificing check expression `τ = t * c - h - (b - g) * f - ρ * g - ρ * (b - g)`, where
`ρ = rho t a f`. -/
@[expose] def tau {R : Type} [CommRing R] (t a b c f g h : R) : R :=
  t * c - h - (b - g) * f - rho t a f * g - rho t a f * (b - g)

/-- **Master defect identity:** over any commutative ring `R`, the sacrificing check expression
`τ` equals `t * (c - a * b) - (h - f * g)`. -/
theorem sacrificeTau_eq {R : Type} [CommRing R] (t a b c f g h : R) :
    tau t a b c f g h = t * (c - a * b) - (h - f * g) := by
  simp only [tau, rho]
  ring

/-- **Algebraic completeness:** if both `(a, b, c)` and `(f, g, h)` are valid multiplication
triples (`c = a * b` and `h = f * g`), then `τ = 0` for every challenge `t : R`. -/
theorem sacrificeTau_eq_zero_of_valid {R : Type} [CommRing R] {a b c f g h : R}
    (hc : c = a * b) (hh : h = f * g) (t : R) :
    tau t a b c f g h = 0 := by
  rw [sacrificeTau_eq, hc, hh]
  ring

/-- **Unique bad challenge over a prime field `ZMod q`:** whenever `a * b ≠ c`, the sacrificing
check `τ = 0` holds if and only if `t = (h - f * g) * (c - a * b)⁻¹` (regardless of whether
`(f, g, h)` itself is valid). -/
theorem sacrificeTau_eq_zero_iff {q : ℕ} [Fact (Nat.Prime q)] {a b c f g h : ZMod q}
    (habc : a * b ≠ c) (t : ZMod q) :
    tau t a b c f g h = 0 ↔ t = (h - f * g) * (c - a * b)⁻¹ := by
  have hd : c - a * b ≠ 0 := sub_ne_zero.mpr (Ne.symm habc)
  rw [sacrificeTau_eq, sub_eq_zero, ← eq_mul_inv_iff_mul_eq₀ hd]

/-! ### Probabilistic soundness and `k`-fold parallel amplification over `ZMod q` -/

/-- Single-challenge sacrificing soundness game: samples a uniform challenge `t ← $ᵗ ZMod q` and
returns `decide (τ = 0)`. -/
noncomputable def sacrificeCheckGame (q : ℕ) [NeZero q] (a b c f g h : ZMod q) : ProbComp Bool := do
  let t ← $ᵗ ZMod q
  return decide (tau t a b c f g h = 0)

/-- `k`-fold parallel sacrificing game: samples `k` independent uniform challenges
`t ← $ᵗ (Fin k → ZMod q)` against `k` auxiliary triples `(f j, g j, h j)` and accepts if and
only if every check passes. -/
noncomputable def sacrificeBatchCheckGame (q k : ℕ) [NeZero q]
    (a b c : ZMod q) (f g h : Fin k → ZMod q) : ProbComp Bool := do
  let t ← $ᵗ (Fin k → ZMod q)
  return decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0)

/-- **Completeness of single sacrificing:** when `c = a * b` and `h = f * g`, `sacrificeCheckGame`
evaluates to `PMF.pure true`. -/
theorem eval_sacrificeCheckGame_eq_pure_true_of_valid {q : ℕ} [NeZero q]
    {a b c f g h : ZMod q} (hc : c = a * b) (hh : h = f * g) :
    ProbComp.eval (sacrificeCheckGame q a b c f g h) = PMF.pure true := by
  simp only [sacrificeCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    sacrificeTau_eq_zero_of_valid hc hh, decide_true]
  exact PMF.map_const _ true

/-- **Exact probabilistic soundness:** over a prime field `ZMod q` (`[Fact (Nat.Prime q)]`),
whenever `a * b ≠ c`, `sacrificeCheckGame` outputs `true` with exact probability `q⁻¹` for any
arbitrary adversarial second triple `(f, g, h)`. -/
theorem eval_sacrificeCheckGame_true_eq_inv_of_invalid {q : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : ZMod q) :
    (ProbComp.eval (sacrificeCheckGame q a b c f g h)) true = (q : ℝ≥0∞)⁻¹ := by
  have hdec : (fun t : ZMod q => decide (tau t a b c f g h = 0)) =
      fun t => decide (t = (h - f * g) * (c - a * b)⁻¹) :=
    funext fun t => decide_eq_decide.mpr (sacrificeTau_eq_zero_iff habc t)
  simp only [sacrificeCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform, hdec,
    PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]

/-- Real-valued soundness `Pr[sacrificeCheckGame q a b c f g h] = 1 / q` when `a * b ≠ c`. -/
theorem probability_sacrificeCheckGame_of_invalid {q : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : ZMod q) :
    Pr[sacrificeCheckGame q a b c f g h] = 1 / q := by
  rw [eval_sacrificeCheckGame_true_eq_inv_of_invalid habc f g h, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- **Completeness of `k`-fold parallel sacrificing:** if `c = a * b` and `h j = f j * g j` for
all `j : Fin k`, `sacrificeBatchCheckGame` evaluates to `PMF.pure true`. -/
theorem eval_sacrificeBatchCheckGame_eq_pure_true_of_valid {q k : ℕ} [NeZero q]
    {a b c : ZMod q} {f g h : Fin k → ZMod q}
    (hc : c = a * b) (hh : ∀ j : Fin k, h j = f j * g j) :
    ProbComp.eval (sacrificeBatchCheckGame q k a b c f g h) = PMF.pure true := by
  have hall : ∀ t : Fin k → ZMod q,
      decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0) = true := fun t =>
    decide_eq_true fun j => sacrificeTau_eq_zero_of_valid hc (hh j) (t j)
  simp only [sacrificeBatchCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    hall]
  exact PMF.map_const _ true

/-- **Exact `k`-fold parallel soundness:** over a prime field `ZMod q` (`[Fact (Nat.Prime q)]`),
whenever `a * b ≠ c`, `sacrificeBatchCheckGame q k` outputs `true` with exact probability
`(q⁻¹) ^ k` against any `k` arbitrary triples `(f j, g j, h j)` under independent challenges. -/
theorem eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid {q k : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : Fin k → ZMod q) :
    (ProbComp.eval (sacrificeBatchCheckGame q k a b c f g h)) true = ((q : ℝ≥0∞)⁻¹) ^ k := by
  let t₀ : Fin k → ZMod q := fun j => (h j - f j * g j) * (c - a * b)⁻¹
  have hdec : (fun t : Fin k → ZMod q =>
      decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0)) =
      fun t => decide (t = t₀) :=
    funext fun t => decide_eq_decide.mpr <| by
      rw [funext_iff]
      exact forall_congr' fun j => sacrificeTau_eq_zero_iff habc (t j)
  simp only [sacrificeBatchCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    hdec, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, ENNReal.inv_pow]

/-- Real-valued `k`-fold parallel soundness `Pr[sacrificeBatchCheckGame q k ...] = (1 / q) ^ k`
when `a * b ≠ c`. -/
theorem probability_sacrificeBatchCheckGame_of_invalid {q k : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : Fin k → ZMod q) :
    Pr[sacrificeBatchCheckGame q k a b c f g h] = (1 / (q : ℝ)) ^ k := by
  rw [eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid habc f g h, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-! ### Exact simulation of the public opened transcript `((ρ, σ), τ)` -/

/-- Opened masked pair `(ρ, σ)` produced by sacrificing a uniform pair `(f, g)` against `(a, b)`
under fixed challenge `t : ZMod q`. -/
noncomputable def sacrificeOpeningGame (q : ℕ) [NeZero q] (a b t : ZMod q) :
    ProbComp (ZMod q × ZMod q) := do
  let fg ← $ᵗ (ZMod q × ZMod q)
  return (rho t a fg.fst, b - fg.snd)

/-- Full public sacrificing transcript `((ρ, σ), τ)` when `(f, g)` is sampled uniformly from
`ZMod q × ZMod q` and `h = f * g`. -/
noncomputable def sacrificeTranscriptGame (q : ℕ) [NeZero q] (a b c t : ZMod q) :
    ProbComp ((ZMod q × ZMod q) × ZMod q) := do
  let fg ← $ᵗ (ZMod q × ZMod q)
  let h := fg.fst * fg.snd
  return ((rho t a fg.fst, b - fg.snd), tau t a b c fg.fst fg.snd h)

/-- Input-independent simulator for the public sacrificing transcript: samples `(ρ, σ)` uniformly
from `ZMod q × ZMod q` and outputs `((ρ, σ), 0)` without reading `(a, b, c)` or `t`. -/
noncomputable def sacrificeTranscriptSim (q : ℕ) [NeZero q] :
    ProbComp ((ZMod q × ZMod q) × ZMod q) := do
  let rs ← $ᵗ (ZMod q × ZMod q)
  return (rs, 0)

/-- The public sacrificing transcript `sacrificeTranscriptGame` evaluates to the pushforward of
uniform `(f, g) ← $ᵗ (ZMod q × ZMod q)` through `((rho t a f, b - g), tau t a b c f g (f * g))`.
-/
theorem eval_sacrificeTranscriptGame (q : ℕ) [NeZero q] (a b c t : ZMod q) :
    ProbComp.eval (sacrificeTranscriptGame q a b c t) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map fun fg =>
        ((rho t a fg.fst, b - fg.snd), tau t a b c fg.fst fg.snd (fg.fst * fg.snd)) := by
  simp only [sacrificeTranscriptGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]

/-- The simulated public sacrificing transcript `sacrificeTranscriptSim` evaluates to the
pushforward of uniform `rs ← $ᵗ (ZMod q × ZMod q)` through `(rs, 0)`. -/
theorem eval_sacrificeTranscriptSim (q : ℕ) [NeZero q] :
    ProbComp.eval (sacrificeTranscriptSim q) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map fun rs => (rs, (0 : ZMod q)) := by
  simp only [sacrificeTranscriptSim, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]

/-- The opened pair `(ρ, σ)` is uniformly distributed on `ZMod q × ZMod q` for every `(a, b, t)`. -/
theorem eval_sacrificeOpeningGame (q : ℕ) [NeZero q] (a b t : ZMod q) :
    ProbComp.eval (sacrificeOpeningGame q a b t) = PMF.uniformOfFintype (ZMod q × ZMod q) := by
  simp only [sacrificeOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.uniformOfFintype_map_sub_left (G := ZMod q × ZMod q) (t * a, b)

/-- **Perfect public transcript simulation:** for any valid triple `(a, b, c)` (`c = a * b`) and
any fixed challenge `t : ZMod q`, the public transcript `((ρ, σ), τ)` is identically distributed to
the input-independent simulator `sacrificeTranscriptSim q`. -/
theorem eval_sacrificeTranscriptGame_eq_sim {q : ℕ} [NeZero q]
    {a b c : ZMod q} (hc : c = a * b) (t : ZMod q) :
    ProbComp.eval (sacrificeTranscriptGame q a b c t) =
      ProbComp.eval (sacrificeTranscriptSim q) := by
  have htau : ∀ fg : ZMod q × ZMod q, tau t a b c fg.fst fg.snd (fg.fst * fg.snd) = 0 := fun fg =>
    sacrificeTau_eq_zero_of_valid hc rfl t
  simp only [sacrificeTranscriptGame, sacrificeTranscriptSim, bind_pure_comp,
    ProbComp.eval_map, ProbComp.eval_uniform, htau]
  rw [show (fun fg : ZMod q × ZMod q => ((rho t a fg.fst, b - fg.snd), (0 : ZMod q))) =
      (fun rs => (rs, (0 : ZMod q))) ∘ ((t * a, b) - ·) from rfl,
    ← PMF.map_comp, PMF.uniformOfFintype_map_sub_left (G := ZMod q × ZMod q) (t * a, b)]

/-! ### Lifting to `m`-party additive shares and `SPDZ.AuthShare` -/

/-- Party `i`'s local additive share of `τ = t * c - h - σ * f - ρ * g - ρ * σ` from its candidate
`c`-share `candC` and sacrificed `Beaver.TripleShare` `sac`, where party `0` subtracts the public
product term `ρ * σ`. -/
@[expose] def localSacrificeTau {R : Type} [CommRing R] {m : ℕ}
    (i : Fin m) (t ρ σ candC : R) (sac : TripleShare R) : R :=
  t * candC - sac.c - σ * sac.a - ρ * sac.b - (if i.val = 0 then ρ * σ else 0)

/-- Sum of `localSacrificeTau` across all `m` parties (`m > 0`) reconstructs `tau` on the
reconstructed triples. -/
theorem sum_localSacrificeTau_eq {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (t : R) (cand sac : Fin m → TripleShare R) :
    let ρ := ∑ i : Fin m, (t * (cand i).a - (sac i).a)
    let σ := ∑ i : Fin m, ((cand i).b - (sac i).b)
    (∑ i : Fin m, localSacrificeTau i t ρ σ (cand i).c (sac i)) =
      tau t (∑ i : Fin m, (cand i).a) (∑ i : Fin m, (cand i).b) (∑ i : Fin m, (cand i).c)
        (∑ i : Fin m, (sac i).a) (∑ i : Fin m, (sac i).b) (∑ i : Fin m, (sac i).c) := by
  simp only [localSacrificeTau, tau, rho, Fin.val_eq_zero_iff, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- SPDZ authenticated share `⟨τ⟩ = t • ⟨c⟩ - ⟨h⟩ - σ • ⟨f⟩ - ρ • ⟨g⟩ - ρ * σ` given public
opened scalars `ρ, σ : ZMod q`. -/
@[expose] def authSacrificeTau {q m : ℕ} (t ρ σ : ZMod q)
    (sc sf sg sh : AuthShare q m) : AuthShare q m :=
  AuthShare.addConst (-(ρ * σ)) (t • sc - sh - σ • sf - ρ • sg)

/-- Reconstructed secret of `authSacrificeTau` (`m > 0`) equals `tau` on the underlying shared
secrets when `ρ = (t • sa - sf).secret` and `σ = (sb - sg).secret`. -/
theorem secret_authSacrificeTau_eq {q m : ℕ} [NeZero m] (t : ZMod q)
    (sa sb sc sf sg sh : AuthShare q m) :
    let ρ := (t • sa - sf).secret
    let σ := (sb - sg).secret
    (authSacrificeTau t ρ σ sc sf sg sh).secret =
      tau t sa.secret sb.secret sc.secret sf.secret sg.secret sh.secret := by
  simp only [authSacrificeTau, AuthShare.secret_addConst, AuthShare.secret_sub,
    AuthShare.secret_smul, tau, rho]
  ring

/-- `SPDZ.AuthShare.Valid alpha` is preserved by `authSacrificeTau` (`m > 0`) whenever all input
shares satisfy `Valid alpha`. -/
theorem valid_authSacrificeTau {q m : ℕ} [NeZero m] {alpha : ZMod q} (t ρ σ : ZMod q)
    {sc sf sg sh : AuthShare q m}
    (hc : sc.Valid alpha) (hf : sf.Valid alpha) (hg : sg.Valid alpha) (hh : sh.Valid alpha) :
    (authSacrificeTau t ρ σ sc sf sg sh).Valid alpha :=
  AuthShare.Valid.addConst (-(ρ * σ)) ((((hc.smul t).sub hh).sub (hf.smul σ)).sub (hg.smul ρ))

/-- Each party `i`'s value share in `authSacrificeTau` matches `localSacrificeTau` applied to
party `i`'s value shares. -/
theorem valShares_authSacrificeTau_eq_localSacrificeTau {q m : ℕ} (t ρ σ : ZMod q)
    (sc sf sg sh : AuthShare q m) (i : Fin m) :
    (authSacrificeTau t ρ σ sc sf sg sh).valShares i =
      localSacrificeTau i t ρ σ (sc.valShares i)
        ⟨sf.valShares i, sg.valShares i, sh.valShares i⟩ := by
  change (if i.val = 0 then
      ((t * sc.valShares i - sh.valShares i) - σ * sf.valShares i - ρ * sg.valShares i) +
        -(ρ * σ)
    else
      (t * sc.valShares i - sh.valShares i) - σ * sf.valShares i - ρ * sg.valShares i) =
    t * sc.valShares i - sh.valShares i - σ * sf.valShares i - ρ * sg.valShares i -
      (if i.val = 0 then ρ * σ else 0)
  split_ifs <;> ring

end Cslib.Crypto.Protocols.MPC.Sacrifice
