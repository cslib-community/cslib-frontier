/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Prime-modulus LWE good-secret amplification and worst-case search-to-decision

Classical prime-modulus search-to-decision step toward `#1213` (and `#3673`), building on
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient` without claiming the full
quantum GapSVP/SIVP-to-LWE reduction (which stays open in `#1213`).

This module formalizes the two classical prime-modulus components of `[Regev2009]` Section 4:

* **Good-secret fraction and distinguisher amplification (`[Regev2009]` Lemma 4.1, p. 30):**
  * `fixedSecretEnsemble` and `goodSecretSet`: fixed-secret sample ensemble and the set of secrets
    whose per-secret distinguishing gap exceeds a threshold `θ`.
  * `advantage_le_avg_fixedSecret` and `goodSecretFraction_ge_of_advantage`: Markov averaging
    showing that an average-case distinguishing advantage `ε` forces density at least
    `(ε - θ) / (1 - θ)` (and `ε / 2` at `θ = ε / 2`) of good secrets.
  * `amplifyDistinguisherWord`: certified uniform strict-PPT distinguisher comparing empirical
    acceptance counts on `N` disjoint `m`-row input blocks against `N` fresh approximate uniform
    blocks (`ProbComp.sampleModNat`), achieving concrete Hoeffding + TV bounds
    (`amplifyDistinguisherWord_uniform_le`, `amplifyDistinguisherWord_goodSecret_ge`) and
    exponential `2 ^ (-t)` / `1 - 2 ^ (-t)` separation (`amplifyDistinguisherWord_exp_bounds`) on
    every good secret, as well as one-sided sign elimination turning any good-secret fraction into
    average-case advantage (`advantage_amplifyDistinguisherWord_ge_of_goodFraction`).
  * `rerandomizeDistinguisherWord`: certified uniform strict-PPT single-block secret
    re-randomization turning an average-case distinguisher into one with uniform per-secret
    advantage on every fixed secret `s`, which composes with `amplifyDistinguisherWord` to yield
    an all-secret `1 - 2 ^ (-t)` distinguisher (`allSecret_exp_bounds_of_avg_advantage`).
* **Worst-case all-secret search-to-decision (`[Regev2009]` Lemma 4.2, p. 31):**
  * `fixedSecretSearchGame` and `rerandomizeSearchWord`: worst-case fixed-secret search game and
    certified uniform strict-PPT secret re-randomization reducing arbitrary fixed secrets `s` to
    uniform-secret `searchGame` up to `n * (q / 2 ^ width)` TV error
    (`succProbability_fixedSecretSearchGame_rerandomizeSearchWord`).
  * `worstCaseSearchToDecisionWord`: certified uniform strict-PPT worst-case all-secret solver
    composing `rerandomizeSearchWord` with `reduceSearchToDecisionWord`, with concrete Hoeffding +
    TV bounds (`worstCaseSearchToDecisionWord_succ_ge`), overwhelming `1 - 2 ^ (-t)` recovery for
    every `s : Fin n → ZMod q` from either an average-case distinguisher
    (`one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord`) or a good-secret-fraction
    distinguisher (`one_sub_inv_two_pow_le_worstCaseSearchFromGoodFractionWord`), and the
    asymptotic theorems (`exists_worstCaseSolver_of_nonnegl_advantage`,
    `exists_worstCaseSolver_of_nonnegl_goodFraction`,
    `primeDecisionLWE_of_no_overwhelming_worstCaseSearch`).

## Main definitions

* `Cslib.Crypto.PrimeLWE.fixedSecretEnsemble`, `Cslib.Crypto.PrimeLWE.fixedSecretSearchGame`:
  fixed-secret encoded LWE ensemble and search game over `ZMod q`.
* `Cslib.Crypto.PrimeLWE.goodSecretSet`: finite set of secrets achieving per-secret distinguishing
  advantage at least `θ`.
* `Cslib.Crypto.PrimeLWE.rerandomizeRows`: computable residue-matrix secret re-randomization.
* `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord`, `Cslib.Crypto.PrimeLWE.ampDistTrials`,
  `Cslib.Crypto.PrimeLWE.ampDistWidth`: certified PPT distinguisher amplification and schedules.
* `Cslib.Crypto.PrimeLWE.rerandomizeDistinguisherWord`: certified PPT secret-rerandomized
  distinguisher.
* `Cslib.Crypto.PrimeLWE.rerandomizeSearchWord`: certified PPT worst-case-to-average-case search
  self-reduction.
* `Cslib.Crypto.PrimeLWE.worstCaseSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.worstCaseSearchTrials`: certified PPT worst-case all-secret
  search-to-decision solver and trial schedule (reusing `searchAmpWidth` for bit width).

## Main results

* `Cslib.Crypto.PrimeLWE.goodSecretFraction_ge_of_advantage`: Markov good-secret density lower
  bound from average-case distinguishing advantage (`[Regev2009]` Lemma 4.1 averaging step).
* `Cslib.Crypto.PrimeLWE.isPPT_amplifyDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_uniform_le`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_goodSecret_ge`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_exp_bounds`,
  `Cslib.Crypto.PrimeLWE.advantage_amplifyDistinguisherWord_ge_of_goodFraction`: concrete and
  exponential amplification bounds (`[Regev2009]` Lemma 4.1).
* `Cslib.Crypto.PrimeLWE.isPPT_rerandomizeDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.allSecret_exp_bounds_of_avg_advantage`: all-secret exponential
  distinguishing from average-case advantage via secret re-randomization.
* `Cslib.Crypto.PrimeLWE.isPPT_rerandomizeSearchWord`,
  `Cslib.Crypto.PrimeLWE.succProbability_fixedSecretSearchGame_rerandomizeSearchWord`: certified
  worst-case-to-average-case search self-reduction for arbitrary fixed secrets.
* `Cslib.Crypto.PrimeLWE.isPPT_worstCaseSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.worstCaseSearchToDecisionWord_succ_ge`,
  `Cslib.Crypto.PrimeLWE.one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.one_sub_inv_two_pow_le_worstCaseSearchFromGoodFractionWord`: concrete
  all-secret `1 - 2 ^ (-t)` search-to-decision bounds (`[Regev2009]` Lemma 4.2).
* `Cslib.Crypto.PrimeLWE.exists_worstCaseSolver_of_nonnegl_advantage`,
  `Cslib.Crypto.PrimeLWE.exists_worstCaseSolver_of_nonnegl_goodFraction`,
  `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_no_overwhelming_worstCaseSearch`: asymptotic
  worst-case all-secret search-to-decision reductions and `PrimeDecisionLWE` contrapositive.

## Source-to-Lean mapping and deviations

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 2 (p. 15),
  Lemma 4.1 (p. 30), and Lemma 4.2 (p. 31). Framed as a classical prime-modulus step toward `#1213`
  (no `CslibFrontierResults/` registration is claimed; the quantum GapSVP/SIVP reduction remains
  open in `#1213`):
  1. **Discrete `ZMod q` noise vs. torus `𝕋`:** Samples live in `Matrix (Fin m) (Fin (n + 1))
     (ZMod q)` with arbitrary discrete `noise : PMF (ZMod q)` encoded via `encMatrix`, rather than
     discretized torus samples `A_{s,χ}` over `ℤ_p × 𝕋`.
  2. **Fixed sample schedules vs. sample oracle:** Each distinguisher or solver receives an explicit
     batch of `m κ` (or `M κ`) encoded samples instead of querying a sample oracle adaptively;
     asymptotic statements quantify over unary polynomial-time sample schedules `M` and failure
     exponents `t` (specializing to `t = n` for Regev's `1 - 2 ^ (-n)`).
  3. **Prime modulus schedule:** Requires `Fact (Nat.Prime (q κ))` and unary polynomial-time
     computability of `n, m, q` (in particular covering prime `q ≤ poly(n)` without fixing
     `n κ = κ`).
  4. **Approximate modular sampling:** Uniform draws over `ZMod q` inside the certified PPT
     reductions use `ProbComp.sampleModNat width q` with explicit total-variation error budgets
     absorbed into the `2 ^ (-t)` failure bounds.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability Turing.MultiTapeTM Filter LWE
open scoped ENNReal NNReal _root_.Matrix

/-! ### Fixed-secret LWE ensembles, search games, and Markov good-secret averaging -/

/-- The encoded prime-modulus LWE sample distribution for a fixed secret `s`. -/
@[expose]
noncomputable def fixedSecretEnsemble (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (s : Fin n → ZMod q) : PMF (List Bool) :=
  (sampleLaw n m q noise s).map (encMatrix m (n + 1) q)

/-- The prime-modulus search LWE game for a fixed secret `s`: draw `m` LWE samples under `s` and
check whether `solver` outputs `encZModVec n q s`. -/
@[expose]
noncomputable def fixedSecretSearchGame (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (s : Fin n → ZMod q) (solver : List Bool → ProbComp (List Bool)) : Game := do
  let P ← sampleLaw n m q noise s
  let guessWord ← ProbComp.eval (solver (encMatrix m (n + 1) q P))
  return guessWord = encZModVec n q s

/-- Averaging `fixedSecretEnsemble` over a uniform secret recovers `realEnsemble`. -/
theorem realEnsemble_eq_bind_fixedSecretEnsemble (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) :
    realEnsemble n m q noise κ =
      (PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s =>
        fixedSecretEnsemble (n κ) (m κ) (q κ) (noise κ) s := by
  simp only [realEnsemble, fixedSecretEnsemble, publicMatrixLaw, sampleLaw,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]

/-- Averaging `fixedSecretSearchGame` over a uniform secret recovers `searchGame`. -/
theorem searchGame_eq_bind_fixedSecretSearchGame (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (solver : List Bool → ProbComp (List Bool)) :
    searchGame n m q noise solver =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        fixedSecretSearchGame n m q noise s solver := by
  simp only [searchGame, fixedSecretSearchGame, sampleLaw, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

open Classical in
/-- Finite set of secrets `s : Fin n → ZMod q` on which `D` distinguishes `fixedSecretEnsemble`
from `uniformEnsemble` with advantage at least `θ`. -/
@[expose]
noncomputable def goodSecretSet (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (D : List Bool → ProbComp Bool) (θ : ℝ) : Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun s =>
    θ ≤ (Game.advantage
      (distinguishingGame (fixedSecretEnsemble n m q noise s) D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) : ℝ)

private theorem card_secret_eq (n q : ℕ) [Fact (Nat.Prime q)] :
    Fintype.card (Fin n → ZMod q) = q ^ n := by
  simp [ZMod.card]

/-- Average-case distinguishing advantage is bounded by the uniform average of per-secret
distinguishing advantages over `Fin n → ZMod q`. -/
theorem advantage_le_avg_fixedSecret (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (D : List Bool → ProbComp Bool) :
    (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) : ℝ) ≤
      (∑ s : Fin n → ZMod q, (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s) D)
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) : ℝ)) /
        ((q : ℝ) ^ n) := by
  have hreal : distinguishingGame
      (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0) D =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        distinguishingGame (fixedSecretEnsemble n m q noise s) D := by
    rw [distinguishingGame_eq_bind,
      realEnsemble_eq_bind_fixedSecretEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0, PMF.monad_bind_eq_bind, PMF.bind_bind]
    rfl
  have hunif : distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun _ =>
        distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D :=
    (PMF.bind_const _ _).symm
  have hle_enn := Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun s => distinguishingGame (fixedSecretEnsemble n m q noise s) D)
    (fun _ => distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D)
  rw [← hreal, ← hunif] at hle_enn
  have hne : (∑' s : Fin n → ZMod q, PMF.uniformOfFintype (Fin n → ZMod q) s *
      (Game.advantage (distinguishingGame (fixedSecretEnsemble n m q noise s) D)
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) :
        ℝ≥0∞)) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun s _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top
  have hreal_le := ENNReal.toReal_mono hne hle_enn
  rw [ENNReal.coe_toReal, tsum_fintype, ENNReal.toReal_sum fun s _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top] at hreal_le
  refine hreal_le.trans_eq ?_
  simp only [PMF.uniformOfFintype_apply, card_secret_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.coe_toReal, Nat.cast_pow, ENNReal.toReal_pow, ← Finset.mul_sum,
    div_eq_inv_mul]

/-- Markov good-secret averaging (`[Regev2009]` Lemma 4.1 averaging step): if the average-case
distinguishing advantage is at least `ε` and `θ < 1`, then at least a `(ε - θ) / (1 - θ)` fraction
of secrets `s : Fin n → ZMod q` have per-secret distinguishing advantage at least `θ`. -/
theorem goodSecretFraction_ge_of_advantage {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (D : List Bool → ProbComp Bool) {ε θ : ℝ} (hθ : θ < 1)
    (hadv : ε ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) : ℝ)) :
    (ε - θ) / (1 - θ) ≤
      ((goodSecretSet n m q noise D θ).card : ℝ) / ((q : ℝ) ^ n) := by
  classical
  let adv (s : Fin n → ZMod q) : ℝ :=
    Game.advantage (distinguishingGame (fixedSecretEnsemble n m q noise s) D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D)
  let G := goodSecretSet n m q noise D θ
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
    positivity
  have hsum_ge : ε * (q : ℝ) ^ n ≤ ∑ s : Fin n → ZMod q, adv s :=
    (le_div_iff₀ hqn_pos).mp (hadv.trans (advantage_le_avg_fixedSecret n m q noise D))
  have hadv_le_one (s : Fin n → ZMod q) : adv s ≤ 1 := by
    have h1 := Game.advantage_le_one (distinguishingGame (fixedSecretEnsemble n m q noise s) D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D)
    exact_mod_cast h1
  have hsplit : ∑ s : Fin n → ZMod q, adv s = (∑ s ∈ G, adv s) + ∑ s ∈ Gᶜ, adv s :=
    (Finset.sum_add_sum_compl G adv).symm
  have hG : ∑ s ∈ G, adv s ≤ (G.card : ℝ) := by
    calc ∑ s ∈ G, adv s ≤ ∑ _s ∈ G, (1 : ℝ) := Finset.sum_le_sum fun s _ => hadv_le_one s
      _ = (G.card : ℝ) := by simp
  have hGc : ∑ s ∈ Gᶜ, adv s ≤ ((Gᶜ.card : ℝ)) * θ := by
    calc ∑ s ∈ Gᶜ, adv s ≤ ∑ _s ∈ Gᶜ, θ := Finset.sum_le_sum fun s hs => by
          simp only [Finset.mem_compl, G, goodSecretSet, Finset.mem_filter, Finset.mem_univ,
            true_and, not_le] at hs
          exact hs.le
      _ = (Gᶜ.card : ℝ) * θ := by simp
  have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (q : ℝ) ^ n := by
    have hc : G.card + Gᶜ.card = q ^ n := by
      rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hc
  have hcomb : (ε - θ) * (q : ℝ) ^ n ≤ (G.card : ℝ) * (1 - θ) := by nlinarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  rw [div_le_div_iff₀ h1θ hqn_pos]
  linarith

/-- Symmetric `ε / 2` specialization of `goodSecretFraction_ge_of_advantage`: whenever
`0 ≤ ε ≤ 1` and the average-case advantage is at least `ε`, at least an `ε / 2` fraction of
secrets have per-secret advantage at least `ε / 2`. -/
theorem half_le_goodSecretFraction_of_advantage {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (D : List Bool → ProbComp Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hadv : ε ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        D)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) D) : ℝ)) :
    ε / 2 ≤ ((goodSecretSet n m q noise D (ε / 2)).card : ℝ) / ((q : ℝ) ^ n) := by
  have h := goodSecretFraction_ge_of_advantage noise D (θ := ε / 2) (by linarith) hadv
  have hle : ε / 2 ≤ (ε - ε / 2) / (1 - ε / 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact hle.trans h

/-! ### Computable row re-randomization and vector subtraction -/

/-- Computably re-randomize the secret of an `m`-row matrix `[b | A]` by `s'` modulo `q`,
mapping each row `[b_i | a_i]` to `[(b_i + a_i ⬝ᵥ s') % q | a_i % q]`. -/
@[expose]
def rerandomizeRows (n m q : ℕ) (rows : List (List ℕ)) (s' : List ℕ) : List (List ℕ) :=
  (List.range m).map fun i =>
    let row := rows.getD i []
    let dot := ((List.range n).map fun c => row.getD (c + 1) 0 * s'.getD c 0).sum
    let b' := (row.getD 0 0 + dot) % q
    let a' := (List.range n).map fun c => row.getD (c + 1) 0 % q
    b' :: a'

/-- Absolute difference between two natural counts. -/
private def natAbsDiff (a b : ℕ) : ℕ :=
  if a < b then b - a else a - b

private theorem natAbsDiff_cast (a b : ℕ) : (natAbsDiff a b : ℝ) = |(a : ℝ) - b| := by
  unfold natAbsDiff
  split_ifs with h
  · rw [Nat.cast_sub h.le, abs_of_nonpos (by exact_mod_cast (by omega : (a : ℤ) - b ≤ 0))]
    ring
  · rw [Nat.cast_sub (not_lt.mp h), abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ (a : ℤ) - b))]

/-- Decode a framed binary vector word into canonical residues modulo `q`. -/
private def decodeVecModNat (q : ℕ) (word : List Bool) : List ℕ :=
  (frames word).map fun w => (decodeIntBin w % (q : ℤ)).toNat

/-- Subtract `s'` coordinatewise from `guess` modulo `q` over length `n`. -/
private def subVecModNat (n q : ℕ) (guess s' : List ℕ) : List ℕ :=
  (List.range n).map fun j => (guess.getD j 0 + (q - s'.getD j 0 % q)) % q

private theorem encodeNatRows_ofFn_eq_encMatrix {m cols q : ℕ} [Fact (Nat.Prime q)]
    (M : Matrix (Fin m) (Fin cols) (ZMod q)) :
    encodeNatRows (List.ofFn fun i : Fin m => List.ofFn fun c : Fin cols => (M i c).val) =
      encMatrix m cols q M := by
  dsimp only [encodeNatRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_eq_encList_bits_map (enc := encList (encZMod q)),
    encList_eq_encList_bits_map (enc := encList encIntBin)]
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn]
  rw [encList_eq_encList_bits_map (enc := encZMod q),
    encList_eq_encList_bits_map (enc := encIntBin)]
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  simp only [List.getElem_ofFn, encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val]
  rfl

private theorem encodeNatRows_rerandomizeRows {n m q : ℕ} [Fact (Nat.Prime q)]
    (M : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (s' : Fin n → ZMod q) :
    encodeNatRows (rerandomizeRows n m q
        (List.ofFn fun i => List.ofFn fun c => (M i c).val)
        (List.ofFn fun c => (s' c).val)) =
      encMatrix m (n + 1) q (rerandomizeSecret M s') := by
  rw [← encodeNatRows_ofFn_eq_encMatrix]
  congr 1
  dsimp only [rerandomizeRows]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.ofFn_succ]
  have hdot :
      ((((List.range n).map fun c =>
        ((List.ofFn fun r : Fin m => List.ofFn fun c : Fin (n + 1) => (M r c).val).getD i
          []).getD (c + 1) 0 *
          (List.ofFn fun c => (s' c).val).getD c 0).sum : ℕ) : ZMod q) =
        Matrix.mulVec (fun (r : Fin m) (c : Fin n) => M r c.succ) s' ⟨i, him⟩ := by
    rw [List.sum_map_range]
    simp only [Nat.cast_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
      dite_eq_left (by omega : c.val + 1 < n + 1), List.getD_ofFn_eq_dite, dite_eq_left c.isLt]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    rfl
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  rcases c with _ | c
  · simp only [List.getElem_cons_zero, rerandomizeSecret, Fin.cons_zero]
    rw [← ZMod.val_natCast (n := q)]
    refine congrArg ZMod.val ?_
    rw [Nat.cast_add, hdot, List.getD_ofFn_eq_dite, dite_eq_left him,
      List.getD_ofFn_eq_dite, dite_eq_left (Nat.succ_pos n)]
    simp only [ZMod.natCast_zmod_val]
    rfl
  · have hcn : c < n := by simpa using hc₁
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      rerandomizeSecret, Fin.cons_succ]
    rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
      dite_eq_left (by omega : c + 1 < n + 1), ← ZMod.val_natCast (n := q)]
    refine congrArg ZMod.val ?_
    simp only [ZMod.natCast_zmod_val]
    rfl

private theorem decodeVecModNat_encZModVec {n q : ℕ} [Fact (Nat.Prime q)]
    (v : Fin n → ZMod q) :
    decodeVecModNat q (encZModVec n q v) = List.ofFn fun j => (v j).val := by
  dsimp only [decodeVecModNat, encZModVec, Function.Embedding.coeFn_mk]
  rw [frames_encList, List.map_ofFn]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hjn : j < n := by simpa using hj₂
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_def]
  dsimp only [encZMod, Function.Embedding.coeFn_mk]
  rw [decodeIntBin_encIntBin, ZMod.cast_eq_val]
  norm_cast
  exact Nat.mod_eq_of_lt (ZMod.val_lt (v ⟨j, hjn⟩))

private theorem subVecModNat_recover {n q : ℕ} [Fact (Nat.Prime q)]
    (s s' : Fin n → ZMod q) :
    encList encIntBin ((subVecModNat n q
        (decodeVecModNat q (encZModVec n q (s + s')))
        (List.ofFn fun j => (s' j).val)).map Int.ofNat) =
      encZModVec n q s := by
  have hq : 0 < q := Nat.Prime.pos Fact.out
  rw [decodeVecModNat_encZModVec]
  dsimp only [encZModVec, Function.Embedding.coeFn_mk, subVecModNat]
  rw [encList_eq_encList_bits_map (enc := encZMod q),
    encList_eq_encList_bits_map (enc := encIntBin), List.map_map, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hjn : j < n := by simpa using hj₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def,
    encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val]
  congr 2
  rw [List.getD_ofFn_eq_dite, dite_eq_left hjn, List.getD_ofFn_eq_dite, dite_eq_left hjn]
  rw [← ZMod.val_natCast (n := q)]
  refine congrArg ZMod.val ?_
  have hlt : (s' ⟨j, hjn⟩).val % q < q := Nat.mod_lt _ hq
  rw [Nat.cast_add, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub,
    Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    Pi.add_apply, add_neg_cancel_right]

private def rerandomizeMatrixEquiv {n m q : ℕ} (s' : Fin n → ZMod q) :
    Matrix (Fin m) (Fin (n + 1)) (ZMod q) ≃ Matrix (Fin m) (Fin (n + 1)) (ZMod q) where
  toFun P := rerandomizeSecret P s'
  invFun P := rerandomizeSecret P (-s')
  left_inv P := by
    funext i c
    refine Fin.cases ?_ (fun c => ?_) c
    · simp only [rerandomizeSecret, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec, dotProduct,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      ring
    · simp only [rerandomizeSecret, Fin.cons_succ]
  right_inv P := by
    funext i c
    refine Fin.cases ?_ (fun c => ?_) c
    · simp only [rerandomizeSecret, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec, dotProduct,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      ring
    · simp only [rerandomizeSecret, Fin.cons_succ]

/-! ### Exact uniform residue sampler and shared arithmetic helpers -/

private noncomputable def uniformModNatWC (q : ℕ) [NeZero q] : ProbComp ℕ :=
  ZMod.val <$> ProbComp.uniform (ZMod q)

private theorem closeTo_uniformModNatWC_sampleModNat (width q : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (uniformModNatWC q)) (ProbComp.eval (ProbComp.sampleModNat width q))
      ((q : ℝ≥0∞) / 2 ^ width) := by
  have h := (closeTo_uniform_sampleModNat width q).map ZMod.val
  have hleft :
      (PMF.uniformOfFintype (ZMod q)).map ZMod.val = ProbComp.eval (uniformModNatWC q) := by
    simp [uniformModNatWC, ProbComp.eval_map, ProbComp.eval_uniform]
  have hright : ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
      ZMod.val = ProbComp.eval (ProbComp.sampleModNat width q) := by
    rw [PMF.map_comp, ProbComp.eval_sampleModNat]
    simp only [PMF.map_comp, Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos q))]
  simpa only [hleft, hright] using h

private theorem eval_replicate_uniformModNatWC (k q : ℕ) [NeZero q] :
    ProbComp.eval (OracleComp.replicate k (uniformModNatWC q)) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
  ProbComp.eval_replicate_of_uniform k (uniformModNatWC q) ZMod.val
    (by simp [uniformModNatWC, ProbComp.eval_map, ProbComp.eval_uniform])

private theorem two_pow_le_exp (t : ℕ) : ((2 : ℝ) ^ t) ≤ Real.exp t := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) h2 t
    _ = Real.exp t := by rw [← Real.exp_natCast_mul, mul_one]

private theorem exp_neg_le_inv_two_pow (t : ℕ) : Real.exp (-(t : ℝ)) ≤ ((2 : ℝ) ^ t)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (two_pow_le_exp t)

private theorem nat_mul_div_two_pow_le (k q pad : ℕ) :
    (k : ℝ) * ((q : ℝ) / 2 ^ (q + k + pad)) ≤ ((2 : ℝ) ^ pad)⁻¹ := by
  have hprod : (k * q : ℕ) ≤ 2 ^ (q + k) := by
    calc k * q ≤ 2 ^ k * 2 ^ q := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (q + k) := by rw [← Nat.pow_add, add_comm]
  have hden : (k : ℝ) * q ≤ (2 : ℝ) ^ (q + k) := by exact_mod_cast hprod
  rw [mul_div_assoc', div_le_iff₀ (by positivity), pow_add]
  calc (k : ℝ) * q ≤ (2 : ℝ) ^ (q + k) := hden
    _ = ((2 : ℝ) ^ pad)⁻¹ * ((2 : ℝ) ^ (q + k) * (2 : ℝ) ^ pad) := by field_simp

private theorem nat_prod_div_two_pow_le (A B q t pad : ℕ) :
    ((A * B : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (q + A + B + t + pad)) ≤
      ((2 : ℝ) ^ (t + pad))⁻¹ := by
  have hprod : (A * B * q : ℕ) ≤ 2 ^ (q + A + B) := by
    calc A * B * q ≤ 2 ^ A * 2 ^ B * 2 ^ q :=
          Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
            Nat.lt_two_pow_self.le
      _ = 2 ^ (q + A + B) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show A + B + q = q + A + B by omega]
  have hden : (A * B * q : ℝ) ≤ (2 : ℝ) ^ (q + A + B) := by exact_mod_cast hprod
  have hpow : (2 : ℝ) ^ (q + A + B + t + pad) = (2 : ℝ) ^ (q + A + B) * (2 : ℝ) ^ (t + pad) := by
    rw [show q + A + B + t + pad = (q + A + B) + (t + pad) by omega, pow_add]
  rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity), hpow]
  calc ((A : ℝ) * B) * q ≤ (2 : ℝ) ^ (q + A + B) := by simpa [mul_assoc] using hden
    _ = ((2 : ℝ) ^ (t + pad))⁻¹ * ((2 : ℝ) ^ (q + A + B) * (2 : ℝ) ^ (t + pad)) := by
        field_simp

private theorem closeTo_succProb_abs_sub_le {g₁ g₂ : Game} {k q width : ℕ}
    (hc : CloseTo g₁ g₂ ((k : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width))) :
    |(Game.succProbability g₁ : ℝ) - Game.succProbability g₂| ≤
      (k : ℝ) * ((q : ℝ) / 2 ^ width) := by
  let ε : ℝ := (k : ℝ) * ((q : ℝ) / 2 ^ width)
  have hε : 0 ≤ ε := by positivity
  have hENN : ((k : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) = ENNReal.ofReal ε := by
    dsimp only [ε]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    simp [ENNReal.ofReal_pow]
  rw [hENN] at hc
  have hdiff := hc.abs_toReal_sub_le hε {true}
  rwa [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability, ← Game.coe_succProbability] at hdiff

private theorem closeTo_distinguishingGame_abs_sub_le (dist : PMF (List Bool))
    (D₁ D₂ : List Bool → ProbComp Bool) {k q width : ℕ}
    (hc : ∀ w, CloseTo (ProbComp.eval (D₁ w)) (ProbComp.eval (D₂ w))
      ((k : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width))) :
    |(Game.succProbability (distinguishingGame dist D₁) : ℝ) -
      Game.succProbability (distinguishingGame dist D₂)| ≤
      (k : ℝ) * ((q : ℝ) / 2 ^ width) :=
  closeTo_succProb_abs_sub_le (by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    exact CloseTo.bind_right _ fun w _ => hc w)

private theorem exists_poly_upper_pos {p : ℕ → ℕ}
    (hp : PolynomiallyBounded p) (hpos : ∀ κ, 0 < p κ) :
    ∃ c d : ℕ, 0 < c ∧ ∀ κ, p κ ≤ c * (κ + 1) ^ d := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  refine ⟨c, d, ?_, hcd⟩
  have h0 := hcd 0
  have hp0 := hpos 0
  simp only [zero_add, one_pow, mul_one] at h0
  omega

private theorem inv_two_mul_le_goodFrac_amp {C_frac : ℕ} (hCf : 0 < C_frac) :
    ((2 * C_frac : ℕ) : ℝ)⁻¹ ≤
      (C_frac : ℝ)⁻¹ * (1 - ((2 : ℝ) ^ (C_frac + 2))⁻¹) - ((2 : ℝ) ^ (C_frac + 2))⁻¹ := by
  have hCf_pos : (0 : ℝ) < C_frac := Nat.cast_pos.mpr hCf
  have hCf_one : (1 : ℝ) ≤ C_frac := by exact_mod_cast hCf
  have hpow : 4 * (C_frac : ℝ) ≤ (2 : ℝ) ^ (C_frac + 2) := by
    have hlt : C_frac ≤ 2 ^ C_frac := Nat.lt_two_pow_self.le
    have h1 : 4 * C_frac ≤ 2 ^ (C_frac + 2) := by
      rw [pow_add]
      norm_num
      omega
    exact_mod_cast h1
  have hinv : ((2 : ℝ) ^ (C_frac + 2))⁻¹ ≤ (4 * (C_frac : ℝ))⁻¹ := inv_anti₀ (by positivity) hpow
  have hmul : (C_frac : ℝ)⁻¹ * ((2 : ℝ) ^ (C_frac + 2))⁻¹ ≤ (4 * (C_frac : ℝ))⁻¹ := by
    calc (C_frac : ℝ)⁻¹ * ((2 : ℝ) ^ (C_frac + 2))⁻¹
        ≤ 1 * ((2 : ℝ) ^ (C_frac + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hCf_one) (by positivity)
      _ = ((2 : ℝ) ^ (C_frac + 2))⁻¹ := one_mul _
      _ ≤ (4 * (C_frac : ℝ))⁻¹ := hinv
  have halg : ((2 * C_frac : ℕ) : ℝ)⁻¹ =
      (C_frac : ℝ)⁻¹ - (4 * (C_frac : ℝ))⁻¹ - (4 * (C_frac : ℝ))⁻¹ := by
    push_cast
    field_simp
    ring
  linarith

/-! ### Regev Lemma 4.1: Certified PPT distinguisher amplification -/

private noncomputable def unifTrialAmpWord (κ m n q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

private noncomputable def unifTrialAmpExact (κ m n q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (uniformModNatWC q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

/-- Certified uniform strict-PPT amplified distinguisher (`[Regev2009]` Lemma 4.1):
given `N * m` encoded rows split into `N` disjoint `m`-row blocks, counts how many blocks
`adversary κ` accepts (`cIn`), draws `N` independent approximate uniform `m`-row blocks via
`ProbComp.sampleModNat width q` to obtain `cU`, and accepts iff `N ≤ 2 * C * |cIn - cU|`. -/
noncomputable def amplifyDistinguisherWord (κ n m q N width C : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let res ← (List.range N).mapM fun t =>
    adversary κ (encodeNatRows ((rows.drop (t * m)).take m))
  let cU ← OracleComp.countTrue N (unifTrialAmpWord κ m n q width adversary)
  return decide (N ≤ 2 * C * natAbsDiff (res.count true) cU)

private noncomputable def amplifyDistinguisherExact (κ n m q N C : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let res ← (List.range N).mapM fun t =>
    adversary κ (encodeNatRows ((rows.drop (t * m)).take m))
  let cU ← OracleComp.countTrue N (unifTrialAmpExact κ m n q adversary)
  return decide (N ≤ 2 * C * natAbsDiff (res.count true) cU)

/-- Canonical trial count `8 * C ^ 2 * (t + 3)` amplifying per-secret distinguishing advantage at
least `C⁻¹` to Hoeffding error at most `(1 / 2) * 2 ^ (-t)`. -/
@[expose]
def ampDistTrials (C t : ℕ) : ℕ :=
  8 * C ^ 2 * (t + 3)

/-- Canonical sampling bit width `q + N + m * (n + 1) + t + 2` keeping approximate-sampling TV
error in `amplifyDistinguisherWord` at most `(1 / 4) * 2 ^ (-t)`. -/
@[expose]
def ampDistWidth (n m q N t : ℕ) : ℕ :=
  q + N + m * (n + 1) + t + 2

/-- Uniform strict PPT certificate for `amplifyDistinguisherWord` over arbitrary unary
polynomial-time parameter schedules. -/
@[program_certificate]
theorem isPPTOn_amplifyDistinguisherWord {α : Type} {input : α ↪ List Bool}
    {κ n m q N width C : α → ℕ} {word : α → List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      amplifyDistinguisherWord (κ a) (n a) (m a) (q a) (N a) (width a) (C a) adversary
        (word a) := by
  have _ : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ : IsPPTOn input (encList encBool) fun a =>
      (List.range (N a)).mapM fun t =>
        adversary (κ a) (encodeNatRows (((decodeZModRows (q a) (word a)).drop (t * m a)).take
          (m a))) :=
    IsPPTOn.mapMWith (element := encUnary) (output := encBool) (by realize_ppt) (by realize_ppt)
  realize_ppt [amplifyDistinguisherWord, unifTrialAmpWord, unflattenRows, natAbsDiff]

/-- `amplifyDistinguisherWord` is uniformly strict PPT whenever its parameter schedules are
computable in unary polynomial time and `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_amplifyDistinguisherWord {n m q N width C : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool fun κ word =>
      amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N κ) (width κ) (C κ) adversary word :=
  isPPTOn_amplifyDistinguisherWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hadversary

private theorem closeTo_amplifyDistinguisherExact_word (κ n m q N width C : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) :
    CloseTo (ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary word))
      (ProbComp.eval (amplifyDistinguisherWord κ n m q N width C adversary word))
      (((N * (m * (n + 1)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold amplifyDistinguisherExact amplifyDistinguisherWord
  have htrial : CloseTo (ProbComp.eval (unifTrialAmpExact κ m n q adversary))
      (ProbComp.eval (unifTrialAmpWord κ m n q width adversary))
      ((m * (n + 1) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simpa only [unifTrialAmpExact, unifTrialAmpWord, ProbComp.eval_bind] using
      ((closeTo_uniformModNatWC_sampleModNat width q).eval_replicate (m * (n + 1))).bind_left _
  have hcU : CloseTo
      (ProbComp.eval (OracleComp.countTrue N (unifTrialAmpExact κ m n q adversary)))
      (ProbComp.eval (OracleComp.countTrue N (unifTrialAmpWord κ m n q width adversary)))
      (((N * (m * (n + 1)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    unfold OracleComp.countTrue
    simp only [ProbComp.eval_map]
    refine ((htrial.eval_replicate N).map _).mono ?_
    push_cast
    ring_nf
    rfl
  simp only [ProbComp.eval_bind]
  exact CloseTo.bind_right _ fun res _ => hcU.bind_left _

private theorem eval_unifTrialAmpExact (κ m n q : ℕ) [Fact (Nat.Prime q)]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    ProbComp.eval (unifTrialAmpExact κ m n q adversary) =
      uniformLaw (fun M => adversary κ (encMatrix m (n + 1) q M)) := by
  unfold unifTrialAmpExact uniformLaw
  rw [ProbComp.eval_bind, eval_replicate_uniformModNatWC]
  let e : (Fin (m * (n + 1)) → ZMod q) ≃ Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
    { toFun := fun flat i c => flat ⟨i.val * (n + 1) + c.val, by nlinarith [i.isLt, c.isLt]⟩
      invFun := fun M idx =>
        have hlt : idx.val / (n + 1) < m := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm (n + 1) m]
          exact idx.isLt)
        M ⟨idx.val / (n + 1), hlt⟩ ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun flat => funext fun idx => by
        simp only [Nat.div_add_mod' idx.val (n + 1), Fin.eta]
      right_inv := fun M => by
        ext i c
        simp [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt c.isLt, Nat.mod_eq_of_lt c.isLt] }
  relabel_uniform e with flat
  refine congrArg (fun w => ProbComp.eval (adversary κ w)) ?_
  have hunf : unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val) =
      List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) => (e flat i c).val := by
    dsimp only [unflattenRows, e, Equiv.coe_fn_mk]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have him : i < m := by simpa using hi₂
    have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) := by nlinarith [him]
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega) fun c hc₁ hc₂ => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl
  rw [hunf, encodeNatRows_ofFn_eq_encMatrix]

private theorem slice_block_decodeZModRows {n m q N : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) (t : Fin N) :
    encodeNatRows (((decodeZModRows q (encMatrix (N * m) (n + 1) q P)).drop (t.val * m)).take m) =
      encMatrix m (n + 1) q (fun i c => P (finProdFinEquiv (t, i)) c) := by
  rw [decodeZModRows_encMatrix,
    ← encodeNatRows_ofFn_eq_encMatrix (M := fun i c => P (finProdFinEquiv (t, i)) c)]
  congr 1
  have hle : t.val * m + m ≤ N * m := by nlinarith [t.isLt]
  refine List.ext_getElem (by
    simp
    omega) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  simp only [List.getElem_ofFn]
  exact congrArg (fun k => (P k ⟨c, by simpa using hc₁⟩).val)
    (Fin.ext (by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring))

private theorem eval_amplifyDistinguisherExact_pi {n m q N C : ℕ} [Fact (Nat.Prime q)] (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (rowμ : PMF (Fin (n + 1) → ZMod q)) :
    ((PMF.pi fun _ : Fin (N * m) => rowμ).bind fun P =>
      ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
        (encMatrix (N * m) (n + 1) q P))) =
      (PMF.pi fun _ : Fin N => (PMF.pi fun _ : Fin m => rowμ).bind fun B =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q B))).bind fun xIn =>
      (PMF.pi fun _ : Fin N =>
        uniformLaw fun B => adversary κ (encMatrix m (n + 1) q B)).bind fun xU =>
          PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU))) := by
  let D := fun B : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q B)
  have hblock (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) :
      ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
        (encMatrix (N * m) (n + 1) q P)) =
        (PMF.pi fun t : Fin N =>
          ProbComp.eval (D (fun i c => P (finProdFinEquiv (t, i)) c))).bind fun xIn =>
        (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
          PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU))) := by
    unfold amplifyDistinguisherExact
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi, PMF.bind_map]
    have hpi_eq : (PMF.pi fun t : Fin N =>
        ProbComp.eval (adversary κ (encodeNatRows
          (((decodeZModRows q (encMatrix (N * m) (n + 1) q P)).drop (t.val * m)).take m)))) =
        PMF.pi fun t : Fin N =>
          ProbComp.eval (D (fun i c => P (finProdFinEquiv (t, i)) c)) := by
      congr 1
      funext t
      exact congrArg (fun w => ProbComp.eval (adversary κ w)) (slice_block_decodeZModRows P t)
    rw [hpi_eq]
    refine congrArg _ (funext fun xIn => ?_)
    change (ProbComp.eval (OracleComp.countTrue N (unifTrialAmpExact κ m n q adversary))).bind
        (fun cU => PMF.pure (decide (N ≤ 2 * C * natAbsDiff ((List.ofFn xIn).count true) cU))) = _
    have hsum (x : Fin N → Bool) : (∑ i : Fin N, (x i).toNat) = trueCount x := by
      unfold trueCount
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
    have hcnt : (List.ofFn xIn).count true = trueCount xIn := by
      simpa only [BitString.weight_eq_sum_toNat, hsum] using
        (BitString.count_true_ofFn xIn).trans (BitString.weight_eq_sum_toNat xIn)
    rw [ProbComp.eval_countTrue, eval_unifTrialAmpExact, PMF.bind_map, hcnt]
    simp_rw [hsum]
    rfl
  calc (PMF.pi fun _ : Fin (N * m) => rowμ).bind (fun P =>
          ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
            (encMatrix (N * m) (n + 1) q P)))
      = ((PMF.pi fun _ : Fin (N * m) => rowμ).map
          (fun P t i => P (finProdFinEquiv (t, i)))).bind (fun Bs =>
          (PMF.pi fun t : Fin N => ProbComp.eval (D (Bs t))).bind fun xIn =>
          (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
            PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU)))) := by
        rw [PMF.bind_map]
        exact congrArg _ (funext hblock)
    _ = ((PMF.pi fun _ : Fin N => PMF.pi fun _ : Fin m => rowμ).bind fun Bs =>
          PMF.pi fun t : Fin N => ProbComp.eval (D (Bs t))).bind fun xIn =>
          (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
            PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU))) := by
        rw [Probability.PMF.pi_map_finProdFinEquiv, PMF.bind_bind]
    _ = _ := by
        have hkb : ((PMF.pi fun _ : Fin N => PMF.pi fun _ : Fin m => rowμ).bind fun Bs =>
            PMF.pi fun t : Fin N => ProbComp.eval (D (Bs t))) =
            PMF.pi fun _ : Fin N => (PMF.pi fun _ : Fin m => rowμ).bind fun B =>
              ProbComp.eval (D B) :=
          (Probability.PMF.pi_bind (fun _ : Fin N => PMF.pi fun _ : Fin m => rowμ)
            (fun _ B => ProbComp.eval (D B))).symm
        rw [hkb]

private theorem two_sample_hoeffding_far {N C : ℕ} (hC : 0 < C) (μ₁ μ₂ : PMF Bool) :
    ((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ =>
        PMF.pure (decide ((N : ℝ) / (4 * C) ≤ |(trueCount x₁ : ℝ) - N * (μ₁ true).toReal| ∨
          (N : ℝ) / (4 * C) ≤ |(trueCount x₂ : ℝ) - N * (μ₂ true).toReal|))) true ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2))) := by
  classical
  have hB : 0 ≤ 4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by positivity
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hB]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have h1 := Probability.PMF.toReal_apply_le_one
      ((PMF.pi fun _ : Fin 0 => μ₁).bind fun x₁ =>
        (PMF.pi fun _ : Fin 0 => μ₂).bind fun x₂ =>
          PMF.pure (decide ((0 : ℝ) / (4 * C) ≤ |(trueCount x₁ : ℝ) - 0 * (μ₁ true).toReal| ∨
            (0 : ℝ) / (4 * C) ≤ |(trueCount x₂ : ℝ) - 0 * (μ₂ true).toReal|))) true
    simp only [zero_div, zero_mul] at h1 ⊢
    linarith
  let ν := (PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
    (PMF.pi fun _ : Fin N => μ₂).map fun x₂ => (x₁, x₂)
  let E₁ : Set ((Fin N → Bool) × (Fin N → Bool)) :=
    {p | (N : ℝ) / (4 * C) ≤ |(trueCount p.1 : ℝ) - N * (μ₁ true).toReal|}
  let E₂ : Set ((Fin N → Bool) × (Fin N → Bool)) :=
    {p | (N : ℝ) / (4 * C) ≤ |(trueCount p.2 : ℝ) - N * (μ₂ true).toReal|}
  have heq : ((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ =>
        PMF.pure (decide ((N : ℝ) / (4 * C) ≤ |(trueCount x₁ : ℝ) - N * (μ₁ true).toReal| ∨
          (N : ℝ) / (4 * C) ≤ |(trueCount x₂ : ℝ) - N * (μ₂ true).toReal|))) true =
      ν.toOuterMeasure (E₁ ∪ E₂) := by
    change _ = ν.toOuterMeasure {a | a ∈ E₁ ∪ E₂}
    rw [← PMF.map_decide_apply_true ν (· ∈ E₁ ∪ E₂)]
    congr 1
    simp only [ν, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [heq]
  have hmargin (proj : ((Fin N → Bool) × (Fin N → Bool)) → Fin N → Bool) (μ : PMF Bool)
      (hmap : ν.map proj = PMF.pi fun _ : Fin N => μ) :
      (ν.toOuterMeasure
        {p | (N : ℝ) / (4 * C) ≤ |(trueCount (proj p) : ℝ) - N * (μ true).toReal|}).toReal ≤
        2 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by
    have h := Probability.PMF.iid_bool_count_far_le (N := N) hN μ (ε := (N : ℝ) / (4 * C))
      (by positivity)
    rw [← hmap, PMF.toOuterMeasure_map_apply] at h
    refine h.trans_eq ?_
    congr 2
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
    field_simp
    ring
  have h1 : (ν.toOuterMeasure E₁).toReal ≤ 2 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) :=
    hmargin Prod.fst μ₁ (by
      simp only [ν, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const,
        PMF.bind_pure])
  have h2 : (ν.toOuterMeasure E₂).toReal ≤ 2 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) :=
    hmargin Prod.snd μ₂ (by
      simp only [ν, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_pure,
        PMF.bind_const])
  calc (ν.toOuterMeasure (E₁ ∪ E₂)).toReal
      ≤ (ν.toOuterMeasure E₁).toReal + (ν.toOuterMeasure E₂).toReal :=
        Probability.PMF.toOuterMeasure_toReal_le_add ν Set.Subset.rfl
    _ ≤ 4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by linarith

private theorem two_sample_event_le {N C : ℕ} (hC : 0 < C) (μ₁ μ₂ : PMF Bool)
    (p : (Fin N → Bool) → (Fin N → Bool) → Bool) (b : Bool)
    (himp : ∀ x₁ x₂, b = p x₁ x₂ →
      (N : ℝ) / (4 * C) ≤ |(trueCount x₁ : ℝ) - N * (μ₁ true).toReal| ∨
      (N : ℝ) / (4 * C) ≤ |(trueCount x₂ : ℝ) - N * (μ₂ true).toReal|) :
    (((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ => PMF.pure (p x₁ x₂)) b).toReal ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  classical
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (le_trans ?_ (two_sample_hoeffding_far (N := N) hC μ₁ μ₂))
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun x₁ => mul_le_mul_right
    (tsum_le_tsum fun x₂ => mul_le_mul_right ?_ _) _
  simp only [PMF.pure_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    rw [eq_comm, decide_eq_true_eq] at h2
    exact h2 (himp x₁ x₂ h1)
  · exact zero_le
  · exact le_rfl

private theorem amplifyDistinguisherExact_uniform_le {n m q N C : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) :
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
      (amplifyDistinguisherExact κ n m q N C adversary)) : ℝ) ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  classical
  let D := fun B : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q B)
  have hlaw : distinguishingGame
      (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
      (amplifyDistinguisherExact κ n m q N C adversary) =
      (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xIn =>
      (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
        PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU))) := by
    rw [distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
    dsimp only [Function.comp_def]
    change (PMF.uniformOfFintype (Fin (N * m) → Fin (n + 1) → ZMod q)).bind
      (fun P => ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
        (encMatrix (N * m) (n + 1) q P))) = _
    rw [← PMF.pi_uniformOfFintype]
    exact (eval_amplifyDistinguisherExact_pi κ adversary
      (PMF.uniformOfFintype (Fin (n + 1) → ZMod q))).trans (by
      have hu : (PMF.pi fun _ : Fin m => PMF.uniformOfFintype (Fin (n + 1) → ZMod q)) =
          PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :=
        PMF.pi_uniformOfFintype
      simp only [hu, uniformLaw, D]
      rfl)
  rw [Game.coe_succProbability, hlaw]
  refine two_sample_event_le (N := N) hC (uniformLaw D) (uniformLaw D) _ true fun xIn xU h1 => ?_
  by_contra h2
  push Not at h2
  rw [eq_comm, decide_eq_true_eq] at h1
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hcast : (N : ℝ) ≤ 2 * (C : ℝ) * |(trueCount xIn : ℝ) - trueCount xU| := by
    rw [← natAbsDiff_cast]
    exact_mod_cast h1
  have htri := abs_sub_le (trueCount xIn : ℝ) ((N : ℝ) * (uniformLaw D true).toReal)
    (trueCount xU : ℝ)
  rw [abs_sub_comm ((N : ℝ) * (uniformLaw D true).toReal)] at htri
  have hlt : |(trueCount xIn : ℝ) - trueCount xU| < (N : ℝ) / (2 * C) := by
    have hsum : (N : ℝ) / (4 * C) + (N : ℝ) / (4 * C) = (N : ℝ) / (2 * C) := by ring
    linarith [h2.1, h2.2]
  have hlt2 := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * C)
  field_simp at hlt2
  linarith

private theorem amplifyDistinguisherExact_goodSecret_ge {n m q N C : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (noise : PMF (ZMod q)) (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (s : Fin n → ZMod q)
    (hgood : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (fixedSecretEnsemble n m q noise s) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    1 - 4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) ≤
      Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n (N * m) q noise s)
        (amplifyDistinguisherExact κ n m q N C adversary)) := by
  classical
  let D := fun B : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q B)
  let μs := (sampleLaw n m q noise s).bind fun B => ProbComp.eval (D B)
  have hgap : (C : ℝ)⁻¹ ≤ |(μs true).toReal - (uniformLaw D true).toReal| := by
    simpa only [Game.coe_advantage, Game.coe_succProbability, distinguishingGame_eq_bind,
      fixedSecretEnsemble, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, μs, uniformLaw, D] using hgood
  have hlaw : distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
      (amplifyDistinguisherExact κ n m q N C adversary) =
      (PMF.pi fun _ : Fin N => μs).bind fun xIn =>
      (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
        PMF.pure (decide (N ≤ 2 * C * natAbsDiff (trueCount xIn) (trueCount xU))) := by
    rw [distinguishingGame_eq_bind, fixedSecretEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
    dsimp only [Function.comp_def]
    change (sampleLaw n (N * m) q noise s).bind
      (fun P => ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
        (encMatrix (N * m) (n + 1) q P))) = _
    rw [sampleLaw_eq_pi]
    exact (eval_amplifyDistinguisherExact_pi κ adversary (rowLaw n q noise s)).trans (by
      have hs : (PMF.pi fun _ : Fin m => rowLaw n q noise s) = sampleLaw n m q noise s :=
        (sampleLaw_eq_pi n m q noise s).symm
      simp only [hs, μs, D]
      rfl)
  have hfalse : (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
      (amplifyDistinguisherExact κ n m q N C adversary) false).toReal ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by
    rw [hlaw]
    refine two_sample_event_le (N := N) hC μs (uniformLaw D) _ false fun xIn xU h1 => ?_
    by_contra h2
    push Not at h2
    rw [eq_comm, decide_eq_false_iff_not, not_le] at h1
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    have hcast : 2 * (C : ℝ) * |(trueCount xIn : ℝ) - trueCount xU| < N := by
      rw [← natAbsDiff_cast]
      exact_mod_cast h1
    have hdiff : |(trueCount xIn : ℝ) - trueCount xU| < (N : ℝ) / (2 * C) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hNgap : (N : ℝ) / C ≤
        |(N : ℝ) * (μs true).toReal - (N : ℝ) * (uniformLaw D true).toReal| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg N)
    have ht1 := abs_sub_le ((N : ℝ) * (μs true).toReal) (trueCount xIn : ℝ)
      ((N : ℝ) * (uniformLaw D true).toReal)
    have ht2 := abs_sub_le (trueCount xIn : ℝ) (trueCount xU : ℝ)
      ((N : ℝ) * (uniformLaw D true).toReal)
    rw [abs_sub_comm ((N : ℝ) * (μs true).toReal) (trueCount xIn : ℝ)] at ht1
    have hsum : (N : ℝ) / (4 * C) + (N : ℝ) / (4 * C) + (N : ℝ) / (2 * C) = (N : ℝ) / C := by ring
    linarith [h2.1, h2.2]
  rw [Game.coe_succProbability]
  linarith [PMF.toReal_false_eq_one_sub
      (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
        (amplifyDistinguisherExact κ n m q N C adversary))]

/-- Concrete uniform-world false-positive upper bound for `amplifyDistinguisherWord`
(`[Regev2009]` Lemma 4.1): for any `0 < C`, `amplifyDistinguisherWord` accepts `N * m` uniform
samples with probability at most `4 * exp(-N / (8 * C^2)) + N * m * (n + 1) * (q / 2^width)`. -/
theorem amplifyDistinguisherWord_uniform_le {n m q N width C : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) :
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
      (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
  have hdiff := closeTo_distinguishingGame_abs_sub_le
    (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
    (amplifyDistinguisherExact κ n m q N C adversary)
    (amplifyDistinguisherWord κ n m q N width C adversary)
    (closeTo_amplifyDistinguisherExact_word κ n m q N width C adversary)
  have hexact := amplifyDistinguisherExact_uniform_le (n := n) (m := m) (q := q) (N := N)
    hC κ adversary
  linarith [(abs_le.mp hdiff).left]

/-- Concrete good-secret acceptance lower bound for `amplifyDistinguisherWord` (`[Regev2009]`
Lemma 4.1): for any `0 < C` and any fixed secret `s` with per-secret distinguishing advantage at
least `C⁻¹`, `amplifyDistinguisherWord` accepts `fixedSecretEnsemble n (N * m) q noise s` with
probability at least `1 - 4 * exp(-N / (8 * C^2)) - N * m * (n + 1) * (q / 2^width)`. -/
theorem amplifyDistinguisherWord_goodSecret_ge {n m q N width C : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (noise : PMF (ZMod q)) (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (s : Fin n → ZMod q)
    (hgood : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (fixedSecretEnsemble n m q noise s) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    1 - 4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) -
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n (N * m) q noise s)
        (amplifyDistinguisherWord κ n m q N width C adversary)) := by
  have hdiff := closeTo_distinguishingGame_abs_sub_le
    (fixedSecretEnsemble n (N * m) q noise s)
    (amplifyDistinguisherExact κ n m q N C adversary)
    (amplifyDistinguisherWord κ n m q N width C adversary)
    (closeTo_amplifyDistinguisherExact_word κ n m q N width C adversary)
  have hexact := amplifyDistinguisherExact_goodSecret_ge (N := N) hC noise κ adversary s hgood
  linarith [(abs_le.mp hdiff).right]

private theorem ampDist_err_le_inv_two_pow {n m q C t : ℕ} (hC : 0 < C) :
    4 * Real.exp (-((ampDistTrials C t : ℕ) : ℝ) / (8 * (C : ℝ) ^ 2)) +
      ((ampDistTrials C t * (m * (n + 1)) : ℕ) : ℝ) *
        ((q : ℝ) / 2 ^ (ampDistWidth n m q (ampDistTrials C t) t)) ≤
      ((2 : ℝ) ^ t)⁻¹ := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hhoeff : 4 * Real.exp (-((ampDistTrials C t : ℕ) : ℝ) / (8 * (C : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
    have hexp_eq : -((ampDistTrials C t : ℕ) : ℝ) / (8 * (C : ℝ) ^ 2) = -((t + 3 : ℕ) : ℝ) := by
      dsimp only [ampDistTrials]
      push_cast
      field_simp
    rw [hexp_eq]
    have hle := exp_neg_le_inv_two_pow (t + 3)
    have hpow : ((2 : ℝ) ^ (t + 3))⁻¹ = (1 / 8 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_add, mul_inv]
      norm_num
      ring
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)]
  have htv : ((ampDistTrials C t * (m * (n + 1)) : ℕ) : ℝ) *
      ((q : ℝ) / 2 ^ (ampDistWidth n m q (ampDistTrials C t) t)) ≤
      (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
    have h := nat_prod_div_two_pow_le (ampDistTrials C t) (m * (n + 1)) q t 2
    have hpow : ((2 : ℝ) ^ (t + 2))⁻¹ = (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_add, mul_inv]
      norm_num
      ring
    simpa only [ampDistWidth, hpow] using h
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
  linarith

/-- Exponential amplification bounds (`[Regev2009]` Lemma 4.1): with `N = ampDistTrials C t` and
`width = ampDistWidth n m q N t` (`0 < C`), `amplifyDistinguisherWord` accepts uniform samples
with probability at most `2 ^ (-t)` and accepts `fixedSecretEnsemble` with probability at least
`1 - 2 ^ (-t)` on every secret `s` whose per-secret advantage is at least `C⁻¹`. -/
theorem amplifyDistinguisherWord_exp_bounds {n m q C t : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (noise : PMF (ZMod q)) (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) :
    let N := ampDistTrials C t
    let width := ampDistWidth n m q N t
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
      (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ ∧
    ∀ s : Fin n → ZMod q,
      (C : ℝ)⁻¹ ≤ (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s) (adversary κ))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (adversary κ)) : ℝ) →
      1 - ((2 : ℝ) ^ t)⁻¹ ≤
        Game.succProbability (distinguishingGame
          (fixedSecretEnsemble n (N * m) q noise s)
          (amplifyDistinguisherWord κ n m q N width C adversary)) := by
  dsimp only
  have herr := ampDist_err_le_inv_two_pow (n := n) (m := m) (q := q) (t := t) hC
  refine ⟨(amplifyDistinguisherWord_uniform_le hC κ adversary).trans herr, fun s hs => ?_⟩
  have hgood := amplifyDistinguisherWord_goodSecret_ge (n := n) (m := m) (q := q)
    (N := ampDistTrials C t) (width := ampDistWidth n m q (ampDistTrials C t) t) (C := C)
    hC noise κ adversary s hs
  linarith

/-- One-sided sign elimination: if a `ρ`-fraction of secrets have per-secret distinguishing
advantage at least `C⁻¹` (regardless of sign cancellations across secrets), then
`amplifyDistinguisherWord` with exponent `t` achieves average-case distinguishing advantage at
least `ρ * (1 - 2 ^ (-t)) - 2 ^ (-t)` under uniform secrets. -/
theorem advantage_amplifyDistinguisherWord_ge_of_goodFraction {n m q C t : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (noise : PMF (ZMod q)) (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) {ρ : ℝ}
    (hfrac : ρ ≤ ((goodSecretSet n m q noise (adversary κ) (C : ℝ)⁻¹).card : ℝ) / ((q : ℝ) ^ n)) :
    let N := ampDistTrials C t
    let width := ampDistWidth n m q N t
    ρ * (1 - ((2 : ℝ) ^ t)⁻¹) - ((2 : ℝ) ^ t)⁻¹ ≤
      (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) (fun _ => noise) 0)
          (amplifyDistinguisherWord κ n m q N width C adversary))
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
          (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) := by
  classical
  dsimp only
  let N := ampDistTrials C t
  let width := ampDistWidth n m q N t
  let D' := amplifyDistinguisherWord κ n m q N width C adversary
  obtain ⟨hunif, hgood⟩ := amplifyDistinguisherWord_exp_bounds (n := n) (m := m) (q := q) (t := t)
    hC noise κ adversary
  let G := goodSecretSet n m q noise (adversary κ) (C : ℝ)⁻¹
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
    positivity
  have hreal_ge : ρ * (1 - ((2 : ℝ) ^ t)⁻¹) ≤
      Game.succProbability (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) (fun _ => noise) 0) D') := by
    rw [Game.coe_succProbability, distinguishingGame_eq_bind,
      realEnsemble_eq_bind_fixedSecretEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q)
        (fun _ => noise) 0, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp only [PMF.uniformOfFintype_apply, card_secret_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← Finset.mul_sum]
    have hsum : (G.card : ℝ) * (1 - ((2 : ℝ) ^ t)⁻¹) ≤
        ∑ s : Fin n → ZMod q,
          (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) D' true).toReal := by
      calc (G.card : ℝ) * (1 - ((2 : ℝ) ^ t)⁻¹)
          = ∑ _s ∈ G, (1 - ((2 : ℝ) ^ t)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ G,
            (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) D' true).toReal := by
            refine Finset.sum_le_sum fun s hs => ?_
            simp only [G, goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            simpa only [Game.coe_succProbability] using hgood s hs
        _ ≤ ∑ s : Fin n → ZMod q,
            (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) D' true).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have hnonneg : 0 ≤ 1 - ((2 : ℝ) ^ t)⁻¹ := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have : ((2 : ℝ) ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    calc ρ * (1 - ((2 : ℝ) ^ t)⁻¹)
        ≤ ((G.card : ℝ) / ((q : ℝ) ^ n)) * (1 - ((2 : ℝ) ^ t)⁻¹) :=
          mul_le_mul_of_nonneg_right hfrac hnonneg
      _ = ((q : ℝ) ^ n)⁻¹ * ((G.card : ℝ) * (1 - ((2 : ℝ) ^ t)⁻¹)) := by ring
      _ ≤ ((q : ℝ) ^ n)⁻¹ * ∑ s : Fin n → ZMod q,
          (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) D' true).toReal :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  exact Game.sub_le_coe_advantage_of_le hreal_ge hunif

/-! ### Secret re-randomization of distinguishers: all-secret amplification -/

/-- Certified uniform strict-PPT single-block secret re-randomization of a distinguisher:
draws an approximate uniform shift `s'` via `ProbComp.sampleModNat width q`, applies
`rerandomizeRows`, and invokes `adversary κ`. -/
noncomputable def rerandomizeDistinguisherWord (κ n m q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (rerandomizeRows n m q rows s'))

private noncomputable def rerandomizeDistinguisherExact (κ n m q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let s' ← OracleComp.replicate n (uniformModNatWC q)
  adversary κ (encodeNatRows (rerandomizeRows n m q rows s'))

/-- Uniform strict PPT certificate for `rerandomizeDistinguisherWord` over arbitrary unary
polynomial-time parameter schedules. -/
@[program_certificate]
theorem isPPTOn_rerandomizeDistinguisherWord {α : Type} {input : α ↪ List Bool}
    {κ n m q width : α → ℕ} {word : α → List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      rerandomizeDistinguisherWord (κ a) (n a) (m a) (q a) (width a) adversary (word a) := by
  have _ := ComputableInPolyTime.binary_sum
  have _ : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  realize_ppt [rerandomizeDistinguisherWord, rerandomizeRows]

/-- `rerandomizeDistinguisherWord` is uniformly strict PPT whenever its parameter schedules are
computable in unary polynomial time and `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_rerandomizeDistinguisherWord {n m q width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool fun κ word =>
      rerandomizeDistinguisherWord κ (n κ) (m κ) (q κ) (width κ) adversary word :=
  isPPTOn_rerandomizeDistinguisherWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hadversary

private theorem closeTo_rerandomizeDistinguisherExact_word (κ n m q width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) :
    CloseTo (ProbComp.eval (rerandomizeDistinguisherExact κ n m q adversary word))
      (ProbComp.eval (rerandomizeDistinguisherWord κ n m q width adversary word))
      ((n : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  simpa only [rerandomizeDistinguisherExact, rerandomizeDistinguisherWord, ProbComp.eval_bind]
    using ((closeTo_uniformModNatWC_sampleModNat width q).eval_replicate n).bind_left _

private theorem distinguishingGame_rerandomizeExact_real {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (s : Fin n → ZMod q) :
    distinguishingGame (fixedSecretEnsemble n m q noise s)
      (rerandomizeDistinguisherExact κ n m q adversary) =
      distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ) := by
  simp only [distinguishingGame_eq_bind, fixedSecretEnsemble, realEnsemble, publicMatrixLaw,
    sampleLaw, rerandomizeDistinguisherExact, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_map, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_bind,
    eval_replicate_uniformModNatWC, decodeZModRows_encMatrix, encodeNatRows_rerandomizeRows,
    rerandomizeSecret_publicMatrix, Function.comp_def]
  pmf_hoist (PMF.uniformOfFintype (Fin n → ZMod q))
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft s)
    (fun s' => (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin m => noise).bind fun e =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q (publicMatrix A s' e))))

private theorem distinguishingGame_rerandomizeExact_uniform {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) :
    distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      (rerandomizeDistinguisherExact κ n m q adversary) =
      distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ) := by
  simp only [distinguishingGame_eq_bind, uniformEnsemble, rerandomizeDistinguisherExact,
    PMF.monad_bind_eq_bind, PMF.bind_map, ProbComp.eval_bind, eval_replicate_uniformModNatWC,
    decodeZModRows_encMatrix, encodeNatRows_rerandomizeRows, Function.comp_def]
  rw [PMF.bind_comm]
  have h (s' : Fin n → ZMod q) :
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun P =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q (rerandomizeSecret P s')))) =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun P =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q P))) :=
    PMF.uniformOfFintype_bind_equiv (rerandomizeMatrixEquiv s')
      (fun P => ProbComp.eval (adversary κ (encMatrix m (n + 1) q P)))
  simp_rw [h]
  exact PMF.bind_const _ _

/-- Concrete worst-case-to-average-case per-secret distinguishing bound for
`rerandomizeDistinguisherWord`: for every fixed secret `s : Fin n → ZMod q`, its per-secret
advantage matches the average-case advantage of `adversary κ` up to `2 * n * (q / 2 ^ width)`. -/
theorem advantage_rerandomizeDistinguisherWord_ge {n m q width : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (s : Fin n → ZMod q) :
    (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ) - 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ width)) ≤
      Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s)
          (rerandomizeDistinguisherWord κ n m q width adversary))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (rerandomizeDistinguisherWord κ n m q width adversary)) := by
  have hd1 := closeTo_distinguishingGame_abs_sub_le
    (fixedSecretEnsemble n m q noise s)
    (rerandomizeDistinguisherExact κ n m q adversary)
    (rerandomizeDistinguisherWord κ n m q width adversary)
    (closeTo_rerandomizeDistinguisherExact_word κ n m q width adversary)
  have hd2 := closeTo_distinguishingGame_abs_sub_le
    (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
    (rerandomizeDistinguisherExact κ n m q adversary)
    (rerandomizeDistinguisherWord κ n m q width adversary)
    (closeTo_rerandomizeDistinguisherExact_word κ n m q width adversary)
  rw [distinguishingGame_rerandomizeExact_real] at hd1
  rw [distinguishingGame_rerandomizeExact_uniform] at hd2
  rw [Game.coe_advantage, Game.coe_advantage]
  have h1 := abs_le.mp hd1
  have h2 := abs_le.mp hd2
  cases abs_cases ((Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ)) : ℝ) -
      (Game.succProbability (distinguishingGame
        (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) (adversary κ)) : ℝ)) <;>
    cases abs_cases ((Game.succProbability (distinguishingGame
      (fixedSecretEnsemble n m q noise s)
      (rerandomizeDistinguisherWord κ n m q width adversary)) : ℝ) -
      (Game.succProbability (distinguishingGame
        (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherWord κ n m q width adversary)) : ℝ)) <;> linarith

/-- All-secret exponential distinguisher amplification from an average-case distinguisher:
composing `amplifyDistinguisherWord` with `rerandomizeDistinguisherWord` at width `q + n + C + 2`
yields acceptance probability at most `2 ^ (-t)` on uniform matrices and at least `1 - 2 ^ (-t)`
on `fixedSecretEnsemble` for every fixed secret `s : Fin n → ZMod q`. -/
theorem allSecret_exp_bounds_of_avg_advantage {n m q C t : ℕ} [Fact (Nat.Prime q)]
    (hC : 0 < C) (noise : PMF (ZMod q)) (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool)
    (hadv : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    let D_r : ℕ → List Bool → ProbComp Bool := fun k w =>
      rerandomizeDistinguisherWord k n m q (q + n + C + 2) adversary w
    let N := ampDistTrials (2 * C) t
    let width := ampDistWidth n m q N t
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
      (amplifyDistinguisherWord κ n m q N width (2 * C) D_r)) : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ ∧
    ∀ s : Fin n → ZMod q,
      1 - ((2 : ℝ) ^ t)⁻¹ ≤
        Game.succProbability (distinguishingGame
          (fixedSecretEnsemble n (N * m) q noise s)
          (amplifyDistinguisherWord κ n m q N width (2 * C) D_r)) := by
  dsimp only
  let D_r : ℕ → List Bool → ProbComp Bool := fun k w =>
    rerandomizeDistinguisherWord k n m q (q + n + C + 2) adversary w
  obtain ⟨hunif, hgood⟩ := amplifyDistinguisherWord_exp_bounds (n := n) (m := m) (q := q)
    (C := 2 * C) (t := t) (by omega) noise κ D_r
  refine ⟨hunif, fun s => hgood s ?_⟩
  have hrr := advantage_rerandomizeDistinguisherWord_ge (n := n) (m := m) (q := q)
    (width := q + n + C + 2) noise κ adversary s
  have htv : 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ (q + n + C + 2))) ≤ ((2 * C : ℕ) : ℝ)⁻¹ := by
    have hle := nat_mul_div_two_pow_le n q (C + 2)
    rw [show q + n + (C + 2) = q + n + C + 2 by omega] at hle
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    have hC2 : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
    have hinv : 2 * ((2 : ℝ) ^ (C + 2))⁻¹ ≤ ((2 * C : ℕ) : ℝ)⁻¹ := by
      rw [pow_add, mul_inv, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : ((2 : ℝ) ^ C)⁻¹ ≤ (C : ℝ)⁻¹ := inv_anti₀ hC_pos hC2
      have h2 : (2 : ℝ) * (((2 : ℝ) ^ C)⁻¹ * ((2 : ℝ) ^ 2)⁻¹) = (1 / 2 : ℝ) * ((2 : ℝ) ^ C)⁻¹ := by
        ring
      have h3 : (2 * (C : ℝ))⁻¹ = (1 / 2 : ℝ) * (C : ℝ)⁻¹ := by field_simp
      linarith
    linarith
  have hhalf : ((2 * C : ℕ) : ℝ)⁻¹ ≤
      (C : ℝ)⁻¹ - 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ (q + n + C + 2))) := by
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    have heq : (C : ℝ)⁻¹ - ((2 * C : ℕ) : ℝ)⁻¹ = ((2 * C : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    linarith
  exact hhalf.trans (by linarith)

/-! ### Worst-case-to-average-case search self-reduction and Regev Lemma 4.2 -/

/-- Certified uniform strict-PPT worst-case-to-average-case search self-reduction:
re-randomizes the secret of `word` by an approximate uniform `s'`, runs `solver`, and subtracts
`s'` modulo `q` from the decoded output vector. -/
noncomputable def rerandomizeSearchWord (n m q width : ℕ)
    (solver : List Bool → ProbComp (List Bool)) (word : List Bool) : ProbComp (List Bool) := do
  let rows := decodeZModRows q word
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let guessWord ← solver (encodeNatRows (rerandomizeRows n m q rows s'))
  let recovered := subVecModNat n q (decodeVecModNat q guessWord) s'
  return encList encIntBin (recovered.map Int.ofNat)

private noncomputable def rerandomizeSearchExact (n m q : ℕ) [NeZero q]
    (solver : List Bool → ProbComp (List Bool)) (word : List Bool) : ProbComp (List Bool) := do
  let rows := decodeZModRows q word
  let s' ← OracleComp.replicate n (uniformModNatWC q)
  let guessWord ← solver (encodeNatRows (rerandomizeRows n m q rows s'))
  let recovered := subVecModNat n q (decodeVecModNat q guessWord) s'
  return encList encIntBin (recovered.map Int.ofNat)

@[local fun_prop]
private theorem poly_decodeVecModNat {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {word : α → List Bool}
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => decodeVecModNat (q a) (word a)) input (encList encNat) := by
  realize_ppt [decodeVecModNat]

@[local fun_prop]
private theorem poly_subVecModNat {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {guess s' : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hguess : ComputableInPolyTime guess input (encList encNat))
    (hs' : ComputableInPolyTime s' input (encList encNat)) :
    ComputableInPolyTime (fun a => subVecModNat (n a) (q a) (guess a) (s' a))
      input (encList encNat) := by
  realize_ppt [subVecModNat]

/-- Uniform strict PPT certificate for `rerandomizeSearchWord` over arbitrary unary
polynomial-time parameter schedules and a parameterized solver family. -/
@[program_certificate]
theorem isPPTOn_rerandomizeSearchWord {α : Type} {input : α ↪ List Bool}
    {n m q width : α → ℕ} {word : α → List Bool}
    {solver : α → List Bool → ProbComp (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hsolver : IsPPTOn (encProd input encBits) encBits fun p => solver p.1 p.2) :
    IsPPTOn input encBits fun a =>
      rerandomizeSearchWord (n a) (m a) (q a) (width a) (solver a) (word a) := by
  have _ := ComputableInPolyTime.binary_sum
  have _ : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun xs : List ℕ => encList encIntBin (xs.map Int.ofNat))
      (encList encNat) encBits :=
    (by
      have _ : ComputableInPolyTime Int.ofNat encNat encIntBin :=
        ComputableInPolyTime.intBin_natCast
      realize_ppt : ComputableInPolyTime (fun xs : List ℕ => xs.map Int.ofNat)
        (encList encNat) (encList encIntBin)).encoding_comp
  have _ : ComputableInPolyTime (fun a => decodeZModRows (q a) (word a))
      input (encList (encList encNat)) :=
    computableInPolyTime_decodeZModRows (by realize_ppt) hword
  have _ : ComputableInPolyTime
      (fun p : α × List ℕ =>
        encodeNatRows (rerandomizeRows (n p.1) (m p.1) (q p.1)
          (decodeZModRows (q p.1) (word p.1)) p.2))
      (encProd input (encList encNat)) encBits :=
    computableInPolyTime_encodeNatRows (by realize_ppt [rerandomizeRows])
  have h1 : IsPPTOn input (encList encNat) fun a =>
      OracleComp.replicate (n a) (ProbComp.sampleModNat (width a) (q a)) := by
    realize_ppt
  have h2 : IsPPTOn (encProd input (encList encNat)) encBits fun p =>
      solver p.1 (encodeNatRows (rerandomizeRows (n p.1) (m p.1) (q p.1)
        (decodeZModRows (q p.1) (word p.1)) p.2)) :=
    IsPPTOn.preprocess hsolver
      (prepare := fun p : α × List ℕ =>
        (p.1, encodeNatRows (rerandomizeRows (n p.1) (m p.1) (q p.1)
          (decodeZModRows (q p.1) (word p.1)) p.2)))
      (by realize_ppt)
  have h3 : ComputableInPolyTime
      (fun p : (α × List ℕ) × List Bool =>
        encList encIntBin ((subVecModNat (n p.1.1) (q p.1.1)
          (decodeVecModNat (q p.1.1) p.2) p.1.2).map Int.ofNat))
      (encProd (encProd input (encList encNat)) encBits) encBits := by
    realize_ppt
  exact h1.bind_with (h2.bind_with h3.isPPTOn)

/-- `rerandomizeSearchWord` is uniformly strict PPT whenever its parameter schedules are
computable in unary polynomial time and `solver` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_rerandomizeSearchWord {n m q width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {solver : ℕ → List Bool → ProbComp (List Bool)} (hsolver : IsPPT encBits solver) :
    IsPPT encBits fun κ word =>
      rerandomizeSearchWord (n κ) (m κ) (q κ) (width κ) (solver κ) word :=
  isPPTOn_rerandomizeSearchWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)
    (IsPPTOn.preprocess hsolver
      (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2))
      (by realize_ppt))

private theorem closeTo_rerandomizeSearchExact_word (n m q width : ℕ) [NeZero q]
    (solver : List Bool → ProbComp (List Bool)) (word : List Bool) :
    CloseTo (ProbComp.eval (rerandomizeSearchExact n m q solver word))
      (ProbComp.eval (rerandomizeSearchWord n m q width solver word))
      ((n : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  simpa only [rerandomizeSearchExact, rerandomizeSearchWord, ProbComp.eval_bind] using
    ((closeTo_uniformModNatWC_sampleModNat width q).eval_replicate n).bind_left _

private theorem succProbability_fixedSecretSearchGame_rerandomizeSearchExact {n m q : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (solver : List Bool → ProbComp (List Bool)) (s : Fin n → ZMod q) :
    Game.succProbability (searchGame n m q noise solver) ≤
      Game.succProbability
        (fixedSecretSearchGame n m q noise s (rerandomizeSearchExact n m q solver)) := by
  have hle_enn : searchGame n m q noise solver true ≤
      fixedSecretSearchGame n m q noise s (rerandomizeSearchExact n m q solver) true := by
    have hrhs : fixedSecretSearchGame n m q noise s (rerandomizeSearchExact n m q solver) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
            (PMF.pi fun _ : Fin m => noise).bind fun e =>
              (ProbComp.eval (solver (encMatrix m (n + 1) q (publicMatrix A (s + s') e)))).bind
                fun guessWord =>
                  PMF.pure (decide (encList encIntBin
                    ((subVecModNat n q (decodeVecModNat q guessWord)
                      (List.ofFn fun j => (s' j).val)).map Int.ofNat) = encZModVec n q s)) := by
      simp only [fixedSecretSearchGame, sampleLaw, rerandomizeSearchExact,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        eval_replicate_uniformModNatWC, decodeZModRows_encMatrix, encodeNatRows_rerandomizeRows,
        rerandomizeSecret_publicMatrix, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      pmf_hoist (PMF.uniformOfFintype (Fin n → ZMod q))
    have hlhs : searchGame n m q noise solver =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
            (PMF.pi fun _ : Fin m => noise).bind fun e =>
              (ProbComp.eval (solver (encMatrix m (n + 1) q (publicMatrix A (s + s') e)))).bind
                fun guessWord =>
                  PMF.pure (decide (guessWord = encZModVec n q (s + s'))) := by
      simp only [searchGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      exact (PMF.uniformOfFintype_bind_equiv (Equiv.addLeft s) _).symm
    rw [hlhs, hrhs]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun s' _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun A _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun e _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun guessWord _ => ?_
    simp only [PMF.pure_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have h1' : guessWord = encZModVec n q (s + s') := by
        simpa [eq_comm] using h1
      rw [h1', subVecModNat_recover s s'] at h2
      simp at h2
    · exact zero_le
    · exact le_rfl
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle_enn

/-- Concrete worst-case-to-average-case search self-reduction bound: for every fixed secret
`s : Fin n → ZMod q`, `rerandomizeSearchWord` recovers `s` with probability at least the
average-case `searchGame` success probability of `solver` minus `n * (q / 2 ^ width)`. -/
theorem succProbability_fixedSecretSearchGame_rerandomizeSearchWord {n m q width : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (solver : List Bool → ProbComp (List Bool)) (s : Fin n → ZMod q) :
    (Game.succProbability (searchGame n m q noise solver) : ℝ) -
        (n : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability
        (fixedSecretSearchGame n m q noise s (rerandomizeSearchWord n m q width solver)) := by
  have hclose : CloseTo
      (fixedSecretSearchGame n m q noise s (rerandomizeSearchExact n m q solver))
      (fixedSecretSearchGame n m q noise s (rerandomizeSearchWord n m q width solver))
      ((n : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [fixedSecretSearchGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact CloseTo.bind_right _ fun P _ =>
      (closeTo_rerandomizeSearchExact_word n m q width solver _).map _
  have hdiff := closeTo_succProb_abs_sub_le hclose
  have hexact : (Game.succProbability (searchGame n m q noise solver) : ℝ) ≤
      Game.succProbability
        (fixedSecretSearchGame n m q noise s (rerandomizeSearchExact n m q solver)) := by
    exact_mod_cast succProbability_fixedSecretSearchGame_rerandomizeSearchExact noise solver s
  linarith [(abs_le.mp hdiff).right]

/-- Certified uniform strict-PPT worst-case all-secret search-to-decision reduction
(`[Regev2009]` Lemma 4.2): composes `rerandomizeSearchWord` with `reduceSearchToDecisionWord`. -/
noncomputable def worstCaseSearchToDecisionWord (κ n m q N width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp (List Bool) :=
  rerandomizeSearchWord n (searchSamples n q N m) q width
    (reduceSearchToDecisionWord κ n m q N width adversary) word

/-- Canonical trial count `C ^ 2 * (8 * (n * q + t + 2))` yielding Hoeffding failure at most
`(1 / 2) * 2 ^ (-t)` for `worstCaseSearchToDecisionWord` whenever `adv ≥ C⁻¹`. -/
@[expose]
def worstCaseSearchTrials (n q C t : ℕ) : ℕ :=
  C ^ 2 * (8 * (n * q + t + 2))

/-- Uniform strict PPT certificate for `worstCaseSearchToDecisionWord` over arbitrary unary
polynomial-time parameter schedules. -/
@[program_certificate]
theorem isPPTOn_worstCaseSearchToDecisionWord {α : Type} {input : α ↪ List Bool}
    {κ n m q N width : α → ℕ} {word : α → List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBits fun a =>
      worstCaseSearchToDecisionWord (κ a) (n a) (m a) (q a) (N a) (width a) adversary
        (word a) :=
  isPPTOn_rerandomizeSearchWord hn (by realize_ppt [searchSamples]) hq hwidth hword
    (isPPTOn_reduceSearchToDecisionWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hadversary)

/-- `worstCaseSearchToDecisionWord` is uniformly strict PPT whenever its parameter schedules are
computable in unary polynomial time and `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_worstCaseSearchToDecisionWord {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBits fun κ word =>
      worstCaseSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word :=
  isPPTOn_worstCaseSearchToDecisionWord (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hadversary

/-- Concrete finite-budget worst-case all-secret search-to-decision bound (`[Regev2009]`
Lemma 4.2): for every fixed secret `s : Fin n → ZMod q`, `worstCaseSearchToDecisionWord` recovers
`s` with probability at least `1 - (n * q + 1) * 2 * exp(-(N * adv^2) / 8) - TV`. -/
theorem worstCaseSearchToDecisionWord_succ_ge {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)} (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (N width : ℕ) (s : Fin n → ZMod q) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
          (distinguishingGame
            (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            (adversary κ))
          (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
            (adversary κ)) : ℝ) ^ 2) / 8)) -
        ((N * (m * (n + 1) + n * q * (n + m)) + n : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (worstCaseSearchToDecisionWord κ n m q N width adversary)) := by
  have hrr := succProbability_fixedSecretSearchGame_rerandomizeSearchWord
    (m := searchSamples n q N m) (width := width) noise
    (reduceSearchToDecisionWord κ n m q N width adversary) s
  have hsd := searchToDecisionWord (n := n) (m := m) (q := q) (noise := noise) κ adversary N width
  have hcast : ((N * (m * (n + 1) + n * q * (n + m)) + n : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) =
      ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) +
        (n : ℝ) * ((q : ℝ) / 2 ^ width) := by
    push_cast
    ring
  rw [hcast]
  unfold worstCaseSearchToDecisionWord
  linarith

private theorem exp_mul_add_le_inv_two_pow (a : ℝ) (t : ℕ) :
    (a + 1) * (2 * Real.exp (-(a + (t + 2 : ℕ)))) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
  have h1 : (a + 1) * Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos a)).mpr (by linarith [Real.add_one_le_exp a])
  have h2 : Real.exp (-((t + 2 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
    have h := exp_neg_le_inv_two_pow (t + 2)
    have hpow : ((2 : ℝ) ^ (t + 2))⁻¹ = (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_add, mul_inv]
      norm_num
      ring
    rwa [hpow] at h
  have hsplit : Real.exp (-(a + (t + 2 : ℕ))) = Real.exp (-a) * Real.exp (-((t + 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  calc (a + 1) * (2 * (Real.exp (-a) * Real.exp (-((t + 2 : ℕ) : ℝ))))
      = ((a + 1) * Real.exp (-a)) * (2 * Real.exp (-((t + 2 : ℕ) : ℝ))) := by ring
    _ ≤ 1 * (2 * ((1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹)) :=
        mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by ring

private theorem worstCase_tv_bound_le (n m q N t : ℕ) :
    ((N * (m * (n + 1) + n * q * (n + m)) + n : ℕ) : ℝ) *
        ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
  let A := m * (n + 1) + n * q * (n + m)
  have h1 : ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) ≤
      ((2 : ℝ) ^ (t + 2))⁻¹ := by
    have h := nat_prod_div_two_pow_le N A q t 2
    have hpow : (2 : ℝ) ^ (q + N + A + t + 2) ≤ (2 : ℝ) ^ (searchAmpWidth n m q (n + t) N) :=
      pow_le_pow_right₀ (by norm_num) (by
        dsimp only [searchAmpWidth, A]
        omega)
    have hdiv : (q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N) ≤
        (q : ℝ) / 2 ^ (q + N + A + t + 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hpow
    exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans h
  have h2 : (n : ℝ) * ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) ≤
      ((2 : ℝ) ^ (t + 2))⁻¹ := by
    have hpow : (2 : ℝ) ^ (q + n + (t + 2)) ≤ (2 : ℝ) ^ (searchAmpWidth n m q (n + t) N) :=
      pow_le_pow_right₀ (by norm_num) (by
        dsimp only [searchAmpWidth]
        omega)
    have hdiv : (q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N) ≤
        (q : ℝ) / 2 ^ (q + n + (t + 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hpow
    exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans
      (nat_mul_div_two_pow_le n q (t + 2))
  have hsplit : ((2 : ℝ) ^ (t + 2))⁻¹ + ((2 : ℝ) ^ (t + 2))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
    rw [pow_add, mul_inv]
    norm_num
    ring
  have hcast : ((N * A + n : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) =
      ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) +
        (n : ℝ) * ((q : ℝ) / 2 ^ (searchAmpWidth n m q (n + t) N)) := by
    push_cast
    ring
  change ((N * A + n : ℕ) : ℝ) * _ ≤ _
  rw [hcast]
  linarith

/-- Overwhelming-probability worst-case all-secret search-to-decision (`[Regev2009]` Lemma 4.2):
when `0 < C` and `adversary κ` achieves average-case distinguishing advantage at least `C⁻¹`,
`worstCaseSearchToDecisionWord` with `N = worstCaseSearchTrials n q C t` and
`width = searchAmpWidth n m q (n + t) N` recovers every fixed secret `s : Fin n → ZMod q` with
probability at least `1 - 2 ^ (-t)` (in particular `1 - 2 ^ (-n)` at `t = n`). -/
theorem one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord {n m q κ C t : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hC : 0 < C)
    (hinv : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ))
    (s : Fin n → ZMod q) :
    let N := worstCaseSearchTrials n q C t
    let width := searchAmpWidth n m q (n + t) N
    1 - ((2 : ℝ) ^ t)⁻¹ ≤
      Game.succProbability (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (worstCaseSearchToDecisionWord κ n m q N width adversary)) := by
  dsimp only
  let N := worstCaseSearchTrials n q C t
  let width := searchAmpWidth n m q (n + t) N
  let adv : ℝ := Game.advantage
    (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ))
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      (adversary κ))
  have hadv_sq : ((n * q + t + 2 : ℕ) : ℝ) ≤ (N : ℝ) * adv ^ 2 / 8 := by
    have h1 : 1 ≤ (C : ℝ) * adv := by
      have h1' : 1 ≤ adv * C := (div_le_iff₀ (by positivity)).mp (by
        rw [one_div]
        exact hinv)
      linarith
    have h2 : 1 ≤ (C : ℝ) ^ 2 * adv ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hmul : ((n * q + t + 2 : ℕ) : ℝ) * 8 ≤ (N : ℝ) * adv ^ 2 := by
      calc ((n * q + t + 2 : ℕ) : ℝ) * 8
          = 1 * (8 * ((n * q + t + 2 : ℕ) : ℝ)) := by ring
        _ ≤ ((C : ℝ) ^ 2 * adv ^ 2) * (8 * ((n * q + t + 2 : ℕ) : ℝ)) := by gcongr
        _ = (N : ℝ) * adv ^ 2 := by
            dsimp only [N, worstCaseSearchTrials]
            push_cast
            ring
    linarith
  have hhoeff : (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
    have hle : Real.exp (-(N * adv ^ 2) / 8) ≤ Real.exp (-((n * q : ℝ) + ((t + 2 : ℕ) : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast at hadv_sq ⊢
      linarith
    calc (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8))
        ≤ (n * q + 1 : ℝ) * (2 * Real.exp (-((n * q : ℝ) + ((t + 2 : ℕ) : ℝ)))) := by gcongr
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := exp_mul_add_le_inv_two_pow (n * q) t
  have htv := worstCase_tv_bound_le n m q N t
  have hbound := worstCaseSearchToDecisionWord_succ_ge (n := n) (m := m) (q := q) (noise := noise)
    κ adversary N width s
  change 1 - (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) - _ ≤ _ at hbound
  linarith

/-- Combined concrete `[Regev2009]` Lemmas 4.1 + 4.2: from any distinguisher with per-secret
advantage at least `C_gap⁻¹` on at least a `C_frac⁻¹` fraction of secrets (even with arbitrary
sign cancellations across secrets), composing `worstCaseSearchToDecisionWord` with
`amplifyDistinguisherWord` recovers every fixed secret `s : Fin n → ZMod q` with probability at
least `1 - 2 ^ (-t)`. -/
theorem one_sub_inv_two_pow_le_worstCaseSearchFromGoodFractionWord
    {n m q κ C_gap C_frac t : ℕ} [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (adversary : ℕ → List Bool → ProbComp Bool) (hC_gap : 0 < C_gap) (hC_frac : 0 < C_frac)
    (hfrac : (C_frac : ℝ)⁻¹ ≤
      ((goodSecretSet n m q noise (adversary κ) (C_gap : ℝ)⁻¹).card : ℝ) / ((q : ℝ) ^ n))
    (s : Fin n → ZMod q) :
    let t₁ := C_frac + 2
    let N₁ := ampDistTrials C_gap t₁
    let w₁ := ampDistWidth n m q N₁ t₁
    let D₁ : ℕ → List Bool → ProbComp Bool := fun k w =>
      amplifyDistinguisherWord k n m q N₁ w₁ C_gap adversary w
    let N₂ := worstCaseSearchTrials n q (2 * C_frac) t
    let w₂ := searchAmpWidth n (N₁ * m) q (n + t) N₂
    1 - ((2 : ℝ) ^ t)⁻¹ ≤
      Game.succProbability (fixedSecretSearchGame n (searchSamples n q N₂ (N₁ * m)) q noise s
        (worstCaseSearchToDecisionWord κ n (N₁ * m) q N₂ w₂ D₁)) := by
  dsimp only
  let t₁ := C_frac + 2
  let N₁ := ampDistTrials C_gap t₁
  let w₁ := ampDistWidth n m q N₁ t₁
  let D₁ : ℕ → List Bool → ProbComp Bool := fun k w =>
    amplifyDistinguisherWord k n m q N₁ w₁ C_gap adversary w
  have hadv₁ := advantage_amplifyDistinguisherWord_ge_of_goodFraction (t := t₁) hC_gap noise κ
    adversary hfrac
  exact one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord (m := N₁ * m) (C := 2 * C_frac)
    (t := t) noise D₁ (by omega) ((inv_two_mul_le_goodFrac_amp hC_frac).trans hadv₁) s

/-! ### Asymptotic worst-case search-to-decision theorems (`[Regev2009]` Lemma 4.2) -/

/-- Asymptotic constructive worst-case search-to-decision step after `[Regev2009]` Lemma 4.2
(p. 31, May 2, 2009 author PDF): for unary polynomial-time `n, m, q, t` (`q` prime), any uniform
strict PPT distinguisher with non-negligible `PrimeDecisionLWE` advantage yields a unary
polynomial-time sample schedule `M` and a certified uniform strict PPT solver recovering every
fixed secret `s : Fin (n κ) → ZMod (q κ)` with probability at least `1 - 2 ^ (-t κ)` for
infinitely many `κ`. -/
theorem exists_worstCaseSolver_of_nonnegl_advantage (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (adversary : Distinguisher) (hadversary : IsPPT encBool adversary)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
      (distinguishingGame (uniformEnsemble n m q κ) (adversary κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (t κ))⁻¹ ≤
            Game.succProbability
              (fixedSecretSearchGame (n κ) (M κ) (q κ) (noise κ) s (solver κ)) := by
  obtain ⟨p, hp, hpos, hfreq⟩ := by
    rw [negligible_iff_eventually_le_inv_polynomial] at hnonnegl
    push Not at hnonnegl
    exact hnonnegl
  obtain ⟨c, d, hc_pos, hcd⟩ := exists_poly_upper_pos hp hpos
  let C (κ : ℕ) : ℕ := c * (κ + 1) ^ d
  let N (κ : ℕ) : ℕ := worstCaseSearchTrials (n κ) (q κ) (C κ) (t κ)
  let width (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m κ) (q κ) (n κ + t κ) (N κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  have hC : ComputableInPolyTime C encUnary encUnary := by realize_ppt [C]
  have hN : ComputableInPolyTime N encUnary encUnary := by realize_ppt [N, worstCaseSearchTrials]
  have hwidth : ComputableInPolyTime width encUnary encUnary := by
    realize_ppt [width, searchAmpWidth]
  have hM : ComputableInPolyTime M encUnary encUnary := by realize_ppt [M, searchSamples]
  refine ⟨M, hM,
    fun κ word => worstCaseSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word,
    isPPT_worstCaseSearchToDecisionWord hn hm hq hN hwidth hadversary,
    hfreq.mono fun κ hadv s => ?_⟩
  have hinv : (C κ : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ)
        (fun _ => noise κ) 0) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ) 0)
        (adversary κ)) : ℝ) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by exact_mod_cast hpos κ) (by exact_mod_cast hcd κ)).trans
      hadv.le
  exact one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord (noise κ) adversary
    (by positivity : 0 < C κ) hinv s

/-- Asymptotic combined `[Regev2009]` Lemmas 4.1 + 4.2 step: for unary polynomial-time
`n, m, q, t` (`q` prime), any uniform strict PPT distinguisher achieving inverse-polynomial
per-secret advantage on an inverse-polynomial fraction of secrets infinitely often (even with sign
cancellations) yields a unary polynomial-time sample schedule `M` and a certified uniform strict
PPT solver recovering every fixed secret `s : Fin (n κ) → ZMod (q κ)` with probability at least
`1 - 2 ^ (-t κ)` infinitely often. -/
theorem exists_worstCaseSolver_of_nonnegl_goodFraction (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (adversary : Distinguisher) (hadversary : IsPPT encBool adversary)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ : ℕ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (p_gap κ : ℝ)⁻¹).card : ℝ) /
          ((q κ : ℝ) ^ (n κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (t κ))⁻¹ ≤
            Game.succProbability
              (fixedSecretSearchGame (n κ) (M κ) (q κ) (noise κ) s (solver κ)) := by
  obtain ⟨c₁, d₁, hc₁, hcd₁⟩ := exists_poly_upper_pos hp_gap hp_gap_pos
  obtain ⟨c₂, d₂, hc₂, hcd₂⟩ := exists_poly_upper_pos hp_frac hp_frac_pos
  let C_gap (κ : ℕ) : ℕ := c₁ * (κ + 1) ^ d₁
  let C_frac (κ : ℕ) : ℕ := c₂ * (κ + 1) ^ d₂
  let t₁ (κ : ℕ) : ℕ := C_frac κ + 2
  let N₁ (κ : ℕ) : ℕ := ampDistTrials (C_gap κ) (t₁ κ)
  let w₁ (κ : ℕ) : ℕ := ampDistWidth (n κ) (m κ) (q κ) (N₁ κ) (t₁ κ)
  let m₁ (κ : ℕ) : ℕ := N₁ κ * m κ
  let N₂ (κ : ℕ) : ℕ := worstCaseSearchTrials (n κ) (q κ) (2 * C_frac κ) (t κ)
  let w₂ (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m₁ κ) (q κ) (n κ + t κ) (N₂ κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N₂ κ) (m₁ κ)
  let D₁ : Distinguisher := fun κ w =>
    amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N₁ κ) (w₁ κ) (C_gap κ) adversary w
  have hC_gap : ComputableInPolyTime C_gap encUnary encUnary := by realize_ppt [C_gap]
  have hC_frac : ComputableInPolyTime C_frac encUnary encUnary := by realize_ppt [C_frac]
  have ht₁ : ComputableInPolyTime t₁ encUnary encUnary := by realize_ppt [t₁]
  have hN₁ : ComputableInPolyTime N₁ encUnary encUnary := by realize_ppt [N₁, ampDistTrials]
  have hw₁ : ComputableInPolyTime w₁ encUnary encUnary := by realize_ppt [w₁, ampDistWidth]
  have hm₁ : ComputableInPolyTime m₁ encUnary encUnary := by realize_ppt [m₁]
  have hN₂ : ComputableInPolyTime N₂ encUnary encUnary := by
    realize_ppt [N₂, worstCaseSearchTrials]
  have hw₂ : ComputableInPolyTime w₂ encUnary encUnary := by
    realize_ppt [w₂, searchAmpWidth]
  have hM : ComputableInPolyTime M encUnary encUnary := by realize_ppt [M, searchSamples]
  have hD₁ : IsPPT encBool D₁ :=
    isPPT_amplifyDistinguisherWord hn hm hq hN₁ hw₁ hC_gap hadversary
  refine ⟨M, hM,
    fun κ w => worstCaseSearchToDecisionWord κ (n κ) (m₁ κ) (q κ) (N₂ κ) (w₂ κ) D₁ w,
    isPPT_worstCaseSearchToDecisionWord hn hm₁ hq hN₂ hw₂ hD₁,
    hfreq.mono fun κ hκ s => ?_⟩
  have hsub : goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (p_gap κ : ℝ)⁻¹ ⊆
      goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (C_gap κ : ℝ)⁻¹ := by
    intro s' hs'
    simp only [goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
    exact (inv_anti₀ (by exact_mod_cast hp_gap_pos κ) (by exact_mod_cast hcd₁ κ)).trans hs'
  have hfrac' : (C_frac κ : ℝ)⁻¹ ≤
      ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (C_gap κ : ℝ)⁻¹).card : ℝ) /
        ((q κ : ℝ) ^ (n κ)) := by
    have h1 : (C_frac κ : ℝ)⁻¹ ≤ (p_frac κ : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hp_frac_pos κ) (by exact_mod_cast hcd₂ κ)
    have h2 : ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ)
        (p_gap κ : ℝ)⁻¹).card : ℝ) ≤
        ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (C_gap κ : ℝ)⁻¹).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (h1.trans hκ).trans (div_le_div_of_nonneg_right h2 (by positivity))
  have hadv₁ := advantage_amplifyDistinguisherWord_ge_of_goodFraction (t := t₁ κ)
    (by positivity : 0 < C_gap κ) (noise κ) κ adversary hfrac'
  exact one_sub_inv_two_pow_le_worstCaseSearchToDecisionWord (m := m₁ κ) (C := 2 * C_frac κ)
    (t := t κ) (noise κ) D₁ (by positivity)
    ((inv_two_mul_le_goodFrac_amp (by positivity : 0 < C_frac κ)).trans hadv₁) s

/-- Contrapositive worst-case search-to-decision step after `[Regev2009]` Lemma 4.2 (p. 31, May 2,
2009 author PDF): for unary polynomial-time `n, m, q, t` (`q` prime), if no uniform strict PPT
solver on any unary polynomial-time sample schedule `M` can recover every fixed secret
`s : Fin (n κ) → ZMod (q κ)` with probability at least `1 - 2 ^ (-t κ)` infinitely often, then
`PrimeDecisionLWE n m q noise` holds. -/
theorem primeDecisionLWE_of_no_overwhelming_worstCaseSearch (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hhard : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∀ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver →
        ∀ᶠ κ : ℕ in atTop, ∃ s : Fin (n κ) → ZMod (q κ),
          (Game.succProbability
            (fixedSecretSearchGame (n κ) (M κ) (q κ) (noise κ) s (solver κ)) : ℝ) <
            1 - ((2 : ℝ) ^ (t κ))⁻¹) :
    PrimeDecisionLWE n m q noise := by
  intro adversary hadversary
  by_contra hnonnegl
  obtain ⟨M, hM, solver, hsolver, hfreq⟩ :=
    exists_worstCaseSolver_of_nonnegl_advantage n m q t noise hn hm hq ht adversary hadversary
      hnonnegl
  obtain ⟨κ, hall, s, hlt⟩ := (hfreq.and_eventually (hhard M hM solver hsolver)).exists
  linarith [hall s]

end Cslib.Crypto.PrimeLWE
