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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Worst-case all-secret search-to-decision for prime-modulus LWE

Classical prime-modulus worst-case reductions modeled after `[Regev2009]` Lemmas 4.1 and 4.2,
extending `CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient` from uniform-secret
`PrimeSearchLWE` to worst-case fixed secrets `s : Fin (n κ) → ZMod (q κ)` with `1 - 2 ^ (-κ)`
recovery probability (tracked in `#1213` and `#3673`; no `CslibFrontierResults/` registration is
claimed and no new Prop-valued assumption is added).

* **Fixed-secret games and good-secret averaging (after `[Regev2009]` Lemma 4.1, p. 30):**
  * `fixedSecretEnsemble`, `searchGameForSecret`, and `goodSecretSet`: fixed-secret LWE ensemble,
    fixed-secret search game matching `PrimeModulus.searchGame`, and the finite set of secrets on
    which a distinguisher achieves gap at least `θ`.
  * `advantage_le_avg_fixedSecret`, `goodSecretFraction_ge_of_advantage`, and
    `half_le_goodSecretFraction_of_advantage`: Markov averaging over uniform secrets.
* **Certified secret re-randomization and distinguisher amplification (after Lemma 4.1):**
  * `rerandomizeDistinguisherWord`: single-block uniform strict-PPT secret re-randomizer lifting
    average-case distinguishing advantage uniformly onto every fixed secret `s`.
  * `amplifyDistinguisherWord`, `ampDistTrials`, `ampDistWidth`: uniform strict-PPT two-sample
    empirical gap tester amplifying any good-secret gap `≥ C⁻¹` to `1 - 2 ^ (-t)` acceptance vs.
    `≤ 2 ^ (-t)` uniform acceptance while eliminating sign cancellations across secrets; composes
    with `rerandomizeDistinguisherWord` in `allSecret_exp_bounds_of_avg_advantage`.
* **Worst-case all-secret search-to-decision (after `[Regev2009]` Lemma 4.2, p. 31):**
  * `rerandomizeSearchWord`: uniform strict-PPT worst-case-to-average-case search self-reduction.
  * `one_sub_inv_two_pow_le_reduceSearchToDecisionWord` and
    `one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord`: concrete `1 - 2 ^ (-t)` recovery for
    every fixed secret `s : Fin n → ZMod q` from an average-case or good-fraction distinguisher.
  * `exists_worstCaseSearchSolver_of_nonnegl_advantage`,
    `exists_worstCaseSearchSolver_of_not_primeDecisionLWE`,
    `primeDecisionLWE_of_worstCaseSearch`, and
    `exists_worstCaseSearchSolver_of_nonnegl_goodFraction`: constructive asymptotic reductions for
    infinitely many `κ` using a single fixed unary polynomial-time schedule `M` and uniform strict
    PPT solver `W` (`IsPPT encBits W`).

## Source-to-Lean mapping and deviations

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Lemmas 4.1–4.2
  (pp. 30–31). All reductions are unregistered steps toward `#1213` and `#3673`:
  1. Prime unary modulus `q κ` (`Fact (Nat.Prime (q κ))`, `ComputableInPolyTime q encUnary
     encUnary`) without `q ≤ poly(n)`, arbitrary noise `noise κ`, and single polynomial batch
     `encMatrix` instead of oracle-query LWE.
  2. Uniform strict-PPT distinguishers/solvers (`IsPPT encBool` / `IsPPT encBits`) on framed words
     with `ProbComp.sampleModNat` approximate sampling rather than exact `ZMod q` draws.
  3. Because a non-negligible distinguishing advantage guarantees inverse-polynomial gap only for
     infinitely many `κ` (`∃ᶠ κ in atTop`), the asymptotic worst-case search conclusion quantifies
     over infinitely many `κ` for one fixed solver `W` built from the polynomial witness.

## Main definitions

* `Cslib.Crypto.PrimeLWE.fixedSecretEnsemble`, `Cslib.Crypto.PrimeLWE.searchGameForSecret`,
  `Cslib.Crypto.PrimeLWE.goodSecretSet`
* `Cslib.Crypto.PrimeLWE.rerandomizeDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.rerandomizeSearchWord`
* `Cslib.Crypto.PrimeLWE.ampDistTrials`, `Cslib.Crypto.PrimeLWE.ampDistWidth`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord`

## Main results

* `Cslib.Crypto.PrimeLWE.advantage_le_avg_fixedSecret`,
  `Cslib.Crypto.PrimeLWE.goodSecretFraction_ge_of_advantage`,
  `Cslib.Crypto.PrimeLWE.half_le_goodSecretFraction_of_advantage`
* `Cslib.Crypto.PrimeLWE.isPPTOn_rerandomizeDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.isPPT_rerandomizeDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.advantage_rerandomizeDistinguisherWord_ge`
* `Cslib.Crypto.PrimeLWE.isPPTOn_rerandomizeSearchWord`,
  `Cslib.Crypto.PrimeLWE.isPPT_rerandomizeSearchWord`,
  `Cslib.Crypto.PrimeLWE.succProbability_searchGameForSecret_rerandomizeSearchWord`
* `Cslib.Crypto.PrimeLWE.isPPTOn_amplifyDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.isPPT_amplifyDistinguisherWord`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_uniform_le`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_goodSecret_ge`,
  `Cslib.Crypto.PrimeLWE.amplifyDistinguisherWord_exp_bounds`,
  `Cslib.Crypto.PrimeLWE.advantage_amplifyDistinguisherWord_ge_of_goodFraction`,
  `Cslib.Crypto.PrimeLWE.allSecret_exp_bounds_of_avg_advantage`
* `Cslib.Crypto.PrimeLWE.one_sub_inv_two_pow_le_reduceSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord`,
  `Cslib.Crypto.PrimeLWE.exists_worstCaseSearchSolver_of_nonnegl_advantage`,
  `Cslib.Crypto.PrimeLWE.exists_worstCaseSearchSolver_of_not_primeDecisionLWE`,
  `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_worstCaseSearch`,
  `Cslib.Crypto.PrimeLWE.exists_worstCaseSearchSolver_of_nonnegl_goodFraction`
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability Turing.MultiTapeTM Filter LWE
open scoped ENNReal NNReal _root_.Matrix

/-! ### Fixed-secret ensembles, games, and good-secret Markov averaging -/

/-- Encoded prime-modulus LWE sample ensemble for a fixed secret `s : Fin n → ZMod q`. -/
@[expose] noncomputable def fixedSecretEnsemble (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q) : PMF (List Bool) :=
  (sampleLaw n m q noise s).map (encMatrix m (n + 1) q)

/-- Decomposing `realEnsemble` into uniform choice of `s` followed by `fixedSecretEnsemble`. -/
theorem realEnsemble_eq_bind_fixedSecretEnsemble (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) :
    realEnsemble n m q noise κ =
      (PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind
        (fixedSecretEnsemble (n κ) (m κ) (q κ) (noise κ)) := by
  simp only [realEnsemble, publicMatrixLaw, pmf_norm]
  congr 1
  funext s
  simp only [fixedSecretEnsemble, sampleLaw, pmf_norm]

/-- Fixed-secret prime search-LWE game at a deterministic secret `secret : Fin n → ZMod q`. -/
@[expose] noncomputable def searchGameForSecret (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (secret : Fin n → ZMod q)
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let error ← PMF.pi (fun _ : Fin m => noise)
  let word := encMatrix _ _ _ (publicMatrix publicPart secret error)
  let guessWord ← ProbComp.eval (adversary word)
  return guessWord = encZModVec n q secret

/-- Expressing `searchGameForSecret` via `sampleLaw`. -/
theorem searchGameForSecret_eq_sampleLaw (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q)
    (adversary : List Bool → ProbComp (List Bool)) :
    searchGameForSecret n m q noise s adversary =
      (sampleLaw n m q noise s).bind fun P =>
        (ProbComp.eval (adversary (encMatrix m (n + 1) q P))).map
          fun w => decide (w = encZModVec n q s) := by
  simp only [searchGameForSecret, sampleLaw, PMF.map, pmf_norm]

/-- Averaging `searchGameForSecret` over a uniform secret recovers `searchGame`. -/
theorem searchGame_eq_bind_searchGameForSecret (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (adversary : List Bool → ProbComp (List Bool)) :
    searchGame n m q noise adversary =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        searchGameForSecret n m q noise s adversary := by
  simp only [searchGame, searchGameForSecret]
  rfl

open Classical in
/-- Finite set of secrets `s : Fin n → ZMod q` on which `distinguisher` achieves distinguishing
advantage at least `θ` between `fixedSecretEnsemble` and `uniformEnsemble`. -/
@[expose] noncomputable def goodSecretSet (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (distinguisher : List Bool → ProbComp Bool) (θ : ℝ) :
    Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun s =>
    θ ≤ (Game.advantage
      (distinguishingGame (fixedSecretEnsemble n m q noise s) distinguisher)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        distinguisher) : ℝ)

private theorem card_secret_eq (n q : ℕ) [Fact (Nat.Prime q)] :
    Fintype.card (Fin n → ZMod q) = q ^ n := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Average-case advantage between `realEnsemble` and `uniformEnsemble` is bounded by the uniform
expectation of per-secret advantages over `s : Fin n → ZMod q`. -/
theorem advantage_le_avg_fixedSecret (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (distinguisher : List Bool → ProbComp Bool) :
    (Game.advantage
        (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
          (fun _ => noise) 0) distinguisher)
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          distinguisher) : ℝ) ≤
      (∑ s : Fin n → ZMod q, (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s) distinguisher)
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          distinguisher) : ℝ)) / ((q : ℝ) ^ n) := by
  let u : PMF (Fin n → ZMod q) := PMF.uniformOfFintype _
  let g1 : (Fin n → ZMod q) → Game := fun s =>
    distinguishingGame (fixedSecretEnsemble n m q noise s) distinguisher
  let g2 : (Fin n → ZMod q) → Game := fun _ =>
    distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) distinguisher
  have hreal : distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
      (fun _ => noise) 0) distinguisher = u.bind g1 := by
    rw [distinguishingGame_eq_bind, realEnsemble_eq_bind_fixedSecretEnsemble]
    simp only [u, g1, distinguishingGame_eq_bind, pmf_norm]
  have hunif : distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      distinguisher = u.bind g2 := by
    simp only [g2, PMF.bind_const]
  have htsum := Game.coe_advantage_bind_le_tsum u g1 g2
  have hne : ∑' s : Fin n → ZMod q, u s * (Game.advantage (g1 s) (g2 s) : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← u.tsum_coe]
    exact tsum_le_tsum (fun s => mul_le_of_le_one_right zero_le
      (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)))
  have hreal_le := ENNReal.toReal_mono hne htsum
  rw [← hreal, ← hunif, ENNReal.coe_toReal, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top)]
    at hreal_le
  have hcard : ((Fintype.card (Fin n → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ n := by
    exact_mod_cast card_secret_eq n q
  refine hreal_le.trans_eq ?_
  simp only [u, g1, g2, ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hcard, ENNReal.coe_toReal, inv_mul_eq_div, ← Finset.sum_div]

/-- **Markov averaging on secrets (`[Regev2009]` Lemma 4.1 averaging step):** if a
distinguisher achieves average advantage `ε` between `realEnsemble` and `uniformEnsemble`, then
for every threshold `θ < 1`, at least `(ε - θ) / (1 - θ)` fraction of secrets achieve per-secret
advantage at least `θ`. -/
theorem goodSecretFraction_ge_of_advantage {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (distinguisher : List Bool → ProbComp Bool) {ε θ : ℝ}
    (hθ1 : θ < 1)
    (hadv : ε ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) distinguisher)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        distinguisher) : ℝ)) :
    (ε - θ) / (1 - θ) ≤
      ((goodSecretSet n m q noise distinguisher θ).card : ℝ) / ((q : ℝ) ^ n) := by
  classical
  let G := goodSecretSet n m q noise distinguisher θ
  let a : (Fin n → ZMod q) → ℝ := fun s => (Game.advantage
    (distinguishingGame (fixedSecretEnsemble n m q noise s) distinguisher)
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      distinguisher) : ℝ)
  have hbound (s : Fin n → ZMod q) : a s ≤ if s ∈ G then 1 else θ := by
    split_ifs with hs
    · exact_mod_cast Game.advantage_le_one _ _
    · have hnot : ¬ θ ≤ a s := by simpa only [G, goodSecretSet, Finset.mem_filter,
        Finset.mem_univ, true_and] using hs
      exact (not_le.mp hnot).le
  have hsum_le : ∑ s : Fin n → ZMod q, a s ≤
      ∑ s : Fin n → ZMod q, (if s ∈ G then (1 : ℝ) else θ) :=
    Finset.sum_le_sum fun s _ => hbound s
  have hrhs : ∑ s : Fin n → ZMod q, (if s ∈ G then (1 : ℝ) else θ) =
      (G.card : ℝ) * 1 + (((q ^ n : ℕ) : ℝ) - G.card) * θ := by
    rw [← Finset.sum_add_sum_compl G, Finset.sum_congr rfl fun s hs => ite_eq_left hs,
      Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_compl.mp hs),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ G), card_secret_eq]
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast Nat.Prime.pos Fact.out) n
  have hdiv : ε ≤ ((G.card : ℝ) / (q : ℝ) ^ n) * (1 - θ) + θ := by
    have h1 := hadv.trans (advantage_le_avg_fixedSecret n m q noise distinguisher)
    have hrhs' : ∑ s : Fin n → ZMod q, (if s ∈ G then (1 : ℝ) else θ) =
        (G.card : ℝ) * 1 + ((q : ℝ) ^ n - G.card) * θ := by
      push_cast at hrhs
      exact hrhs
    have h2 : (∑ s : Fin n → ZMod q, a s) / (q : ℝ) ^ n ≤
        ((G.card : ℝ) * 1 + ((q : ℝ) ^ n - G.card) * θ) / (q : ℝ) ^ n :=
      div_le_div_of_nonneg_right (hsum_le.trans_eq hrhs') hqpos.le
    refine h1.trans (h2.trans_eq ?_)
    field_simp
    ring
  rw [div_le_iff₀ (sub_pos.mpr hθ1)]
  linarith

/-- Symmetric `ε / 2` specialization of `goodSecretFraction_ge_of_advantage`. -/
theorem half_le_goodSecretFraction_of_advantage {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (distinguisher : List Bool → ProbComp Bool) {ε : ℝ}
    (hε1 : ε < 2)
    (hadv : ε ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) distinguisher)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        distinguisher) : ℝ)) :
    ε / 2 ≤ ((goodSecretSet n m q noise distinguisher (ε / 2)).card : ℝ) / ((q : ℝ) ^ n) := by
  have h := goodSecretFraction_ge_of_advantage noise distinguisher (by linarith : ε / 2 < 1) hadv
  rcases le_total ε 0 with hε0 | hε0
  · linarith [show (0 : ℝ) ≤ (goodSecretSet n m q noise distinguisher (ε / 2)).card / (q : ℝ) ^ n by
      positivity]
  · refine le_trans ?_ h
    rw [le_div_iff₀ (by linarith : 0 < 1 - ε / 2)]
    nlinarith

/-! ### Computable residue helpers and secret re-randomization -/

/-- Re-randomize decoded LWE matrix rows by adding secret shift `s'` (`b ↦ b + a ⬝ᵥ s'`). -/
private def rerandomizeRows (n m q : ℕ) (block : List (List ℕ)) (s' : List ℕ) :
    List (List ℕ) :=
  (List.range m).map fun i =>
    let row := block.getD i []
    let dot := ((List.range n).map fun c => row.getD (c + 1) 0 * s'.getD c 0).sum
    let b' := (row.getD 0 0 + dot) % q
    let a' := (List.range n).map fun c => row.getD (c + 1) 0 % q
    b' :: a'

/-- Decode a candidate secret vector word and subtract `s'` coordinatewise modulo `q`. -/
private def subVecModWord (n q : ℕ) (s' : List ℕ) (guessWord : List Bool) : List Bool :=
  let gs := (frames guessWord).map fun w => (decodeIntBin w % (q : ℤ)).toNat
  encList encIntBin
    ((List.range n).map fun j => Int.ofNat ((gs.getD j 0 + (q - s'.getD j 0 % q)) % q))

private def sliceBlockRows (m t : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  (rows.drop (t * m)).take m

private noncomputable def uniformModNat (q : ℕ) [NeZero q] : ProbComp ℕ :=
  ZMod.val <$> ProbComp.uniform (ZMod q)

private theorem closeTo_uniformModNat_sampleModNat (width q : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (uniformModNat q)) (ProbComp.eval (ProbComp.sampleModNat width q))
      ((q : ℝ≥0∞) / 2 ^ width) := by
  have h := (closeTo_uniform_sampleModNat width q).map ZMod.val
  have hleft : (PMF.uniformOfFintype (ZMod q)).map ZMod.val = ProbComp.eval (uniformModNat q) := by
    simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform]
  have hright : ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
      ZMod.val = ProbComp.eval (ProbComp.sampleModNat width q) := by
    rw [PMF.map_comp, ProbComp.eval_sampleModNat]
    simp only [PMF.map_comp, Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos q))]
  simpa only [hleft, hright] using h

private theorem encList_encZMod_eq (q : ℕ) [NeZero q] (l : List (ZMod q)) :
    encList (encZMod q) l = encList encIntBin (l.map fun a => (a.val : ℤ)) := by
  rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encIntBin), List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  dsimp only [encZMod, Function.Embedding.coeFn_mk, Function.comp_def]
  rw [ZMod.cast_eq_val]

private theorem encList_encList_encZMod_eq (q : ℕ) [NeZero q] (rs : List (List (ZMod q))) :
    encList (encList (encZMod q)) rs =
      encList (encList encIntBin) (rs.map fun r => r.map fun a => (a.val : ℤ)) := by
  rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encList encIntBin),
    List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => encList_encZMod_eq q r

private theorem encodeNatRows_unflattenRows {m n q : ℕ} [Fact (Nat.Prime q)]
    (flat : Fin (m * (n + 1)) → ZMod q) :
    encodeNatRows (unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val)) =
      encMatrix m (n + 1) q (fun i c => flat ⟨i.val * (n + 1) + c.val, by
        nlinarith [i.isLt, c.isLt]⟩) := by
  dsimp only [encodeNatRows, unflattenRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_encList_encZMod_eq, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) := by nlinarith [him]
  refine List.ext_getElem (by
    simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn]
    rw [Nat.min_eq_left (by omega)]) fun c hc₁ hc₂ => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rfl

private theorem encodeNatRows_rerandomizeRows {n m q : ℕ} [Fact (Nat.Prime q)]
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (s' : Fin n → ZMod q) :
    encodeNatRows (rerandomizeRows n m q
        (List.ofFn fun i => List.ofFn fun c => (block i c).val)
        (List.ofFn fun c => (s' c).val)) =
      encMatrix m (n + 1) q (rerandomizeSecret block s') := by
  dsimp only [encodeNatRows, rerandomizeRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_encList_encZMod_eq, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  rw [List.ofFn_succ, List.map_cons]
  have hdot :
      ((((List.range n).map fun c =>
        ((List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) => (block i c).val).getD i
          []).getD (c + 1) 0 *
          (List.ofFn fun c => (s' c).val).getD c 0).sum : ℕ) : ZMod q) =
        Matrix.mulVec (fun (r' : Fin m) (c : Fin n) => block r' c.succ) s' ⟨i, him⟩ := by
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
    congr 1
    rw [← ZMod.val_natCast (n := q)]
    refine congrArg ZMod.val ?_
    rw [Nat.cast_add, hdot, List.getD_ofFn_eq_dite, dite_eq_left him,
      List.getD_ofFn_eq_dite, dite_eq_left (Nat.succ_pos n)]
    simp only [ZMod.natCast_zmod_val]
    rfl
  · have hcn : c < n := by
      have h := hc₁
      simp only [List.length_cons, List.length_map, List.length_range] at h
      omega
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      rerandomizeSecret, Fin.cons_succ]
    congr 1
    rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
      dite_eq_left (by omega : c + 1 < n + 1), ← ZMod.val_natCast (n := q)]
    refine congrArg ZMod.val ?_
    simp only [ZMod.natCast_zmod_val]
    rfl

private theorem subVecModWord_recover {n q : ℕ} [Fact (Nat.Prime q)]
    (s s' : Fin n → ZMod q) :
    subVecModWord n q (List.ofFn fun j => (s' j).val) (encZModVec n q (s + s')) =
      encZModVec n q s := by
  have hq : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.Prime.pos Fact.out)
  dsimp only [subVecModWord, encZModVec, Function.Embedding.coeFn_mk]
  simp_rw [encList_encZMod_eq]
  rw [frames_encList, List.map_ofFn, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  intro j hj₁ hj₂
  have hjn : j < n := by
    simp only [List.length_map, List.length_range] at hj₁
    exact hj₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  congr 1
  simp only [List.map_ofFn, Function.comp_def, List.getD_ofFn_eq_dite, dite_eq_left hjn]
  rw [decodeIntBin_encIntBin,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ZMod.val_lt _),
    Int.toNat_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (s' ⟨j, hjn⟩))]
  have hval : (((s + s') ⟨j, hjn⟩).val + (q - (s' ⟨j, hjn⟩).val)) % q =
      (s ⟨j, hjn⟩).val := by
    rw [← ZMod.val_natCast (n := q)]
    congr 1
    push_cast [Nat.cast_sub (ZMod.val_lt (s' ⟨j, hjn⟩)).le]
    simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, Pi.add_apply]
    ring
  rw [hval]

private theorem slice_block_decodeZModRows {n m q N : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) (t : Fin N) :
    sliceBlockRows m t.val (decodeZModRows q (encMatrix (N * m) (n + 1) q P)) =
      List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) =>
        (P (finProdFinEquiv (t, i)) c).val := by
  rw [sliceBlockRows, decodeZModRows_encMatrix]
  have hbound : t.val * m + m ≤ N * m := by nlinarith [t.isLt]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  intro i hi₁ hi₂
  have him : i < m := by
    simp only [List.length_ofFn] at hi₂
    exact hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  intro c hc₁ hc₂
  have hc' : c < n + 1 := by
    simp only [List.length_ofFn] at hc₂
    exact hc₂
  simp only [List.getElem_ofFn]
  refine congrArg (fun k => (P k ⟨c, hc'⟩).val) (Fin.ext ?_)
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

private theorem poly_rerandomizeRows {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {block : α → List (List ℕ)} {s' : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hblock : ComputableInPolyTime block input (encList (encList encNat)))
    (hs' : ComputableInPolyTime s' input (encList encNat)) :
    ComputableInPolyTime (fun a => rerandomizeRows (n a) (m a) (q a) (block a) (s' a))
      input (encList (encList encNat)) := by
  have _ := ComputableInPolyTime.binary_sum
  realize_ppt [rerandomizeRows]

private theorem poly_subVecModWord {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {s' : α → List ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hs' : ComputableInPolyTime s' input (encList encNat))
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => subVecModWord (n a) (q a) (s' a) (w a)) input encBits := by
  have _ : ComputableInPolyTime Int.ofNat encNat encIntBin := ComputableInPolyTime.intBin_natCast
  have hgs : ComputableInPolyTime
      (fun a => (frames (w a)).map fun x => (decodeIntBin x % (q a : ℤ)).toNat)
      input (encList encNat) := by
    realize_ppt
  have hmap : ComputableInPolyTime (fun a =>
      let gs := (frames (w a)).map fun x => (decodeIntBin x % (q a : ℤ)).toNat
      (List.range (n a)).map fun j =>
        Int.ofNat ((gs.getD j 0 + (q a - (s' a).getD j 0 % q a)) % q a))
      input (encList encIntBin) := by
    realize_ppt
  simpa only [subVecModWord] using hmap.encoding_comp

/-- Single-block secret re-randomizer for distinguishers: draws `s'` via `ProbComp.sampleModNat`,
shifts `b ↦ b + A *ᵥ s'`, and invokes `adversary κ`. -/
noncomputable def rerandomizeDistinguisherWord (κ n m q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (rerandomizeRows n m q (decodeZModRows q word) s'))

private noncomputable def rerandomizeDistinguisherExact (κ n m q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let s' ← OracleComp.replicate n (uniformModNat q)
  adversary κ (encodeNatRows (rerandomizeRows n m q (decodeZModRows q word) s'))

/-- Uniform strict-PPT certificate for `rerandomizeDistinguisherWord` over arbitrary unary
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
  have _ : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ := poly_rerandomizeRows (hn.comp (ComputableInPolyTime.fst input (encList encNat)))
    (hm.comp (ComputableInPolyTime.fst input (encList encNat)))
    (by realize_ppt : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
      (encProd input (encList encNat)) encNat)
    (computableInPolyTime_decodeZModRows
      (by realize_ppt : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
        (encProd input (encList encNat)) encNat)
      (hword.comp (ComputableInPolyTime.fst input (encList encNat))))
    (ComputableInPolyTime.snd input (encList encNat))
  realize_ppt [rerandomizeDistinguisherWord]

/-- Uniform strict-PPT certificate for `rerandomizeDistinguisherWord`. -/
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

private theorem rerandomizeMatrixEquiv_bind {n m q : ℕ} [Fact (Nat.Prime q)]
    (s' : Fin n → ZMod q) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).map
        (fun P => rerandomizeSecret P s') =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    { toFun := fun P => rerandomizeSecret P s'
      invFun := fun P => rerandomizeSecret P (-s')
      left_inv := fun P => by
        funext i c
        refine Fin.cases ?_ (fun c => ?_) c
        · simp only [rerandomizeSecret, Fin.cons_zero, Fin.cons_succ]
          rw [add_assoc, ← Pi.add_apply, ← Matrix.mulVec_add (fun i c => P i c.succ) s' (-s'),
            add_neg_cancel]
          simp [Matrix.mulVec, dotProduct]
        · simp [rerandomizeSecret]
      right_inv := fun P => by
        funext i c
        refine Fin.cases ?_ (fun c => ?_) c
        · simp only [rerandomizeSecret, Fin.cons_zero, Fin.cons_succ]
          rw [add_assoc, ← Pi.add_apply, ← Matrix.mulVec_add (fun i c => P i c.succ) (-s') s',
            neg_add_cancel]
          simp [Matrix.mulVec, dotProduct]
        · simp [rerandomizeSecret] }

private theorem distinguishingGame_rerandomizeExact_real {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (s : Fin n → ZMod q) :
    distinguishingGame (fixedSecretEnsemble n m q noise s)
        (rerandomizeDistinguisherExact κ n m q adversary) =
      distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) (adversary κ) := by
  have hs' : ProbComp.eval (OracleComp.replicate n (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform n (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  have hshift (A : Matrix (Fin m) (Fin n) (ZMod q)) (e : Fin m → ZMod q) :
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          ProbComp.eval (adversary κ (encMatrix m (n + 1) q (publicMatrix A (s + s') e)))) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          ProbComp.eval (adversary κ (encMatrix m (n + 1) q (publicMatrix A s' e))) := by
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addLeft s), PMF.bind_map]
    rfl
  simp only [distinguishingGame_eq_bind, fixedSecretEnsemble, realEnsemble, publicMatrixLaw,
    sampleLaw, rerandomizeDistinguisherExact, hs', pmf_norm, decodeZModRows_encMatrix,
    encodeNatRows_rerandomizeRows, rerandomizeSecret_publicMatrix, hshift]
  pmf_swap

private theorem distinguishingGame_rerandomizeExact_uniform {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) :
    distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherExact κ n m q adversary) =
      distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ) := by
  have hs' : ProbComp.eval (OracleComp.replicate n (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform n (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  simp only [distinguishingGame_eq_bind, uniformEnsemble, rerandomizeDistinguisherExact, hs',
    pmf_norm, decodeZModRows_encMatrix, encodeNatRows_rerandomizeRows]
  rw [PMF.bind_comm]
  refine (PMF.bind_congr_on_support _ _ _ fun s' _ => ?_).trans (PMF.bind_const _ _)
  have hbm := (PMF.bind_map (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q)))
      (fun M => rerandomizeSecret M s')
      (fun M => ProbComp.eval (adversary κ (encMatrix m (n + 1) q M)))).symm
  simp only [Function.comp_def] at hbm
  rw [hbm, rerandomizeMatrixEquiv_bind s']

/-- `rerandomizeDistinguisherWord` transfers average-case distinguishing advantage between
`realEnsemble` and `uniformEnsemble` uniformly onto every fixed secret `s`, up to
`2 * (n * (q / 2 ^ width))` statistical sampling error. -/
theorem advantage_rerandomizeDistinguisherWord_ge {n m q width : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (s : Fin n → ZMod q) :
    (Game.advantage
        (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
          (fun _ => noise) 0) (adversary κ))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (adversary κ)) : ℝ) - 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ width)) ≤
      (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s)
          (rerandomizeDistinguisherWord κ n m q width adversary))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (rerandomizeDistinguisherWord κ n m q width adversary)) : ℝ) := by
  let tv : ℝ := (n : ℝ) * ((q : ℝ) / 2 ^ width)
  have htv_eq : (n : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width) = ENNReal.ofReal tv := by
    dsimp only [tv]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (pow_pos two_pos width), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hclose (ens : PMF (List Bool)) :
      CloseTo
        (distinguishingGame ens (rerandomizeDistinguisherExact κ n m q adversary))
        (distinguishingGame ens (rerandomizeDistinguisherWord κ n m q width adversary))
        (ENNReal.ofReal tv) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    refine CloseTo.bind_right _ fun w _ => ?_
    simp only [rerandomizeDistinguisherExact, rerandomizeDistinguisherWord, pmf_norm]
    rw [← htv_eq]
    exact ((closeTo_uniformModNat_sampleModNat width q).eval_replicate n).bind_left _
  have h1 := (hclose (fixedSecretEnsemble n m q noise s)).abs_toReal_sub_le
    (by positivity : 0 ≤ tv) {true}
  have h2 := (hclose (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)).abs_toReal_sub_le
    (by positivity : 0 ≤ tv) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability, ← Game.coe_succProbability,
    distinguishingGame_rerandomizeExact_real] at h1
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability, ← Game.coe_succProbability,
    distinguishingGame_rerandomizeExact_uniform] at h2
  rw [Game.coe_advantage, Game.coe_advantage]
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  have habs :
      |(Game.succProbability (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m)
          (fun _ => q) (fun _ => noise) 0) (adversary κ)) : ℝ) -
        Game.succProbability (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m)
          (fun _ => q) 0) (adversary κ))| ≤
      |(Game.succProbability (distinguishingGame (fixedSecretEnsemble n m q noise s)
          (rerandomizeDistinguisherWord κ n m q width adversary)) : ℝ) -
        Game.succProbability (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m)
          (fun _ => q) 0) (rerandomizeDistinguisherWord κ n m q width adversary))| + 2 * tv := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [le_abs_self ((Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n m q noise s) (rerandomizeDistinguisherWord κ n m q width
          adversary)) : ℝ) - Game.succProbability (distinguishingGame (uniformEnsemble
        (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherWord κ n m q width adversary))),
        neg_le_abs ((Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n m q noise s) (rerandomizeDistinguisherWord κ n m q width
          adversary)) : ℝ) - Game.succProbability (distinguishingGame (uniformEnsemble
        (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherWord κ n m q width adversary)))]
    · linarith [le_abs_self ((Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n m q noise s) (rerandomizeDistinguisherWord κ n m q width
          adversary)) : ℝ) - Game.succProbability (distinguishingGame (uniformEnsemble
        (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherWord κ n m q width adversary))),
        neg_le_abs ((Game.succProbability (distinguishingGame
        (fixedSecretEnsemble n m q noise s) (rerandomizeDistinguisherWord κ n m q width
          adversary)) : ℝ) - Game.succProbability (distinguishingGame (uniformEnsemble
        (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (rerandomizeDistinguisherWord κ n m q width adversary)))]
  linarith

/-- Standalone worst-case-to-average-case search self-reduction: draws `s'` via
`ProbComp.sampleModNat`, shifts the input sample secret to `s + s'`, invokes `solver`, and
subtracts `s'` modulo `q`. -/
noncomputable def rerandomizeSearchWord (n m q width : ℕ)
    (solver : List Bool → ProbComp (List Bool)) (word : List Bool) : ProbComp (List Bool) := do
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let guessWord ← solver (encodeNatRows (rerandomizeRows n m q (decodeZModRows q word) s'))
  return subVecModWord n q s' guessWord

private noncomputable def rerandomizeSearchExact (n m q : ℕ) [NeZero q]
    (solver : List Bool → ProbComp (List Bool)) (word : List Bool) : ProbComp (List Bool) := do
  let s' ← OracleComp.replicate n (uniformModNat q)
  let guessWord ← solver (encodeNatRows (rerandomizeRows n m q (decodeZModRows q word) s'))
  return subVecModWord n q s' guessWord

/-- Uniform strict-PPT certificate for `rerandomizeSearchWord` over arbitrary unary
polynomial-time parameter schedules and uniform strict-PPT solvers. -/
@[program_certificate]
theorem isPPTOn_rerandomizeSearchWord {α : Type} {input : α ↪ List Bool}
    {κ n m q width : α → ℕ} {word : α → List Bool}
    {solver : ℕ → List Bool → ProbComp (List Bool)}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hsolver : IsPPT encBits solver) :
    IsPPTOn input encBits fun a =>
      rerandomizeSearchWord (n a) (m a) (q a) (width a) (solver (κ a)) (word a) := by
  have _ := ComputableInPolyTime.binary_sum
  have _ : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ := poly_rerandomizeRows (hn.comp (ComputableInPolyTime.fst input (encList encNat)))
    (hm.comp (ComputableInPolyTime.fst input (encList encNat)))
    (by realize_ppt : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
      (encProd input (encList encNat)) encNat)
    (computableInPolyTime_decodeZModRows
      (by realize_ppt : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
        (encProd input (encList encNat)) encNat)
      (hword.comp (ComputableInPolyTime.fst input (encList encNat))))
    (ComputableInPolyTime.snd input (encList encNat))
  have _ := poly_subVecModWord
    (hn.comp (ComputableInPolyTime.fst input (encList encNat) |>.comp
      (ComputableInPolyTime.fst (encProd input (encList encNat)) encBits)))
    (by realize_ppt : ComputableInPolyTime (fun p : (α × List ℕ) × List Bool => q p.1.1)
      (encProd (encProd input (encList encNat)) encBits) encNat)
    (ComputableInPolyTime.snd input (encList encNat) |>.comp
      (ComputableInPolyTime.fst (encProd input (encList encNat)) encBits))
    (ComputableInPolyTime.snd (encProd input (encList encNat)) encBits)
  realize_ppt [rerandomizeSearchWord]

/-- Uniform strict-PPT certificate for `rerandomizeSearchWord`. -/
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
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hsolver

/-- `rerandomizeSearchWord` solves `searchGameForSecret` on every fixed secret `s` with at least
the uniform-secret `searchGame` success probability of `solver`, minus `n * (q / 2 ^ width)` TV
error. -/
theorem succProbability_searchGameForSecret_rerandomizeSearchWord {n m q width : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (solver : List Bool → ProbComp (List Bool)) (s : Fin n → ZMod q) :
    (Game.succProbability (searchGame n m q noise solver) : ℝ) -
        ((n : ℝ) * ((q : ℝ) / 2 ^ width)) ≤
      Game.succProbability (searchGameForSecret n m q noise s
        (rerandomizeSearchWord n m q width solver)) := by
  let tv : ℝ := (n : ℝ) * ((q : ℝ) / 2 ^ width)
  have hENN : (n : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width) = ENNReal.ofReal tv := by
    dsimp only [tv]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (pow_pos two_pos width), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hclose : CloseTo (searchGameForSecret n m q noise s (rerandomizeSearchExact n m q solver))
      (searchGameForSecret n m q noise s (rerandomizeSearchWord n m q width solver))
      (ENNReal.ofReal tv) := by
    simp only [searchGameForSecret, rerandomizeSearchExact, rerandomizeSearchWord, pmf_norm]
    refine CloseTo.bind_right _ fun A _ => CloseTo.bind_right _ fun e _ => ?_
    rw [← hENN]
    exact ((closeTo_uniformModNat_sampleModNat width q).eval_replicate n).bind_left fun s' =>
      (ProbComp.eval (solver (encodeNatRows (rerandomizeRows n m q
        (decodeZModRows q (encMatrix m (n + 1) q (publicMatrix A s e))) s')))).map
        fun guessWord => decide (subVecModWord n q s' guessWord = encZModVec n q s)
  have hexact_le : (searchGame n m q noise solver) true ≤
      (searchGameForSecret n m q noise s (rerandomizeSearchExact n m q solver)) true := by
    have hs' : ProbComp.eval (OracleComp.replicate n (uniformModNat q)) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
      ProbComp.eval_replicate_of_uniform n (uniformModNat q) ZMod.val
        (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
    have hrelabel : searchGame n m q noise solver =
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
          (PMF.pi fun _ : Fin m => noise).bind fun e =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
              (ProbComp.eval (solver (encMatrix m (n + 1) q (publicMatrix A (s + s') e)))).bind
                fun w => PMF.pure (decide (w = encZModVec n q (s + s'))) := by
      simp only [searchGame, pmf_norm]
      pmf_swap with A e
      relabel_uniform (Equiv.addLeft s)
    simp only [searchGameForSecret, rerandomizeSearchExact, hs', pmf_norm,
      decodeZModRows_encMatrix, encodeNatRows_rerandomizeRows, rerandomizeSecret_publicMatrix]
    rw [hrelabel]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun A _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun e _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun s' _ =>
          Probability.PMF.bind_apply_mono_on_support _ _ fun w _ => ?_
    by_cases hw : w = encZModVec n q (s + s')
    · simp only [hw, PMF.pure_apply, decide_true, ↓reduceIte, subVecModWord_recover, le_rfl]
    · simp [hw]
  have hdiff := hclose.abs_toReal_sub_le (by positivity : 0 ≤ tv) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, ← Game.coe_succProbability] at hdiff
  have hexact_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hexact_le
  rw [← Game.coe_succProbability, ← Game.coe_succProbability] at hexact_real
  linarith [(abs_le.mp hdiff).right]

/-! ### Certified PPT distinguisher amplification (`[Regev2009]` Lemma 4.1) -/

private def countDist (a b : ℕ) : ℕ :=
  if a < b then b - a else a - b

/-- Canonical trial count `8 * C ^ 2 * (t + 3)` amplifying a gap `≥ C⁻¹` to error `≤ 2 ^ (-t)`. -/
@[expose] def ampDistTrials (C t : ℕ) : ℕ := 8 * C ^ 2 * (t + 3)

/-- Canonical bit width `q + N + m * (n + 1) + t + 3` bounding sampling TV error by `2 ^ (-t)`. -/
@[expose] def ampDistWidth (n m q N t : ℕ) : ℕ := q + N + m * (n + 1) + t + 3

/-- Certified uniform strict-PPT two-sample distinguisher amplifier: compares empirical acceptance
counts of `adversary κ` across `N` disjoint `m`-row blocks against `N` fresh approximate uniform
blocks, accepting iff `|cR - cU| ≥ N / (2 * C)`. -/
noncomputable def amplifyDistinguisherWord (κ n m q N width C : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let resR ← (List.range N).mapM fun t =>
    adversary κ (encodeNatRows (sliceBlockRows m t rows))
  let cR := resR.count true
  let cU ← OracleComp.countTrue N do
    let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
    adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))
  return decide (N ≤ 2 * C * countDist cR cU)

private noncomputable def ampUniformTrialExact (κ m n q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (uniformModNat q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

private noncomputable def amplifyDistinguisherExact (κ n m q N C : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool := do
  let rows := decodeZModRows q word
  let resR ← (List.range N).mapM fun t =>
    adversary κ (encodeNatRows (sliceBlockRows m t rows))
  let cU ← OracleComp.countTrue N (ampUniformTrialExact κ m n q adversary)
  return decide (N ≤ 2 * C * countDist (resR.count true) cU)

/-- Uniform strict-PPT certificate for `amplifyDistinguisherWord`. -/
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
  have _ : ComputableInPolyTime (fun a => m a * (n a + 1)) input encUnary := by realize_ppt
  have _ : IsPPTOn (encProd input encUnary) encBool fun p =>
      adversary (κ p.1) (encodeNatRows (sliceBlockRows (m p.1) p.2
        (decodeZModRows (q p.1) (word p.1)))) := by
    have _ := computableInPolyTime_decodeZModRows
      (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => q p.1)
        (encProd input encUnary) encNat)
      (hword.comp (ComputableInPolyTime.fst input encUnary))
    realize_ppt [sliceBlockRows]
  have _ : IsPPTOn input (encList encBool) fun a =>
      (List.range (N a)).mapM fun t =>
        adversary (κ a) (encodeNatRows (sliceBlockRows (m a) t
          (decodeZModRows (q a) (word a)))) :=
    IsPPTOn.mapMWith (element := encUnary) (output := encBool) (by realize_ppt) (by realize_ppt)
  realize_ppt [amplifyDistinguisherWord, unflattenRows, countDist]

/-- Uniform strict-PPT certificate for `amplifyDistinguisherWord` over security parameter `κ`. -/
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
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    hadversary

private theorem closeTo_amplifyDistinguisherExact_word (κ n m q N width C : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) :
    CloseTo (ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary word))
      (ProbComp.eval (amplifyDistinguisherWord κ n m q N width C adversary word))
      (((N * (m * (n + 1)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold amplifyDistinguisherExact amplifyDistinguisherWord ampUniformTrialExact
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun resR _ => ?_
  unfold OracleComp.countTrue
  simp only [ProbComp.eval_map]
  have htrial : CloseTo (ProbComp.eval do
        let flat ← OracleComp.replicate (m * (n + 1)) (uniformModNat q)
        adversary κ (encodeNatRows (unflattenRows m (n + 1) flat)))
      (ProbComp.eval do
        let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
        adversary κ (encodeNatRows (unflattenRows m (n + 1) flat)))
      (((m * (n + 1) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [ProbComp.eval_bind]
    exact ((closeTo_uniformModNat_sampleModNat width q).eval_replicate (m * (n + 1))).bind_left _
  have hcnt := ((htrial.eval_replicate N).map (List.count true)).bind_left
    (fun cU => PMF.pure (decide (N ≤ 2 * C * countDist (resR.count true) cU)))
  refine hcnt.mono ?_
  push_cast
  ring_nf
  rfl

private theorem eval_ampUniformTrialExact (κ m n q : ℕ) [Fact (Nat.Prime q)]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    ProbComp.eval (ampUniformTrialExact κ m n q adversary) =
      uniformLaw (fun M => adversary κ (encMatrix m (n + 1) q M)) := by
  unfold ampUniformTrialExact uniformLaw
  rw [ProbComp.eval_bind]
  have hrep : ProbComp.eval (OracleComp.replicate (m * (n + 1)) (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin (m * (n + 1)) → ZMod q)).map
        fun flat => List.ofFn fun k => (flat k).val :=
    ProbComp.eval_replicate_of_uniform (m * (n + 1)) (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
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
  rw [hrep]
  relabel_uniform e with flat
  exact congrArg (fun w => ProbComp.eval (adversary κ w)) (encodeNatRows_unflattenRows flat)

private theorem sum_toNat_eq_trueCount {N : ℕ} (x : Fin N → Bool) :
    (∑ i : Fin N, (x i).toNat) = trueCount x := by
  unfold trueCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i
  · rfl
  · rfl

private theorem list_count_ofFn_true {N : ℕ} (x : Fin N → Bool) :
    (List.ofFn x).count true = trueCount x :=
  (BitString.count_true_ofFn x).trans
    ((BitString.weight_eq_sum_toNat x).trans (sum_toNat_eq_trueCount x))

private theorem eval_amplifyDistinguisherExact_block {n m q N C : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) :
    ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
        (encMatrix (N * m) (n + 1) q P)) =
      (PMF.pi fun t : Fin N => ProbComp.eval (adversary κ (encMatrix m (n + 1) q
          fun i c => P (finProdFinEquiv (t, i)) c))).bind fun xR =>
        (PMF.pi fun _ : Fin N => uniformLaw fun M =>
            adversary κ (encMatrix m (n + 1) q M)).bind fun xU =>
          PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU))) := by
  unfold amplifyDistinguisherExact
  simp only [pmf_norm]
  rw [ProbComp.eval_countTrue, eval_ampUniformTrialExact]
  have hR : ProbComp.eval ((List.range N).mapM fun t =>
      adversary κ (encodeNatRows (sliceBlockRows m t
        (decodeZModRows q (encMatrix (N * m) (n + 1) q P))))) =
      (PMF.pi fun t : Fin N => ProbComp.eval (adversary κ (encMatrix m (n + 1) q
        fun i c => P (finProdFinEquiv (t, i)) c))).map List.ofFn := by
    rw [ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi]
    congr 2
    funext t
    rw [slice_block_decodeZModRows]
    simp only [encodeNatRows, encMatrix, Function.Embedding.coeFn_mk, encList_encList_encZMod_eq,
      show (Int.ofNat : ℕ → ℤ) = Nat.cast from rfl, List.map_ofFn, Function.comp_def]
  rw [hR, PMF.bind_map]
  refine congrArg _ (funext fun xR => ?_)
  simp only [Function.comp_def, list_count_ofFn_true, sum_toNat_eq_trueCount, PMF.bind_map]

private theorem dist_pi_amplifyExact_eq {n m q N C : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (rowLaw_μ : PMF (Fin (n + 1) → ZMod q)) :
    let D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
    let μ := (PMF.pi fun _ : Fin m => rowLaw_μ).bind fun M => ProbComp.eval (D M)
    ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map (encMatrix (N * m) (n + 1) q)).bind
        (fun w => ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary w)) =
      (PMF.pi fun _ : Fin N => μ).bind fun xR =>
        (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
          PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU))) := by
  intro D μ
  have hev₁ : ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map (encMatrix (N * m) (n + 1) q)).bind
        (fun w => ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary w)) =
      (PMF.pi fun _ : Fin (N * m) => rowLaw_μ).bind fun P =>
        ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary
          (encMatrix (N * m) (n + 1) q P)) :=
    PMF.bind_map _ _ _
  have hev₂ : ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
        (fun P t i => P (finProdFinEquiv (t, i)))).bind (fun B =>
        (PMF.pi fun t : Fin N => ProbComp.eval (D (B t))).bind fun xR =>
          (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
            PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU)))) =
      (PMF.pi fun _ : Fin (N * m) => rowLaw_μ).bind fun P =>
        (PMF.pi fun t : Fin N => ProbComp.eval (D fun i c => P (finProdFinEquiv (t, i)) c)).bind
          fun xR => (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
            PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU))) :=
    PMF.bind_map _ _ _
  have hev : ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map (encMatrix (N * m) (n + 1) q)).bind
        (fun w => ProbComp.eval (amplifyDistinguisherExact κ n m q N C adversary w)) =
      ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
        (fun P t i => P (finProdFinEquiv (t, i)))).bind fun B =>
        (PMF.pi fun t : Fin N => ProbComp.eval (D (B t))).bind fun xR =>
          (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
            PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU))) :=
    hev₁.trans ((congrArg ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).bind)
      (funext fun P => eval_amplifyDistinguisherExact_block κ adversary P)).trans hev₂.symm)
  rw [hev, Probability.PMF.pi_map_finProdFinEquiv]
  have hpi : (PMF.pi fun _ : Fin N => PMF.pi fun _ : Fin m => rowLaw_μ).bind
      (fun B => PMF.pi fun t : Fin N => ProbComp.eval (D (B t))) =
      PMF.pi fun _ : Fin N => μ :=
    (Probability.PMF.pi_bind (fun _ : Fin N => PMF.pi fun _ : Fin m => rowLaw_μ)
      (fun _ M => ProbComp.eval (D M))).symm
  have hassoc := (PMF.bind_bind (PMF.pi fun _ : Fin N => PMF.pi fun _ : Fin m => rowLaw_μ)
    (fun B => PMF.pi fun t : Fin N => ProbComp.eval (D (B t)))
    (fun xR => (PMF.pi fun _ : Fin N => uniformLaw D).bind fun xU =>
      PMF.pure (decide (N ≤ 2 * C * countDist (trueCount xR) (trueCount xU))))).symm
  rw [hassoc, hpi]

private theorem two_sample_product_le {N : ℕ} (μ₁ μ₂ : PMF Bool)
    (P : (Fin N → Bool) → (Fin N → Bool) → Bool) (b : Bool)
    (bad₁ bad₂ : Set (Fin N → Bool))
    (hbad : ∀ x₁ x₂, P x₁ x₂ = b → x₁ ∈ bad₁ ∨ x₂ ∈ bad₂) :
    ((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ => PMF.pure (P x₁ x₂)) b ≤
      (PMF.pi fun _ : Fin N => μ₁).toOuterMeasure bad₁ +
        (PMF.pi fun _ : Fin N => μ₂).toOuterMeasure bad₂ := by
  classical
  let P₁ := PMF.pi fun _ : Fin N => μ₁
  let P₂ := PMF.pi fun _ : Fin N => μ₂
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have hpt (x₁ : Fin N → Bool) :
      P₁ x₁ * ((P₂.bind fun x₂ => PMF.pure (P x₁ x₂)) b) ≤
        bad₁.indicator P₁ x₁ + P₁ x₁ * ∑' x₂, bad₂.indicator P₂ x₂ := by
    by_cases h1 : x₁ ∈ bad₁
    · rw [Set.indicator_of_mem h1]
      calc P₁ x₁ * ((P₂.bind fun x₂ => PMF.pure (P x₁ x₂)) b)
          ≤ P₁ x₁ * 1 := mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = P₁ x₁ := mul_one _
        _ ≤ P₁ x₁ + P₁ x₁ * ∑' x₂, bad₂.indicator P₂ x₂ := le_self_add
    · rw [Set.indicator_of_notMem h1, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply]
      refine tsum_le_tsum fun x₂ => ?_
      by_cases hp : P x₁ x₂ = b
      · have h2 := (hbad x₁ x₂ hp).resolve_left h1
        simp [hp, Set.indicator_of_mem h2]
      · simp [Ne.symm hp]
  calc ∑' x₁, P₁ x₁ * ((P₂.bind fun x₂ => PMF.pure (P x₁ x₂)) b)
      ≤ ∑' x₁, (bad₁.indicator P₁ x₁ + P₁ x₁ * ∑' x₂, bad₂.indicator P₂ x₂) := tsum_le_tsum hpt
    _ = (∑' x₁, bad₁.indicator P₁ x₁) + ∑' x₂, bad₂.indicator P₂ x₂ := by
        rw [tsum_add, ENNReal.tsum_mul_right, P₁.tsum_coe, one_mul]

private theorem countDist_eq_abs (a b : ℕ) : (countDist a b : ℝ) = |(a : ℝ) - b| := by
  unfold countDist
  split_ifs with h
  · rw [Nat.cast_sub h.le, abs_of_nonpos (by exact_mod_cast (by omega : (a : ℤ) - b ≤ 0))]
    ring
  · rw [Nat.cast_sub (not_lt.mp h),
      abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ (a : ℤ) - b))]

private theorem hoeffding_bad_sum_le {N C : ℕ} (hN : 0 < N) (hC : 0 < C) (μ₁ μ₂ : PMF Bool) :
    let γ : ℝ := (N : ℝ) / (4 * (C : ℝ))
    let bad (p : ℝ) : Set (Fin N → Bool) := {x | γ ≤ |(trueCount x : ℝ) - (N : ℝ) * p|}
    (PMF.pi fun _ : Fin N => μ₁).toOuterMeasure (bad (μ₁ true).toReal) +
        (PMF.pi fun _ : Fin N => μ₂).toOuterMeasure (bad (μ₂ true).toReal) ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2))) := by
  intro γ bad
  have hγ : 0 ≤ γ := by positivity
  have htail (μ : PMF Bool) :
      ((PMF.pi fun _ : Fin N => μ).toOuterMeasure (bad (μ true).toReal)).toReal ≤
        2 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) := by
    refine (Probability.PMF.iid_bool_count_far_le hN μ hγ).trans_eq ?_
    congr 2
    have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [γ]
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal
      (PMF.toOuterMeasure_ne_top (PMF.pi fun _ : Fin N => μ₁) (bad (μ₁ true).toReal)),
    ← ENNReal.ofReal_toReal
      (PMF.toOuterMeasure_ne_top (PMF.pi fun _ : Fin N => μ₂) (bad (μ₂ true).toReal)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith [htail μ₁, htail μ₂])

private theorem two_sample_hoeffding_far {N C : ℕ} (hN : 0 < N) (hC : 0 < C)
    (μ₁ μ₂ : PMF Bool) :
    let P (x₁ x₂ : Fin N → Bool) : Bool :=
      decide (N ≤ 2 * C * countDist (trueCount x₁) (trueCount x₂))
    let bound := ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)))
    (μ₁ = μ₂ → ((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ => PMF.pure (P x₁ x₂)) true ≤ bound) ∧
    ((C : ℝ)⁻¹ ≤ |(μ₁ true).toReal - (μ₂ true).toReal| →
      ((PMF.pi fun _ : Fin N => μ₁).bind fun x₁ =>
        (PMF.pi fun _ : Fin N => μ₂).bind fun x₂ => PMF.pure (P x₁ x₂)) false ≤ bound) := by
  intro P bound
  let p₁ := (μ₁ true).toReal
  let p₂ := (μ₂ true).toReal
  let γ : ℝ := (N : ℝ) / (4 * (C : ℝ))
  let bad (p : ℝ) : Set (Fin N → Bool) := {x | γ ≤ |(trueCount x : ℝ) - (N : ℝ) * p|}
  have h2γ : γ + γ = (N : ℝ) / (2 * (C : ℝ)) := by
    dsimp only [γ]
    ring
  have hsum_bd := hoeffding_bad_sum_le hN hC μ₁ μ₂
  constructor
  · intro heq
    refine (two_sample_product_le μ₁ μ₂ P true (bad p₁) (bad p₂) fun x₁ x₂ hp => ?_).trans hsum_bd
    by_contra! hnot
    simp only [bad, Set.mem_ofPred_eq, not_le] at hnot
    have hnat : N ≤ 2 * C * countDist (trueCount x₁) (trueCount x₂) := of_decide_eq_true hp
    have hle : (N : ℝ) ≤ 2 * (C : ℝ) * |(trueCount x₁ : ℝ) - trueCount x₂| := by
      have hr : (N : ℝ) ≤ 2 * (C : ℝ) * (countDist (trueCount x₁) (trueCount x₂) : ℝ) := by
        exact_mod_cast hnat
      rwa [countDist_eq_abs] at hr
    have htri := abs_sub_le (trueCount x₁ : ℝ) ((N : ℝ) * p₁) (trueCount x₂ : ℝ)
    rw [abs_sub_comm ((N : ℝ) * p₁) (trueCount x₂ : ℝ)] at htri
    have h2 : (N : ℝ) / (2 * (C : ℝ)) ≤ |(trueCount x₁ : ℝ) - trueCount x₂| :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mpr (by linarith)
    have hp12 : p₁ = p₂ := by simp [p₁, p₂, heq]
    rw [← hp12] at hnot
    linarith [hnot.1, hnot.2, htri, h2, h2γ]
  · intro hgap
    refine (two_sample_product_le μ₁ μ₂ P false (bad p₁) (bad p₂) fun x₁ x₂ hp => ?_).trans hsum_bd
    by_contra! hnot
    simp only [bad, Set.mem_ofPred_eq, not_le] at hnot
    have hlt : |(trueCount x₁ : ℝ) - trueCount x₂| < (N : ℝ) / (2 * (C : ℝ)) := by
      have hn : countDist (trueCount x₁) (trueCount x₂) * (2 * C) < N := by
        have hfalse := of_decide_eq_false hp
        nlinarith
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C), ← countDist_eq_abs]
      exact_mod_cast hn
    have hNgap : (N : ℝ) / (C : ℝ) ≤ |(N : ℝ) * p₁ - (N : ℝ) * p₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg N)
    have htri := abs_sub_le ((N : ℝ) * p₁) (trueCount x₁ : ℝ) ((N : ℝ) * p₂)
    have htri2 := abs_sub_le (trueCount x₁ : ℝ) (trueCount x₂ : ℝ) ((N : ℝ) * p₂)
    rw [abs_sub_comm ((N : ℝ) * p₁) (trueCount x₁ : ℝ)] at htri
    have hsub : (N : ℝ) / (C : ℝ) - (γ + γ) = (N : ℝ) / (2 * (C : ℝ)) := by
      dsimp only [γ]
      ring
    linarith [hnot.1, hnot.2, hlt, hNgap, htri, htri2, hsub]

private theorem amplifyDistinguisherWord_bound_core {n m q N width C : ℕ} [Fact (Nat.Prime q)]
    (adversary : ℕ → List Bool → ProbComp Bool) (κ : ℕ)
    (rowLaw_μ : PMF (Fin (n + 1) → ZMod q))
    (b : Bool)
    (hex : ((PMF.pi fun _ : Fin N => (PMF.pi fun _ : Fin m => rowLaw_μ).bind fun M =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q M))).bind fun x₁ =>
      (PMF.pi fun _ : Fin N => uniformLaw fun M =>
          adversary κ (encMatrix m (n + 1) q M)).bind fun x₂ =>
        PMF.pure (decide (N ≤ 2 * C * countDist (trueCount x₁) (trueCount x₂)))) b ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)))) :
    ((distinguishingGame ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
        (encMatrix (N * m) (n + 1) q))
      (amplifyDistinguisherWord κ n m q N width C adversary)) b).toReal ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
  let tv : ℝ := ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)
  have hENN : ((N * (m * (n + 1)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width) = ENNReal.ofReal tv := by
    dsimp only [tv]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (pow_pos two_pos width), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hclose : CloseTo
      (distinguishingGame ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
          (encMatrix (N * m) (n + 1) q))
        (amplifyDistinguisherExact κ n m q N C adversary))
      (distinguishingGame ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
          (encMatrix (N * m) (n + 1) q))
        (amplifyDistinguisherWord κ n m q N width C adversary))
      (ENNReal.ofReal tv) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    refine CloseTo.bind_right _ fun w _ => ?_
    rw [← hENN]
    exact closeTo_amplifyDistinguisherExact_word κ n m q N width C adversary w
  have hex' : (distinguishingGame ((PMF.pi fun _ : Fin (N * m) => rowLaw_μ).map
      (encMatrix (N * m) (n + 1) q))
      (amplifyDistinguisherExact κ n m q N C adversary)) b ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2))) := by
    rw [distinguishingGame_eq_bind, Cslib.Probability.PMF.monad_bind_eq_bind,
      dist_pi_amplifyExact_eq]
    exact hex
  have hex_real := ENNReal.toReal_le_of_le_ofReal (by positivity) hex'
  have hdiff := hclose.abs_toReal_sub_le (by positivity : 0 ≤ tv) {b}
  simp only [PMF.toOuterMeasure_apply_singleton] at hdiff
  linarith [(abs_le.mp hdiff).left]

private theorem pi_uniform_eq_matrix_uniform {r c q : ℕ} [Fact (Nat.Prime q)] :
    (PMF.pi fun _ : Fin r => PMF.uniformOfFintype (Fin c → ZMod q)) =
      PMF.uniformOfFintype (Matrix (Fin r) (Fin c) (ZMod q)) := by
  refine PMF.ext fun (M : Matrix (Fin r) (Fin c) (ZMod q)) => ?_
  have hpi : (PMF.pi fun _ : Fin r => PMF.uniformOfFintype (Fin c → ZMod q))
      (fun i j => M i j) =
      ((q : ℝ≥0∞) ^ c)⁻¹ ^ r := by
    simp only [PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  have hunif : PMF.uniformOfFintype (Matrix (Fin r) (Fin c) (ZMod q)) M =
      (((q : ℝ≥0∞) ^ c) ^ r)⁻¹ := by
    rw [PMF.uniformOfFintype_apply,
      show Fintype.card (Matrix (Fin r) (Fin c) (ZMod q)) =
        Fintype.card (Fin r → Fin c → ZMod q) from rfl]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  have hpow : (((q : ℝ≥0∞) ^ c)⁻¹) ^ r = (((q : ℝ≥0∞) ^ c) ^ r)⁻¹ :=
    (ENNReal.inv_pow).symm
  exact hpi.trans (hpow.trans hunif.symm)

/-- Concrete upper bound on false positives of `amplifyDistinguisherWord` on `uniformEnsemble`. -/
theorem amplifyDistinguisherWord_uniform_le {n m q N width C : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (hN : 0 < N) (hC : 0 < C) :
    (Game.succProbability (distinguishingGame
        (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
        (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
  have hunif : uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0 =
      (PMF.pi fun _ : Fin (N * m) => PMF.uniformOfFintype (Fin (n + 1) → ZMod q)).map
        (encMatrix (N * m) (n + 1) q) := by
    simp only [uniformEnsemble, pi_uniform_eq_matrix_uniform]
  rw [Game.coe_succProbability, hunif]
  refine amplifyDistinguisherWord_bound_core adversary κ _ true ?_
  have hu : ((PMF.pi fun _ : Fin m => PMF.uniformOfFintype (Fin (n + 1) → ZMod q)).bind fun M =>
        ProbComp.eval (adversary κ (encMatrix m (n + 1) q M))) =
      uniformLaw fun M => adversary κ (encMatrix m (n + 1) q M) := by
    rw [pi_uniform_eq_matrix_uniform]
    rfl
  exact (two_sample_hoeffding_far hN hC _ _).1 hu

/-- Concrete lower bound on acceptance of `amplifyDistinguisherWord` on any fixed secret `s`
in `goodSecretSet n m q noise (adversary κ) (C⁻¹)`. -/
theorem amplifyDistinguisherWord_goodSecret_ge {n m q N width C : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hN : 0 < N) (hC : 0 < C) {s : Fin n → ZMod q}
    (hs : s ∈ goodSecretSet n m q noise (fun w => adversary κ w) (C : ℝ)⁻¹) :
    1 - (4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)) ≤
      (Game.succProbability (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
        (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) := by
  have hfixed : fixedSecretEnsemble n (N * m) q noise s =
      (PMF.pi fun _ : Fin (N * m) => rowLaw n q noise s).map (encMatrix (N * m) (n + 1) q) := by
    rw [fixedSecretEnsemble, sampleLaw_eq_pi]
  have hsum := Probability.PMF.toReal_true_add_toReal_false
    (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
      (amplifyDistinguisherWord κ n m q N width C adversary))
  have hfalse : ((distinguishingGame ((PMF.pi fun _ : Fin (N * m) => rowLaw n q noise s).map
        (encMatrix (N * m) (n + 1) q))
      (amplifyDistinguisherWord κ n m q N width C adversary)) false).toReal ≤
      4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((N * (m * (n + 1)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
    refine amplifyDistinguisherWord_bound_core adversary κ _ false ?_
    refine (two_sample_hoeffding_far hN hC _ _).2 ?_
    have hmem : (C : ℝ)⁻¹ ≤ (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s) (fun w => adversary κ w))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (fun w => adversary κ w)) : ℝ) := by
      simpa only [goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and] using hs
    have h1 : ((PMF.map (encMatrix m (n + 1) q) (PMF.pi fun _ : Fin m => rowLaw n q noise s)).bind
        fun word => ProbComp.eval (adversary κ word)) =
        (PMF.pi fun _ : Fin m => rowLaw n q noise s).bind fun M =>
          ProbComp.eval (adversary κ (encMatrix m (n + 1) q M)) := by
      change ((PMF.pi fun _ : Fin m => rowLaw n q noise s).map
          (fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => encMatrix m (n + 1) q M)).bind
          (fun word => ProbComp.eval (adversary κ word)) = _
      exact PMF.bind_map _ _ _
    have h2 : (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind
        (fun M => ProbComp.eval (adversary κ (encMatrix m (n + 1) q M))) =
        uniformLaw fun M => adversary κ (encMatrix m (n + 1) q M) := rfl
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      distinguishingGame_eq_bind, distinguishingGame_eq_bind, fixedSecretEnsemble, sampleLaw_eq_pi,
      uniformEnsemble] at hmem
    simp only [pmf_norm] at hmem
    rw [h1, h2] at hmem
    exact hmem
  rw [hfixed] at hsum
  rw [Game.coe_succProbability, hfixed]
  linarith

private theorem ampDist_err_le_inv_two_pow {n m q C t : ℕ} (hC : 0 < C) :
    4 * Real.exp (-(ampDistTrials C t : ℝ) / (8 * (C : ℝ) ^ 2)) +
        ((ampDistTrials C t * (m * (n + 1)) : ℕ) : ℝ) *
          ((q : ℝ) / 2 ^ ampDistWidth n m q (ampDistTrials C t) t) ≤
      (2 : ℝ) ^ (-(t : ℤ)) := by
  let N := ampDistTrials C t
  let A := m * (n + 1)
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hexp_eq : -(N : ℝ) / (8 * (C : ℝ) ^ 2) = -((t : ℝ) + 3) := by
    dsimp only [N, ampDistTrials]
    push_cast
    field_simp
  have htwo_pow : (2 : ℝ) ^ (-(t : ℤ)) = (1 / 2 : ℝ) ^ t := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  have h1 : 4 * Real.exp (-(N : ℝ) / (8 * (C : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
    rw [hexp_eq, show -((t : ℝ) + 3) = -(3 : ℝ) + -(t : ℝ) by ring, Real.exp_add, htwo_pow]
    have he3 : Real.exp (-(3 : ℝ)) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      have h8 := Real.two_pow_le_exp 3
      norm_num at h8 ⊢
      exact h8
    have het : Real.exp (-(t : ℝ)) ≤ (1 / 2 : ℝ) ^ t := Real.exp_le_half_pow t le_rfl
    nlinarith [Real.exp_pos (-(t : ℝ))]
  have htv : ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ ampDistWidth n m q N t) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
    have hprod : N * A * q ≤ 2 ^ (q + N + A) := by
      calc N * A * q ≤ 2 ^ N * 2 ^ A * 2 ^ q :=
            Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
              Nat.lt_two_pow_self.le
        _ = 2 ^ (q + N + A) := by
            rw [← Nat.pow_add, ← Nat.pow_add, show N + A + q = q + N + A by omega]
    have hden : (2 : ℝ) ^ ampDistWidth n m q N t = (2 : ℝ) ^ (q + N + A) * (8 * (2 : ℝ) ^ t) := by
      dsimp only [ampDistWidth, A]
      rw [show q + N + m * (n + 1) + t + 3 = (q + N + m * (n + 1)) + (3 + t) by omega,
        pow_add (2 : ℝ) (q + N + m * (n + 1)) (3 + t), pow_add (2 : ℝ) 3 t,
        show (2 : ℝ) ^ 3 = 8 by norm_num]
    rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity), hden]
    have hle : ((N * A * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + N + A) := by exact_mod_cast hprod
    rw [show (1 / 8 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) * ((2 : ℝ) ^ (q + N + A) * (8 * (2 : ℝ) ^ t)) =
        (2 : ℝ) ^ (q + N + A) * ((2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t) by ring,
      show (2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t = 1 by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)], mul_one]
    push_cast at hle
    exact hle
  linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ)) by positivity]

/-- Exponential `2 ^ (-t)` / `1 - 2 ^ (-t)` distinguishing bounds for `amplifyDistinguisherWord`
at `N = ampDistTrials C t` and `width = ampDistWidth n m q N t`. -/
theorem amplifyDistinguisherWord_exp_bounds {n m q C t : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (hC : 0 < C) :
    let N := ampDistTrials C t
    let width := ampDistWidth n m q N t
    ((Game.succProbability (distinguishingGame
        (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0)
        (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ))) ∧
      ∀ s ∈ goodSecretSet n m q noise (fun w => adversary κ w) (C : ℝ)⁻¹,
        1 - (2 : ℝ) ^ (-(t : ℤ)) ≤
          (Game.succProbability (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
            (amplifyDistinguisherWord κ n m q N width C adversary)) : ℝ) := by
  have hN : 0 < ampDistTrials C t := by
    unfold ampDistTrials
    positivity
  have herr := ampDist_err_le_inv_two_pow (n := n) (m := m) (q := q) (t := t) hC
  refine ⟨(amplifyDistinguisherWord_uniform_le κ adversary hN hC).trans herr, fun s hs => ?_⟩
  linarith [amplifyDistinguisherWord_goodSecret_ge
    (width := ampDistWidth n m q (ampDistTrials C t) t) κ noise adversary hN hC hs]

/-- **Sign-eliminating good-fraction advantage (`[Regev2009]` Lemma 4.1):** if at least a
`C_frac⁻¹` fraction of secrets achieve per-secret gap at least `C_gap⁻¹` (possibly with
cancelling signs), `amplifyDistinguisherWord` yields average-case advantage `(2 * C_frac)⁻¹`
on `N * m` samples at `t = C_frac + 2`. -/
theorem advantage_amplifyDistinguisherWord_ge_of_goodFraction {n m q C_gap C_frac : ℕ}
    [Fact (Nat.Prime q)] (κ : ℕ) (noise : PMF (ZMod q))
    (adversary : ℕ → List Bool → ProbComp Bool) (hCg : 0 < C_gap) (hCf : 0 < C_frac)
    (hfrac : (C_frac : ℝ)⁻¹ ≤
      ((goodSecretSet n m q noise (fun w => adversary κ w) (C_gap : ℝ)⁻¹).card : ℝ) /
        ((q : ℝ) ^ n)) :
    ((2 * C_frac : ℕ) : ℝ)⁻¹ ≤
      (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => ampDistTrials C_gap (C_frac + 2) * m)
            (fun _ => q) (fun _ => noise) 0)
          (amplifyDistinguisherWord κ n m q (ampDistTrials C_gap (C_frac + 2))
            (ampDistWidth n m q (ampDistTrials C_gap (C_frac + 2)) (C_frac + 2))
            C_gap adversary))
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => ampDistTrials C_gap (C_frac + 2) * m)
            (fun _ => q) 0)
          (amplifyDistinguisherWord κ n m q (ampDistTrials C_gap (C_frac + 2))
            (ampDistWidth n m q (ampDistTrials C_gap (C_frac + 2)) (C_frac + 2))
            C_gap adversary)) : ℝ) := by
  let t := C_frac + 2
  let N := ampDistTrials C_gap t
  let width := ampDistWidth n m q N t
  let A := amplifyDistinguisherWord κ n m q N width C_gap adversary
  let G := goodSecretSet n m q noise (fun w => adversary κ w) (C_gap : ℝ)⁻¹
  have ⟨hunif, hgood⟩ := amplifyDistinguisherWord_exp_bounds (n := n) (m := m) (q := q)
    (t := t) κ noise adversary hCg
  have hreal_succ : (1 - (2 : ℝ) ^ (-(t : ℤ))) * (C_frac : ℝ)⁻¹ ≤
      (Game.succProbability (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) (fun _ => noise) 0) A) : ℝ) := by
    simp only [distinguishingGame_eq_bind, realEnsemble_eq_bind_fixedSecretEnsemble,
      Game.coe_succProbability, pmf_norm]
    rw [Probability.PMF.bind_apply_toReal]
    have hcard : ((Fintype.card (Fin n → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ n := by
      exact_mod_cast card_secret_eq n q
    calc (1 - (2 : ℝ) ^ (-(t : ℤ))) * (C_frac : ℝ)⁻¹
        ≤ (1 - (2 : ℝ) ^ (-(t : ℤ))) * ((G.card : ℝ) / (q : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr ?_)
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      _ = ∑ s ∈ G, (PMF.uniformOfFintype (Fin n → ZMod q) s).toReal *
            (1 - (2 : ℝ) ^ (-(t : ℤ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, hcard]
          ring
      _ ≤ ∑ s ∈ G, (PMF.uniformOfFintype (Fin n → ZMod q) s).toReal *
            ((distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) A true).toReal) := by
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa only [← Game.coe_succProbability] using hgood s hs
      _ ≤ ∑ s : Fin n → ZMod q, (PMF.uniformOfFintype (Fin n → ZMod q) s).toReal *
            ((distinguishingGame (fixedSecretEnsemble n (N * m) q noise s) A true).toReal) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => by
            positivity
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [distinguishingGame_eq_bind, pmf_norm]
  have hpow : (2 : ℝ) ^ (-(t : ℤ)) ≤ (4 * (C_frac : ℝ))⁻¹ := by
    have hlt : C_frac + 1 ≤ 2 ^ C_frac := Nat.lt_two_pow_self
    have h2t : (4 : ℝ) * C_frac ≤ (2 : ℝ) ^ t := by
      exact_mod_cast (show 4 * C_frac ≤ 2 ^ (C_frac + 2) by
        rw [pow_add]
        nlinarith [show 2 ^ 2 = 4 by norm_num])
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) h2t
  have hpow14 : (2 : ℝ) ^ (-(t : ℤ)) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (4 : ℝ) * C_frac := by
      have : (1 : ℝ) ≤ C_frac := by exact_mod_cast hCf
      linarith
    exact hpow.trans ((inv_anti₀ (by positivity) h1).trans_eq (by norm_num))
  have hsub := Game.sub_le_coe_advantage_of_le hreal_succ hunif
  have hmul : ((2 * C_frac : ℕ) : ℝ)⁻¹ ≤
      (1 - (2 : ℝ) ^ (-(t : ℤ))) * (C_frac : ℝ)⁻¹ - (2 : ℝ) ^ (-(t : ℤ)) := by
    have hCf0 : (0 : ℝ) < C_frac := by exact_mod_cast hCf
    have h1 : (3 / 4 : ℝ) * (C_frac : ℝ)⁻¹ ≤ (1 - (2 : ℝ) ^ (-(t : ℤ))) * (C_frac : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (4 * (C_frac : ℝ))⁻¹ = (1 / 4 : ℝ) * (C_frac : ℝ)⁻¹ := by ring
    push_cast
    linarith [h1, hpow, h2, show ((2 : ℝ) * C_frac)⁻¹ = (1 / 2 : ℝ) * (C_frac : ℝ)⁻¹ by ring]
  exact hmul.trans hsub

/-- **Worst-case to average-case decision reduction (`[Regev2009]` Lemma 4.1):** composing
`rerandomizeDistinguisherWord` with `amplifyDistinguisherWord` turns any uniform strict-PPT
average-case distinguisher with gap `≥ C⁻¹` into a uniform strict-PPT distinguisher achieving
`1 - 2 ^ (-t)` acceptance on every fixed secret `s` vs. `≤ 2 ^ (-t)` on uniform matrices. -/
theorem allSecret_exp_bounds_of_avg_advantage {n m q C t : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (hC : 0 < C)
    (hadv : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    let width₀ := n + q + 2 * C + 2
    let C' := 2 * C
    let N := ampDistTrials C' t
    let width := ampDistWidth n m q N t
    let D_all := amplifyDistinguisherWord κ n m q N width C'
      (fun κ' w => rerandomizeDistinguisherWord κ' n m q width₀ adversary w)
    ((Game.succProbability (distinguishingGame
        (uniformEnsemble (fun _ => n) (fun _ => N * m) (fun _ => q) 0) D_all) : ℝ) ≤
        (2 : ℝ) ^ (-(t : ℤ))) ∧
      ∀ s : Fin n → ZMod q,
        1 - (2 : ℝ) ^ (-(t : ℤ)) ≤
          (Game.succProbability (distinguishingGame (fixedSecretEnsemble n (N * m) q noise s)
            D_all) : ℝ) := by
  intro width₀ C' N width D_all
  have hC' : 0 < C' := by positivity
  have htv : 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ width₀)) ≤ (2 * (C : ℝ))⁻¹ := by
    have hpow_le : n * q * (2 * C) ≤ 2 ^ (n + q + 2 * C) :=
      (Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
        Nat.lt_two_pow_self.le).trans_eq (by rw [← Nat.pow_add, ← Nat.pow_add])
    have h2 : (4 : ℝ) * (2 : ℝ) ^ (n + q + 2 * C) = (2 : ℝ) ^ width₀ := by
      dsimp only [width₀]
      rw [show n + q + 2 * C + 2 = (n + q + 2 * C) + 2 by omega, pow_add (2 : ℝ) (n + q + 2 * C) 2,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity), ← h2]
    have hle : ((n * q * (2 * C) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + q + 2 * C) := by exact_mod_cast hpow_le
    push_cast at hle
    have hC0 : (0 : ℝ) < 2 * C := by positivity
    have hdiv : (n : ℝ) * q ≤ (2 * (C : ℝ))⁻¹ * (2 : ℝ) ^ (n + q + 2 * C) := by
      calc (n : ℝ) * q = ((n : ℝ) * q * (2 * C)) * (2 * (C : ℝ))⁻¹ := by field_simp
        _ ≤ (2 : ℝ) ^ (n + q + 2 * C) * (2 * (C : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 * (C : ℝ))⁻¹ * (2 : ℝ) ^ (n + q + 2 * C) := mul_comm _ _
    linarith [hdiv, show (0 : ℝ) ≤ (2 * (C : ℝ))⁻¹ * (2 : ℝ) ^ (n + q + 2 * C) by positivity]
  have hgood (s : Fin n → ZMod q) :
      s ∈ goodSecretSet n m q noise
        (fun w => rerandomizeDistinguisherWord κ n m q width₀ adversary w) (C' : ℝ)⁻¹ := by
    have hrer := advantage_rerandomizeDistinguisherWord_ge (m := m) (width := width₀)
      κ noise adversary s
    have hmem : (C' : ℝ)⁻¹ ≤ (Game.advantage
        (distinguishingGame (fixedSecretEnsemble n m q noise s)
          (rerandomizeDistinguisherWord κ n m q width₀ adversary))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (rerandomizeDistinguisherWord κ n m q width₀ adversary)) : ℝ) := by
      have hsub : (C' : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ - 2 * ((n : ℝ) * ((q : ℝ) / 2 ^ width₀)) := by
        push_cast [C']
        linarith [show ((2 : ℝ) * C)⁻¹ = (C : ℝ)⁻¹ - (2 * (C : ℝ))⁻¹ by ring]
      exact hsub.trans ((sub_le_sub_right hadv _).trans hrer)
    simpa only [goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have ⟨hu, hg⟩ := amplifyDistinguisherWord_exp_bounds (n := n) (m := m) (q := q) (C := C')
    (t := t) κ noise (fun κ' w => rerandomizeDistinguisherWord κ' n m q width₀ adversary w) hC'
  exact ⟨hu, fun s => hg s (hgood s)⟩

/-! ### Worst-case all-secret search-to-decision (`[Regev2009]` Lemma 4.2) -/

private theorem exp_mul_four_le (a : ℝ) : (a + 1) * (2 * Real.exp (-(a + 4))) ≤ 2 / 5 := by
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have ha := Real.add_one_le_exp a
  rcases le_or_gt (a + 1) 0 with ha0 | ha0
  · exact (mul_nonpos_of_nonpos_of_nonneg ha0 (by positivity)).trans (by norm_num)
  · real_log [ha, h5]

private theorem tv_bound_inv_two_pow (N A q t : ℕ) :
    ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (q + N + A + t + 4)) ≤
      (1 / 16 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
  have hprod : N * A * q ≤ 2 ^ (q + N + A) := by
    calc N * A * q ≤ 2 ^ N * 2 ^ A * 2 ^ q :=
          Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
            Nat.lt_two_pow_self.le
      _ = 2 ^ (q + N + A) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show N + A + q = q + N + A by omega]
  have hpow : (2 : ℝ) ^ (q + N + A + t + 4) =
      (2 : ℝ) ^ (q + N + A) * (16 * (2 : ℝ) ^ t) := by
    rw [show q + N + A + t + 4 = (q + N + A) + (4 + t) by omega,
      pow_add (2 : ℝ) (q + N + A) (4 + t), pow_add (2 : ℝ) 4 t,
      show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hden : ((N * A * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + N + A) := by exact_mod_cast hprod
  rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity), hpow]
  rw [show (1 / 16 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) * ((2 : ℝ) ^ (q + N + A) * (16 * (2 : ℝ) ^ t)) =
      (2 : ℝ) ^ (q + N + A) * ((2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t) by ring,
    show (2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ t = 1 by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)], mul_one]
  push_cast at hden
  linarith

/-- **Concrete worst-case all-secret search-to-decision (`[Regev2009]` Lemma 4.2):** when
`0 < C` and `adversary κ` achieves average distinguishing advantage at least `C⁻¹` between
`realEnsemble` and `uniformEnsemble`, running `reduceSearchToDecisionWord` with
`N = searchAmpTrials n q t C` and `width = searchAmpWidth n m q t N` recovers **every** fixed secret
`s : Fin n → ZMod q` in `searchGameForSecret` with probability at least `1 - 2 ^ (-t)`. -/
theorem one_sub_inv_two_pow_le_reduceSearchToDecisionWord {n m q κ C t : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (hC : 0 < C)
    (hadv : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ))
    (s : Fin n → ZMod q) :
    1 - (2 : ℝ) ^ (-(t : ℤ)) ≤
      Game.succProbability (searchGameForSecret n (searchSamples n q (searchAmpTrials n q t C) m) q
        noise s (reduceSearchToDecisionWord κ n m q (searchAmpTrials n q t C)
          (searchAmpWidth n m q t (searchAmpTrials n q t C)) adversary)) := by
  let N := searchAmpTrials n q t C
  let width := searchAmpWidth n m q t N
  let adv : ℝ := Game.advantage
    (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ))
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) (adversary κ))
  have hadv_sq : ((n * q + t + 4 : ℕ) : ℝ) ≤ (N : ℝ) * adv ^ 2 / 8 := by
    have h1 : 1 ≤ (C : ℝ) * adv := by
      have h1' : 1 ≤ adv * C := (div_le_iff₀ (by positivity)).mp (by rwa [one_div])
      linarith
    have h2 : 1 ≤ (C : ℝ) ^ 2 * adv ^ 2 := by
      simpa only [mul_pow, one_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hmul : ((n * q + t + 4 : ℕ) : ℝ) * 8 ≤ (N : ℝ) * adv ^ 2 := by
      calc ((n * q + t + 4 : ℕ) : ℝ) * 8
          = 1 * (8 * ((n * q + t + 4 : ℕ) : ℝ)) := by ring
        _ ≤ ((C : ℝ) ^ 2 * adv ^ 2) * (8 * ((n * q + t + 4 : ℕ) : ℝ)) := by gcongr
        _ = (N : ℝ) * adv ^ 2 := by
            dsimp only [N, searchAmpTrials]
            push_cast
            ring
    linarith
  have hhoeff : (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) ≤
      (2 / 5 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
    have hle : Real.exp (-(N * adv ^ 2) / 8) ≤
        Real.exp (-((n * q : ℝ) + 4)) * Real.exp (-(t : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast at hadv_sq ⊢
      linarith
    have hexp4 := exp_mul_four_le (n * q)
    have het : Real.exp (-(t : ℝ)) ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
      exact Real.exp_le_half_pow t le_rfl
    calc (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8))
        ≤ ((n * q + 1 : ℝ) * (2 * Real.exp (-((n * q : ℝ) + 4)))) * Real.exp (-(t : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ n * q + 1 by positivity]
      _ ≤ (2 / 5 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
          refine mul_le_mul hexp4 het (by positivity) (by norm_num)
  have htv : ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      (1 / 16 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) :=
    tv_bound_inv_two_pow N (m * (n + 1) + n * q * (n + m)) q t
  have hword := searchToDecisionWord_sampleLaw (n := n) (m := m) (q := q) (noise := noise)
    κ adversary N width s
  rw [searchGameForSecret_eq_sampleLaw]
  linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ)) by positivity]

/-- Concrete worst-case all-secret search-to-decision from a distinguisher with only a `C_frac⁻¹`
fraction of `C_gap⁻¹`-good secrets (possibly with cancelling signs), composing
`amplifyDistinguisherWord` with `reduceSearchToDecisionWord`. -/
theorem one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord {n m q κ C_gap C_frac t : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hCg : 0 < C_gap) (hCf : 0 < C_frac)
    (hfrac : (C_frac : ℝ)⁻¹ ≤
      ((goodSecretSet n m q noise (fun w => adversary κ w) (C_gap : ℝ)⁻¹).card : ℝ) /
        ((q : ℝ) ^ n))
    (D₁ : Distinguisher)
    (hD₁ : D₁ κ = amplifyDistinguisherWord κ n m q (ampDistTrials C_gap (C_frac + 2))
      (ampDistWidth n m q (ampDistTrials C_gap (C_frac + 2)) (C_frac + 2)) C_gap adversary)
    (s : Fin n → ZMod q) :
    let m₁ := ampDistTrials C_gap (C_frac + 2) * m
    let N₂ := searchAmpTrials n q t (2 * C_frac)
    let w₂ := searchAmpWidth n m₁ q t N₂
    1 - (2 : ℝ) ^ (-(t : ℤ)) ≤
      Game.succProbability (searchGameForSecret n (searchSamples n q N₂ m₁) q noise s
        (reduceSearchToDecisionWord κ n m₁ q N₂ w₂ D₁)) := by
  intro m₁ N₂ w₂
  have hadv := advantage_amplifyDistinguisherWord_ge_of_goodFraction (n := n) (m := m) (q := q)
    κ noise adversary hCg hCf hfrac
  rw [← hD₁] at hadv
  exact one_sub_inv_two_pow_le_reduceSearchToDecisionWord noise D₁ (by positivity : 0 < 2 * C_frac)
    hadv s

/-- **Worst-case all-secret search-to-decision for prime-modulus LWE (`[Regev2009]` Lemma 4.2):**
for unary polynomial-time `n, m, q` (`q` prime) and arbitrary `noise`, any uniform strict-PPT
distinguisher `adversary` breaking `PrimeDecisionLWE n m q noise` (non-negligible advantage) yields
a fixed unary polynomial-time batch schedule `M` and a fixed uniform strict-PPT solver `W`
(`IsPPT encBits W`) that recovers **every** worst-case fixed secret `s : Fin (n κ) → ZMod (q κ)`
with probability at least `1 - 2 ^ (-κ)` for infinitely many `κ`. -/
theorem exists_worstCaseSearchSolver_of_nonnegl_advantage (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (adversary : Distinguisher) (hadversary : IsPPT encBool adversary)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
      (distinguishingGame (uniformEnsemble n m q κ) (adversary κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ W : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits W ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - (2 : ℝ) ^ (-(κ : ℤ)) ≤
            Game.succProbability (searchGameForSecret (n κ) (M κ) (q κ) (noise κ) s (W κ)) := by
  have hex : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ (∀ κ, 0 < p κ) ∧
      ∃ᶠ κ : ℕ in atTop, 1 / (p κ : ℝ) <
        (Game.advantage
          (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
          (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) := by
    rw [negligible_iff_eventually_le_inv_polynomial] at hnonnegl
    push Not at hnonnegl
    exact hnonnegl
  obtain ⟨p, hp, hpos, hfreq⟩ := hex
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  have hc_pos : 0 < c := by
    have h0 := hcd 0
    have hp0 := hpos 0
    simp only [zero_add, one_pow, mul_one] at h0
    omega
  let C (κ : ℕ) : ℕ := c * (κ + 1) ^ d
  let N (κ : ℕ) : ℕ := searchAmpTrials (n κ) (q κ) κ (C κ)
  let width (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m κ) (q κ) κ (N κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  have hC : ComputableInPolyTime C encUnary encUnary := by realize_ppt [C]
  have hN : ComputableInPolyTime N encUnary encUnary := by realize_ppt [N, searchAmpTrials]
  have hwidth : ComputableInPolyTime width encUnary encUnary := by
    realize_ppt [width, searchAmpWidth]
  have hM : ComputableInPolyTime M encUnary encUnary := by realize_ppt [M, searchSamples]
  refine ⟨M, hM,
    fun κ word => reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word,
    isPPT_reduceSearchToDecisionWord hn hm hq hN hwidth hadversary,
    hfreq.mono fun κ hadv s => ?_⟩
  have hinv : (C κ : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ)
        (fun _ => noise κ) 0) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ) 0)
        (adversary κ)) : ℝ) := by
    rw [← one_div]
    exact le_of_lt (lt_of_le_of_lt (one_div_le_one_div_of_le (by exact_mod_cast hpos κ)
      (by exact_mod_cast hcd κ)) hadv)
  exact one_sub_inv_two_pow_le_reduceSearchToDecisionWord (noise κ) adversary
    (by positivity : 0 < C κ) hinv s

/-- Unfolding `¬ PrimeDecisionLWE n m q noise` into a worst-case search solver achieving
`1 - 2 ^ (-κ)` success for every fixed secret `s` infinitely often. -/
theorem exists_worstCaseSearchSolver_of_not_primeDecisionLWE (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hnot : ¬ PrimeDecisionLWE n m q noise) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ W : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits W ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - (2 : ℝ) ^ (-(κ : ℤ)) ≤
            Game.succProbability (searchGameForSecret (n κ) (M κ) (q κ) (noise κ) s (W κ)) := by
  by_contra hnone
  apply hnot
  intro adversary hadversary
  by_contra hnonnegl
  exact hnone (exists_worstCaseSearchSolver_of_nonnegl_advantage n m q noise hn hm hq adversary
    hadversary hnonnegl)

/-- Contrapositive decision hardness from worst-case search hardness (using an inline hypothesis
with no new named assumption): if no unary polynomial-time `M` and uniform strict-PPT `W` can solve
`searchGameForSecret` with `1 - 2 ^ (-κ)` probability for all secrets infinitely often, then
`PrimeDecisionLWE n m q noise` holds. -/
theorem primeDecisionLWE_of_worstCaseSearch (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hhard : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∀ W : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits W →
        ∀ᶠ κ : ℕ in atTop, ∃ s : Fin (n κ) → ZMod (q κ),
          (Game.succProbability (searchGameForSecret (n κ) (M κ) (q κ) (noise κ) s (W κ)) : ℝ) <
            1 - (2 : ℝ) ^ (-(κ : ℤ))) :
    PrimeDecisionLWE n m q noise := by
  by_contra hnot
  obtain ⟨M, hM, W, hW, hfreq⟩ :=
    exists_worstCaseSearchSolver_of_not_primeDecisionLWE n m q noise hn hm hq hnot
  obtain ⟨κ, hwin, ⟨s, hfail⟩⟩ := (hfreq.and_eventually (hhard M hM W hW)).exists
  exact (hwin s).not_gt hfail

/-- Good-fraction asymptotic worst-case search-to-decision step (`[Regev2009]` Lemmas 4.1 + 4.2):
for explicit polynomial bounds `p_gap, p_frac`, any uniform strict-PPT distinguisher achieving gap
`≥ (p_gap κ)⁻¹` on at least a `(p_frac κ)⁻¹` fraction of secrets infinitely often yields a single
unary polynomial-time schedule `M` and uniform strict-PPT solver `W` recovering every fixed secret
`s` with probability at least `1 - 2 ^ (-κ)` for infinitely many `κ`. -/
theorem exists_worstCaseSearchSolver_of_nonnegl_goodFraction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (adversary : Distinguisher) (hadversary : IsPPT encBool adversary)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ : ℕ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ)
          (p_gap κ : ℝ)⁻¹).card : ℝ) / ((q κ : ℝ) ^ (n κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ W : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits W ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - (2 : ℝ) ^ (-(κ : ℤ)) ≤
            Game.succProbability (searchGameForSecret (n κ) (M κ) (q κ) (noise κ) s (W κ)) := by
  obtain ⟨c₁, d₁, hcd₁⟩ := polynomiallyBounded_iff_le.mp hp_gap
  obtain ⟨c₂, d₂, hcd₂⟩ := polynomiallyBounded_iff_le.mp hp_frac
  have hc₁ : 0 < c₁ := by
    have h := hcd₁ 0
    have hp := hp_gap_pos 0
    simp only [zero_add, one_pow, mul_one] at h
    omega
  have hc₂ : 0 < c₂ := by
    have h := hcd₂ 0
    have hp := hp_frac_pos 0
    simp only [zero_add, one_pow, mul_one] at h
    omega
  let C_gap (κ : ℕ) : ℕ := c₁ * (κ + 1) ^ d₁
  let C_frac (κ : ℕ) : ℕ := c₂ * (κ + 1) ^ d₂
  let N₁ (κ : ℕ) : ℕ := ampDistTrials (C_gap κ) (C_frac κ + 2)
  let w₁ (κ : ℕ) : ℕ := ampDistWidth (n κ) (m κ) (q κ) (N₁ κ) (C_frac κ + 2)
  let m₁ (κ : ℕ) : ℕ := N₁ κ * m κ
  let N₂ (κ : ℕ) : ℕ := searchAmpTrials (n κ) (q κ) κ (2 * C_frac κ)
  let w₂ (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m₁ κ) (q κ) κ (N₂ κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N₂ κ) (m₁ κ)
  let D₁ : Distinguisher := fun κ w =>
    amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N₁ κ) (w₁ κ) (C_gap κ) adversary w
  have hCg : ComputableInPolyTime C_gap encUnary encUnary := by realize_ppt [C_gap]
  have hCf : ComputableInPolyTime C_frac encUnary encUnary := by realize_ppt [C_frac]
  have hN₁ : ComputableInPolyTime N₁ encUnary encUnary := by realize_ppt [N₁, ampDistTrials]
  have hw₁ : ComputableInPolyTime w₁ encUnary encUnary := by realize_ppt [w₁, ampDistWidth]
  have hm₁ : ComputableInPolyTime m₁ encUnary encUnary := by realize_ppt [m₁]
  have hN₂ : ComputableInPolyTime N₂ encUnary encUnary := by realize_ppt [N₂, searchAmpTrials]
  have hw₂ : ComputableInPolyTime w₂ encUnary encUnary := by realize_ppt [w₂, searchAmpWidth]
  have hM : ComputableInPolyTime M encUnary encUnary := by realize_ppt [M, searchSamples]
  have hD₁ : IsPPT encBool D₁ :=
    isPPT_amplifyDistinguisherWord hn hm hq hN₁ hw₁ hCg hadversary
  refine ⟨M, hM,
    fun κ w => reduceSearchToDecisionWord κ (n κ) (m₁ κ) (q κ) (N₂ κ) (w₂ κ) D₁ w,
    isPPT_reduceSearchToDecisionWord hn hm₁ hq hN₂ hw₂ hD₁,
    hfreq.mono fun κ hκ s => ?_⟩
  have hsub : goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (p_gap κ : ℝ)⁻¹ ⊆
      goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (C_gap κ : ℝ)⁻¹ := by
    intro s' hs'
    simp only [goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
    exact (inv_anti₀ (by exact_mod_cast hp_gap_pos κ) (by exact_mod_cast hcd₁ κ)).trans hs'
  have hfrac' : (C_frac κ : ℝ)⁻¹ ≤
      ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (adversary κ) (C_gap κ : ℝ)⁻¹).card : ℝ) /
        ((q κ : ℝ) ^ (n κ)) :=
    (inv_anti₀ (by exact_mod_cast hp_frac_pos κ) (by exact_mod_cast hcd₂ κ)).trans
      (hκ.trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (by positivity)))
  exact one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord (noise κ) adversary
    (by positivity : 0 < C_gap κ) (by positivity : 0 < C_frac κ) hfrac' D₁ rfl s

end Cslib.Crypto.PrimeLWE
