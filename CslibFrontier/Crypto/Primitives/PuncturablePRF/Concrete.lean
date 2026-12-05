/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete circuit-bounded security and leaf-relation separation for GGM PPRF

Lifts `Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure` into the
`Cslib.Crypto.Game.IndistinguishableWithin` framework for both deterministic De Morgan circuit tests
(`Cslib.Crypto.PRG.IsCircuitTest`) and arbitrary randomized mixtures of circuit tests
(`IsRandomizedCircuitTest`), and exhibits a depth-independent leaf-pair distinguisher breaking any
PRG whose left and right halves satisfy a sparse relation, together with the `≤ 6 * κ + 1`-gate
leaf-equality circuit `pprfLeafEqTest`.

## Scope

In keeping with `#5285` and `#11120`, `PRG.IsCircuitTest` and `IsRandomizedCircuitTest` charge
De Morgan Boolean circuit gate count directly as a non-uniform complexity resource rather than
uniform Turing-machine running time or adversary description length. The lower bound
`advantage_pprfLeafTest_ge` and `pprfLeafEqTest` circuit-size bound likewise operate directly in the
concrete `PRG.Adversary` / Boolean-circuit resource model.

## Main definitions

* `Cslib.Crypto.pprfSelectiveRealGame`, `Cslib.Crypto.pprfSelectiveIdealGame`: concrete selective
  privacy games for families of length-doubling PRGs against `PRG.Adversary` tests.
* `Cslib.Crypto.IsRandomizedCircuitTest`: tests sampling coins from a distribution and evaluating a
  size-bounded Boolean circuit on the input.
* `Cslib.Crypto.pprfLeafBlockPair`, `Cslib.Crypto.pprfLeafTest`, `Cslib.Crypto.pprfPackLeafPair`,
  `Cslib.Crypto.pprfLeafEqTest`: the depth-uniform leaf-pair wiring and equality test.

## Main results

* `Cslib.Crypto.indistinguishableWithin_pprfSelective_of_prgCircuit`: concrete `IsCircuitTest`
  security of `ggmPuncture` with explicit circuit-size overhead and `2 * n k * ε` loss.
* `Cslib.Crypto.advantage_pprfSelective_randomizedCircuit_le`,
  `Cslib.Crypto.indistinguishableWithin_pprfSelective_of_randomizedCircuit`: extension to
  randomized mixtures of size-bounded Boolean circuits.
* `Cslib.Crypto.complexity_pprfLeafTest_le`, `Cslib.Crypto.advantage_pprfLeafTest_ge`,
  `Cslib.Crypto.complexity_pprfLeafEqTest_le`: depth-independent `0`-gate leaf-pair wiring bound,
  general sparse leaf-relation `1 - c / 2 ^ κ` advantage lower bound, and `≤ 6 * κ + 1`-gate
  leaf-equality circuit bound.
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped NNReal ENNReal

/-! ### Selective privacy games and circuit-bounded `IndistinguishableWithin` bounds -/

/-- Concrete selective privacy real game for a length-doubling generator family `G` punctured at
`xStar k`, exposing `packPPRF copath y*` to an arbitrary `PRG.Adversary`. -/
@[expose] noncomputable def pprfSelectiveRealGame {κ n : ℕ → ℕ}
    (G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k)))
    (xStar : ∀ k, BitString (n k))
    (adversary : ∀ k, PRG.Adversary (BitString ((n k + 1) * κ k))) (k : ℕ) : Game :=
  (pprfRealDist (G k) (xStar k)).bind fun p => adversary k (packPPRF p.fst.copath p.snd)

/-- Concrete selective privacy ideal game replacing the punctured evaluation `y*` with an
independent uniform `κ k`-bit string. -/
@[expose] noncomputable def pprfSelectiveIdealGame {κ n : ℕ → ℕ}
    (G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k)))
    (xStar : ∀ k, BitString (n k))
    (adversary : ∀ k, PRG.Adversary (BitString ((n k + 1) * κ k))) (k : ℕ) : Game :=
  (pprfIdealDist (G k) (xStar k)).bind fun p => adversary k (packPPRF p.fst.copath p.snd)

/-- A randomized test built by drawing coins from `coinDist` and running a Boolean circuit whose
gate count is at most `t` for every supported coin outcome. -/
@[expose] def IsRandomizedCircuitTest {Coins : Type*} (coinDist : PMF Coins) {m : ℕ}
    (t : ℕ) (adversary : PRG.Adversary (BitString m)) : Prop :=
  ∃ test : Coins → BooleanFunction m,
    (∀ c ∈ coinDist.support, complexity interpretation (single (test c)) ≤ t) ∧
    adversary = fun x => coinDist.bind fun c => PMF.pure (test c x)

private theorem secure_of_prgIndistinguishableWithin {κ : ℕ → ℕ}
    {G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k))} {ε : ℕ → ℕ → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j => (G j).realExperiment (D j))
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ i, PRG.Adversary (BitString (2 * κ i))) => PRG.IsCircuitTest s (D j)) ε)
    (k s : ℕ) :
    (G k).Secure (PRG.IsCircuitTest s) (ε k s) := by
  classical
  intro A hA
  let D : ∀ j, PRG.Adversary (BitString (2 * κ j)) := fun j =>
    if h : j = k then h ▸ A else fun _ => PMF.pure false
  have hDkEq : D k = A := by simp [D]
  have hDk : PRG.IsCircuitTest s (D k) := hDkEq.symm ▸ hA
  have hadv := hG k s D hDk
  dsimp only at hadv
  rw [hDkEq] at hadv
  rw [PRG.Generator.advantage_eq_game]
  exact_mod_cast hadv

/-- **Randomized-circuit extension of GGM PPRF selective privacy**: averaging over arbitrary coin
distributions `coinDist` preserves the `2 * n * ε` bound whenever each supported coin slice has
De Morgan circuit complexity at most `t`. -/
theorem advantage_pprfSelective_randomizedCircuit_le {Coins : Type*} {coinDist : PMF Coins}
    {κ n t : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure
      (PRG.IsCircuitTest (t + (n + 1) * κ * (n * complexity interpretation ⇑G + 1))) ε)
    (xStar : BitString n) {D : PRG.Adversary (BitString ((n + 1) * κ))}
    (hD : IsRandomizedCircuitTest coinDist t D) :
    Game.advantage
        ((pprfRealDist G xStar).bind fun p => D (packPPRF p.fst.copath p.snd))
        ((pprfIdealDist G xStar).bind fun p => D (packPPRF p.fst.copath p.snd)) ≤
      2 * (n : ℝ≥0) * ε := by
  classical
  rcases hD with ⟨test, htest, rfl⟩
  let branch (μ : PMF (PuncturedKey κ n × BitString κ)) (c : Coins) : Game :=
    if c ∈ coinDist.support then
      μ.bind fun p => PMF.pure (test c (packPPRF p.fst.copath p.snd))
    else PMF.pure false
  have hswap (μ : PMF (PuncturedKey κ n × BitString κ)) :
      (μ.bind fun p => coinDist.bind fun c => PMF.pure (test c (packPPRF p.fst.copath p.snd))) =
        coinDist.bind (branch μ) := by
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support coinDist _ _ fun c hc => ?_
    dsimp only [branch]
    split_ifs
    rfl
  rw [hswap (pprfRealDist G xStar), hswap (pprfIdealDist G xStar)]
  refine mod_cast Game.advantage_bind_le coinDist (branch (pprfRealDist G xStar))
    (branch (pprfIdealDist G xStar)) (ε := ((2 * (n : ℝ≥0) * ε : ℝ≥0) : ℝ)) fun c => ?_
  dsimp only [branch]
  split_ifs with hc
  · exact_mod_cast ggmPPRF_selective_privacy_of_circuit_secure G hG xStar (test c) (htest c hc)
  · rw [Game.advantage_self]
    exact NNReal.coe_nonneg _

/-- **Concrete randomized-circuit `Game.IndistinguishableWithin` bound for GGM PPRF**: transfers
circuit security of `G` directly to arbitrary families of coin-randomized circuit distinguishers. -/
theorem indistinguishableWithin_pprfSelective_of_randomizedCircuit
    {Coins : ℕ → Type*} (coinDist : ∀ k, PMF (Coins k)) {κ n : ℕ → ℕ}
    (G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k)))
    (xStar : ∀ k, BitString (n k)) {ε : ℕ → ℕ → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j => (G j).realExperiment (D j))
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ i, PRG.Adversary (BitString (2 * κ i))) => PRG.IsCircuitTest s (D j)) ε) :
    Game.IndistinguishableWithin (pprfSelectiveRealGame G xStar) (pprfSelectiveIdealGame G xStar)
      (fun k t (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) =>
        IsRandomizedCircuitTest (coinDist k) t (D k))
      (fun k t => 2 * (n k : ℝ≥0) *
        ε k (t + (n k + 1) * κ k * (n k * complexity interpretation ⇑(G k) + 1))) := by
  intro k t adversary hD
  have hsec := secure_of_prgIndistinguishableWithin hG k
    (t + (n k + 1) * κ k * (n k * complexity interpretation ⇑(G k) + 1))
  exact advantage_pprfSelective_randomizedCircuit_le (G k) hsec (xStar k) hD

/-- **Concrete `IsCircuitTest` security of GGM PPRF selective privacy**: deterministic
specialization (`Coins = PUnit`) of `indistinguishableWithin_pprfSelective_of_randomizedCircuit`. -/
theorem indistinguishableWithin_pprfSelective_of_prgCircuit {κ n : ℕ → ℕ}
    (G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k)))
    (xStar : ∀ k, BitString (n k)) {ε : ℕ → ℕ → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j => (G j).realExperiment (D j))
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ i, PRG.Adversary (BitString (2 * κ i))) => PRG.IsCircuitTest s (D j)) ε) :
    Game.IndistinguishableWithin (pprfSelectiveRealGame G xStar) (pprfSelectiveIdealGame G xStar)
      (fun k t (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) =>
        PRG.IsCircuitTest t (D k))
      (fun k t => 2 * (n k : ℝ≥0) *
        ε k (t + (n k + 1) * κ k * (n k * complexity interpretation ⇑(G k) + 1))) := by
  intro k t adversary hD
  rcases hD with ⟨test, htest, hEq⟩
  exact indistinguishableWithin_pprfSelective_of_randomizedCircuit (fun _ => PMF.pure ())
    G xStar hG k t adversary ⟨fun _ => test, fun _ _ => htest, by simp [hEq]⟩

/-! ### Depth-uniform leaf-pair distinguisher and expanding non-PRG counterexample -/

/-- Extract `(leafSibling, puncturedEval)` from the packed PPRF output at positive tree depth
`n` (`0 < n`). -/
@[expose] def pprfLeafBlockPair {κ n : ℕ} (hn : 0 < n) (z : BitString ((n + 1) * κ)) :
    BitString κ × BitString κ :=
  (BitString.blocksEquiv z ⟨n - 1, by omega⟩,
   BitString.blocksEquiv z ⟨n, Nat.lt_succ_self n⟩)

/-- Boolean distinguisher evaluating a relation `R` on the leaf sibling and punctured value of a
depth-`n` packed PPRF output (`0 < n`). -/
@[expose] def pprfLeafTest {κ n : ℕ} (hn : 0 < n) (R : BitString κ → BitString κ → Bool) :
    BooleanFunction ((n + 1) * κ) :=
  fun z => R (pprfLeafBlockPair hn z).1 (pprfLeafBlockPair hn z).2

/-- Two-block leaf-pair predicate evaluated on a `2 * κ`-bit pair. -/
@[expose] def pprfPackLeafPair (κ : ℕ) (R : BitString κ → BitString κ → Bool) :
    BooleanFunction (2 * κ) :=
  fun z => R (BitString.blocksEquiv z 0) (BitString.blocksEquiv z 1)

private def leafSelectWiring {κ n : ℕ} (hn : 0 < n) : Fin (2 * κ) → Fin ((n + 1) * κ) :=
  fun j =>
    let p := finProdFinEquiv.symm j
    let blk : Fin (n + 1) := if p.1 = 0 then ⟨n - 1, by omega⟩ else ⟨n, Nat.lt_succ_self n⟩
    finProdFinEquiv (blk, p.2)

private theorem pprfLeafBlockPair_packPPRF {κ n : ℕ} (hn : 0 < n) (cp : Fin n → BitString κ)
    (y : BitString κ) :
    pprfLeafBlockPair hn (packPPRF cp y) = (cp ⟨n - 1, by omega⟩, y) := by
  have h1 : BitString.blocksEquiv (packPPRF cp y) ⟨n - 1, by omega⟩ = cp ⟨n - 1, by omega⟩ := by
    simp [packPPRF, Fin.snoc, show n - 1 < n by omega]
  have h2 : BitString.blocksEquiv (packPPRF cp y) ⟨n, Nat.lt_succ_self n⟩ = y := by
    simp [packPPRF, Fin.snoc]
  exact Prod.ext h1 h2

private theorem pprfLeafTest_eq_packLeafPair_wiring {κ n : ℕ} (hn : 0 < n)
    (R : BitString κ → BitString κ → Bool) :
    pprfLeafTest hn R = fun z => pprfPackLeafPair κ R (z ∘ leafSelectWiring hn) := by
  funext z
  have h0 : BitString.blocksEquiv (z ∘ leafSelectWiring hn) 0 = (pprfLeafBlockPair hn z).1 := by
    ext i
    simp [BitString.blocksEquiv, leafSelectWiring, pprfLeafBlockPair]
  have h1 : BitString.blocksEquiv (z ∘ leafSelectWiring hn) 1 = (pprfLeafBlockPair hn z).2 := by
    ext i
    simp [BitString.blocksEquiv, leafSelectWiring, pprfLeafBlockPair]
  simp [pprfLeafTest, pprfPackLeafPair, h0, h1]

/-- Selecting `(leafSibling, puncturedEval)` is pure wiring, so `pprfLeafTest` adds zero gates
beyond evaluating `R` on a `2 * κ`-bit pair regardless of positive tree depth `n`. -/
theorem complexity_pprfLeafTest_le {κ n : ℕ} (hn : 0 < n) (R : BitString κ → BitString κ → Bool) :
    complexity interpretation (single (pprfLeafTest hn R)) ≤
      complexity interpretation (single (pprfPackLeafPair κ R)) := by
  have hcomp : single (pprfLeafTest hn R) =
      single (pprfPackLeafPair κ R) ∘ fun z => z ∘ leafSelectWiring hn := by
    funext z o
    change pprfLeafTest hn R z = pprfPackLeafPair κ R (z ∘ leafSelectWiring hn)
    rw [pprfLeafTest_eq_packLeafPair_wiring]
  rw [hcomp]
  refine (complexity_comp_le _ _).trans ?_
  rw [complexity_wiring, zero_add]

private theorem evalBits_last {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (m : ℕ) (k : BitString κ) (x : BitString (m + 1)) :
    GGM.evalBits G k x =
      BitString.block (G (GGM.evalBits G k (Fin.init x)))
        (finTwoEquiv.symm (x ⟨m, Nat.lt_succ_self m⟩)) := by
  induction m generalizing k with
  | zero =>
    change GGM.evalBits G (BitString.block (G k) (finTwoEquiv.symm (x 0))) (Fin.tail x) = _
    have hinit : Fin.init x = Fin.elim0 := Subsingleton.elim _ _
    rw [hinit]
    rfl
  | succ m ih =>
    change GGM.evalBits G (BitString.block (G k) (finTwoEquiv.symm (x 0))) (Fin.tail x) = _
    rw [ih _ (Fin.tail x)]
    rfl

private theorem ggmPuncture_copath_last {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (m : ℕ) (k : BitString κ) (x : BitString (m + 1)) :
    (ggmPuncture G k x).copath ⟨m, Nat.lt_succ_self m⟩ =
      BitString.block (G (GGM.evalBits G k (Fin.init x)))
        (finTwoEquiv.symm !(x ⟨m, Nat.lt_succ_self m⟩)) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    change (ggmPuncture G (BitString.block (G k) (finTwoEquiv.symm (x 0)))
      (Fin.tail x)).copath ⟨m, Nat.lt_succ_self m⟩ = _
    rw [ih]
    rfl

private theorem realGame_pprfLeafTest_eq_one {κ n : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hR : ∀ s : BitString κ,
      R (BitString.block (G s) 0) (BitString.block (G s) 1) = true ∧
      R (BitString.block (G s) 1) (BitString.block (G s) 0) = true) :
    ((pprfRealDist G xStar).bind fun p =>
      PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) true = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst hm
  have hval (k : BitString κ) :
      pprfLeafTest hn R (packPPRF (ggmPuncture G k xStar).copath (GGM.evalBits G k xStar)) =
        true := by
    rw [pprfLeafTest, pprfLeafBlockPair_packPPRF]
    have hc := ggmPuncture_copath_last G m k xStar
    have he := evalBits_last G m k xStar
    simp only [Nat.succ_sub_one] at hc he ⊢
    rw [hc, he]
    cases hx : xStar ⟨m, Nat.lt_succ_self m⟩
    · exact (hR _).2
    · exact (hR _).1
  have hdist : ((pprfRealDist G xStar).bind fun p =>
      PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) = PMF.pure true := by
    simp only [pprfRealDist, PMF.bind_map, Function.comp_def, hval]
    exact PMF.bind_const _ _
  rw [hdist]
  simp

private theorem idealGame_pprfLeafTest_le {κ n c : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hcard : ∀ sib : BitString κ, (Finset.univ.filter fun y => R sib y = true).card ≤ c) :
    ((pprfIdealDist G xStar).bind fun p =>
      PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) true ≤
      (c : ℝ≥0∞) / 2 ^ κ := by
  rw [pprfIdealDist, PMF.bind_bind]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat, PMF.bind_map, Function.comp_def]
  have hinner (k : BitString κ) :
      (∑' y : BitString κ, (2 ^ κ : ℝ≥0∞)⁻¹ *
        (PMF.pure (pprfLeafTest hn R (packPPRF (ggmPuncture G k xStar).copath y))) true) ≤
        (c : ℝ≥0∞) / 2 ^ κ := by
    have hfilter :
        (∑ y : BitString κ,
          (PMF.pure (pprfLeafTest hn R (packPPRF (ggmPuncture G k xStar).copath y))) true) =
        ((Finset.univ.filter fun y =>
          R ((ggmPuncture G k xStar).copath ⟨n - 1, by omega⟩) y = true).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : R ((ggmPuncture G k xStar).copath ⟨n - 1, by omega⟩) y = true <;>
        simp [PMF.pure_apply, pprfLeafTest, pprfLeafBlockPair_packPPRF, hy]
    rw [tsum_fintype, ← Finset.mul_sum, hfilter, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_left (Nat.cast_le.mpr (hcard _)) _
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_right (hinner k) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

private theorem sub_le_advantage_of_real_eq_one_ideal_le {real ideal : Game} {c : ℝ≥0}
    (hreal : real true = 1) (hideal : ideal true ≤ (c : ℝ≥0∞)) :
    1 - c ≤ Game.advantage real ideal := by
  have hsucc : Game.succProbability real = 1 := by simp [Game.succProbability, hreal]
  have hideal' : Game.succProbability ideal ≤ c := by
    simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hideal
  rw [Game.advantage, NNReal.nndist_eq, hsucc]
  exact (tsub_le_tsub_left hideal' 1).trans (le_max_left _ _)

/-- **General sparse leaf-relation attack on GGM PPRF**: for every positive depth `n`, every
`xStar`, and any relation `R` satisfied by `(left, right)` and `(right, left)` of `G s` on all
seeds while matching at most `c` second components per first component, `pprfLeafTest hn R`
distinguishes `pprfRealDist G xStar` from `pprfIdealDist G xStar` with advantage at least
`1 - c / 2 ^ κ`. -/
theorem advantage_pprfLeafTest_ge {κ n c : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hR : ∀ s : BitString κ,
      R (BitString.block (G s) 0) (BitString.block (G s) 1) = true ∧
      R (BitString.block (G s) 1) (BitString.block (G s) 0) = true)
    (hcard : ∀ sib : BitString κ, (Finset.univ.filter fun y => R sib y = true).card ≤ c) :
    1 - (c : ℝ≥0) / 2 ^ κ ≤
      Game.advantage
        ((pprfRealDist G xStar).bind fun p =>
          PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist G xStar).bind fun p =>
          PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) := by
  refine sub_le_advantage_of_real_eq_one_ideal_le
    (realGame_pprfLeafTest_eq_one hn G xStar R hR) ?_
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact idealGame_pprfLeafTest_le hn G xStar R hcard

private def eqPrefixFn (κ : ℕ) (k : ℕ) (hk : k ≤ κ) : BooleanFunction (2 * κ) :=
  fun z => decide (∀ i : Fin k, BitString.blocksEquiv z 0 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
    BitString.blocksEquiv z 1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)

private theorem eqPrefixFn_zero (κ : ℕ) :
    eqPrefixFn κ 0 (Nat.zero_le κ) = fun _ => true := by
  funext z
  simp [eqPrefixFn]

private theorem eqPrefixFn_succ (κ k : ℕ) (hk : k + 1 ≤ κ) :
    eqPrefixFn κ (k + 1) hk = fun z =>
      eqPrefixFn κ k (Nat.le_of_succ_le hk) z &&
        ((BitString.blocksEquiv z 0 ⟨k, hk⟩ && BitString.blocksEquiv z 1 ⟨k, hk⟩) ||
         (!(BitString.blocksEquiv z 0 ⟨k, hk⟩) && !(BitString.blocksEquiv z 1 ⟨k, hk⟩))) := by
  funext z
  simp only [eqPrefixFn]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
    have hkEq := h ⟨k, Nat.lt_succ_self k⟩
    cases h0 : BitString.blocksEquiv z 0 ⟨k, hk⟩ <;> simp_all
  · rintro ⟨hprev, hbit⟩ ⟨i, hi⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact hprev ⟨i, hlt⟩
    · rcases hbit with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

private theorem synthesis_eqPrefixFn (κ k : ℕ) (hk : k ≤ κ) :
    Synthesis interpretation (inputs (2 * κ)) {eqPrefixFn κ k hk} (6 * k + 1) := by
  induction k with
  | zero =>
    rw [eqPrefixFn_zero]
    exact Synthesis.const true
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    let a : BooleanFunction (2 * κ) := fun z => BitString.blocksEquiv z 0 ⟨k, hk⟩
    let b : BooleanFunction (2 * κ) := fun z => BitString.blocksEquiv z 1 ⟨k, hk⟩
    have ha : Synthesis interpretation (inputs (2 * κ)) {a} 0 :=
      Synthesis.of_mem ⟨finProdFinEquiv (0, ⟨k, hk⟩), rfl⟩
    have hb : Synthesis interpretation (inputs (2 * κ)) {b} 0 :=
      Synthesis.of_mem ⟨finProdFinEquiv (1, ⟨k, hk⟩), rfl⟩
    have hbit : Synthesis interpretation (inputs (2 * κ))
        {fun z => (a z && b z) || (!(a z) && !(b z))} 5 := by
      simpa only using (ha.and hb).or ((ha.not).and (hb.not))
    have hcomb := hprev.and hbit
    have hcost : 6 * k + 1 + 5 + 1 = 6 * (k + 1) + 1 := by ring
    rw [hcost] at hcomb
    simpa only [eqPrefixFn_succ κ k hk] using hcomb

/-- Leaf-equality distinguisher checking `leafSibling == puncturedEval` in `packPPRF`. -/
@[expose] def pprfLeafEqTest {κ n : ℕ} (hn : 0 < n) : BooleanFunction ((n + 1) * κ) :=
  pprfLeafTest hn fun a b => decide (a = b)

/-- `pprfLeafEqTest hn` has De Morgan circuit complexity at most `6 * κ + 1`, independent of the
positive PPRF depth `n`. -/
theorem complexity_pprfLeafEqTest_le {κ n : ℕ} (hn : 0 < n) :
    complexity interpretation (single (pprfLeafEqTest (κ := κ) hn)) ≤ 6 * κ + 1 := by
  refine (complexity_pprfLeafTest_le hn fun a b => decide (a = b)).trans ?_
  have hfn : pprfPackLeafPair κ (fun a b => decide (a = b)) = eqPrefixFn κ κ (le_refl κ) := by
    funext z
    simp only [pprfPackLeafPair, eqPrefixFn, decide_eq_decide]
    rw [funext_iff]
  rw [hfn]
  exact Synthesis.complexity_le (synthesis_eqPrefixFn κ κ (le_refl κ))

end Cslib.Crypto
