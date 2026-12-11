/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CorrelationRobust
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum

/-!
# Concrete security, finite counting lower bounds, and batch separations for correlation robustness

Complements `Cslib.Crypto.CorrelationRobust` with original information-theoretic and
polynomial-time impossibility results and computable `0`-coin distinguishing separations
(complementing [IshaiKilianNissimPetrank2003], §5, Definition 1):

## Main definitions

* `Cslib.Crypto.CorrelationRobust.bruteForceAdversary`,
  `Cslib.Crypto.CorrelationRobust.bruteForceDistinguisher`: universal finite counting attack and
  its exponential-batch (`m k = 2 ^ k`) list-enumeration realization.
* `Cslib.Crypto.CorrelationRobust.shiftCoherentDistinguisher`: polynomial-time `IsPPT` attack
  breaking `𝔽₂`-affine / shift-coherent word hashes.
* `Cslib.Crypto.CorrelationRobust.smallImageDistinguisher`: computable `0`-coin distinguisher
  testing `p.2 0 ∈ S` against small-image coordinate hashes (effective even at `m = 1` or large
  `|K|`).
* `Cslib.Crypto.CorrelationRobust.affineDiffDistinguisher`: computable `2`-query `0`-coin
  distinguisher testing `y 0 - y 1 = φ (t 0 - t 1) + d` against additive/affine families.
* `Cslib.Crypto.CorrelationRobust.sameInputEqOutputDistinguisher`: computable `2`-query `0`-coin
  collision distinguisher testing `(t 0 = t 1 ∧ y 0 = y 1)` against families with `H 0 = H 1`.

## Main results

* `Cslib.Crypto.CorrelationRobust.sub_le_advantage_bruteForceAdversary`,
  `Cslib.Crypto.CorrelationRobust.exists_ppt_distinguisher_twoPow_ge`: universal finite lower
  bound `1 - |K| / |L| ^ m` and explicit PPT impossibility at batch size `m k = 2 ^ k`.
* `Cslib.Crypto.CorrelationRobust.isPPT_shiftCoherentDistinguisher`,
  `Cslib.Crypto.CorrelationRobust.sub_le_advantage_shiftCoherentDistinguisher`,
  `Cslib.Crypto.CorrelationRobust.not_correlationRobust_of_shiftCoherent`: polynomial-time attack
  achieving advantage at least `1 - 2 / 2 ^ (m k)` against shift-coherent hashes.
* `Cslib.Crypto.CorrelationRobust.advantage_smallImage_eq`: exact `1 - |S| / |L|` advantage when
  `H 0` takes values in `S`.
* `Cslib.Crypto.CorrelationRobust.advantage_affineDiff_eq`: exact `1 - |L|⁻¹` `2`-query break on
  additive/affine families `H 0 x = φ x + c₀`, `H 1 x = φ x + c₁` (separating `m = 1` bijective
  uniformity from `m ≥ 2`).
* `Cslib.Crypto.CorrelationRobust.advantage_sameHash_eq`,
  `Cslib.Crypto.CorrelationRobust.advantage_atLevel_sameInputEqOutputDistinguisher`: exact
  `(|L| - 1) / (|K| * |L|)` collision advantage against any single-function family `H 0 = H 1`,
  yielding `1 / 2 ^ (k + 1)` against `atLevel hash k (m + 2)`.

## References

* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], §5, Definition 1 (for the correlation-robustness
  definition; all concrete bounds, PPT attacks, and separations here are original library
  infrastructure).
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Universal finite counting lower bound (`1 - |K| / |L| ^ m`) -/

/-- Universal brute-force correlation-robustness adversary: given `(t, u)`, searches `K` for a
key `s` matching `u = fun j => H j (t j + s)`. -/
noncomputable def bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Add K]
    [DecidableEq L] (H : Fin m → K → L) : Adversary m K L :=
  fun p => pure (decide (∃ s : K, (fun j => H j (p.1 j + s)) = p.2))

/-- In `realGame H`, `bruteForceAdversary H` always finds the planted key. -/
private theorem realGame_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [DecidableEq L] (H : Fin m → K → L) :
    realGame H (bruteForceAdversary H) = PMF.pure true := by
  simp only [realGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  drop_uniform with s
  drop_uniform with t
  rw [decide_eq_true ⟨s, rfl⟩]

/-- In `idealGame`, for each fixed `t`, at most `|K|` outputs of `H (t + ·)` lie in `Fin m → L`,
so `bruteForceAdversary H` accepts with probability at most `|K| / |L| ^ m`. -/
private theorem idealGame_bruteForceAdversary_true_le {m : ℕ} {K L : Type} [Fintype K]
    [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    idealGame (bruteForceAdversary H) true ≤
      (Fintype.card K : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ^ m := by
  classical
  simp only [idealGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  rw [PMF.bind_pure_decide_apply_true]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := Fintype.card K)
    (B := Fintype.card L ^ m) (pow_pos Fintype.card_pos _) ?_).trans_eq (by simp)
  rw [Fintype.card_fun, Fintype.card_fin, mul_comm]
  refine Nat.mul_le_mul_right _ ((Finset.card_le_card
    (t := Finset.univ.image fun s : K => fun j => H j (t j + s)) fun u hu => ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ (α := K))))
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩

/-- **Universal information-theoretic correlation-robustness lower bound**: every hash `H` has
advantage at least `1 - |K| / |L| ^ m` against `bruteForceAdversary H`. -/
theorem sub_le_advantage_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    1 - (Fintype.card K : ℝ≥0) / (Fintype.card L : ℝ≥0) ^ m ≤
      advantage H (bruteForceAdversary H) :=
  Game.tsub_le_advantage_of_le (by simp [realGame_bruteForceAdversary H, Game.succProbability]) <|
    Game.succProbability_le_iff_apply_true_le.mpr <| by
      simpa only [ENNReal.coe_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
        ENNReal.coe_natCast, ENNReal.coe_pow] using idealGame_bruteForceAdversary_true_le H

/-! ### PPT realization at exponential batch size (`m k = 2 ^ k`) -/

/-- List-enumeration formulation of `bruteForceAdversary` over `BitString.enumList k`, realized in
polynomial time at `m k = 2 ^ k` by `isPPT_bruteForceDistinguisher_twoPow`. -/
noncomputable def bruteForceDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  pure ((BitString.enumList k).any fun s =>
    List.ofFn p.2 ==
      (List.ofFn fun j => List.ofFn (p.1 j)).map fun tj => hash (List.zipWith xor tj s))

/-- `bruteForceDistinguisher hash m k` computes `bruteForceAdversary (atLevel hash k (m k))`. -/
theorem bruteForceDistinguisher_eq_bruteForceAdversary (hash : List Bool → Bool)
    (m : ℕ → ℕ) (k : ℕ) :
    bruteForceDistinguisher hash m k = bruteForceAdversary (atLevel hash k (m k)) := by
  funext ⟨t, u⟩
  simp only [bruteForceDistinguisher, bruteForceAdversary]
  refine congrArg pure (Bool.eq_iff_iff.mpr ?_)
  simp only [List.any_eq_true, BitString.mem_enumList, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hEq⟩
    refine ⟨BitString.ofList k s, funext fun j => ?_⟩
    have hmap := congrArg (fun l => l.getD j false) hEq
    have hj : (j : ℕ) < (List.ofFn u).length := by simp
    have hsEq : List.ofFn (BitString.ofList k s) = s := by
      refine List.ext_getElem (by simp [hs]) fun i h₁ h₂ => ?_
      simp [BitString.ofList, h₂]
    have hgetL : (List.ofFn u).getD j false = u j := by simp
    have hgetR : ((List.ofFn fun i => List.ofFn (t i)).map fun tj =>
        hash (List.zipWith xor tj s)).getD j false =
        atLevel hash k (m k) j (t j + BitString.ofList k s) := by
      simp [List.getD_eq_getElem?_getD, atLevel, BitString.ofFn_add, hsEq]
    rw [hgetL, hgetR] at hmap
    exact hmap.symm
  · rintro ⟨s, hs⟩
    refine ⟨List.ofFn s, by simp, ?_⟩
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < m k := by simpa using h₁
    simp only [List.getElem_ofFn, List.getElem_map, ← hs]
    rw [← BitString.ofFn_add]
    rfl

private theorem encInput_inputsList_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn fun j => List.ofFn (x.inputs j))
      (encInput m) (encList encBits) :=
  (encInput_inputs_polyTime m .id').of_enc_eq fun _ => rfl

private theorem encInput_outputsBits_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn x.outputs) (encInput m) encBits :=
  (encInput_outputs_polyTime m .id').of_enc_eq fun _ => rfl

/-- At exponential batch size `m k = 2 ^ k`, `bruteForceDistinguisher hash (fun k => 2 ^ k)` runs
in polynomial time in its input length `(encInput (fun k => 2 ^ k) x).length` whenever `hash` is
computable in polynomial time. -/
theorem isPPT_bruteForceDistinguisher_twoPow {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    (bruteForceDistinguisher hash (fun k => 2 ^ k)).IsPPT := by
  let m : ℕ → ℕ := fun k => 2 ^ k
  have hlevel : ComputableInPolyTime (fun x : Input m => x.level) (encInput m) encUnary :=
    encInput_level_polyTime m .id'
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  have hbudget : PolyBounded (fun x : Input m => (encInput m x).length) (fun x => 2 ^ x.level) := by
    refine ⟨id, .id, fun x => ?_⟩
    have hle : ((encBitString (m x.level)) x.outputs).length ≤ (encInput m x).length := by
      simp [encInput, encInputFields, encBits_apply]
      omega
    simpa [m, encBitString] using hle
  have henum : ComputableInPolyTime (fun x : Input m => BitString.enumList x.level)
      (encInput m) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hlevel hbudget
  unfold Distinguisher.IsPPT bruteForceDistinguisher
  realize_ppt

/-- **Impossibility of exponential-batch correlation robustness (`m k = 2 ^ k`)**: every
polynomial-time hash is broken by a polynomial-in-input-length `IsPPT` distinguisher at
`m k = 2 ^ k` with advantage at least `1 - 2 ^ k / 2 ^ (2 ^ k)`. -/
theorem exists_ppt_distinguisher_twoPow_ge {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    ∃ D : Distinguisher (fun k => 2 ^ k), D.IsPPT ∧
      ∀ k : ℕ, 1 - (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ (2 ^ k) ≤
        advantage (atLevel hash k (2 ^ k)) (D k) := by
  refine ⟨bruteForceDistinguisher hash (fun k => 2 ^ k),
    isPPT_bruteForceDistinguisher_twoPow hhash, fun k => ?_⟩
  rw [bruteForceDistinguisher_eq_bruteForceAdversary]
  simpa [BitString.card] using sub_le_advantage_bruteForceAdversary (atLevel hash k (2 ^ k))

/-! ### Polynomial-time attack against shift-coherent hashes -/

private theorem realGame_eq_pure_true_of_all {hash : List Bool → Bool} {m : ℕ → ℕ} {k : ℕ}
    (D : Distinguisher m)
    (hD : ∀ s (t : Fin (m k) → BitString k),
      ProbComp.eval (D k (t, fun j => atLevel hash k (m k) j (t j + s))) = PMF.pure true) :
    realGame (atLevel hash k (m k)) (D k) = PMF.pure true := by
  simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform, hD, PMF.bind_const]

/-- Distinguisher checking whether `u` equals either `(hash (t j))_j` or its bitwise complement. -/
noncomputable def shiftCoherentDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  let expected := List.ofFn fun j => atLevel hash k (m k) j (p.1 j)
  pure ((List.ofFn p.2 == expected) || (List.ofFn p.2 == expected.map Bool.not))

/-- `shiftCoherentDistinguisher hash m` runs in polynomial time in its input length whenever `hash`
is computable in polynomial time. -/
theorem isPPT_shiftCoherentDistinguisher {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) (m : ℕ → ℕ) :
    (shiftCoherentDistinguisher hash m).IsPPT := by
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  unfold Distinguisher.IsPPT shiftCoherentDistinguisher
  have hmapEq (x : Input m) :
      (List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j)) =
        (List.ofFn fun j => List.ofFn (x.inputs j)).map hash := by
    simp [atLevel, Function.comp_def]
  simp_rw [hmapEq]
  realize_ppt

private theorem idealGame_shiftCoherentDistinguisher_le (hash : List Bool → Bool) (m : ℕ → ℕ)
    (k : ℕ) :
    idealGame (shiftCoherentDistinguisher hash m k) true ≤ (2 : ℝ≥0∞) / 2 ^ (m k) := by
  classical
  simp only [idealGame, shiftCoherentDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  let u₀ : BitString (m k) := fun j => atLevel hash k (m k) j (t j)
  let u₁ : BitString (m k) := fun j => !(atLevel hash k (m k) j (t j))
  have h := PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (BitString (m k)))
    fun u => ((List.ofFn u == List.ofFn u₀) || (List.ofFn u == (List.ofFn u₀).map Bool.not)) =
      true
  simp only [Bool.decide_eq_true] at h
  rw [h]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := 2) (B := 2 ^ m k) (by positivity)
    ?_).trans_eq (by simp)
  rw [BitString.card, mul_comm 2]
  refine Nat.mul_le_mul_left _ ((Finset.card_le_card (t := {u₀, u₁}) fun u hu => ?_).trans
    Finset.card_le_two)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, beq_iff_eq,
    List.map_ofFn] at hu
  rcases hu with h0 | h1
  · exact Finset.mem_insert.mpr (Or.inl (List.ofFn_injective h0))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (List.ofFn_injective h1))

/-- **Affine / shift-coherent hashes fail correlation robustness in PPT**: whenever shifting a
level-`k` input by `s` flips or preserves `hash` uniformly across all `t`,
`shiftCoherentDistinguisher` achieves advantage at least `1 - 2 / 2 ^ (m k)` at level `k`
(`m k = 2` gives advantage `1 / 2`). -/
theorem sub_le_advantage_shiftCoherentDistinguisher {hash : List Bool → Bool} (m : ℕ → ℕ)
    (k : ℕ) (hshift : ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ (m k) ≤
      advantage (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) := by
  have hreal :
      realGame (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) = PMF.pure true := by
    refine realGame_eq_pure_true_of_all (shiftCoherentDistinguisher hash m) fun s t => ?_
    obtain ⟨b, hb⟩ := hshift s
    simp only [shiftCoherentDistinguisher, ProbComp.eval_pure]
    cases b
    · have hl : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          List.ofFn fun j => atLevel hash k (m k) j (t j) :=
        List.ext_getElem (by simp) fun i h₁ _ => by simp [atLevel, hb]
      simp [hl]
    · have hr : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          (List.ofFn fun j => atLevel hash k (m k) j (t j)).map Bool.not :=
        List.ext_getElem (by simp) fun i h₁ _ => by simp [atLevel, hb]
      simp [hr]
  exact Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability]) <|
    Game.succProbability_le_iff_apply_true_le.mpr <| by
      simpa [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)] using
        idealGame_shiftCoherentDistinguisher_le hash m k

/-- Any hash whose outputs transform coherently under additive input shifts at infinitely many
levels fails `CorrelationRobust`: at batch size `2` the advantage of `shiftCoherentDistinguisher`
is at least `1 / 2` at each such level. -/
theorem not_correlationRobust_of_shiftCoherent {hash : List Bool → Bool}
    (hshift : ∃ᶠ k in Filter.atTop, ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    ¬ CorrelationRobust hash := by
  intro hcr
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hcr.secure (fun _ => 2) (PolynomiallyBounded.const 2) (shiftCoherentDistinguisher hash _)
      (isPPT_shiftCoherentDistinguisher hcr.polyTime _))
  refine hshift.mono fun k hk => ?_
  have hhalfEq : (1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  simpa only [hhalfEq] using sub_le_advantage_shiftCoherentDistinguisher (fun _ => 2) k hk

/-! ### Computable `0`-coin small-image, affine, and single-hash separations -/

section StructuralSeparations

open Cslib.Probability.PMF

/-- Computable `0`-coin distinguisher checking whether the first output lies in a subset `S`. -/
noncomputable def smallImageDistinguisher {m : ℕ} (K : Type) {L : Type} [DecidableEq L]
    (S : Finset L) : Adversary (m + 1) K L :=
  fun p => pure (decide (p.2 0 ∈ S))

/-- Computable `2`-query `0`-coin distinguisher checking `y 0 - y 1 = φ (t 0 - t 1) + d`. -/
noncomputable def affineDiffDistinguisher {m : ℕ} {K L : Type} [Sub K] [Add L] [Sub L]
    [DecidableEq L] (φ : K → L) (d : L) : Adversary (m + 2) K L :=
  fun p => pure (decide (p.2 0 - p.2 1 = φ (p.1 0 - p.1 1) + d))

/-- Computable `2`-query `0`-coin collision distinguisher checking `(t 0 = t 1 ∧ y 0 = y 1)`. -/
noncomputable def sameInputEqOutputDistinguisher {m : ℕ} {K L : Type}
    [DecidableEq K] [DecidableEq L] : Adversary (m + 2) K L :=
  fun p => pure (decide (p.1 0 = p.1 1 ∧ p.2 0 = p.2 1))

/-- **Small-image concrete exact advantage:** whenever `H 0` takes values inside `S : Finset L`,
`smallImageDistinguisher` achieves exact advantage `1 - |S| / |L|` (remaining nontrivial at
`m = 1` or large `|K|` where `sub_le_advantage_bruteForceAdversary` collapses below `0`). -/
theorem advantage_smallImage_eq {m : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 1) → K → L) (S : Finset L) (himg : ∀ x : K, H 0 x ∈ S) :
    advantage H (smallImageDistinguisher K S) =
      1 - (S.card : ℝ≥0) / (Fintype.card L : ℝ≥0) := by
  have hreal : realGame H (smallImageDistinguisher K S) = PMF.pure true := by
    simp only [realGame, smallImageDistinguisher, himg, decide_true, pmf_norm,
      ProbComp.eval_uniform, PMF.bind_const]
  have hprob : (idealGame (smallImageDistinguisher (m := m) K S)) true =
      (S.card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ := by
    simp only [idealGame, smallImageDistinguisher, pmf_norm, ProbComp.eval_uniform]
    refine bind_apply_of_forall _ fun _ => ?_
    have hmap : ((PMF.uniformOfFintype (Fin (m + 1) → L)).bind fun u =>
        PMF.pure (decide (u 0 ∈ S))) =
        (PMF.uniformOfFintype L).bind fun y => PMF.pure (decide (y ∈ S)) := by
      rw [← uniformOfFintype_pi_map_eval (π := fun _ : Fin (m + 1) => L) 0, PMF.bind_map]
      rfl
    rw [hmap, bind_pure_decide_apply_true, toOuterMeasure_uniformOfFintype]
    have hfilt : Finset.univ.filter (fun x : L => x ∈ ({y : L | y ∈ S} : Set L)) = S := by
      ext x
      simp
    rw [hfilt]
  have hideal : Game.succProbability (idealGame (smallImageDistinguisher (m := m) K S)) =
      (S.card : ℝ≥0) / (Fintype.card L : ℝ≥0) := by
    rw [div_eq_mul_inv]
    ennreal_to_nnreal [Game.succProbability] using hprob
  rw [advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- **Affine / additive `2`-query exact break (`1 - |L|⁻¹`):** if `H 0 x = φ x + c₀` and
`H 1 x = φ x + c₁` for an additive homomorphism `φ : K →+ L`, `affineDiffDistinguisher φ (c₀ - c₁)`
achieves exact advantage `1 - |L|⁻¹` (separating `realGame_oneQuery_eq_idealGame_of_bijective` on
bijective maps `id` from `m ≥ 2`). -/
theorem advantage_affineDiff_eq {m : ℕ} {K L : Type}
    [AddGroup K] [Fintype K] [Nonempty K]
    [AddCommGroup L] [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 2) → K → L) (φ : K →+ L) (c₀ c₁ : L)
    (h0 : ∀ x : K, H 0 x = φ x + c₀) (h1 : ∀ x : K, H 1 x = φ x + c₁) :
    advantage H (affineDiffDistinguisher φ (c₀ - c₁)) = 1 - (Fintype.card L : ℝ≥0)⁻¹ := by
  let D : Adversary (m + 2) K L := affineDiffDistinguisher φ (c₀ - c₁)
  have hreal : realGame H D = PMF.pure true := by
    have hpt : ∀ (s : K) (t : Fin (m + 2) → K),
        H 0 (t 0 + s) - H 1 (t 1 + s) = φ (t 0 - t 1) + (c₀ - c₁) := fun s t => by
      rw [h0, h1, map_add, map_add, map_sub]
      abel
    simp only [realGame, D, affineDiffDistinguisher, pmf_norm, ProbComp.eval_uniform, hpt,
      decide_true, PMF.bind_const]
  have hinner : ∀ rhs : L,
      ((PMF.uniformOfFintype (Fin (m + 2) → L)).bind fun u =>
        PMF.pure (decide (u 0 - u 1 = rhs))) true = (Fintype.card L : ℝ≥0∞)⁻¹ := fun rhs => by
    rw [bind_uniformOfFintype_pi_pair (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)
      (fun u₀ u₁ => PMF.pure (decide (u₀ - u₁ = rhs))), PMF.bind_comm]
    refine PMF.bind_apply_of_forall _ fun u₁ => ?_
    have heq (u₀ : L) : (u₀ - u₁ = rhs) ↔ (rhs + u₁ = u₀) := by
      constructor <;> intro h <;> rw [← h] <;> abel
    simp_rw [heq]
    exact uniformOfFintype_bind_decide_eq_apply_true (rhs + u₁)
  have hprob : (idealGame D) true = (Fintype.card L : ℝ≥0∞)⁻¹ := by
    simp only [idealGame, D, affineDiffDistinguisher, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_apply_of_forall _ fun t => hinner (φ (t 0 - t 1) + (c₀ - c₁))
  have hideal : Game.succProbability (idealGame D) = (Fintype.card L : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hprob
  rw [advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- **Single-hash input-collision break:** for any family `H : Fin (m + 2) → K → L` with
`H 0 = H 1` (including `CorrelationRobust.atLevel` single-hash families),
`sameInputEqOutputDistinguisher` achieves exact advantage `(|L| - 1) / (|K| * |L|)`. -/
theorem advantage_sameHash_eq {m : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Add K]
    [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 2) → K → L) (hsame : H 0 = H 1) :
    advantage H (sameInputEqOutputDistinguisher (m := m) (K := K) (L := L)) =
      ((Fintype.card L : ℝ≥0) - 1) / ((Fintype.card K : ℝ≥0) * Fintype.card L) := by
  let D := sameInputEqOutputDistinguisher (m := m) (K := K) (L := L)
  have hrealP : (realGame H D) true = (Fintype.card K : ℝ≥0∞)⁻¹ := by
    simp only [realGame, D, sameInputEqOutputDistinguisher, pmf_norm, ProbComp.eval_uniform]
    refine PMF.bind_apply_of_forall _ fun s => ?_
    have hcoinc : (fun t : Fin (m + 2) → K =>
        PMF.pure (decide (t 0 = t 1 ∧ H 0 (t 0 + s) = H 1 (t 1 + s)))) =
        fun t => PMF.pure (decide (t 0 = t 1)) := by
      funext t
      by_cases ht : t 0 = t 1 <;> simp [ht, hsame]
    rw [hcoinc]
    exact eval_uniformOfFintype_pi_eq_pair (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)
  have hidealP : (idealGame D) true =
      (Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card L : ℝ≥0∞)⁻¹ := by
    simp only [idealGame, D, sameInputEqOutputDistinguisher, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_apply]
    have hrow : ∀ t : Fin (m + 2) → K,
        ((PMF.uniformOfFintype (Fin (m + 2) → L)).bind fun u =>
          PMF.pure (decide (t 0 = t 1 ∧ u 0 = u 1))) true =
          if t 0 = t 1 then (Fintype.card L : ℝ≥0∞)⁻¹ else 0 := fun t => by
      by_cases ht : t 0 = t 1
      · simp only [ht, true_and, ↓reduceIte]
        exact eval_uniformOfFintype_pi_eq_pair (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)
      · simp [ht, PMF.bind_const]
    simp_rw [hrow, mul_ite, mul_zero]
    have hsum : (∑' t : Fin (m + 2) → K,
        if t 0 = t 1 then (PMF.uniformOfFintype (Fin (m + 2) → K)) t * (Fintype.card L : ℝ≥0∞)⁻¹
        else 0) =
        ((PMF.uniformOfFintype (Fin (m + 2) → K)).bind fun t =>
          PMF.pure (decide (t 0 = t 1))) true * (Fintype.card L : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun t => ?_
      by_cases ht : t 0 = t 1 <;> simp [ht]
    rw [hsum, eval_uniformOfFintype_pi_eq_pair (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)]
  have hreal : Game.succProbability (realGame H D) = (Fintype.card K : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hrealP
  have hideal : Game.succProbability (idealGame D) =
      (Fintype.card K : ℝ≥0)⁻¹ * (Fintype.card L : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hidealP
  have hcardL : (1 : ℝ≥0) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have hle' : (Fintype.card K : ℝ≥0)⁻¹ * (Fintype.card L : ℝ≥0)⁻¹ ≤
      (Fintype.card K : ℝ≥0)⁻¹ :=
    mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ hcardL)
  have hle : Game.succProbability (idealGame D) ≤ Game.succProbability (realGame H D) := by
    rw [hreal, hideal]
    exact hle'
  rw [advantage, Game.advantage_eq_tsub_of_le hle, hreal, hideal]
  have hneK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hneL : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := L)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle', NNReal.coe_div, NNReal.coe_sub hcardL]
  push_cast
  field_simp [hneK, hneL]

/-- Every single-hash family `atLevel hash k (m + 2)` achieves exact `2`-query collision
advantage `1 / 2 ^ (k + 1)` against `sameInputEqOutputDistinguisher`. -/
theorem advantage_atLevel_sameInputEqOutputDistinguisher (hash : List Bool → Bool) (k m : ℕ) :
    advantage (atLevel hash k (m + 2)) sameInputEqOutputDistinguisher =
      (2 ^ (k + 1) : ℝ≥0)⁻¹ := by
  rw [advantage_sameHash_eq _ rfl, BitString.card, Fintype.card_bool]
  have htwo : (2 : ℝ≥0) - 1 = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  push_cast
  rw [htwo, one_div, pow_succ]

end StructuralSeparations

end Cslib.Crypto.CorrelationRobust
