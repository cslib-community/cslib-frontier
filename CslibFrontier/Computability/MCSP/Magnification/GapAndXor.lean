/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.FormulaXor
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.Nat.Subexponential
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.MCSP.FormulaMagnification.SublinearAverageCase
import CslibFrontier.Computability.MCSP.Magnification.MaskOracle
import CslibFrontier.Computability.MCSP.XorLocality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.SmallBias.Code

/-!
# Magnification from `NQuasiP ⊆ NC¹`: `MCSP` in GapAND of Formula-XOR

Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25] prove: if, for some `ε > 0`,
`MCSP[2 ^ (n ^ (1/3))]` is not computed by a GapAND gate of fan-in `O(N)` over Formula-XOR circuits
of size `N ^ ε`, then `NQP ⊄ NC¹`. The proof hashes a truth table `x` of `N = 2 ^ n` bits by a few
bits of an error-correcting code of `x` and asks an `NQP` oracle whether some truth table of small
circuit complexity has the same bits; if `NQP ⊆ NC¹`, the oracle has small formulas.

`gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one` proves the contrapositive for every size
bound `s n = 2 ^ o(n)` (`Cslib.SubexponentiallyBounded s`): if `NQuasiP ⊆ NC 1`, a GapAND gate of
fan-in `N + 1` over Formula-XOR circuits (`Cslib.Circuits.Boolean.GapAndFormulaXorClass`) with
`N ^ o(1)` leaves, constants counted, accepts the truth tables of circuit complexity at most `s n`
and rejects all other words. The statement of the source, at `s n = ⌊2 ^ (n ^ (1/3))⌋`, is
`not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass`.

The code is the small-bias code of Alon, Goldreich, Håstad and Peralta
(`Cslib.BitString.poweringWord`) in place of the Justesen code of the source. A position is a pair
of seeds, and two distinct words agree on at most `(5 / 8) ^ 2 ≤ 1 / 2` of the positions. Each of
the `N + 1` entries of the GapAND gate reads `k + 20` positions, where `2 ^ k` bounds the number of
yes-instances, chosen so that every no-instance is told apart from all yes-instances in nine tenths
of the entries (`Cslib.Fintype.exists_mostly_separating`). An entry asks the oracle
`Cslib.GapMCSP.MaskOracle.language`, which is in `NQuasiP`, about the code bits of its input at its
positions. The code bits are parities, and the formula of the oracle with the header bits of the
query fixed is a Formula-XOR circuit.

## Main results

* `Cslib.GapMCSP.gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one`: if `NQuasiP ⊆ NC 1`, then
  `MCSP[2 ^ o(n)]` is in GapAND of fan-in `N + 1` over Formula-XOR circuits of size `N ^ o(1)`.
* `Cslib.GapMCSP.not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass`: Theorem 25 of the
  source.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.GapMCSP

open Filter Finset Circuits Circuits.Boolean Complexity Cslib.BitString Cslib.BinaryField
  Turing.MultiTapeTM

/-! ### The small-bias code -/

section Code

variable {N : ℕ}

/-- A seed of a small-bias mask on `N` bits. -/
private abbrev Seed (N : ℕ) : Type :=
  BitString (smallBiasDegree N 4) × BitString (smallBiasDegree N 4)

/-- The small-bias mask of a seed. -/
private def mask (s : Seed N) : BitString N :=
  ofList N (poweringWord (fieldTable (smallBiasDegree N 4)) N (List.ofFn s.1) (List.ofFn s.2))

/-- The words of a seed. -/
private def seedWords (s : Seed N) : List Bool × List Bool :=
  (List.ofFn s.1, List.ofFn s.2)

/-- The mask bit of the oracle at a seed is the inner product with the mask. -/
private theorem maskBit_ofFn (x : BitString N) (s : Seed N) :
    MaskOracle.maskBit (List.ofFn x) (seedWords s).1 (seedWords s).2 = mask s ⬝ᵥ x := by
  have h : List.ofFn (mask s) =
      poweringWord (fieldTable (smallBiasDegree N 4)) N (List.ofFn s.1) (List.ofFn s.2) :=
    ofFn_ofList (length_poweringWord _ _ _ _)
  simp only [MaskOracle.maskBit, seedWords, List.length_ofFn]
  rw [← listDot_ofFn, h]

/-- Two distinct words have the same mask bit at no more than `5 / 8` of the seeds. -/
private theorem eight_mul_card_agree_le {x y : BitString N} (hxy : x ≠ y) :
    8 * #{s : Seed N | mask s ⬝ᵥ x = mask s ⬝ᵥ y} ≤ 5 * Fintype.card (Seed N) := by
  have hb : IsSmallBias (1 / ((4 : ℕ) : ℝ))
      ((Cslib.Probability.PMF.uniformOfFintype (Seed N)).map mask) :=
    isSmallBias_poweringWord N (by norm_num)
  have h := ((isSmallBias_map_iff_hammingDist_sampleCode mask).1 hb x y hxy).1
  have hD : hammingDist (sampleCode (mask (N := N)) x) (sampleCode mask y) =
      #{s : Seed N | ¬mask s ⬝ᵥ x = mask s ⬝ᵥ y} := by
    simp only [hammingDist, sampleCode_apply, dotProduct_comm x, dotProduct_comm y, ne_eq]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Seed N)))
    fun s => mask s ⬝ᵥ x = mask s ⬝ᵥ y
  rw [card_univ] at hsum
  rw [hD] at h
  have hr : (8 : ℝ) * #{s : Seed N | mask s ⬝ᵥ x = mask s ⬝ᵥ y} ≤
      5 * Fintype.card (Seed N) := by
    have hs : (#{s : Seed N | mask s ⬝ᵥ x = mask s ⬝ᵥ y} : ℝ) +
        #{s : Seed N | ¬mask s ⬝ᵥ x = mask s ⬝ᵥ y} = Fintype.card (Seed N) := by
      exact_mod_cast hsum
    have h4 : (1 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 3 / 4 := by norm_num
    rw [h4] at h
    linarith
  exact_mod_cast hr

/-- A position of the code: a pair of seeds. -/
private abbrev Position (N : ℕ) : Type := Seed N × Seed N

/-- The code bits of a word at a position. -/
private def posVal (x : BitString N) (p : Position N) : Bool × Bool :=
  (mask p.1 ⬝ᵥ x, mask p.2 ⬝ᵥ x)

/-- Two distinct words agree on at most half of the positions. -/
private theorem two_mul_card_posVal_eq_le (x y : BitString N) (hxy : x ≠ y) :
    2 * #{p : Position N | posVal x p = posVal y p} ≤ Fintype.card (Position N) := by
  have hA := eight_mul_card_agree_le hxy
  have hprod : univ.filter (fun p : Position N => posVal x p = posVal y p) =
      univ.filter (fun s : Seed N => mask s ⬝ᵥ x = mask s ⬝ᵥ y) ×ˢ
        univ.filter (fun s : Seed N => mask s ⬝ᵥ x = mask s ⬝ᵥ y) := by
    ext p
    simp [posVal, Prod.ext_iff]
  rw [hprod, card_product, Fintype.card_prod]
  nlinarith [Nat.mul_le_mul hA hA]

/-- The `2 t` seeds of `t` positions, two for each. -/
private def seedAt {t : ℕ} (g : Fin t → Position N) (j : Fin (t * 2)) : Seed N :=
  if (finProdFinEquiv.symm j).2 = 0 then (g (finProdFinEquiv.symm j).1).1
  else (g (finProdFinEquiv.symm j).1).2

/-- A property of every seed of `t` positions is one of both seeds of each position. -/
private theorem forall_seedAt_iff {t : ℕ} (g : Fin t → Position N) (P : Seed N → Prop) :
    (∀ j, P (seedAt g j)) ↔ ∀ i, P (g i).1 ∧ P (g i).2 := by
  constructor
  · intro h i
    exact ⟨by simpa [seedAt] using h (finProdFinEquiv (i, 0)),
      by simpa [seedAt] using h (finProdFinEquiv (i, 1))⟩
  · intro h j
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    fin_cases b <;> simp [seedAt, h i]

end Code

/-! ### The queries of the entries -/

section Query

variable {N : ℕ}

/-- The header of a query: the arity `n`, the size bound `σ`, `2 ^ m` bits of padding, and the
seeds of the positions `g`. -/
private def headerOf (n σ m : ℕ) {t : ℕ} (g : Fin t → Position N) : MaskOracle.Header :=
  ⟨n, σ, List.replicate (2 ^ m) false, List.ofFn fun j => seedWords (seedAt g j)⟩

/-- The code bits of `x` at the seeds of the positions `g`. -/
private def codeBits {t : ℕ} (g : Fin t → Position N) (x : BitString N) : Fin (t * 2) → Bool :=
  fun j => mask (seedAt g j) ⬝ᵥ x

/-- The length of the queries with arity `n`, size bound `σ`, `2 ^ m` bits of padding, and `t`
positions of seeds of `w` bits. -/
private def queryLength (n σ m t w : ℕ) : ℕ :=
  2 * (2 * n + 1 + (2 * (Nat.bits σ).length + 1 +
    (2 * 2 ^ m + 1 + t * 2 * (2 * (3 * w + 1) + 1)))) + 1 + t * 2

private theorem length_query (n σ m : ℕ) {t : ℕ} (g : Fin t → Position N) (x : BitString N) :
    (MaskOracle.query (headerOf n σ m g) (List.ofFn (codeBits g x))).length =
      queryLength n σ m t (smallBiasDegree N 4) := by
  have hseeds : (encList (encProd encBits encBits)
      (List.ofFn fun j => seedWords (seedAt g j))).length =
        t * 2 * (2 * (3 * smallBiasDegree N 4 + 1) + 1) := by
    rw [length_encList_of_forall _ _ (k := 3 * smallBiasDegree N 4 + 1)]
    · simp
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      simp only [seedWords, length_encProd, encBits_apply, List.length_ofFn]
      ring
  simp only [MaskOracle.query, MaskOracle.encHeader_apply, MaskOracle.encHeaderFields, headerOf,
    List.length_append, Cslib.Encoding.length_delimit, length_encProd, hseeds, List.length_ofFn]
  simp [queryLength]

/-- The oracle accepts the query of `x` at the positions `g` exactly when some truth table of
circuit complexity at most `σ` has the code bits of `x` at the positions. -/
private theorem query_mem_language_iff {n σ m t : ℕ} (hm : 4 * n + 9 ≤ (m + 1) ^ 2)
    (g : Fin t → Position (2 ^ n)) (x : BitString (2 ^ n)) :
    MaskOracle.query (headerOf n σ m g) (List.ofFn (codeBits g x)) ∈ MaskOracle.language ↔
      ∃ y : BitString (2 ^ n),
        complexity interpretation (single ((MCSP.truthTable n).symm y)) ≤ σ ∧
          ∀ i, posVal x (g i) = posVal y (g i) := by
  rw [MaskOracle.mem_language_query_iff
    (MaskOracle.arityOk_query (h := headerOf n σ m g) _ hm (by simp [headerOf]))]
  dsimp only [headerOf]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [MaskOracle.seedsOk_ofFn_iff]
  simp only [maskBit_ofFn, codeBits]
  rw [forall_seedAt_iff g fun s => mask s ⬝ᵥ y = mask s ⬝ᵥ x]
  simp only [posVal, Prod.ext_iff, eq_comm]

end Query

/-! ### Fixing the header bits of a formula -/

/-- The formula `F` on a prefix `P` followed by `t` bits, with the prefix fixed. -/
private def fixPrefix {t : ℕ} (P : List Bool) (F : Formula signature (P.length + t)) :
    Formula signature t :=
  F.bind (Fin.append (fun i : Fin P.length => Formula.const P[i]) Formula.input)

private theorem eval_fixPrefix {t : ℕ} (P : List Bool) (F : Formula signature (P.length + t))
    (y : BitString t) : (fixPrefix P F).eval interpretation y =
      F.eval interpretation (Fin.append (fun i : Fin P.length => P[i]) y) := by
  rw [fixPrefix, Formula.eval_bind]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

private theorem leafSize_fixPrefix_le {t : ℕ} (P : List Bool)
    (F : Formula signature (P.length + t)) : (fixPrefix P F).leafSize ≤ F.leafSize := by
  refine Formula.leafSize_bind_le (fun i => ?_) F
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [Formula.const]
  · simp

/-! ### The entries at one length -/

/-- The number of positions read by an entry, less `20`: `2 ^ k` bounds the number of
yes-instances of length `N`. -/
private def kAt (s : ℕ → ℕ) (N : ℕ) : ℕ :=
  computableFunctionsLogBound (Nat.log 2 N) (s (Nat.log 2 N))

/-- The length of the queries at input length `N`. -/
private def lengthAt (s : ℕ → ℕ) (N : ℕ) : ℕ :=
  queryLength (Nat.log 2 N) (s (Nat.log 2 N)) (Nat.sqrt (4 * Nat.log 2 N + 9)) (kAt s N + 20)
    (smallBiasDegree N 4)

/-- **The entries at one length.** Given formulas `F ℓ` for the oracle at every length `ℓ`, the
GapAND gate of fan-in `N + 1` separates the yes-instances of length `N` from the no-instances, with
Formula-XOR circuits of size at most the leaf size of `F (lengthAt s N)`, and at least `1`. -/
private theorem exists_entries (s : ℕ → ℕ) (F : ∀ ℓ, Formula signature ℓ)
    (hF : ∀ ℓ, (F ℓ).Computes interpretation
      (Language.slice (α := Bool) MaskOracle.language ℓ)) (N : ℕ) :
    ∃ E : Fin (N + 1) → FormulaXor N,
      (∀ r, (E r).size ≤ max (F (lengthAt s N)).leafSize 1) ∧
      (∀ x : BitString N, List.ofFn x ∈ yesSet s → ∀ r, (E r).eval x = true) ∧
      ∀ x : BitString N, List.ofFn x ∈ (yesSet s)ᶜ → 10 * #{r | (E r).eval x = true} ≤ N + 1 := by
  classical
  by_cases hpow : ∃ n, N = 2 ^ n
  swap
  · -- no words of length `N` are truth tables: constant entries
    refine ⟨fun _ => ⟨0, Fin.elim0, Formula.const false⟩, fun _ => ?_, fun x hx => ?_,
      fun x _ => ?_⟩
    · simp [FormulaXor.size, Formula.const]
    · obtain ⟨n, hn, _⟩ := hx
      exact (hpow ⟨n, by simpa using hn⟩).elim
    · simp [FormulaXor.eval]
  obtain ⟨n, rfl⟩ := hpow
  have hn : Nat.log 2 (2 ^ n) = n := Nat.log_pow one_lt_two n
  set k := kAt s (2 ^ n)
  set m := Nat.sqrt (4 * n + 9)
  have hm : 4 * n + 9 ≤ (m + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (4 * n + 9)
    rw [sq]
    exact h.le
  -- the yes-instances and the positions of the entries
  let Y : Finset (BitString (2 ^ n)) := {x | List.ofFn x ∈ yesSet s}
  have hY : #Y ≤ 2 ^ k := by
    have h := ncard_setOf_ofFn_mem_yesSet_le s (2 ^ n)
    have hc : (Y : Set (BitString (2 ^ n))) = {x | List.ofFn x ∈ yesSet s} := by
      ext x
      simp [Y]
    rw [← Set.ncard_coe_finset, hc]
    exact h
  obtain ⟨A, hA⟩ := Fintype.exists_mostly_separating (val := posVal)
    (two_mul_card_posVal_eq_le) hY (by simp) (Nat.lt_succ_self (2 ^ n))
  -- the entry `r` with its query
  let P (r : Fin (2 ^ n + 1)) : List Bool :=
    Cslib.Encoding.delimit (MaskOracle.encHeader (headerOf n (s n) m (A r)))
  have hP (r : Fin (2 ^ n + 1)) : (P r).length + (k + 20) * 2 = lengthAt s (2 ^ n) := by
    have h := length_query n (s n) m (A r) (fun _ => false)
    simp only [MaskOracle.query, List.length_append, List.length_ofFn] at h
    rw [h, lengthAt, hn]
  have hE (r : Fin (2 ^ n + 1)) := FormulaXor.exists_eval_eq_size_le
    (fun j => ({i | mask (seedAt (A r) j) i = true} : Finset (Fin (2 ^ n))))
    (fixPrefix (P r) (F ((P r).length + (k + 20) * 2)))
  choose E hEsize hEeval using hE
  -- the value of an entry
  have hval (x : BitString (2 ^ n)) (r : Fin (2 ^ n + 1)) :
      (E r).eval x = true ↔ A r ∈ Fintype.confusedTuples posVal Y (k + 20) x := by
    rw [hEeval, eval_fixPrefix, hF]
    refine (Language.slice_eq_true_iff (L := MaskOracle.language)).trans ?_
    rw [List.ofFn_fin_append]
    simp only [Fin.getElem_fin, List.ofFn_getElem]
    have hbits : (List.ofFn fun j => parityOn {i | mask (seedAt (A r) j) i = true} x) =
        List.ofFn (codeBits (A r) x) := by
      congr 1
      funext j
      rw [codeBits, dotProduct_comm, dotProduct_eq_parityOn]
    rw [hbits]
    change MaskOracle.query (headerOf n (s n) m (A r)) (List.ofFn (codeBits (A r) x)) ∈
      MaskOracle.language ↔ _
    rw [query_mem_language_iff hm, Fintype.confusedTuples, mem_biUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, ?_, ?_⟩
      · simp only [Y, mem_filter, mem_univ, true_and]
        exact ofFn_mem_yesSet_iff.2 hy
      · simpa [Fintype.mem_piFinset] using hxy
    · rintro ⟨y, hy, hxy⟩
      simp only [Y, mem_filter, mem_univ, true_and] at hy
      exact ⟨y, ofFn_mem_yesSet_iff.1 hy, by simpa [Fintype.mem_piFinset] using hxy⟩
  refine ⟨E, fun r => (hEsize r).trans (max_le_max ?_ le_rfl), fun x hx r => ?_,
    fun x hx => ?_⟩
  · rw [← hP r]
    exact leafSize_fixPrefix_le _ _
  · rw [hval, Fintype.confusedTuples, mem_biUnion]
    refine ⟨x, ?_, by simp⟩
    simp only [Y, mem_filter, mem_univ, true_and]
    exact hx
  · have hxY : x ∉ Y := by
      simp only [Y, mem_filter, mem_univ, true_and]
      exact hx
    refine (Nat.mul_le_mul_left 10 (card_le_card fun r hr => ?_)).trans (hA x hxY)
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact (hval x r).1 hr

/-! ### Sizes `N ^ o(1)` -/

/-- `f N = N ^ o(1)`: for every `ε > 0`, eventually `f N ≤ N ^ ε`. -/
private def SubpolyBounded (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ (N : ℝ) ^ ε

namespace SubpolyBounded

variable {f g : ℕ → ℕ}

private theorem const (c : ℕ) : SubpolyBounded fun _ => c := fun _ hε =>
  tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop (c : ℝ))

private theorem add (hf : SubpolyBounded f) (hg : SubpolyBounded g) :
    SubpolyBounded fun N => f N + g N := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε), tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hε) hε 2 0)] with N h1 h2 h3
  push_cast
  linarith

private theorem mul (hf : SubpolyBounded f) (hg : SubpolyBounded g) :
    SubpolyBounded fun N => f N * g N := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with N h1 h2
  push_cast
  calc (f N : ℝ) * g N ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (N : ℝ) ^ ε := by
        rw [← Real.rpow_add' (Nat.cast_nonneg _) (by linarith), add_halves]

private theorem pow (hf : SubpolyBounded f) (d : ℕ) : SubpolyBounded fun N => f N ^ d := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa [pow_succ] using ih.mul hf

private theorem mono (hg : SubpolyBounded g) (h : ∀ N, f N ≤ g N) : SubpolyBounded f :=
  fun ε hε => (hg ε hε).mono fun N hN => (Nat.cast_le.2 (h N)).trans hN

private theorem log : SubpolyBounded (Nat.log 2) := by
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_log_add_le_rpow (1 / Real.log 2) 0 hε)] with N h
  have h' : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb N 2
  calc (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := h'
    _ = 1 / Real.log 2 * Real.log N + 0 := by ring
    _ ≤ _ := h

/-- The padding `2 ^ √(4 log₂ N + 9)` is `N ^ o(1)`. -/
private theorem two_pow_sqrt : SubpolyBounded fun N => 2 ^ Nat.sqrt (4 * Nat.log 2 N + 9) := by
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.log_mono_right h)
      fun n => ⟨2 ^ n, (Nat.log_pow one_lt_two n).ge⟩
  filter_upwards [hlog.eventually (eventually_ge_atTop (13 * (d + 1) ^ 2)),
    eventually_gt_atTop 0] with N hn hN
  set n := Nat.log 2 N
  set r := Nat.sqrt (4 * n + 9)
  have hr : r * r ≤ 4 * n + 9 := Nat.sqrt_le _
  have hd1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ d.succ_pos
  have hrd : r * (d + 1) ≤ n := by
    refine Nat.mul_self_le_mul_self_iff.1 ?_
    calc r * (d + 1) * (r * (d + 1)) = r * r * (d + 1) ^ 2 := by ring
      _ ≤ (4 * n + 9) * (d + 1) ^ 2 := Nat.mul_le_mul_right _ hr
      _ ≤ 13 * n * (d + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = n * (13 * (d + 1) ^ 2) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ hn
  have hr' : r ≤ n / (d + 1) := (Nat.le_div_iff_mul_le d.succ_pos).2 hrd
  have hexp : ((n / (d + 1) : ℕ) : ℝ) ≤ (n : ℝ) * ε := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_add, Nat.cast_one, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)
  refine (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos hr')).trans ?_
  rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans ?_
  rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne') hε.le

end SubpolyBounded

/-- The field degree is at most `log₂ N + 3`. -/
private theorem smallBiasDegree_le (N : ℕ) : smallBiasDegree N 4 ≤ Nat.log 2 N + 3 := by
  have h := Nat.lt_pow_succ_log_self one_lt_two N
  have h' : max 1 (N * 4) < 2 ^ (Nat.log 2 N + 3) := by
    rw [pow_add, pow_succ] at *
    have := Nat.one_le_two_pow (n := Nat.log 2 N)
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h'
  unfold smallBiasDegree
  omega

/-- The query length is `N ^ o(1)` when `s n = 2 ^ o(n)`. -/
private theorem subpolyBounded_lengthAt {s : ℕ → ℕ} (hs : SubexponentiallyBounded s) (c d : ℕ) :
    SubpolyBounded fun N => max (c * (lengthAt s N + 1) ^ d) 1 := by
  let B (N : ℕ) : ℕ := Nat.log 2 N + kAt s N + 2 ^ Nat.sqrt (4 * Nat.log 2 N + 9) + 1
  have hB : SubpolyBounded B :=
    ((SubpolyBounded.log.add (eventually_computableFunctionsLogBound_le_rpow hs)).add
      SubpolyBounded.two_pow_sqrt).add (SubpolyBounded.const 1)
  refine (((SubpolyBounded.const c).mul (((SubpolyBounded.const 2001).mul
    (hB.pow 2)).pow d)).add (SubpolyBounded.const 1)).mono fun N => ?_
  have hlen : lengthAt s N + 1 ≤ 2001 * B N ^ 2 := by
    have hw := smallBiasDegree_le N
    have hbits : (Nat.bits (s (Nat.log 2 N))).length ≤ kAt s N := by
      rw [Nat.size_eq_bits_len]
      refine (Nat.size_le.2 Nat.lt_two_pow_self).trans ?_
      unfold kAt computableFunctionsLogBound
      nlinarith
    have hBdef : B N = Nat.log 2 N + kAt s N + 2 ^ Nat.sqrt (4 * Nat.log 2 N + 9) + 1 := rfl
    have hP1 := Nat.one_le_two_pow (n := Nat.sqrt (4 * Nat.log 2 N + 9))
    have ht : kAt s N + 20 ≤ 20 * B N := by
      rw [hBdef]
      omega
    have hw' : 24 * smallBiasDegree N 4 + 14 ≤ 86 * B N := by
      rw [hBdef]
      omega
    have hprod := Nat.mul_le_mul ht hw'
    have hsq : B N ≤ B N ^ 2 := Nat.le_self_pow two_ne_zero _
    simp only [lengthAt, queryLength]
    nlinarith
  refine max_le ?_ (by omega)
  have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
  omega

/-! ### The theorem -/

/-- **`NQuasiP ⊆ NC¹` puts `MCSP[2 ^ o(n)]` in GapAND of Formula-XOR**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25, contrapositive]. If every language in
`NQuasiP` is in `NC 1`, then for every size bound `s n = 2 ^ o(n)`
(`Cslib.SubexponentiallyBounded s`) a GapAND gate of fan-in `N + 1` over Formula-XOR circuits of
size `S N = N ^ o(1)` (`Cslib.Circuits.Boolean.GapAndFormulaXorClass`) accepts the truth tables of
length `N` of circuit complexity at most `s n` and rejects all other words of length `N`. The size
of a Formula-XOR circuit counts its leaves, constants included. -/
theorem gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ NC 1)
    {s : ℕ → ℕ} (hs : SubexponentiallyBounded s) :
    ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ ε) ∧
      GapAndFormulaXorClass (fun N => N + 1) S (yesSet s) (yesSet s)ᶜ := by
  obtain ⟨F, p, hp, hF⟩ := mem_FormulaPoly_iff_exists_formulas.1
    (NC_one_subset_FormulaPoly (hN MaskOracle.language MaskOracle.language_mem_NQuasiP))
  obtain ⟨c, d, hpc⟩ := polynomiallyBounded_iff_le.1 hp
  refine ⟨fun N => max (c * (lengthAt s N + 1) ^ d) 1, subpolyBounded_lengthAt hs c d,
    fun N => ⟨N.succ_pos, ?_⟩⟩
  obtain ⟨E, hsize, hyes, hno⟩ := exists_entries s F (fun ℓ => (hF ℓ).2) N
  exact ⟨E, fun r => (hsize r).trans (max_le_max ((hF _).1.trans (hpc _)) le_rfl), hyes, hno⟩

/-- `s n = ⌊2 ^ (n ^ (1/3))⌋` is `2 ^ o(n)`. -/
private theorem subexponentiallyBounded_cubeRoot :
    SubexponentiallyBounded fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ := by
  refine MCSP.subexponentiallyBounded_sqrtThreshold.mono_of_le fun n => ?_
  refine MCSP.le_sqrtThreshold_iff.2 ((Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

/-- **Theorem 25** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 3.2.2]. If, for some
`ε > 0`, no GapAND gate of fan-in `N + 1` over Formula-XOR circuits of size eventually at most
`N ^ ε` accepts the truth tables of length `N` of circuit complexity at most `2 ^ (n ^ (1/3))` and
rejects all other words of length `N`, then `NQuasiP ⊄ NC 1`. The source has a fan-in `O(N)` and
counts the leaves of a Formula-XOR circuit, constants included, as its size. -/
theorem not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass {ε : ℝ} (hε : 0 < ε)
    (h : ∀ S : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ ε) →
      ¬GapAndFormulaXorClass (fun N => N + 1) S
        (yesSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊)
        (yesSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊)ᶜ) :
    ¬∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ NC 1 := fun hN =>
  let ⟨S, hS, hC⟩ :=
    gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one hN subexponentiallyBounded_cubeRoot
  h S (hS ε hε) hC

end Cslib.GapMCSP
