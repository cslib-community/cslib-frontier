/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trevisan's seeded randomness extractor via RRV weak designs

This module formalizes Trevisan's seeded randomness extractor ([Trevisan2001], Section 3;
[Vadhan2012], Section 6.2.2, Theorem 6.13; locators not verified against primary PDF) combined with
the column-partitioned weak-design construction of Raz, Reingold, and Vadhan
([RazReingoldVadhan2002], Section 4; [Vadhan2012], Section 6.2.3, Lemma 6.19; locators not
verified against primary PDF) and explicit Reed–Solomon–Hadamard list-decodable codes over
`Cslib.TrinomialField`:

1. **Column-partitioned RRV weak designs (`rrvDesignRows`, `rrvWeakDesign`):**
   Given block size `n ≥ 1` and block count `m`, the universe `Fin (n * (2 * n))` is partitioned
   into `n` columns of height `2 * n`. Each block `S_i` selects one row `c ∈ Fin (2 * n)` per
   column `u ∈ Fin n` by minimizing the exact integer overlap-weight score
   `∑_{j < i, S_j(u) = c} 2^{overlap_{< u}(i, j)}`. Telescoping the averaging inequality yields
   `∑_{j < i} 2^{|S_i ∩ S_j|} ≤ 2 * i` (`rrvWeakDesign_sum_two_pow_overlap_le`), hence
   `NisanWigderson.reconstructionBits (rrvWeakDesign n m hn) i ≤ 3 * m`
   (`rrvWeakDesign_reconstructionBits_le`).
2. **Executable `TrinomialField` Reed–Solomon ∘ Hadamard code (`rsHadamardBit`,
   `rsHadamardEncode`):**
   An `m_X`-bit message `x` is unpacked into `k_rs = m_X / q + 1` coefficients over
   `TrinomialField t` (`q = 2 * 3 ^ t`), evaluated as a degree-`< k_rs` polynomial at `α` via
   Horner's rule (`trinomialHorner`), and paired with the binary Hadamard inner product at `β`.
   Combining `Code.le_minDist_reedSolomon`, `BitString.two_mul_hammingDist_hadamardCode`,
   `Code.mul_hammingDist_le_hammingDist_concat`, and the binary Johnson bound
   `Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one` gives `(1 / 2 - δ, L)`-list-decodability
   (`exists_rsHadamard_listCode`).
3. **Trevisan extractor (`trevisanExtractor`, `trevisanExtractorBits`,
   `isExtractor_trevisanExtractor`):**
   Applies `NisanWigderson.generator` with `rrvWeakDesign (2 * q) m_out` to `rsHadamardEncode`.
   Counting reconstructions via `NisanWigderson.exists_half_add_div_le_trialAgreement` proves
   `Cslib.Probability.IsExtractor (trevisanExtractor t m_X m_out) k_ent ε` whenever
   `k_ent ≥ 3 * m_out + log₂ (2 * m_out * L / ε)` and
   `(k_rs : ℝ) / (2 * 2 ^ q) ≤ (ε / (4 * m_out)) ^ 2`.
4. **Closed-form parameter instantiation (`trevisanMinEntReq`, `trevisanSourceLen`,
   `trevisanRsTrinStep`, `isExtractor_trevisanExtractor_of_params`):**
   Closed-form parameter choices for output length `extOutLen` and inverse error `extInvEps`
   discharging the code-rate and min-entropy conditions once for downstream PRG consumers.

### Relation to `LinearStrongExtractor`

`CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.LinearStrongExtractor` builds an
`𝔽₂`-linear *strong* extractor (`IsLinearStrongExtractor`) over `BinaryField w = GaloisField 2 w`
(via `Module.finBasis` / `Classical.choose`, hence non-executable) and
`AffineDisperser.Li.WeakDesign` (`rrvWeakDesignTwo`, `rsHadamardCode`, `trevisanRRVExt`). This
module serves a distinct downstream interface: native `MultiTapeTM` `ComputableInPolyTime`
evaluation and canonical `Cslib.Probability.IsExtractor` via `NisanWigderson.Design`. Accordingly,
it works over explicit carryless-multiplication `TrinomialField t` (`trinomialHorner`,
`rsHadamardBit`), tracks exact integer overlap weights `2 ^ overlap` directly in `ℕ`
(`rrvDesignRows`) to bound `NisanWigderson.reconstructionBits ≤ 3 * m`, and pairs the typed
extractor with a bit-level evaluator (`trevisanExtractorBits`) proved bit-for-bit equal to
`trevisanExtractor`.

## Main definitions

* `Cslib.Probability.rrvDesignRows`, `Cslib.Probability.rrvWeakDesign`: explicit column-partitioned
  RRV weak design.
* `Cslib.Probability.trinomialHorner`, `Cslib.Probability.rsHadamardBit`,
  `Cslib.Probability.rsHadamardEncode`: executable `TrinomialField` Reed–Solomon ∘ Hadamard
  codeword evaluator.
* `Cslib.Probability.trevisanExtractor`, `Cslib.Probability.trevisanExtractorBits`: Trevisan's
  seeded randomness extractor on typed bit strings and raw `List Bool`.

## Main results

* `Cslib.Probability.rrvWeakDesign_sum_two_pow_overlap_le`,
  `Cslib.Probability.rrvWeakDesign_reconstructionBits_le`: RRV weak-design overlap and
  reconstruction-bit bounds.
* `Cslib.Probability.exists_rsHadamard_listCode`: `(1 / 2 - δ, L)`-list-decodability of
  `rsHadamardEncode`.
* `Cslib.Probability.isExtractor_trevisanExtractor`: Trevisan's extractor is a
  `(k_ent, ε)`-extractor for `k_ent ≥ 3 * m_out + log₂ (2 * m_out * L / ε)`.

## References

* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002], Section 4 (locator not verified against primary
  PDF)
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001], Section 3 (locator not
  verified against primary PDF)
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Sections 6.2.2–6.2.3 (Theorem 6.13, Lemma 6.19;
  locators not verified against primary PDF)
-/

public section

namespace Cslib.Probability

open Finset Fintype Cslib.Crypto.PRG
open scoped BigOperators Cslib.Probability.PMF

/-! ### Part 1: Column-partitioned RRV weak design -/

section RRVWeakDesign

/-- Exact overlap-weight score of placing column `u` at row `c`: the sum of current weights `ws[j]`
over earlier blocks `prev[j]` whose `u`-th entry equals `c`. -/
@[expose] def rrvColScore (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ) (u c : ℕ) : ℕ :=
  ((prev.zip ws).map fun p => if p.1.getD u t = c then p.2 else 0).sum

/-- Choose `c < t` minimizing `rrvColScore t prev ws u c` (breaking ties by smaller `c`). -/
@[expose] def rrvBestCol (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) : ℕ :=
  ((List.range t).foldl
    (fun acc c =>
      let sc := rrvColScore t prev ws u c
      if sc < acc.2 then (c, sc) else acc)
    (0, rrvColScore t prev ws u 0)).1

/-- Update overlap weights after placing column `u` at row `c`: double `w` whenever an earlier
block also chose `c` at column `u`. -/
@[expose] def rrvUpdateWeights (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ) (u c : ℕ) : List ℕ :=
  (prev.zip ws).map fun p => if p.1.getD u t = c then 2 * p.2 else p.2

/-- Build the next block (a list of `n` row indices `< 2 * n`) and its final overlap weights against
`prev`, column by column from `0` to `n - 1`. -/
@[expose] def rrvBuildRowAux (n : ℕ) (prev : List (List ℕ)) : ℕ → List ℕ × List ℕ
  | 0 => ([], List.replicate prev.length 1)
  | u + 1 =>
    let st := rrvBuildRowAux n prev u
    let c := rrvBestCol (2 * n) prev st.2 u
    (st.1 ++ [c], rrvUpdateWeights (2 * n) prev st.2 u c)

/-- Construct `m` blocks of a column-partitioned RRV weak design with block size `n` and column
height `2 * n`. -/
@[expose] def rrvDesignRows (n : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 =>
    let prev := rrvDesignRows n m
    prev ++ [(rrvBuildRowAux n prev n).1]

private theorem sum_range_ite_eq (a w : ℕ) :
    ∀ t : ℕ, ((List.range t).map fun c => if a = c then w else 0).sum = if a < t then w else 0
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_eq a w t]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hlt : a < t
    · have hne : a ≠ t := by omega
      have hlt' : a < t + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : a = t
      · subst heq
        simp
      · have hlt' : ¬ a < t + 1 := by omega
        simp [hlt, heq, hlt']

private theorem sum_rrvColScore_le (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) :
    ((List.range t).map fun c => rrvColScore t prev ws u c).sum ≤ ws.sum := by
  have hterm (p : List ℕ × ℕ) :
      ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum ≤ p.2 := by
    rw [sum_range_ite_eq]
    split_ifs <;> omega
  have hswap :
      ((List.range t).map fun c => rrvColScore t prev ws u c).sum =
        ((prev.zip ws).map fun p =>
          ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum).sum := by
    simp only [rrvColScore]
    induction (prev.zip ws) with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction (List.range t) with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.map_cons, List.sum_cons] at ihc ⊢
        omega
  rw [hswap]
  calc ((prev.zip ws).map fun p =>
          ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum).sum
      ≤ ((prev.zip ws).map Prod.snd).sum := by
        clear hswap
        induction (prev.zip ws) with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm p) ih
    _ ≤ ws.sum := by
        clear hswap hterm
        induction prev generalizing ws with
        | nil => simp
        | cons r rs ih =>
          cases ws with
          | nil => simp
          | cons w ws' =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left (ih ws') w

private theorem rrvBestCol_spec {t : ℕ} (ht : 0 < t) (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) :
    rrvBestCol t prev ws u < t ∧
      ∀ c < t, rrvColScore t prev ws u (rrvBestCol t prev ws u) ≤ rrvColScore t prev ws u c := by
  let f : ℕ × ℕ → ℕ → ℕ × ℕ := fun acc c =>
    let sc := rrvColScore t prev ws u c
    if sc < acc.2 then (c, sc) else acc
  have hinv : ∀ (L : List ℕ) (acc : ℕ × ℕ),
      acc.1 < t → acc.2 = rrvColScore t prev ws u acc.1 →
      (∀ c ∈ L, c < t) →
      let res := L.foldl f acc
      res.1 < t ∧ res.2 = rrvColScore t prev ws u res.1 ∧
        res.2 ≤ acc.2 ∧ ∀ c ∈ L, res.2 ≤ rrvColScore t prev ws u c := by
    intro L
    induction L with
    | nil =>
      intro acc h1 h2 _
      exact ⟨h1, h2, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons a as ih =>
      intro acc h1 h2 hall
      have ha : a < t := hall a List.mem_cons_self
      have has : ∀ c ∈ as, c < t := fun c hc => hall c (List.mem_cons_of_mem a hc)
      dsimp only [List.foldl_cons]
      by_cases hlt : rrvColScore t prev ws u a < acc.2
      · have hf : f acc a = (a, rrvColScore t prev ws u a) := by simp [f, hlt]
        rw [hf]
        obtain ⟨r1, r2, r3, r4⟩ := ih (a, rrvColScore t prev ws u a) ha rfl has
        refine ⟨r1, r2, r3.trans hlt.le, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact r3
        · exact r4 c hmem
      · have hf : f acc a = acc := by simp [f, hlt]
        rw [hf]
        obtain ⟨r1, r2, r3, r4⟩ := ih acc h1 h2 has
        refine ⟨r1, r2, r3, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact r3.trans (not_lt.mp hlt)
        · exact r4 c hmem
  have h := hinv (List.range t) (0, rrvColScore t prev ws u 0) ht rfl
    (fun _ hc => List.mem_range.mp hc)
  refine ⟨h.1, fun c hc => ?_⟩
  rw [rrvBestCol, ← h.2.1]
  exact h.2.2.2 c (List.mem_range.mpr hc)

private theorem mul_rrvColScore_rrvBestCol_le {t : ℕ} (ht : 0 < t)
    (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) :
    t * rrvColScore t prev ws u (rrvBestCol t prev ws u) ≤ ws.sum := by
  have hmin := (rrvBestCol_spec ht prev ws u).2
  have hsum_ge :
      t * rrvColScore t prev ws u (rrvBestCol t prev ws u) ≤
        ((List.range t).map fun c => rrvColScore t prev ws u c).sum := by
    have hconst :
        ((List.range t).map fun _ => rrvColScore t prev ws u (rrvBestCol t prev ws u)).sum =
          t * rrvColScore t prev ws u (rrvBestCol t prev ws u) := by
      simp [List.sum_replicate]
    rw [← hconst]
    have hle : ∀ (L : List ℕ), (∀ c ∈ L, c < t) →
        (L.map fun _ => rrvColScore t prev ws u (rrvBestCol t prev ws u)).sum ≤
          (L.map fun c => rrvColScore t prev ws u c).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hmin a (hL a List.mem_cons_self))
          (ih fun c hc => hL c (List.mem_cons_of_mem a hc))
    exact hle (List.range t) fun _ hc => List.mem_range.mp hc
  exact hsum_ge.trans (sum_rrvColScore_le t prev ws u)

private theorem sum_rrvUpdateWeights_eq (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ)
    (hlen : prev.length = ws.length) (u c : ℕ) :
    (rrvUpdateWeights t prev ws u c).sum = ws.sum + rrvColScore t prev ws u c := by
  simp only [rrvUpdateWeights, rrvColScore]
  induction prev generalizing ws with
  | nil =>
    cases ws with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih ws' hlen]
      split_ifs <;> omega

private theorem length_rrvUpdateWeights (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ)
    (hlen : prev.length = ws.length) (u c : ℕ) :
    (rrvUpdateWeights t prev ws u c).length = prev.length := by
  simp [rrvUpdateWeights, hlen]

private theorem rrvBuildRowAux_props (n : ℕ) (hn : 1 ≤ n) (prev : List (List ℕ)) :
    ∀ u : ℕ,
      let st := rrvBuildRowAux n prev u
      st.1.length = u ∧
      st.2.length = prev.length ∧
      (∀ c ∈ st.1, c < 2 * n) ∧
      (2 * n) ^ u * st.2.sum ≤ (2 * n + 1) ^ u * prev.length ∧
      ∀ (j : ℕ) (hj : j < prev.length),
        st.2.getD j 0 = 2 ^ ((List.range u).countP fun k =>
          prev[j].getD k (2 * n) = st.1.getD k (2 * n))
  | 0 => by
    refine ⟨rfl, by simp [rrvBuildRowAux], fun _ h => absurd h List.not_mem_nil,
      by simp [rrvBuildRowAux, List.sum_replicate], fun j hj => ?_⟩
    simp only [rrvBuildRowAux, List.range_zero, List.countP_nil, pow_zero]
    rw [← List.getElem_eq_getD (h := by simp [hj]) 0, List.getElem_replicate]
  | u + 1 => by
    obtain ⟨hl1, hl2, hlt, hsum, hwt⟩ := rrvBuildRowAux_props n hn prev u
    set st := rrvBuildRowAux n prev u
    set c := rrvBestCol (2 * n) prev st.2 u
    have ht : 0 < 2 * n := by omega
    have hc_lt : c < 2 * n := (rrvBestCol_spec ht prev st.2 u).1
    have hstep_sum :
        (2 * n) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum ≤
          (2 * n + 1) * st.2.sum := by
      rw [sum_rrvUpdateWeights_eq (2 * n) prev st.2 hl2.symm u c]
      have hbest := mul_rrvColScore_rrvBestCol_le ht prev st.2 u
      nlinarith
    refine ⟨by simp [rrvBuildRowAux, st, hl1],
      length_rrvUpdateWeights (2 * n) prev st.2 hl2.symm u c,
      fun x hx => ?_, ?_, fun j hj => ?_⟩
    · simp only [rrvBuildRowAux, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hlt x hx
      · exact hc_lt
    · change (2 * n) ^ (u + 1) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum ≤
        (2 * n + 1) ^ (u + 1) * prev.length
      calc (2 * n) ^ (u + 1) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum
          = (2 * n) ^ u * ((2 * n) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum) := by
            rw [pow_succ]; ring
        _ ≤ (2 * n) ^ u * ((2 * n + 1) * st.2.sum) := Nat.mul_le_mul_left _ hstep_sum
        _ = (2 * n + 1) * ((2 * n) ^ u * st.2.sum) := by ring
        _ ≤ (2 * n + 1) * ((2 * n + 1) ^ u * prev.length) := Nat.mul_le_mul_left _ hsum
        _ = (2 * n + 1) ^ (u + 1) * prev.length := by rw [pow_succ]; ring
    · have hj_zip : j < (prev.zip st.2).length := by simp [hl2, hj]
      have hget : (rrvUpdateWeights (2 * n) prev st.2 u c).getD j 0 =
          if prev[j].getD u (2 * n) = c then 2 * st.2.getD j 0 else st.2.getD j 0 := by
        simp only [rrvUpdateWeights]
        rw [← List.getElem_eq_getD (h := by simpa using hj_zip) 0, List.getElem_map,
          List.getElem_zip, ← List.getElem_eq_getD (h := by rw [hl2]; exact hj) 0]
      rw [show (rrvBuildRowAux n prev (u + 1)).2 = rrvUpdateWeights (2 * n) prev st.2 u c from rfl,
        hget, hwt j hj]
      have hrange :
          (List.range (u + 1)).countP
              (fun k => prev[j].getD k (2 * n) = (st.1 ++ [c]).getD k (2 * n)) =
            (List.range u).countP (fun k => prev[j].getD k (2 * n) = st.1.getD k (2 * n)) +
              (if prev[j].getD u (2 * n) = c then 1 else 0) := by
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
        have hlen_app : (st.1 ++ [c]).length = u + 1 := by simp [hl1]
        have hleft :
            (List.range u).countP
                (fun k => prev[j].getD k (2 * n) = (st.1 ++ [c]).getD k (2 * n)) =
              (List.range u).countP (fun k => prev[j].getD k (2 * n) = st.1.getD k (2 * n)) := by
          refine List.countP_congr fun k hk => ?_
          have hku : k < u := List.mem_range.mp hk
          rw [← List.getElem_eq_getD (l := st.1 ++ [c]) (h := by omega) (2 * n),
            List.getElem_append_left (by rw [hl1]; exact hku),
            ← List.getElem_eq_getD (l := st.1) (h := by rw [hl1]; exact hku) (2 * n)]
        have hright : (st.1 ++ [c]).getD u (2 * n) = c := by
          rw [← List.getElem_eq_getD (h := by omega) (2 * n),
            List.getElem_append_right (by rw [hl1])]
          simp [hl1]
        rw [hleft, hright]
        by_cases heq : prev[j].getD u (2 * n) = c <;> simp
      rw [show (rrvBuildRowAux n prev (u + 1)).1 = st.1 ++ [c] from rfl, hrange]
      split_ifs <;> simp [pow_succ, mul_comm]

private theorem two_mul_add_one_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 1) ^ n ≤ 2 * (2 * n) ^ n := by
  have hstep : ((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ Real.exp (1 / (2 * (n : ℝ))) := by
    have h1 : ((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / (2 * (n : ℝ)) + 1 := by
      push_cast; field_simp; ring
    rw [h1]
    exact Real.add_one_le_exp _
  have hpow : (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) ^ n ≤ Real.exp (1 / 2) := by
    calc (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) ^ n
        ≤ (Real.exp (1 / (2 * (n : ℝ)))) ^ n := pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * (1 / (2 * (n : ℝ)))) := (Real.exp_natCast_mul n _).symm
      _ = Real.exp (1 / 2) := by
          congr 1; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hreal : ((2 * n + 1 : ℕ) : ℝ) ^ n ≤ 2 * ((2 * n : ℕ) : ℝ) ^ n := by
    have h := hpow.trans hexp_half
    rw [div_pow, div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < ((2 * n : ℕ) : ℝ)) n)] at h
    exact h
  exact_mod_cast hreal

/-- `rrvDesignRows n m` always produces exactly `m` rows. -/
theorem length_rrvDesignRows (n m : ℕ) : (rrvDesignRows n m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rrvDesignRows, ih]

private theorem rrvDesignRows_prefix (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i : ℕ) (hi : i < m₁),
      (rrvDesignRows n m₂)[i]'(by rw [length_rrvDesignRows]; omega) =
        (rrvDesignRows n m₁)[i]'(by rw [length_rrvDesignRows]; omega)
  | m₁, m₂, h, i, hi => by
    induction h with
    | refl => rfl
    | @step k hk ih =>
      have hik : i < k := lt_of_lt_of_le hi hk
      simp only [rrvDesignRows]
      rw [List.getElem_append_left (by rw [length_rrvDesignRows]; exact hik)]
      exact ih

/-- Row-length, range, and overlap-weight invariants of `rrvDesignRows n m`. -/
private theorem rrvDesignRows_props (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ,
      (∀ (i : ℕ) (hi : i < m),
        ((rrvDesignRows n m)[i]'(by rw [length_rrvDesignRows]; exact hi)).length = n ∧
        ∀ c ∈ (rrvDesignRows n m)[i]'(by rw [length_rrvDesignRows]; exact hi), c < 2 * n) ∧
      ∀ (i : ℕ) (hi : i < m),
        ∑ j : Fin i,
          2 ^ ((List.range n).countP fun k =>
            ((rrvDesignRows n m)[j.val]'(by rw [length_rrvDesignRows]; omega)).getD k (2 * n) =
              ((rrvDesignRows n m)[i]'(by rw [length_rrvDesignRows]; exact hi)).getD k (2 * n)) ≤
          2 * i
  | 0 => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨hrow, hsum_prev⟩ := rrvDesignRows_props n hn m
    set prev := rrvDesignRows n m
    have hprev_len : prev.length = m := length_rrvDesignRows n m
    obtain ⟨hl1, hl2, hlt, hsum, hwt⟩ := rrvBuildRowAux_props n hn prev n
    have hnew_sum : (rrvBuildRowAux n prev n).2.sum ≤ 2 * m := by
      have hmul : (2 * n) ^ n * (rrvBuildRowAux n prev n).2.sum ≤ (2 * n) ^ n * (2 * m) := by
        calc (2 * n) ^ n * (rrvBuildRowAux n prev n).2.sum
            ≤ (2 * n + 1) ^ n * prev.length := hsum
          _ ≤ (2 * (2 * n) ^ n) * prev.length := Nat.mul_le_mul_right _ (two_mul_add_one_pow_le hn)
          _ = (2 * n) ^ n * (2 * m) := by rw [hprev_len]; ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) n)
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_m | heq_m
      · simpa only [rrvDesignRows_prefix n (Nat.le_succ m) i hlt_m] using hrow i hlt_m
      · subst heq_m
        have hget : (rrvDesignRows n (i + 1))[i]'(by rw [length_rrvDesignRows]; omega) =
            (rrvBuildRowAux n prev n).1 := by
          simp only [rrvDesignRows]
          rw [List.getElem_append_right (by rw [length_rrvDesignRows])]
          simp [length_rrvDesignRows, prev]
        rw [hget]
        exact ⟨hl1, hlt⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_m | heq_m
      · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (hsum_prev i hlt_m)
        rw [rrvDesignRows_prefix n (Nat.le_succ m) j.val (by omega),
          rrvDesignRows_prefix n (Nat.le_succ m) i hlt_m]
      · subst heq_m
        have hget_m : (rrvDesignRows n (i + 1))[i]'(by rw [length_rrvDesignRows]; omega) =
            (rrvBuildRowAux n prev n).1 := by
          simp only [rrvDesignRows]
          rw [List.getElem_append_right (by rw [length_rrvDesignRows])]
          simp [length_rrvDesignRows, prev]
        have hterm (j : Fin i) :
            2 ^ ((List.range n).countP fun k =>
              ((rrvDesignRows n (i + 1))[j.val]'(by
                rw [length_rrvDesignRows]; omega)).getD k (2 * n) =
                ((rrvDesignRows n (i + 1))[i]'(by
                  rw [length_rrvDesignRows]; omega)).getD k (2 * n)) =
              (rrvBuildRowAux n prev n).2.getD j.val 0 := by
          rw [hget_m, rrvDesignRows_prefix n (Nat.le_succ i) j.val j.isLt]
          exact (hwt j.val (by omega)).symm
        simp_rw [hterm]
        have hsum_eq : ∑ j : Fin i, (rrvBuildRowAux n prev n).2.getD j.val 0 =
            (rrvBuildRowAux n prev n).2.sum := by
          have hl2' : (rrvBuildRowAux n prev n).2.length = i := hl2.trans hprev_len
          rw [Finset.sum_equiv (finCongr hl2'.symm) (t := Finset.univ) (fun _ => by simp)
            (g := fun k : Fin (rrvBuildRowAux n prev n).2.length =>
              (rrvBuildRowAux n prev n).2[k.val])]
          · exact Fin.sum_univ_getElem (rrvBuildRowAux n prev n).2
          · intro j _
            simp only [finCongr_apply, Fin.val_cast]
            exact (List.getElem_eq_getD (h := by rw [hl2']; exact j.isLt) 0).symm
        rw [hsum_eq]
        exact hnew_sum

/-- Entry `(i, u)` of `rrvDesignRows n m` as a coordinate in `Fin (n * (2 * n))`. -/
private def rrvBlockElem (n m : ℕ) (hn : 1 ≤ n) (i : Fin m) (u : Fin n) : Fin (n * (2 * n)) :=
  let row := (rrvDesignRows n m)[i.val]'(by rw [length_rrvDesignRows]; exact i.isLt)
  have hrow := (rrvDesignRows_props n hn m).1 i.val i.isLt
  have hcu : row[u.val]'(by rw [hrow.1]; exact u.isLt) < 2 * n :=
    hrow.2 _ (List.getElem_mem _)
  ⟨u.val * (2 * n) + row[u.val]'(by rw [hrow.1]; exact u.isLt), by
    have : (u.val + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right (2 * n) u.isLt
    linarith⟩

private theorem rrvBlockElem_strictMono (n m : ℕ) (hn : 1 ≤ n) (i : Fin m) :
    StrictMono (rrvBlockElem n m hn i) := by
  intro u₁ u₂ hlt
  change (rrvBlockElem n m hn i u₁).val < (rrvBlockElem n m hn i u₂).val
  dsimp only [rrvBlockElem]
  have hrow := (rrvDesignRows_props n hn m).1 i.val i.isLt
  have hc1 := hrow.2 _ (List.getElem_mem (l := (rrvDesignRows n m)[i.val]'(by
    rw [length_rrvDesignRows]; exact i.isLt)) (n := u₁.val) (by rw [hrow.1]; exact u₁.isLt))
  have hmul : (u₁.val + 1) * (2 * n) ≤ u₂.val * (2 * n) :=
    Nat.mul_le_mul_right (2 * n) hlt
  linarith

/-- **Column-partitioned RRV weak design** ([RazReingoldVadhan2002], Section 4; [Vadhan2012],
Section 6.2.3, Lemma 6.19; locators not verified against primary PDF) packaged as a
`NisanWigderson.Design (n * (2 * n)) n n m` whose pairwise overlaps satisfy
`∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i`. -/
def rrvWeakDesign (n m : ℕ) (hn : 1 ≤ n) :
    NisanWigderson.Design (n * (2 * n)) n n m where
  block i := Finset.univ.image (rrvBlockElem n m hn i)
  card_block i := by
    rw [Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective,
      Finset.card_univ, Fintype.card_fin]
  card_inter_le {i j} _ := by
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    rw [Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective,
      Finset.card_univ, Fintype.card_fin]

/-- Exact column-match formula for `restrict` of `rrvWeakDesign`. -/
private theorem rrvWeakDesign_restrict_apply (n m : ℕ) (hn : 1 ≤ n) (i : Fin m)
    (z : Fin (n * (2 * n)) → Bool) (u : Fin n) :
    (rrvWeakDesign n m hn).restrict i z u = z (rrvBlockElem n m hn i u) := by
  rw [NisanWigderson.Design.restrict_apply]
  congr 1
  have hemb :
      OrderEmbedding.ofStrictMono (rrvBlockElem n m hn i) (rrvBlockElem_strictMono n m hn i) =
        ((rrvWeakDesign n m hn).block i).orderEmbOfFin ((rrvWeakDesign n m hn).card_block i) := by
    apply Finset.orderEmbOfFin_unique'
    intro k
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact (congrArg (fun f => f u) hemb).symm

/-- Overlap cardinality of two blocks of `rrvWeakDesign` equals the column-match count in
`rrvDesignRows`. -/
private theorem card_overlap_rrvWeakDesign (n m : ℕ) (hn : 1 ≤ n) (i j : Fin m) :
    #((rrvWeakDesign n m hn).overlap i j) =
      (List.range n).countP fun k =>
        ((rrvDesignRows n m)[j.val]'(by rw [length_rrvDesignRows]; exact j.isLt)).getD k (2 * n) =
          ((rrvDesignRows n m)[i.val]'(by rw [length_rrvDesignRows]; exact i.isLt)).getD k
            (2 * n) := by
  rw [NisanWigderson.Design.card_overlap]
  have hrow_i := (rrvDesignRows_props n hn m).1 i.val i.isLt
  have hrow_j := (rrvDesignRows_props n hn m).1 j.val j.isLt
  have hinter :
      (rrvWeakDesign n m hn).block i ∩ (rrvWeakDesign n m hn).block j =
        (Finset.univ.filter fun u : Fin n =>
          ((rrvDesignRows n m)[j.val]'(by
            rw [length_rrvDesignRows]; exact j.isLt)).getD u.val (2 * n) =
            ((rrvDesignRows n m)[i.val]'(by
              rw [length_rrvDesignRows]; exact i.isLt)).getD u.val (2 * n)).image
          (rrvBlockElem n m hn i) := by
    ext x
    simp only [rrvWeakDesign, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨u₁, rfl⟩, ⟨u₂, hu₂⟩⟩
      have hval := congrArg Fin.val hu₂
      dsimp only [rrvBlockElem] at hval
      have hc1 := hrow_i.2 _ (List.getElem_mem (n := u₁.val) (by rw [hrow_i.1]; exact u₁.isLt))
      have hc2 := hrow_j.2 _ (List.getElem_mem (n := u₂.val) (by rw [hrow_j.1]; exact u₂.isLt))
      have hu_eq : u₂.val = u₁.val := by
        have h2n : 0 < 2 * n := by omega
        have hd := congrArg (· / (2 * n)) hval
        rw [Nat.mul_comm u₂.val (2 * n), Nat.mul_comm u₁.val (2 * n),
          Nat.mul_add_div h2n, Nat.mul_add_div h2n,
          Nat.div_eq_of_lt hc2, Nat.div_eq_of_lt hc1, add_zero, add_zero] at hd
        exact hd
      have hcol_eq :
          ((rrvDesignRows n m)[j.val]'(by
            rw [length_rrvDesignRows]; exact j.isLt))[u₁.val]'(by
              rw [hrow_j.1]; exact u₁.isLt) =
            ((rrvDesignRows n m)[i.val]'(by
              rw [length_rrvDesignRows]; exact i.isLt))[u₁.val]'(by
                rw [hrow_i.1]; exact u₁.isLt) := by
        have hm := congrArg (· % (2 * n)) hval
        rw [Nat.mul_comm u₂.val (2 * n), Nat.mul_comm u₁.val (2 * n),
          Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hc1] at hm
        simpa [hu_eq] using hm
      refine ⟨u₁, ?_, rfl⟩
      rw [← List.getElem_eq_getD (h := by rw [hrow_j.1]; exact u₁.isLt) (2 * n),
        ← List.getElem_eq_getD (h := by rw [hrow_i.1]; exact u₁.isLt) (2 * n)]
      exact hcol_eq
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, rfl⟩, ⟨u, ?_⟩⟩
      apply Fin.ext
      dsimp only [rrvBlockElem]
      rw [← List.getElem_eq_getD (h := by rw [hrow_j.1]; exact u.isLt) (2 * n),
        ← List.getElem_eq_getD (h := by rw [hrow_i.1]; exact u.isLt) (2 * n)] at hu
      rw [hu]
  rw [hinter, Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective]
  have hcount :
      (List.range n).countP (fun k =>
        ((rrvDesignRows n m)[j.val]'(by
          rw [length_rrvDesignRows]; exact j.isLt)).getD k (2 * n) =
          ((rrvDesignRows n m)[i.val]'(by
            rw [length_rrvDesignRows]; exact i.isLt)).getD k (2 * n)) =
        #(Finset.univ.filter fun u : Fin n =>
          ((rrvDesignRows n m)[j.val]'(by
            rw [length_rrvDesignRows]; exact j.isLt)).getD u.val (2 * n) =
            ((rrvDesignRows n m)[i.val]'(by
              rw [length_rrvDesignRows]; exact i.isLt)).getD u.val (2 * n)) := by
    rw [List.countP_eq_length_filter]
    have hcard :
        ((List.range n).filter fun k =>
          decide (((rrvDesignRows n m)[j.val]'(by
            rw [length_rrvDesignRows]; exact j.isLt)).getD k (2 * n) =
            ((rrvDesignRows n m)[i.val]'(by
              rw [length_rrvDesignRows]; exact i.isLt)).getD k (2 * n))).length =
          #(Finset.range n |>.filter fun k =>
            ((rrvDesignRows n m)[j.val]'(by
              rw [length_rrvDesignRows]; exact j.isLt)).getD k (2 * n) =
              ((rrvDesignRows n m)[i.val]'(by
                rw [length_rrvDesignRows]; exact i.isLt)).getD k (2 * n)) := by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1
      ext k
      simp
    rw [hcard]
    refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun u hu => ⟨u.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  exact hcount.symm

/-- **RRV weak-design overlap sum bound** ([RazReingoldVadhan2002], Section 4; [Vadhan2012],
Section 6.2.3, Lemma 6.19; locators not verified against primary PDF): for every block `i`,
`∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i`. -/
theorem rrvWeakDesign_sum_two_pow_overlap_le (n m : ℕ) (hn : 1 ≤ n) (i : Fin m) :
    ∑ j : Fin i, 2 ^ #((rrvWeakDesign n m hn).overlap i (Fin.castLE i.isLt.le j)) ≤
      2 * (i : ℕ) := by
  have h := (rrvDesignRows_props n hn m).2 i.val i.isLt
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
  rw [card_overlap_rrvWeakDesign]
  rfl

/-- **RRV weak-design reconstruction-bit bound**: every Nisan–Wigderson reconstruction of
`rrvWeakDesign n m hn` uses at most `3 * m` bits. -/
theorem rrvWeakDesign_reconstructionBits_le (n m : ℕ) (hn : 1 ≤ n) (i : Fin m) :
    NisanWigderson.reconstructionBits (rrvWeakDesign n m hn) i ≤ 3 * m := by
  unfold NisanWigderson.reconstructionBits
  have h := rrvWeakDesign_sum_two_pow_overlap_le n m hn i
  have hi : (i : ℕ) ≤ m := i.isLt.le
  omega

end RRVWeakDesign

/-! ### Part 2: Executable `TrinomialField` Reed–Solomon ∘ Hadamard code -/

section RSHadamard

/-- Horner evaluation over `TrinomialField t` of ascending-degree coefficient codes
`coeffs = [c₀, c₁, …, c_{k-1}]` at field code `a`. -/
@[expose] def trinomialHorner (t : ℕ) (coeffs : List ℕ) (a : ℕ) : ℕ :=
  coeffs.foldr (fun c acc => c ^^^ reduceTrinomialCode t (clmul acc a)) 0

/-- `trinomialHorner` stays strictly below `2 ^ (2 * 3 ^ t)` on reduced inputs. -/
theorem trinomialHorner_lt (t : ℕ) (coeffs : List ℕ) (a : ℕ)
    (hcoeffs : ∀ c ∈ coeffs, c < 2 ^ (2 * 3 ^ t)) (ha : a < 2 ^ (2 * 3 ^ t)) :
    trinomialHorner t coeffs a < 2 ^ (2 * 3 ^ t) := by
  induction coeffs with
  | nil => simp [trinomialHorner]
  | cons c cs ih =>
    have hc : c < 2 ^ (2 * 3 ^ t) := hcoeffs c List.mem_cons_self
    have hacc : trinomialHorner t cs a < 2 ^ (2 * 3 ^ t) :=
      ih fun x hx => hcoeffs x (List.mem_cons_of_mem c hx)
    simp only [trinomialHorner, List.foldr_cons]
    refine Nat.xor_lt_two_pow hc (reduceTrinomialCode_lt t ?_)
    have h4 : 4 * 3 ^ t = 2 * (2 * 3 ^ t) := by ring
    rw [h4]
    exact clmul_lt_two_pow_two_mul hacc ha

/-- `trinomialHorner` computes ascending-degree polynomial evaluation in `TrinomialField t`. -/
theorem mk_polyOfCode_trinomialHorner (t : ℕ) (coeffs : List ℕ) (a : ℕ) :
    AdjoinRoot.mk (trinomial t) (polyOfCode (trinomialHorner t coeffs a)) =
      ∑ j : Fin coeffs.length,
        AdjoinRoot.mk (trinomial t) (polyOfCode coeffs[j.val]) *
          (AdjoinRoot.mk (trinomial t) (polyOfCode a)) ^ j.val := by
  induction coeffs with
  | nil => simp [trinomialHorner]
  | cons c cs ih =>
    change AdjoinRoot.mk (trinomial t)
        (polyOfCode (c ^^^ reduceTrinomialCode t (clmul (trinomialHorner t cs a) a))) =
      ∑ j : Fin (cs.length + 1),
        AdjoinRoot.mk (trinomial t) (polyOfCode (c :: cs)[j.val]) *
          (AdjoinRoot.mk (trinomial t) (polyOfCode a)) ^ j.val
    simp only [polyOfCode_xor, map_add,
      mk_polyOfCode_reduceTrinomialCode, polyOfCode_clmul, map_mul]
    rw [ih, Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, pow_zero, mul_one, Fin.val_zero,
      Fin.val_succ, pow_succ]
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Split a bit list `x` into `k` consecutive `q`-bit little-endian natural-number codes. -/
@[expose] def bitListToCodes (q k : ℕ) (x : List Bool) : List ℕ :=
  (List.range k).map fun j => BitString.lsbValue ((x.drop (j * q)).take q)

/-- Number of `TrinomialField t` coefficients needed to pack an `m_X`-bit message. -/
abbrev rsCoeffCount (t m_X : ℕ) : ℕ :=
  m_X / (2 * 3 ^ t) + 1

/-- Unpack an `m_X`-bit message `x` into `rsCoeffCount t m_X` elements of `TrinomialField t`. -/
private noncomputable def rsCoeffs (t m_X : ℕ) (x : BitString m_X) :
    Fin (rsCoeffCount t m_X) → TrinomialField t :=
  fun r => (TrinomialField.equivBits t).symm fun j =>
    if h : r.val * (2 * 3 ^ t) + j.val < m_X then x ⟨r.val * (2 * 3 ^ t) + j.val, h⟩ else false

private theorem rsCoeffs_injective (t m_X : ℕ) :
    Function.Injective (rsCoeffs t m_X) := by
  intro x y hxy
  funext idx
  set q := 2 * 3 ^ t
  have hq : 0 < q := by positivity
  have hr_lt : idx.val / q < rsCoeffCount t m_X :=
    Nat.lt_succ_of_le (Nat.div_le_div_right idx.isLt.le)
  have hj_lt : idx.val % q < q := Nat.mod_lt idx.val hq
  have heq := congrArg
    (fun f => TrinomialField.equivBits t (f ⟨idx.val / q, hr_lt⟩) ⟨idx.val % q, hj_lt⟩) hxy
  simp only [rsCoeffs] at heq
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at heq
  have hdiv : idx.val / q * q + idx.val % q = idx.val := by
    rw [mul_comm]; exact Nat.div_add_mod idx.val q
  simpa [q, hdiv, idx.isLt] using heq

/-- Binary inner product of the low `q` bits of natural-number codes `a` and `b`. -/
@[expose] def codeDotBit (q a b : ℕ) : Bool :=
  (List.range q).foldl (fun acc j => acc ^^ (a.testBit j && b.testBit j)) false

private theorem codeDotBit_eq_hadamardCode {q : ℕ} (u v : BitString q) :
    codeDotBit q (BitString.equivFin q u).val (BitString.equivFin q v).val =
      BitString.hadamardCode u v := by
  have htest (w : BitString q) (j : ℕ) (hj : j < q) :
      (BitString.equivFin q w).val.testBit j = w ⟨j, hj⟩ :=
    BitString.testBit_equivFin w ⟨j, hj⟩
  have hcard : ∀ (k : ℕ) (hk : k ≤ q),
      (List.range k).foldl (fun acc j => acc ^^ ((BitString.equivFin q u).val.testBit j &&
        (BitString.equivFin q v).val.testBit j)) false =
        decide (Odd #(Finset.univ.filter fun i : Fin q =>
          i.val < k ∧ u i = true ∧ v i = true)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        htest u k (by omega), htest v k (by omega)]
      have hsplit :
          #(Finset.univ.filter fun i : Fin q => i.val < k + 1 ∧ u i = true ∧ v i = true) =
            #(Finset.univ.filter fun i : Fin q => i.val < k ∧ u i = true ∧ v i = true) +
              if u ⟨k, by omega⟩ = true ∧ v ⟨k, by omega⟩ = true then 1 else 0 := by
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin q => i.val < k ∧ u i = true ∧ v i = true)
            (Finset.univ.filter fun i : Fin q => i.val = k ∧ u i = true ∧ v i = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hunion :
            (Finset.univ.filter fun i : Fin q => i.val < k + 1 ∧ u i = true ∧ v i = true) =
              (Finset.univ.filter fun i : Fin q => i.val < k ∧ u i = true ∧ v i = true) ∪
              (Finset.univ.filter fun i : Fin q => i.val = k ∧ u i = true ∧ v i = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨hlt, hu, hv⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inl ⟨h, hu, hv⟩
            · exact Or.inr ⟨h, hu, hv⟩
          · rintro (⟨h, hu, hv⟩ | ⟨h, hu, hv⟩) <;> exact ⟨by omega, hu, hv⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        congr 1
        by_cases hkv : u ⟨k, by omega⟩ = true ∧ v ⟨k, by omega⟩ = true
        · rw [ite_eq_left hkv]
          have hsing :
              (Finset.univ.filter fun i : Fin q => i.val = k ∧ u i = true ∧ v i = true) =
                {⟨k, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl, _, _⟩; rfl
            · rintro rfl; exact ⟨rfl, hkv.1, hkv.2⟩
          rw [hsing, Finset.card_singleton]
        · rw [ite_eq_right hkv]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_)
          have heq : i = ⟨k, by omega⟩ := Fin.ext hi.1
          exact hkv (heq ▸ hi.2)
      rw [hsplit]
      cases hu : u ⟨k, by omega⟩ <;> cases hv : v ⟨k, by omega⟩
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, true_and, ↓reduceIte]
        by_cases hodd : Odd #(Finset.univ.filter fun i : Fin q =>
            i.val < k ∧ u i = true ∧ v i = true)
        · simp [hodd, Nat.odd_add_one]
        · simp [hodd, Nat.odd_add_one]
  rw [codeDotBit, hcard q le_rfl]
  rw [BitString.hadamardCode_apply, dotProduct]
  have hfilt : (Finset.univ.filter fun i : Fin q => i.val < q ∧ u i = true ∧ v i = true) =
      Finset.univ.filter fun i : Fin q => u i = true ∧ v i = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
  rw [hfilt]
  have hbool : ∀ m : ℕ, decide (Odd m) = ((m : Bool)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← ih]
      change decide (Odd (m + 1)) = (decide (Odd m) ^^ true)
      by_cases h : Odd m <;> simp [Nat.odd_add_one, h]
  rw [hbool]
  have hsum_cast : (∑ i : Fin q, u i * v i) =
      ((#(Finset.univ.filter fun i : Fin q => u i = true ∧ v i = true) : ℕ) : Bool) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> cases v i <;> rfl
  exact hsum_cast.symm

/-- **Reed–Solomon ∘ Hadamard codeword evaluation** on `(α, β) : BitString (2 * (2 * 3 ^ t))`. -/
noncomputable def rsHadamardEncode (t m_X : ℕ) (x : BitString m_X) :
    BitString (2 * (2 * 3 ^ t)) → Bool :=
  fun ab =>
    let q := 2 * 3 ^ t
    let α : BitString q := fun j => ab ⟨j.val, by omega⟩
    let β : BitString q := fun j => ab ⟨q + j.val, by omega⟩
    let a : TrinomialField t := (TrinomialField.equivBits t).symm α
    let val : TrinomialField t := polynomialHash (rsCoeffs t m_X x) a
    BitString.hadamardCode (TrinomialField.equivBits t val) β

/-- Executable word-level evaluator matching `rsHadamardEncode` bit-for-bit. -/
@[expose] def rsHadamardBit (t m_X : ℕ) (xBits abBits : List Bool) : Bool :=
  let q := 2 * 3 ^ t
  let coeffs := bitListToCodes q (rsCoeffCount t m_X) xBits
  let aCode := BitString.lsbValue (abBits.take q)
  let bCode := BitString.lsbValue ((abBits.drop q).take q)
  let valCode := trinomialHorner t coeffs aCode
  codeDotBit q valCode bCode

private theorem lsbValue_append_replicate_false (L : List Bool) (p : ℕ) :
    BitString.lsbValue (L ++ List.replicate p false) = BitString.lsbValue L := by
  induction L with
  | nil =>
    induction p with
    | zero => rfl
    | succ p _ =>
      simp [BitString.lsbValue, List.replicate_succ]
  | cons b bs ihb => simp [BitString.lsbValue, ihb]

/-- `rsHadamardBit` agrees identically with `rsHadamardEncode`. -/
private theorem rsHadamardBit_eq_rsHadamardEncode (t m_X : ℕ) (x : BitString m_X)
    (ab : BitString (2 * (2 * 3 ^ t))) :
    rsHadamardBit t m_X (List.ofFn x) (List.ofFn ab) = rsHadamardEncode t m_X x ab := by
  let q := 2 * 3 ^ t
  let α : BitString q := fun j => ab ⟨j.val, by omega⟩
  let β : BitString q := fun j => ab ⟨q + j.val, by omega⟩
  have htake : (List.ofFn ab).take q = List.ofFn α := by
    refine List.ext_getElem (by simp [q]) fun j hj1 hj2 => ?_
    simp [α]
  have hdrop : ((List.ofFn ab).drop q).take q = List.ofFn β := by
    refine List.ext_getElem (by simp [q]; omega) fun j hj1 hj2 => ?_
    simp [β]
  have haCode : BitString.lsbValue ((List.ofFn ab).take q) = (BitString.equivFin q α).val := by
    rw [htake, BitString.lsbValue_ofFn]
  have hbCode : BitString.lsbValue (((List.ofFn ab).drop q).take q) =
      (BitString.equivFin q β).val := by
    rw [hdrop, BitString.lsbValue_ofFn]
  have hcoeffs_eq (r : Fin (rsCoeffCount t m_X)) :
      (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x))[r.val]'(by
        simp only [bitListToCodes, List.length_map, List.length_range]; exact r.isLt) =
        (TrinomialField.equivFin t (rsCoeffs t m_X x r)).val := by
    simp only [bitListToCodes, List.getElem_map, List.getElem_range]
    let chunk : BitString q := fun j =>
      if h : r.val * q + j.val < m_X then x ⟨r.val * q + j.val, h⟩ else false
    have hchunk :
        BitString.lsbValue (((List.ofFn x).drop (r.val * q)).take q) =
          BitString.lsbValue (List.ofFn chunk) := by
      have hpad :
          List.ofFn chunk =
            (((List.ofFn x).drop (r.val * q)).take q) ++
              List.replicate (q - (((List.ofFn x).drop (r.val * q)).take q).length) false := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        have hj_q : j < q := by simpa using hj1
        simp only [List.getElem_ofFn, chunk]
        by_cases hlt : r.val * q + j < m_X
        · have hj_take : j < (((List.ofFn x).drop (r.val * q)).take q).length := by
            simp; omega
          rw [dite_eq_left hlt, List.getElem_append_left hj_take, List.getElem_take,
            List.getElem_drop, List.getElem_ofFn]
        · have hj_take : (((List.ofFn x).drop (r.val * q)).take q).length ≤ j := by
            simp; omega
          rw [dite_eq_right hlt, List.getElem_append_right hj_take, List.getElem_replicate]
      rw [hpad, lsbValue_append_replicate_false]
    rw [hchunk, BitString.lsbValue_ofFn]
    have heq_f : TrinomialField.equivFin t (rsCoeffs t m_X x r) = BitString.equivFin q chunk := by
      simp [TrinomialField.equivFin, rsCoeffs, chunk, q]
    exact congrArg Fin.val heq_f.symm
  have hcoeffs_lt : ∀ c ∈ bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x), c < 2 ^ q := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    have hr' : r < rsCoeffCount t m_X := by simpa [bitListToCodes] using hr
    rw [hcoeffs_eq ⟨r, hr'⟩]
    exact (TrinomialField.equivFin t _).isLt
  have hval_lt :
      trinomialHorner t (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x))
        (BitString.equivFin q α).val < 2 ^ q :=
    trinomialHorner_lt t _ _ hcoeffs_lt (BitString.equivFin q α).isLt
  have hval_eq :
      trinomialHorner t (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x))
        (BitString.equivFin q α).val =
        (BitString.equivFin q (TrinomialField.equivBits t
          (polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm α)))).val := by
    have hmk := mk_polyOfCode_trinomialHorner t
      (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x)) (BitString.equivFin q α).val
    have hlen : (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x)).length =
        rsCoeffCount t m_X := by simp [bitListToCodes]
    have hmk_a : AdjoinRoot.mk (trinomial t) (polyOfCode (BitString.equivFin q α).val) =
        (TrinomialField.equivBits t).symm α := by
      have h1 := TrinomialField.equivFin_symm_eq_mk_polyOfCode t (BitString.equivFin q α)
      have h2 : (TrinomialField.equivFin t).symm (BitString.equivFin q α) =
          (TrinomialField.equivBits t).symm α := by
        simp [TrinomialField.equivFin, q]
      exact h1.symm.trans h2
    have hmk_val :
        AdjoinRoot.mk (trinomial t)
          (polyOfCode (trinomialHorner t (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x))
            (BitString.equivFin q α).val)) =
          polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm α) := by
      rw [hmk, hmk_a, polynomialHash]
      refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun r _ => ?_
      have hr : r.val < rsCoeffCount t m_X := by have := r.isLt; omega
      have hcoeff_r := hcoeffs_eq ⟨r.val, hr⟩
      simp only [finCongr_apply, Fin.val_cast]
      rw [hcoeff_r, TrinomialField.mk_polyOfCode_val_equivFin]
      rfl
    have hfin := TrinomialField.val_equivFin_mk_polyOfCode t hval_lt
    rw [hmk_val] at hfin
    exact hfin.symm
  change codeDotBit q
      (trinomialHorner t (bitListToCodes q (rsCoeffCount t m_X) (List.ofFn x))
        (BitString.lsbValue ((List.ofFn ab).take q)))
      (BitString.lsbValue (((List.ofFn ab).drop q).take q)) =
    BitString.hadamardCode (TrinomialField.equivBits t
      (polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm α))) β
  rw [haCode, hbCode, hval_eq, codeDotBit_eq_hadamardCode]

private def splitHalfEquiv (q : ℕ) : BitString (2 * q) ≃ BitString q × BitString q where
  toFun ab := (fun j => ab ⟨j.val, by omega⟩, fun j => ab ⟨q + j.val, by omega⟩)
  invFun p i := if h : i.val < q then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - q, by omega⟩
  left_inv ab := by
    funext i
    by_cases h : i.val < q
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext j
    · simp [j.isLt]
    · have h : ¬ (q + j.val < q) := by omega
      simp [h]

/-- Relative Hamming distance lower bound for distinct `rsHadamardEncode` codewords. -/
private theorem hammingDist_rsHadamardEncode_ge (t m_X : ℕ) {x y : BitString m_X} (hxy : x ≠ y) :
    ((2 ^ (2 * 3 ^ t) - (rsCoeffCount t m_X - 1)) * 2 ^ (2 * 3 ^ t - 1) : ℕ) ≤
      hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) := by
  set q := 2 * 3 ^ t
  have hq_pos : 0 < q := by positivity
  let e : BitString (2 * q) ≃ TrinomialField t × BitString q :=
    (splitHalfEquiv q).trans (Equiv.prodCongr (TrinomialField.equivBits t).symm (Equiv.refl _))
  let outer (z : BitString m_X) : TrinomialField t → BitString q :=
    fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X z) a)
  have hcomp (z : BitString m_X) (ab : BitString (2 * q)) :
      rsHadamardEncode t m_X z ab = Code.concat BitString.hadamardCode (outer z) (e ab) := rfl
  have hdist_eq :
      hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) =
        hammingDist (Code.concat BitString.hadamardCode (outer x))
          (Code.concat BitString.hadamardCode (outer y)) := by
    simp only [hammingDist, hcomp]
    exact Finset.card_bij (fun ab _ => e ab)
      (fun ab hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
  rw [hdist_eq]
  have hinner : ∀ u v : BitString q, u ≠ v →
      2 ^ (q - 1) ≤ hammingDist (BitString.hadamardCode u) (BitString.hadamardCode v) := by
    intro u v huv
    have h2 := BitString.two_mul_hammingDist_hadamardCode huv
    have hcard_q : Fintype.card (Fin q) = q := Fintype.card_fin q
    rw [hcard_q] at h2
    have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
    omega
  have houter : 2 ^ q - (rsCoeffCount t m_X - 1) ≤ hammingDist (outer x) (outer y) := by
    let Px : Polynomial (TrinomialField t) :=
      ∑ r : Fin (rsCoeffCount t m_X), Polynomial.C (rsCoeffs t m_X x r) * Polynomial.X ^ r.val
    let Py : Polynomial (TrinomialField t) :=
      ∑ r : Fin (rsCoeffCount t m_X), Polynomial.C (rsCoeffs t m_X y r) * Polynomial.X ^ r.val
    have hcoeff (z : BitString m_X) (j : ℕ) :
        (∑ r : Fin (rsCoeffCount t m_X),
          Polynomial.C (rsCoeffs t m_X z r) * Polynomial.X ^ r.val).coeff j =
          if h : j < rsCoeffCount t m_X then rsCoeffs t m_X z ⟨j, h⟩ else 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases h : j < rsCoeffCount t m_X
      · rw [dite_eq_left h, Finset.sum_eq_single ⟨j, h⟩]
        · simp
        · intro r _ hr
          have : j ≠ r.val := fun heq => hr (Fin.ext heq.symm)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dite_eq_right h]
        refine Finset.sum_eq_zero fun r _ => ?_
        have : j ≠ r.val := fun heq => h (heq ▸ r.isLt)
        simp [this]
    have hne : Px ≠ Py := by
      intro heq
      apply hxy
      apply rsCoeffs_injective t m_X
      funext r
      have hc := congrArg (fun p => p.coeff r.val) heq
      dsimp only [Px, Py] at hc
      rw [hcoeff x r.val, hcoeff y r.val, dite_eq_left r.isLt, dite_eq_left r.isLt] at hc
      exact hc
    have hdeg_le (z : BitString m_X) :
        (∑ r : Fin (rsCoeffCount t m_X),
          Polynomial.C (rsCoeffs t m_X z r) * Polynomial.X ^ r.val).natDegree ≤
          rsCoeffCount t m_X - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun r _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hdeg_x : Px.natDegree ≤ rsCoeffCount t m_X - 1 := hdeg_le x
    have hdeg_y : Py.natDegree ≤ rsCoeffCount t m_X - 1 := hdeg_le y
    have heval (z : BitString m_X) (a : TrinomialField t) :
        (∑ r : Fin (rsCoeffCount t m_X),
          Polynomial.C (rsCoeffs t m_X z r) * Polynomial.X ^ r.val).eval a =
          polynomialHash (rsCoeffs t m_X z) a := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [polynomialHash]
    have heval_x (a : TrinomialField t) : Px.eval a = polynomialHash (rsCoeffs t m_X x) a :=
      heval x a
    have heval_y (a : TrinomialField t) : Py.eval a = polynomialHash (rsCoeffs t m_X y) a :=
      heval y a
    have hagree : #{a : TrinomialField t | Px.eval a = Py.eval a} ≤ rsCoeffCount t m_X - 1 := by
      have h := Code.card_filter_eval_eq_eval_le (α := (id : TrinomialField t → TrinomialField t))
        Function.injective_id hdeg_x hdeg_y hne
      simpa using h
    have hcompl :
        hammingDist (outer x) (outer y) + #{a : TrinomialField t | Px.eval a = Py.eval a} =
          Fintype.card (TrinomialField t) := by
      have heq_f : (Finset.univ.filter fun a : TrinomialField t => outer x a ≠ outer y a) =
          (Finset.univ.filter fun a : TrinomialField t => ¬ Px.eval a = Py.eval a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, outer, heval_x, heval_y,
          ne_eq, (TrinomialField.equivBits t).injective.eq_iff]
      rw [hammingDist, heq_f, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hcard_q : Fintype.card (TrinomialField t) = 2 ^ q := TrinomialField.card t
    rw [hcard_q] at hcompl
    omega
  calc (2 ^ q - (rsCoeffCount t m_X - 1)) * 2 ^ (q - 1)
      ≤ hammingDist (outer x) (outer y) * 2 ^ (q - 1) := Nat.mul_le_mul_right _ houter
    _ = 2 ^ (q - 1) * hammingDist (outer x) (outer y) := mul_comm _ _
    _ ≤ hammingDist (Code.concat BitString.hadamardCode (outer x))
          (Code.concat BitString.hadamardCode (outer y)) :=
        Code.mul_hammingDist_le_hammingDist_concat hinner (outer x) (outer y)

/-- **List-decodability of `rsHadamardEncode`** via the binary Johnson bound ([Vadhan2012],
Section 6.2.2, Lemma 6.17; locator not verified against primary PDF): whenever `0 < δ`,
`δ ≤ 1 / 2`, and `(rsCoeffCount t m_X : ℝ) / (2 * 2 ^ (2 * 3 ^ t)) ≤ δ ^ 2`, there exists a
`ListCode` with encoder `rsHadamardEncode t m_X` that list-decodes up to radius `1 / 2 - δ` with
list size `L = ⌊1 / (2 * δ ^ 2)⌋₊ + 1`. -/
theorem exists_rsHadamard_listCode (t m_X : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hdist : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤ δ ^ 2) :
    ∃ C : ListCode (BitString m_X) (BitString (2 * (2 * 3 ^ t))) Bool
        (Nat.floor (1 / (2 * δ ^ 2)) + 1),
      C.encode = rsHadamardEncode t m_X ∧ C.ListDecodes (1 / 2 - δ) := by
  classical
  set q := 2 * 3 ^ t
  set k := rsCoeffCount t m_X
  set L := Nat.floor (1 / (2 * δ ^ 2)) + 1
  have hq_pos : 0 < q := by positivity
  have hk_le : k ≤ 2 ^ q := by
    by_contra hgt
    push Not at hgt
    have hk_gt : (2 ^ q : ℝ) < (k : ℝ) := by exact_mod_cast hgt
    have h1 : (1 / 2 : ℝ) < (k : ℝ) / (2 * (2 ^ q : ℝ)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hcard_dom : (Fintype.card (BitString (2 * q)) : ℝ) =
      (2 ^ q : ℝ) * (2 * (2 ^ (q - 1) : ℝ)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : 2 ^ (2 * q) = 2 ^ q * (2 * 2 ^ (q - 1)) := by
      rw [two_mul, pow_add]
      congr 1
      conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
    exact_mod_cast h1
  have hpair_dist : ∀ x y : BitString m_X, x ≠ y →
      (1 / 2 - δ ^ 2) * (Fintype.card (BitString (2 * q)) : ℝ) ≤
        (hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) : ℝ) := by
    intro x y hxy
    have hnat := hammingDist_rsHadamardEncode_ge t m_X hxy
    have hreal : (((2 ^ q - (k - 1)) * 2 ^ (q - 1) : ℕ) : ℝ) ≤
        (hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) : ℝ) := by
      exact_mod_cast hnat
    have hk1 : k - 1 ≤ 2 ^ q := (Nat.sub_le k 1).trans hk_le
    have hsub : (2 ^ q : ℝ) - (k : ℝ) ≤ ((2 ^ q - (k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_pow, Nat.cast_ofNat]
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have h2 : (1 / 2 - δ ^ 2) * ((2 ^ q : ℝ) * (2 * (2 ^ (q - 1) : ℝ))) ≤
        ((2 ^ q : ℝ) - (k : ℝ)) * (2 ^ (q - 1) : ℝ) := by
      have hk_mul : (k : ℝ) ≤ 2 * (2 ^ q : ℝ) * δ ^ 2 := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hdist
      have h2q1 : (0 : ℝ) ≤ (2 ^ (q - 1) : ℝ) := by positivity
      nlinarith
    rw [hcard_dom]
    calc (1 / 2 - δ ^ 2) * ((2 ^ q : ℝ) * (2 * (2 ^ (q - 1) : ℝ)))
        ≤ ((2 ^ q : ℝ) - (k : ℝ)) * (2 ^ (q - 1) : ℝ) := h2
      _ ≤ ((2 ^ q - (k - 1) : ℕ) : ℝ) * (2 ^ (q - 1) : ℝ) := by gcongr
      _ = (((2 ^ q - (k - 1)) * 2 ^ (q - 1) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := hreal
  have hinj : Function.Injective (rsHadamardEncode t m_X) := by
    intro x y heq
    by_contra hne
    have hd := hpair_dist x y hne
    rw [heq, hammingDist_self, Nat.cast_zero] at hd
    have hpos_dom : (0 : ℝ) < (Fintype.card (BitString (2 * q)) : ℝ) := by positivity
    have hpos_coef : (0 : ℝ) < 1 / 2 - δ ^ 2 := by nlinarith
    nlinarith
  rw [← Code.isListDecodable_range_iff_exists_listCode hinj]
  have hrange : Set.range (rsHadamardEncode t m_X) =
      ((Finset.univ.image (rsHadamardEncode t m_X) : Finset (BitString (2 * q) → Bool)) :
        Set (BitString (2 * q) → Bool)) := by
    ext c; simp
  rw [hrange, Code.isListDecodable_finset_iff]
  intro w
  set Cfin := (Finset.univ.image (rsHadamardEncode t m_X) : Finset (BitString (2 * q) → Bool))
  have hC : ∀ c ∈ Cfin, ∀ c' ∈ Cfin, c ≠ c' →
      (1 / 2 - δ ^ 2) * (Fintype.card (BitString (2 * q)) : ℝ) ≤ (hammingDist c c' : ℝ) := by
    intro c hc c' hc' hcc'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hc'
    exact hpair_dist x y fun hxy => hcc' (congrArg _ hxy)
  have hjohn := Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one hδ.le hC w
  have hlt_real :
      (#{c ∈ Cfin | (hammingDist c w : ℝ) ≤
        (1 / 2 - δ) * (Fintype.card (BitString (2 * q)) : ℝ)} : ℝ) <
        1 / (2 * δ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    exact hjohn
  have hlt_floor :
      #{c ∈ Cfin | (hammingDist c w : ℝ) ≤ (1 / 2 - δ) * (Fintype.card (BitString (2 * q)) : ℝ)} <
        Nat.floor (1 / (2 * δ ^ 2)) + 1 := by
    have h := Nat.lt_floor_add_one (1 / (2 * δ ^ 2))
    exact_mod_cast hlt_real.trans h
  exact hlt_floor.le

end RSHadamard

/-! ### Part 3: Trevisan's seeded randomness extractor -/

section TrevisanExtractor

/-- Codeword coordinate bit-length `2 * (2 * 3 ^ t)` for `rsHadamardEncode t`. -/
abbrev trevisanBlockSize (t : ℕ) : ℕ :=
  2 * (2 * 3 ^ t)

/-- Seed length `(4 * 3 ^ t) * (8 * 3 ^ t)` of `trevisanExtractor t m_X m_out`. -/
abbrev trevisanSeedLength (t : ℕ) : ℕ :=
  trevisanBlockSize t * (2 * trevisanBlockSize t)

/-- `trevisanBlockSize t` is always at least `1`. -/
private theorem one_le_trevisanBlockSize (t : ℕ) : 1 ≤ trevisanBlockSize t := by
  have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  dsimp only [trevisanBlockSize]
  omega

/-- **Trevisan's seeded randomness extractor** ([Trevisan2001], Section 3;
[RazReingoldVadhan2002], Section 4; [Vadhan2012], Section 6.2.2; locators not verified against
primary PDF) on typed bit strings: evaluates `NisanWigderson.generator` with the RRV weak design
`rrvWeakDesign (trevisanBlockSize t) m_out` on `rsHadamardEncode t m_X x`. -/
noncomputable def trevisanExtractor (t m_X m_out : ℕ)
    (x : BitString m_X) (y : BitString (trevisanSeedLength t)) : BitString m_out :=
  NisanWigderson.generator (rrvWeakDesign (trevisanBlockSize t) m_out (one_le_trevisanBlockSize t))
    (rsHadamardEncode t m_X x) y

/-- Executable word-level Trevisan extractor matching `trevisanExtractor` bit-for-bit. -/
@[expose] def trevisanExtractorBits (t m_X m_out : ℕ) (xBits yBits : List Bool) : List Bool :=
  let n_code := trevisanBlockSize t
  let rows := rrvDesignRows n_code m_out
  rows.map fun row =>
    let abBits := (List.range n_code).map fun u =>
      yBits.getD (u * (2 * n_code) + row.getD u (2 * n_code)) false
    rsHadamardBit t m_X xBits abBits

/-- `trevisanExtractorBits` agrees identically with `trevisanExtractor`. -/
theorem trevisanExtractorBits_eq (t m_X m_out : ℕ)
    (x : BitString m_X) (y : BitString (trevisanSeedLength t)) :
    trevisanExtractorBits t m_X m_out (List.ofFn x) (List.ofFn y) =
      List.ofFn (trevisanExtractor t m_X m_out x y) := by
  set n_code := trevisanBlockSize t
  have hn : 1 ≤ n_code := one_le_trevisanBlockSize t
  refine List.ext_getElem (by simp [trevisanExtractorBits, length_rrvDesignRows])
    fun i hi1 hi2 => ?_
  have hi : i < m_out := by simpa using hi2
  simp only [trevisanExtractorBits, List.getElem_map, List.getElem_ofFn, trevisanExtractor,
    NisanWigderson.generator_apply]
  have hab :
      ((List.range n_code).map fun u =>
        (List.ofFn y).getD
          (u * (2 * n_code) +
            ((rrvDesignRows n_code m_out)[i]'(by
              rw [length_rrvDesignRows]; exact hi)).getD u (2 * n_code))
          false) =
        List.ofFn ((rrvWeakDesign n_code m_out hn).restrict ⟨i, hi⟩ y) := by
    refine List.ext_getElem (by simp) fun u hu1 hu2 => ?_
    have hu : u < n_code := by simpa using hu2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      rrvWeakDesign_restrict_apply]
    have hrow := (rrvDesignRows_props n_code hn m_out).1 i hi
    have hrow_u :
        ((rrvDesignRows n_code m_out)[i]'(by
          rw [length_rrvDesignRows]; exact hi)).getD u (2 * n_code) =
          ((rrvDesignRows n_code m_out)[i]'(by
            rw [length_rrvDesignRows]; exact hi))[u]'(by rw [hrow.1]; exact hu) :=
      (List.getElem_eq_getD (h := by rw [hrow.1]; exact hu) (2 * n_code)).symm
    have hidx : u * (2 * n_code) +
        ((rrvDesignRows n_code m_out)[i]'(by
          rw [length_rrvDesignRows]; exact hi))[u]'(by rw [hrow.1]; exact hu) <
        trevisanSeedLength t :=
      (rrvBlockElem n_code m_out hn ⟨i, hi⟩ ⟨u, hu⟩).isLt
    rw [hrow_u, ← List.getElem_eq_getD (h := by simpa using hidx) false, List.getElem_ofFn]
    rfl
  rw [hab, rsHadamardBit_eq_rsHadamardEncode]

/-- Exact cardinality of `NisanWigderson.Reconstruction D` equals
`∑ i : Fin m, 2 ^ reconstructionBits D i`. -/
private theorem card_reconstruction_eq {ℓ n a m : ℕ} (D : NisanWigderson.Design ℓ n a m)
    [Fintype (NisanWigderson.Reconstruction D)] :
    Fintype.card (NisanWigderson.Reconstruction D) =
      ∑ i : Fin m, 2 ^ NisanWigderson.reconstructionBits D i := by
  classical
  let e : (Σ pos : Fin m,
        ((j : Fin pos) → (D.overlap pos (Fin.castLE pos.isLt.le j) → Bool) → Bool) ×
        Bool × ({j : Fin m // pos < j} → Bool)) ≃ NisanWigderson.Reconstruction D :=
    { toFun := fun ⟨pos, table, bit, tail⟩ => ⟨pos, table, bit, tail⟩
      invFun := fun R => ⟨R.pos, R.table, R.bit, R.tail⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.card_congr e.symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool]
  have hpi : (∏ j : Fin i, Fintype.card ((D.overlap i (Fin.castLE i.isLt.le j) → Bool) → Bool)) =
      2 ^ (∑ j : Fin i, 2 ^ #(D.overlap i (Fin.castLE i.isLt.le j))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have htail_card : Fintype.card {j : Fin m // i < j} = m - (i : ℕ) - 1 := by
    have hbij : Fintype.card {j : Fin m // i < j} = #(Finset.Ioo (i : ℕ) m) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun j _ => (j : ℕ))
        (fun j hj => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ioo]
  rw [hpi, htail_card, NisanWigderson.reconstructionBits, pow_add]
  have hi_lt : (i : ℕ) < m := i.isLt
  have h1 : 2 * 2 ^ (m - (i : ℕ) - 1) = 2 ^ (m - (i : ℕ)) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [h1]

/-- Markov averaging for a Nisan–Wigderson extractor: if the average output distribution over
`source` is more than `ε`-far from uniform in statistical distance, then the optimal threshold test
achieves distinguishing advantage at least `ε / 2` on a set of inputs of `source`-mass strictly
exceeding `ε / 2`. -/
private theorem exists_distinguisher_bad_mass {ℓ n a m_X m_out : ℕ}
    (D : NisanWigderson.Design ℓ n a m_out) (enc : BitString m_X → BitString n → Bool)
    (source : PMF (BitString m_X)) {ε : ℝ} (hε : 0 < ε)
    (hgt : ε < dist
      (source.bind fun x => (PMF.uniformOfFintype (BitString ℓ)).map
        fun y => NisanWigderson.generator D (enc x) y)
      (PMF.uniformOfFintype (BitString m_out))) :
    ∃ test : BitString m_out → Bool,
      ε / 2 < ∑ x ∈ Finset.univ.filter (fun x : BitString m_X =>
        ε / 2 ≤ ((NisanWigderson.generator D (enc x)).realExperiment
            (fun u => PMF.pure (test u)) true).toReal -
          (Generator.idealExperiment (fun u => PMF.pure (test u)) true).toReal),
        (source x).toReal := by
  classical
  set P_out : PMF (BitString m_out) :=
    source.bind fun x => (PMF.uniformOfFintype (BitString ℓ)).map
      fun y => NisanWigderson.generator D (enc x) y
  set U_out : PMF (BitString m_out) := PMF.uniformOfFintype (BitString m_out)
  let test : BitString m_out → Bool := fun u => decide ((U_out u).toReal < (P_out u).toReal)
  refine ⟨test, ?_⟩
  have hgap : ε < ∑ u : BitString m_out,
      if test u then (P_out u).toReal - (U_out u).toReal else 0 := by
    rw [PMF.dist_eq_sum_filter_lt] at hgt
    simpa only [Finset.sum_filter, test, decide_eq_true_eq] using hgt
  have hP_acc (x : BitString m_X) :
      ((NisanWigderson.generator D (enc x)).realExperiment
          (fun u => PMF.pure (test u)) true).toReal =
        ∑ u : BitString m_out, if test u then
          (((PMF.uniformOfFintype (BitString ℓ)).map
            fun y => NisanWigderson.generator D (enc x) y) u).toReal else 0 := by
    have hlaw : (NisanWigderson.generator D (enc x)).realExperiment
        (fun u => PMF.pure (test u)) =
        ((PMF.uniformOfFintype (BitString ℓ)).map
          fun y => NisanWigderson.generator D (enc x) y).bind fun u => PMF.pure (test u) := by
      simp only [Generator.realExperiment, Generator.outputDist]
    rw [hlaw, PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases test u <;> simp
  have hU_acc :
      (Generator.idealExperiment (fun u => PMF.pure (test u)) true).toReal =
        ∑ u : BitString m_out, if test u then (U_out u).toReal else 0 := by
    change ((U_out.bind fun u => PMF.pure (test u)) true).toReal = _
    rw [PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases test u <;> simp
  let adv (x : BitString m_X) : ℝ :=
    ((NisanWigderson.generator D (enc x)).realExperiment
      (fun u => PMF.pure (test u)) true).toReal -
    (Generator.idealExperiment (fun u => PMF.pure (test u)) true).toReal
  have havg : ε < ∑ x : BitString m_X, (source x).toReal * adv x := by
    refine hgap.trans_eq ?_
    have hP_sum (u : BitString m_out) :
        (P_out u).toReal =
          ∑ x : BitString m_X, (source x).toReal *
            (((PMF.uniformOfFintype (BitString ℓ)).map
              fun y => NisanWigderson.generator D (enc x) y) u).toReal :=
      PMF.bind_apply_toReal source _ u
    calc ∑ u : BitString m_out, (if test u then (P_out u).toReal - (U_out u).toReal else 0)
        = ∑ u : BitString m_out, ∑ x : BitString m_X, (source x).toReal *
            (if test u then
              (((PMF.uniformOfFintype (BitString ℓ)).map
                fun y => NisanWigderson.generator D (enc x) y) u).toReal - (U_out u).toReal
            else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases ht : test u
          · simp only [ht, ↓reduceIte, hP_sum u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              PMF.sum_toReal, one_mul]
          · simp [ht]
      _ = ∑ x : BitString m_X, ∑ u : BitString m_out, (source x).toReal *
            (if test u then
              (((PMF.uniformOfFintype (BitString ℓ)).map
                fun y => NisanWigderson.generator D (enc x) y) u).toReal - (U_out u).toReal
            else 0) := Finset.sum_comm
      _ = ∑ x : BitString m_X, (source x).toReal * adv x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          dsimp only [adv]
          rw [hP_acc x, hU_acc, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases ht : test u <;> simp [ht]
  let Bad : Finset (BitString m_X) := Finset.univ.filter fun x => ε / 2 ≤ adv x
  have hadv_le_one (x : BitString m_X) : adv x ≤ 1 := by
    dsimp only [adv]
    have h1 : ((NisanWigderson.generator D (enc x)).realExperiment
        (fun u => PMF.pure (test u)) true).toReal ≤ 1 := by
      have := PMF.coe_le_one ((NisanWigderson.generator D (enc x)).realExperiment
        (fun u => PMF.pure (test u))) true
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have h2 : 0 ≤ (Generator.idealExperiment (fun u => PMF.pure (test u)) true).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hbound : ∑ x : BitString m_X, (source x).toReal * adv x ≤
      (∑ x ∈ Bad, (source x).toReal) + ε / 2 := by
    have hsplit : ∑ x : BitString m_X, (source x).toReal * adv x =
        (∑ x ∈ Bad, (source x).toReal * adv x) +
          (∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ε / 2 ≤ adv x) _).symm
    rw [hsplit]
    have h1 : ∑ x ∈ Bad, (source x).toReal * adv x ≤ ∑ x ∈ Bad, (source x).toReal :=
      Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hadv_le_one x)
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x ≤
        ε / 2 := by
      calc ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x
          ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * (ε / 2) :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.mp hx).2)
                ENNReal.toReal_nonneg
        _ = (∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal) * (ε / 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (ε / 2) := by
            gcongr
            calc ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal
                ≤ ∑ x : BitString m_X, (source x).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ = 1 := PMF.sum_toReal source
        _ = ε / 2 := one_mul _
    linarith
  linarith

/-- **Trevisan's extractor theorem** ([Trevisan2001], Section 3; [RazReingoldVadhan2002],
Section 4; [Vadhan2012], Section 6.2.2, Theorem 6.13; locators not verified against primary PDF):
for `1 ≤ m_out`, `0 < ε ≤ 1`, and field parameter `t` satisfying
`(rsCoeffCount t m_X : ℝ) / (2 * 2 ^ (2 * 3 ^ t)) ≤ (ε / (4 * m_out)) ^ 2`,
`trevisanExtractor t m_X m_out` is a `(k_ent, ε)`-extractor whenever
`3 * m_out + Real.logb 2 (2 * m_out * (⌊1 / (2 * (ε / (4 * m_out)) ^ 2)⌋₊ + 1) / ε) ≤ k_ent`. -/
theorem isExtractor_trevisanExtractor {t m_X m_out : ℕ} (hm : 1 ≤ m_out)
    {k_ent ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hcode : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤
      (ε / (4 * (m_out : ℝ))) ^ 2)
    (hk : (3 * m_out : ℝ) +
      Real.logb 2 (2 * (m_out : ℝ) *
        ((Nat.floor (1 / (2 * (ε / (4 * (m_out : ℝ))) ^ 2)) + 1 : ℕ) : ℝ) / ε) ≤ k_ent) :
    IsExtractor (trevisanExtractor t m_X m_out) k_ent ε := by
  classical
  set n_code := trevisanBlockSize t
  have hn : 1 ≤ n_code := one_le_trevisanBlockSize t
  set D := rrvWeakDesign n_code m_out hn
  set δ : ℝ := ε / (4 * (m_out : ℝ))
  have hm_pos : (0 : ℝ) < (m_out : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_iff₀ (by positivity)]
    cast_linarith
  set L : ℕ := Nat.floor (1 / (2 * δ ^ 2)) + 1
  obtain ⟨C, hC_enc, hC_dec⟩ := exists_rsHadamard_listCode t m_X hδ_pos hδ_le hcode
  intro source hsource
  by_contra hgt
  push Not at hgt
  have hgt' : ε < dist
      (source.bind fun x => (PMF.uniformOfFintype (BitString (trevisanSeedLength t))).map
        fun y => NisanWigderson.generator D (C.encode x) y)
      (PMF.uniformOfFintype (BitString m_out)) := by
    simpa only [trevisanExtractor, hC_enc] using hgt
  obtain ⟨test, hbad_mass⟩ := exists_distinguisher_bad_mass D C.encode source hε hgt'
  let adv (x : BitString m_X) : ℝ :=
    ((NisanWigderson.generator D (C.encode x)).realExperiment
      (fun u => PMF.pure (test u)) true).toReal -
    (Generator.idealExperiment (fun u => PMF.pure (test u)) true).toReal
  let Bad : Finset (BitString m_X) := Finset.univ.filter fun x => ε / 2 ≤ adv x
  let _ : Fintype (NisanWigderson.Reconstruction D) :=
    Fintype.ofEquiv
      (Σ pos : Fin m_out,
        ((j : Fin pos) → (D.overlap pos (Fin.castLE pos.isLt.le j) → Bool) → Bool) ×
        Bool × ({j : Fin m_out // pos < j} → Bool))
      { toFun := fun ⟨pos, table, bit, tail⟩ => ⟨pos, table, bit, tail⟩
        invFun := fun R => ⟨R.pos, R.table, R.bit, R.tail⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hbad_sub : Bad ⊆ Finset.univ.biUnion fun R : NisanWigderson.Reconstruction D =>
      C.candidates (R.guess test) := by
    intro x hx
    have hx_adv : ε / 2 ≤ adv x := (Finset.mem_filter.mp hx).2
    obtain ⟨tr, htr⟩ := NisanWigderson.exists_half_add_div_le_trialAgreement D (C.encode x) test
      hm hx_adv
    refine Finset.mem_biUnion.mpr ⟨NisanWigderson.Reconstruction.ofTrial D (C.encode x) tr,
      Finset.mem_univ _, ?_⟩
    rw [NisanWigderson.Reconstruction.guess_ofTrial]
    have hδ_le_half : δ ≤ (ε / 2) / (m_out : ℝ) := by
      dsimp only [δ]
      rw [div_div]
      exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    have htr' : 1 / 2 + δ ≤ (NisanWigderson.trialAgreement D (C.encode x) test tr : ℝ) := by
      linarith
    exact hC_dec.mem_candidates_of_half_add_le
      (by simpa only [NisanWigderson.trialAgreement, eq_comm] using htr')
  have hcard_recon : Fintype.card (NisanWigderson.Reconstruction D) ≤ m_out * 2 ^ (3 * m_out) := by
    rw [card_reconstruction_eq D]
    calc ∑ i : Fin m_out, 2 ^ NisanWigderson.reconstructionBits D i
        ≤ ∑ _i : Fin m_out, 2 ^ (3 * m_out) :=
          Finset.sum_le_sum fun i _ =>
            Nat.pow_le_pow_right two_pos (rrvWeakDesign_reconstructionBits_le n_code m_out hn i)
      _ = m_out * 2 ^ (3 * m_out) := by simp
  have hcard_bad : #Bad ≤ m_out * 2 ^ (3 * m_out) * L := by
    calc #Bad ≤ #(Finset.univ.biUnion fun R : NisanWigderson.Reconstruction D =>
            C.candidates (R.guess test)) := Finset.card_le_card hbad_sub
      _ ≤ ∑ _R : NisanWigderson.Reconstruction D, L :=
            (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun R _ => C.card_candidates_le _)
      _ = Fintype.card (NisanWigderson.Reconstruction D) * L := by simp
      _ ≤ m_out * 2 ^ (3 * m_out) * L := Nat.mul_le_mul_right L hcard_recon
  have hmass_upper : ∑ x ∈ Bad, (source x).toReal ≤ ε / 2 := by
    have hpt := (PMF.le_minEntropy_iff source).mp hsource
    have hsum_le : ∑ x ∈ Bad, (source x).toReal ≤ (#Bad : ℝ) * (2 : ℝ) ^ (-k_ent) := by
      calc ∑ x ∈ Bad, (source x).toReal
          ≤ ∑ _x ∈ Bad, (2 : ℝ) ^ (-k_ent) := Finset.sum_le_sum fun x _ => hpt x
        _ = (#Bad : ℝ) * (2 : ℝ) ^ (-k_ent) := by simp
    have hcard_real : (#Bad : ℝ) ≤ (m_out : ℝ) * (2 : ℝ) ^ (3 * m_out : ℝ) * (L : ℝ) := by
      have h : (#Bad : ℝ) ≤ ((m_out * 2 ^ (3 * m_out) * L : ℕ) : ℝ) := by exact_mod_cast hcard_bad
      rw [show (3 * m_out : ℝ) = ((3 * m_out : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      simpa [Nat.cast_mul, Nat.cast_pow] using h
    have hpow_le : (2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε) ≤
        (2 : ℝ) ^ k_ent := by
      have harg_pos : (0 : ℝ) < 2 * (m_out : ℝ) * (L : ℝ) / ε := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
        positivity
      calc (2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε)
          = (2 : ℝ) ^ (3 * m_out : ℝ) *
              (2 : ℝ) ^ (Real.logb 2 (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
            rw [Real.rpow_logb zero_lt_two (by norm_num) harg_pos]
        _ = (2 : ℝ) ^ ((3 * m_out : ℝ) + Real.logb 2 (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
            rw [← Real.rpow_add zero_lt_two]
        _ ≤ (2 : ℝ) ^ k_ent := Real.rpow_le_rpow_of_exponent_le one_le_two hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_ent := by positivity
    calc ∑ x ∈ Bad, (source x).toReal
        ≤ (#Bad : ℝ) * (2 : ℝ) ^ (-k_ent) := hsum_le
      _ ≤ (m_out : ℝ) * (2 : ℝ) ^ (3 * m_out : ℝ) * (L : ℝ) * ((2 : ℝ) ^ k_ent)⁻¹ := by
          rw [Real.rpow_neg zero_le_two]
          gcongr
      _ ≤ ε / 2 := by
          rw [mul_inv_le_iff₀ h2k_pos]
          have hmul : (m_out : ℝ) * (2 : ℝ) ^ (3 * m_out : ℝ) * (L : ℝ) =
              (ε / 2) * ((2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
            field_simp [hε.ne']
          rw [hmul]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  linarith

/-! ### Closed-form parameter instantiation for `trevisanExtractor` -/

/-- Required min-entropy `k_ent` for `trevisanExtractor` with output length `extOutLen` and inverse
error `extInvEps`. -/
abbrev trevisanMinEntReq (extOutLen extInvEps : ℕ) : ℕ :=
  3 * extOutLen + 3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6

/-- Shared source length `m_X` for a Trevisan extraction stage with output length `extOutLen`,
inverse error `extInvEps`, and leakage bound `leakBits`. -/
abbrev trevisanSourceLen (extOutLen extInvEps leakBits : ℕ) : ℕ :=
  trevisanMinEntReq extOutLen extInvEps + leakBits + (Nat.log 2 extInvEps + 1) + 1

/-- Trinomial field step for the Reed–Solomon ∘ Hadamard code inside `trevisanExtractor`. -/
abbrev trevisanRsTrinStep (extOutLen extInvEps sourceLen : ℕ) : ℕ :=
  trinomialStep (16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2) 1

/-- `trevisanExtractor` at `trevisanRsTrinStep` and `trevisanMinEntReq` is a
`(trevisanMinEntReq extOutLen extInvEps, 1 / extInvEps)`-extractor whenever `1 ≤ extOutLen` and
`1 ≤ extInvEps`. -/
theorem isExtractor_trevisanExtractor_of_params {sourceLen extOutLen extInvEps : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps) :
    IsExtractor
      (trevisanExtractor (trevisanRsTrinStep extOutLen extInvEps sourceLen) sourceLen extOutLen)
      (trevisanMinEntReq extOutLen extInvEps : ℝ) (1 / (extInvEps : ℝ)) := by
  set t := trevisanRsTrinStep extOutLen extInvEps sourceLen
  set ε_ext : ℝ := 1 / (extInvEps : ℝ)
  have hinv_pos : (0 : ℝ) < (extInvEps : ℝ) := by exact_mod_cast hInvEps
  have hε_pos : 0 < ε_ext := by positivity
  have hε_le : ε_ext ≤ 1 := by
    dsimp only [ε_ext]; rw [div_le_one hinv_pos]; exact_mod_cast hInvEps
  have hm_pos : (0 : ℝ) < (extOutLen : ℝ) := by exact_mod_cast hExtOut
  have hcode : (rsCoeffCount t sourceLen : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤
      (ε_ext / (4 * (extOutLen : ℝ))) ^ 2 := by
    have hrhs : (ε_ext / (4 * (extOutLen : ℝ))) ^ 2 =
        1 / (16 * (extInvEps : ℝ) ^ 2 * (extOutLen : ℝ) ^ 2) := by
      dsimp only [ε_ext]; field_simp; ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hnat : rsCoeffCount t sourceLen * (16 * extInvEps ^ 2 * extOutLen ^ 2) ≤
        2 * 2 ^ (2 * 3 ^ t) :=
      calc rsCoeffCount t sourceLen * (16 * extInvEps ^ 2 * extOutLen ^ 2)
          ≤ (sourceLen + 1) * (16 * extInvEps ^ 2 * extOutLen ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
        _ = 16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2 := by ring
        _ ≤ 2 ^ (2 * 3 ^ t) := le_two_pow_trinomialDeg _ 1
        _ ≤ 2 * 2 ^ (2 * 3 ^ t) := Nat.le_mul_of_pos_left _ (by decide)
    exact_mod_cast hnat
  have hk_ext : (3 * (extOutLen : ℝ)) +
      Real.logb 2 (2 * (extOutLen : ℝ) *
        ((Nat.floor (1 / (2 * (ε_ext / (4 * (extOutLen : ℝ))) ^ 2)) + 1 : ℕ) : ℝ) / ε_ext) ≤
      (trevisanMinEntReq extOutLen extInvEps : ℝ) := by
    have hprod_ge1 : (1 : ℝ) ≤ ((extInvEps * extOutLen : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hInvEps hExtOut
    set L_list := Nat.floor (1 / (2 * (ε_ext / (4 * (extOutLen : ℝ))) ^ 2)) + 1
    have hL_le : (L_list : ℝ) ≤ 9 * ((extInvEps * extOutLen : ℕ) : ℝ) ^ 2 := by
      have hval : 1 / (2 * (ε_ext / (4 * (extOutLen : ℝ))) ^ 2) =
          8 * ((extInvEps * extOutLen : ℕ) : ℝ) ^ 2 := by
        dsimp only [ε_ext]; push_cast; field_simp; ring
      have hfl := Nat.floor_le (a := 1 / (2 * (ε_ext / (4 * (extOutLen : ℝ))) ^ 2)) (by positivity)
      rw [hval] at hfl
      dsimp only [L_list]; rw [Nat.cast_succ, hval]; nlinarith
    have harg_le : 2 * (extOutLen : ℝ) * (L_list : ℝ) / ε_ext ≤
        (2 : ℝ) ^ (3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6 : ℕ) := by
      have hlt_pow := Nat.lt_pow_succ_log_self one_lt_two (extInvEps * extOutLen + 2)
      have hpow_cube : ((extInvEps * extOutLen : ℕ) : ℝ) ^ 3 ≤
          (2 : ℝ) ^ (3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) : ℕ) := by
        have hnat : (extInvEps * extOutLen) ^ 3 ≤
            (2 ^ (Nat.log 2 (extInvEps * extOutLen + 2) + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
        rw [← pow_mul, mul_comm _ 3] at hnat; exact_mod_cast hnat
      calc 2 * (extOutLen : ℝ) * (L_list : ℝ) / ε_ext
          = 2 * ((extInvEps * extOutLen : ℕ) : ℝ) * (L_list : ℝ) := by
            dsimp only [ε_ext]; push_cast; field_simp
        _ ≤ 2 * ((extInvEps * extOutLen : ℕ) : ℝ) * (9 * ((extInvEps * extOutLen : ℕ) : ℝ) ^ 2) :=
            by gcongr
        _ = 18 * ((extInvEps * extOutLen : ℕ) : ℝ) ^ 3 := by ring
        _ ≤ 64 * (2 : ℝ) ^ (3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) : ℕ) := by
            nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (extInvEps * extOutLen)) 3]
        _ = (2 : ℝ) ^ (3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6 : ℕ) := by
            rw [pow_add]; norm_num; ring
    have hlog_le := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog_le
    dsimp only [trevisanMinEntReq]
    cast_linarith
  exact isExtractor_trevisanExtractor hExtOut hε_pos hε_le hcode hk_ext

end TrevisanExtractor

end Cslib.Probability
