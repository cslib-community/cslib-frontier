/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkPerm
public import CslibFrontier.Computability.MCSP.SharpMagnification.ExplicitHighGirth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Probability.ProductDensity
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Polylogarithmic-Seed Sharp `B₂` Hash Family (CLY22 Construction 5 & Theorem 3.9)

This module closes the explicitness and polylogarithmic seed-length gap of Chen, Li, and Yang
(CCC 2022, ECCC TR22-086, Construction 5 and Theorem 3.9), lifting the fixed-`n` non-explicit
constructions of `ExpanderWalkHash.lean` and `PolylogSharpHash.lean` to a single **uniform,
explicitly binary-seeded, polynomial-time computable** `B₂` almost-universal hash family with
`O(ℓ * log ^ 3 n) = o(log ^ 5 n)` seed length:

1. **Binary-seeded `k`-wise coordinate sampler (`kwiseBitsCoord`, `kwiseBitsCoord_miss_prob_le`):**
   Decodes `2 * (ℓ + 1)` coefficients in `ZMod q` (`q = bertrandPrime n`) from contiguous
   `(2 * L + ℓ + 4)`-bit chunks of a binary seed, evaluates the degree-`< 2 * (ℓ + 1)` polynomial
   modulo `q` via `Polynomial.evalCoeffListMod`, and reduces modulo `n`.
2. **Explicit moderate-shrinkage hash (`clyModerateHashB2`, `clyModerateHashEval`):**
   Combines the deterministic polynomial-time high-girth graph `greedyHighGirthEdges`, the
   expander-walk Feistel permutation `feistelWalkPerm`, and `kwiseBitsCoord` into an
   `ExplicitHashB2 n (m + m) (clyModerateSeedLen n ℓ) (2 * n)` family with collision probability
   at most `2 * Real.exp (-ℓ / 20480)`.
3. **Final sharp hash family (`clyFinalHashB2`, `clyFinalHashEval`,
   `asymptotic_clyFinalHashB2_theorem39`):**
   Composes `clyModerateHashB2` with `explicitExpanderWalkHashB2` via `ExplicitHashB2.comp`:
   - Binary seed length `clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * (Nat.log 2 n) ^ 3`, which is
     `o((Nat.log 2 n) ^ 5)` for any `ℓ n ≤ clyPolylogMaxOutputLength n` (`L ^ 2 / (1280 * LL)`).
   - `B₂` circuit size `≤ 2 * n + 2 * (n / L ^ 2) * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1`.
   - Collision probability `≤ 3 * Real.exp (-ℓ / 20480)`.
   - Uniform polynomial-time evaluator `clyFinalHashEval` certified `ComputableInPolyTime` on unary
     `(n, ℓ)` and bit-lists `(seed, x)`, agreeing pointwise with the `B₂` circuits
     (`ofList_clyFinalHashEval_eq_eval`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086),
  Construction 5 and Theorem 3.9.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.LubyRackoff
open Cslib.Probability Finset Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Binary-seeded `k`-wise independent coordinate sampler -/

section BinaryKWiseSampler

/-- Decode `k` modular coefficients in `ZMod q` from a binary seed `s : BitString (k * chunk)` by
reading `k` contiguous `chunk`-bit blocks via `BitString.equivFin`. -/
@[expose] def decodeKwiseCoeffs (q k chunk : ℕ) (s : BitString (k * chunk)) : Fin k → ZMod q :=
  fun i => ((BitString.equivFin chunk (bitStringBlocksEquiv chunk k
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm k chunk)) s) i)).val : ZMod q)

/-- Sample `b` coordinates in `Fin n` from a binary seed `s : BitString (k * chunk)` using a
degree-`< k` polynomial over `ZMod q`. -/
@[expose] def kwiseBitsCoord {n b k chunk : ℕ} (q : ℕ) (hn : 0 < n) (s : BitString (k * chunk))
    (j : Fin b) : Fin n :=
  ⟨(polynomialHash (decodeKwiseCoeffs q k chunk s) (j.val : ZMod q)).val % n, Nat.mod_lt _ hn⟩

/-- Executable list of `k` natural-number coefficients read from `chunk`-bit slices of `seed`. -/
@[expose] def extractKwiseCoeffs (k chunk : ℕ) (seed : List Bool) : List ℕ :=
  (List.range k).map fun i => lsbValue ((seed.drop (i * chunk)).take chunk)

/-- Executable `k`-wise coordinate sample at index `j`. -/
@[expose] def kwiseBitsCoordEval (n q k chunk : ℕ) (seed : List Bool) (j : ℕ) : ℕ :=
  (Polynomial.evalCoeffListMod q j (extractKwiseCoeffs k chunk seed)) % max n 1

/-- `extractKwiseCoeffs` on `List.ofFn s` recovers the `BitString.equivFin` values of each block.
-/
private theorem getElem_extractKwiseCoeffs_ofFn (k chunk : ℕ) (s : BitString (k * chunk))
    (i : Fin k) :
    (extractKwiseCoeffs k chunk (List.ofFn s)).getD i.val 0 =
      (BitString.equivFin chunk (bitStringBlocksEquiv chunk k
        (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm k chunk)) s) i)).val := by
  have hi : i.val < (extractKwiseCoeffs k chunk (List.ofFn s)).length := by
    simp [extractKwiseCoeffs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [extractKwiseCoeffs, List.getElem_map, List.getElem_range]
  have hslice : ((List.ofFn s).drop (i.val * chunk)).take chunk =
      List.ofFn (bitStringBlocksEquiv chunk k
        (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm k chunk)) s) i) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have : i.val * chunk + chunk ≤ k * chunk := by nlinarith [i.isLt]
      omega
    · intro r hr₁ hr₂
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, bitStringBlocksEquiv,
        Equiv.coe_fn_mk, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply, Fin.cast_mk]
      congr 1
      exact Fin.ext (by dsimp; ring)
  rw [hslice, lsbValue_ofFn]

/-- Pointwise agreement of `kwiseBitsCoordEval` with `kwiseBitsCoord`. -/
theorem kwiseBitsCoordEval_eq {n b q k chunk : ℕ} (hn : 0 < n) [NeZero q]
    (s : BitString (k * chunk)) (j : Fin b) :
    kwiseBitsCoordEval n q k chunk (List.ofFn s) j.val = (kwiseBitsCoord q hn s j).val := by
  have hpoly :
      (Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) : ZMod q) =
        polynomialHash (decodeKwiseCoeffs q k chunk s) (j.val : ZMod q) := by
    rw [Polynomial.natCast_evalCoeffListMod, Polynomial.ofCoeffList_eq_sum,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, List.length_map, extractKwiseCoeffs,
      List.length_range]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    have hg := getElem_extractKwiseCoeffs_ofFn k chunk s i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [extractKwiseCoeffs]),
      Option.getD_some] at hg
    simp only [extractKwiseCoeffs, List.getElem_map, List.getElem_range] at hg
    rw [hg]
    rfl
  have hlt : Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) < q :=
    Polynomial.evalCoeffListMod_lt_modulus j.val _
  have hval :
      Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) =
        (polynomialHash (decodeKwiseCoeffs q k chunk s) (j.val : ZMod q)).val := by
    rw [← hpoly, ZMod.val_natCast_of_lt hlt]
  simp only [kwiseBitsCoordEval, kwiseBitsCoord, Nat.max_eq_left hn, hval]

/-- Statistical distance between `decodeKwiseCoeffs` on a uniform binary seed and a uniform
coefficient tuple `Fin k → ZMod q` is at most `k * q / 2 ^ chunk`. -/
private theorem dist_decodeKwiseCoeffs_le (q k chunk : ℕ) [NeZero q] :
    dist ((PMF.uniformOfFintype (BitString (k * chunk))).map (decodeKwiseCoeffs q k chunk))
      (PMF.uniformOfFintype (Fin k → ZMod q)) ≤ (k : ℝ) * q / (2 ^ chunk : ℝ) := by
  classical
  let e : BitString (k * chunk) ≃ (Fin k → Fin (2 ^ chunk)) :=
    ((Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm k chunk))).trans
      (bitStringBlocksEquiv chunk k)).trans (Equiv.piCongrRight fun _ => BitString.equivFin chunk)
  have hmap : (PMF.uniformOfFintype (BitString (k * chunk))).map e =
      PMF.uniformOfFintype (Fin k → Fin (2 ^ chunk)) := by
    ext f
    have hiff (a : BitString (k * chunk)) : f = e a ↔ a = e.symm f := by
      rw [eq_comm, e.eq_symm_apply.symm]
    simp [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, hiff, Fintype.card_congr e]
  have hfac :
      (PMF.uniformOfFintype (BitString (k * chunk))).map (decodeKwiseCoeffs q k chunk) =
        (PMF.uniformOfFintype (Fin k → Fin (2 ^ chunk))).map
          (fun ds i => ((ds i).val : ZMod q)) := by
    rw [← hmap, PMF.map_comp]
    rfl
  have hpi1 : PMF.uniformOfFintype (Fin k → Fin (2 ^ chunk)) =
      Probability.PMF.pi (fun _ : Fin k => PMF.uniformOfFintype (Fin (2 ^ chunk))) := by
    ext f
    simp [PMF.uniformOfFintype_apply, Probability.PMF.pi_apply, Fintype.card_pi,
      Finset.prod_const, ENNReal.inv_pow]
  have hpi2 : PMF.uniformOfFintype (Fin k → ZMod q) =
      Probability.PMF.pi (fun _ : Fin k => PMF.uniformOfFintype (ZMod q)) := by
    ext f
    simp [PMF.uniformOfFintype_apply, Probability.PMF.pi_apply, Fintype.card_pi,
      Finset.prod_const, ENNReal.inv_pow]
  rw [hfac, hpi1, hpi2,
    ← Probability.PMF.pi_map (f := fun (_ : Fin k) (x : Fin (2 ^ chunk)) => (x.val : ZMod q))]
  refine (Probability.PMF.dist_pi_le_sum _ _).trans ?_
  have h2chunk : NeZero (2 ^ chunk) := ⟨by positivity⟩
  calc ∑ _ : Fin k,
        dist ((PMF.uniformOfFintype (Fin (2 ^ chunk))).map fun x => (x.val : ZMod q))
          (PMF.uniformOfFintype (ZMod q))
      ≤ ∑ _ : Fin k, (q : ℝ) / (2 ^ chunk : ℝ) := by
        refine sum_le_sum fun _ _ => ?_
        simpa using Probability.PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ chunk) q
    _ = (k : ℝ) * q / (2 ^ chunk : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- **Binary-seeded `k`-wise coordinate sampling bound:** using `2 * m_ind` `chunk`-bit
coefficients reduced modulo prime `q` (`b ≤ q`, `n ≤ q ≤ 2 * n`), `b` sampled coordinates miss a
weight-`≥ r` string (`12 * m_ind * n ≤ b * r`) with probability at most
`2 * (1 / 2) ^ m_ind + 2 * m_ind * q / 2 ^ chunk`. -/
theorem kwiseBitsCoord_miss_prob_le {n b q m_ind chunk r : ℕ} (hn : 0 < n) [Fact q.Prime]
    (hbq : b ≤ q) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) {z : BitString n}
    (hr : r ≤ weight z) (hbr : 12 * m_ind * n ≤ b * r) :
    ((Finset.univ.filter fun s : BitString (2 * m_ind * chunk) =>
        ∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false).card : ℝ) /
        (Fintype.card (BitString (2 * m_ind * chunk)) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ m_ind + (2 * m_ind : ℝ) * q / (2 ^ chunk : ℝ) := by
  classical
  let E : Set (Fin (2 * m_ind) → ZMod q) :=
    {key | ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false}
  let μ := (PMF.uniformOfFintype (BitString (2 * m_ind * chunk))).map
    (decodeKwiseCoeffs q (2 * m_ind) chunk)
  let ν := PMF.uniformOfFintype (Fin (2 * m_ind) → ZMod q)
  have hμ : (μ.toOuterMeasure E).toReal =
      ((Finset.univ.filter fun s : BitString (2 * m_ind * chunk) =>
        ∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false).card : ℝ) /
        (Fintype.card (BitString (2 * m_ind * chunk)) : ℝ) := by
    rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact congrArg (fun S : Finset (BitString (2 * m_ind * chunk)) =>
      (S.card : ℝ) / (Fintype.card (BitString (2 * m_ind * chunk)) : ℝ))
      (by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
        change (∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false) ↔
          ∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false
        exact Iff.rfl)
  have hν : (ν.toOuterMeasure E).toReal ≤ 2 * ((1 : ℝ) / 2) ^ m_ind := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact kwiseSample_miss_prob_le hn hbq hnq hq2n hr hbr
  have hdist := le_of_abs_le (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ ν E)
  have hd := dist_decodeKwiseCoeffs_le q (2 * m_ind) chunk
  push_cast at hd
  rw [← hμ]
  linarith

end BinaryKWiseSampler

/-! ### Section 2: Explicit binary-seeded incidence + coordinate-sampling `B₂` hash -/

section ExplicitIncidenceHash

open Classical in
private theorem exists_incidenceDetCircuit {n k m : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet) (label : Fin n → Fin k) :
    ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation
        (fun x v => parityOn (Finset.univ.filter fun i => v ∈ edgeMap (label i)) x) ∧
      c.size ≤ 2 * n := by
  let rows : Fin m → Finset (Fin n) := fun v => Finset.univ.filter fun i => v ∈ edgeMap (label i)
  have hrow_sum : ∑ v : Fin m, (rows v).card = 2 * n := by
    simp only [rows, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt (i : Fin n) : ∑ v : Fin m, (if v ∈ edgeMap (label i) then 1 else 0) = 2 := by
      rw [← Finset.card_filter]
      have hGe := hmemEdge (label i)
      rcases heq : edgeMap (label i) with ⟨a, b⟩
      rw [heq] at hGe
      have hpair : (Finset.univ.filter fun v : Fin m => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      rw [hpair, card_pair (G.ne_of_adj hGe)]
    simp [hpt, Nat.mul_comm]
  have hrow_ne : ∃ v : Fin m, (rows v).Nonempty := by
    let i₀ : Fin n := ⟨0, hn⟩
    rcases heq : edgeMap (label i₀) with ⟨a, b⟩
    exact ⟨a, i₀, mem_filter.mpr ⟨mem_univ _, by simp [heq]⟩⟩
  exact exists_b2Circuit_multiParity_le_of_sum_le rows hrow_ne hrow_sum.le

open Classical in
/-- Multi-parity `B₂` incidence detector circuit for a single labelling `label : Fin n → Fin k`. -/
private noncomputable def incidenceDetCircuit {n k m : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet) (label : Fin n → Fin k) :
    {c : Circuit (fullSignature 2 Bool) n m //
      c.Computes fullInterpretation
        (fun x v => parityOn (Finset.univ.filter fun i => v ∈ edgeMap (label i)) x) ∧
      c.size ≤ 2 * n} :=
  ⟨Classical.choose (exists_incidenceDetCircuit hn edgeMap hmemEdge label),
    Classical.choose_spec (exists_incidenceDetCircuit hn edgeMap hmemEdge label)⟩

open Classical in
private theorem explicitIncidenceHashB2_universal {n k m b s₁ s₂ r : ℕ}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet)
    (label : BitString s₁ → Fin n → Fin k) (hinjLabel : ∀ u, Function.Injective (label u))
    (sample : BitString s₂ → Fin b → Fin n) (ε : ℝ≥0)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString s₁ | IsEulerianEdgeSet edgeMap (S.image (label u))} : ℝ) /
        Fintype.card (BitString s₁) ≤ ε)
    (hlarge : ∀ z : BitString n, r < weight z →
      (#{w : BitString s₂ | ∀ j, z (sample w j) = false} : ℝ) /
        Fintype.card (BitString s₂) ≤ ε) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (s₁ + s₂)))
      (fun (s : BitString (s₁ + s₂)) (x : BitString n) =>
        let p := bitStringAddEquiv s₁ s₂ s
        (b2CircuitAppendCoords (incidenceDetCircuit hn edgeMap hmemEdge (label p.1)).val
          (sample p.2)).eval fullInterpretation x)
      (ε : ℝ≥0∞) :=
  IsUniversalHash.of_card_div_le fun x y hxy => by
    let C : BitString s₁ → Circuit (fullSignature 2 Bool) n m :=
      fun u => (incidenceDetCircuit hn edgeMap hmemEdge (label u)).val
    have hC (u : BitString s₁) := (incidenceDetCircuit hn edgeMap hmemEdge (label u)).prop
    let S := Finset.univ.filter fun i => (x + y) i = true
    let D : BitString s₁ → Prop := fun u => IsEulerianEdgeSet edgeMap (S.image (label u))
    let W : BitString s₂ → Prop := fun w => ∀ j, (x + y) (sample w j) = false
    have hcoll (u : BitString s₁) (w : BitString s₂) :
        (b2CircuitAppendCoords (C u) (sample w)).eval fullInterpretation x =
            (b2CircuitAppendCoords (C u) (sample w)).eval fullInterpretation y ↔
          D u ∧ W w :=
      incidence_coll_iff edgeMap (hinjLabel u) (hC u).1 (fun _ _ => by simp) x y (sample w)
    have heqv :
        (#(Finset.univ.filter fun s : BitString (s₁ + s₂) =>
          (b2CircuitAppendCoords (C (bitStringAddEquiv s₁ s₂ s).1)
            (sample (bitStringAddEquiv s₁ s₂ s).2)).eval fullInterpretation x =
          (b2CircuitAppendCoords (C (bitStringAddEquiv s₁ s₂ s).1)
            (sample (bitStringAddEquiv s₁ s₂ s).2)).eval fullInterpretation y) : ℝ) /
        (Fintype.card (BitString (s₁ + s₂)) : ℝ) =
        (#(Finset.univ.filter fun p : BitString s₁ × BitString s₂ => D p.1 ∧ W p.2) : ℝ) /
        (Fintype.card (BitString s₁ × BitString s₂) : ℝ) := by
      congr 1
      · exact congrArg Nat.cast (card_equiv (bitStringAddEquiv s₁ s₂) fun s => by
          simp only [mem_filter, mem_univ, true_and]
          exact hcoll _ _)
      · exact congrArg Nat.cast (Fintype.card_congr (bitStringAddEquiv s₁ s₂))
    rw [heqv, ← nnratCast_dens, dens_filter_fst_and_snd D W]
    by_cases hr : #S ≤ r
    · refine (NNRat.cast_le.mpr (mul_le_of_le_one_right (by positivity) dens_le_one)).trans ?_
      rw [nnratCast_dens]
      exact hsmall S (xorSupport_nonempty hxy) hr
    · refine (NNRat.cast_le.mpr (mul_le_of_le_one_left (by positivity) dens_le_one)).trans ?_
      rw [nnratCast_dens]
      exact hlarge (x + y) (lt_of_not_ge hr)

/-- Explicit binary-seeded incidence + coordinate-sampling `B₂` hash family built from a fixed
explicit edge map `edgeMap : Fin k → Sym2 (Fin m)` into a simple graph `G` on `Fin m`. -/
private noncomputable def explicitIncidenceHashB2 {n k m b s₁ s₂ r : ℕ}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet)
    (label : BitString s₁ → Fin n → Fin k) (hinjLabel : ∀ u, Function.Injective (label u))
    (sample : BitString s₂ → Fin b → Fin n) (ε : ℝ≥0)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString s₁ | IsEulerianEdgeSet edgeMap (S.image (label u))} : ℝ) /
        Fintype.card (BitString s₁) ≤ ε)
    (hlarge : ∀ z : BitString n, r < weight z →
      (#{w : BitString s₂ | ∀ j, z (sample w j) = false} : ℝ) /
        Fintype.card (BitString s₂) ≤ ε) :
    ExplicitHashB2 n (m + b) (s₁ + s₂) (2 * n) ε where
  circuit s :=
    let p := bitStringAddEquiv s₁ s₂ s
    b2CircuitAppendCoords (incidenceDetCircuit hn edgeMap hmemEdge (label p.1)).val (sample p.2)
  size_le s :=
    (size_b2CircuitAppendCoords _ _).symm ▸
      (incidenceDetCircuit hn edgeMap hmemEdge (label (bitStringAddEquiv s₁ s₂ s).1)).prop.2
  universal :=
    explicitIncidenceHashB2_universal hn edgeMap hmemEdge label hinjLabel sample ε hsmall hlarge

end ExplicitIncidenceHash

/-! ### Section 3: Explicit CLY22 Theorem 3.9 parameters, seed bounds, and `PolyTime` evaluator -/

section CLYFinalHash

/-- Transparent bijection `Fin (p ^ 2) ≃ ZMod p × ZMod p` via division and remainder by `p`. -/
@[expose] def finSqEquiv (p : ℕ) [NeZero p] : Fin (p ^ 2) ≃ ZMod p × ZMod p where
  toFun i := ((i.val / p : ZMod p), (i.val % p : ZMod p))
  invFun uv := ⟨uv.1.val * p + uv.2.val, by
    have h1 := ZMod.val_lt uv.1
    have h2 := ZMod.val_lt uv.2
    rw [sq]
    nlinarith⟩
  left_inv i := by
    apply Fin.ext
    have hp : 0 < p := NeZero.pos p
    have hdiv : i.val / p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [sq] using i.isLt)
    have hmod : i.val % p < p := Nat.mod_lt _ hp
    simp only [ZMod.val_natCast_of_lt hdiv, ZMod.val_natCast_of_lt hmod]
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv uv := by
    have hp : 0 < p := NeZero.pos p
    have h2 : uv.2.val < p := ZMod.val_lt uv.2
    have hdiv : (uv.1.val * p + uv.2.val) / p = uv.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hmod : (uv.1.val * p + uv.2.val) % p = uv.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    ext <;> simp [hdiv, hmod]

/-- Maximum polylogarithmic output length `L ^ 2 / (1280 * LL)` of the explicit CLY22 Theorem 3.9
hash family, where `L = Nat.log 2 n` and `LL = Nat.log 2 L`. -/
@[expose] def clyPolylogMaxOutputLength (n : ℕ) : ℕ :=
  (Nat.log 2 n) ^ 2 / (1280 * Nat.log 2 (Nat.log 2 n))

/-- High-girth vertex count `m = n / L ^ 2` of the moderate-shrinkage stage. -/
@[expose] def clyModerateWidth (n : ℕ) : ℕ :=
  n / (Nat.log 2 n) ^ 2

/-- Average-degree parameter `d = 8 * L ^ 2 + 8` of the deterministic high-girth graph. -/
@[expose] def clyModerateDegree (n : ℕ) : ℕ :=
  8 * (Nat.log 2 n) ^ 2 + 8

/-- Target girth `g = L / (16 * LL) + 3` of the deterministic high-girth graph. -/
@[expose] def clyModerateGirth (n : ℕ) : ℕ :=
  Nat.log 2 n / (16 * Nat.log 2 (Nat.log 2 n)) + 3

/-- Weight cutoff `r = 48 * ℓ * L ^ 2` separating the small- and large-weight regimes. -/
@[expose] def clyModerateRadius (n ℓ : ℕ) : ℕ :=
  48 * ℓ * (Nat.log 2 n) ^ 2

/-- Number of expander-walk Feistel compositions `t = 8192 * (L + 3) * r + ℓ + 1`. -/
@[expose] def clyFeistelWalkSteps (n ℓ : ℕ) : ℕ :=
  8192 * (Nat.log 2 n + 3) * clyModerateRadius n ℓ + ℓ + 1

/-- Bit-width `2 * L + ℓ + 4` of each coefficient chunk in the `k`-wise coordinate sampler. -/
@[expose] def clyKwiseChunkWidth (n ℓ : ℕ) : ℕ :=
  2 * Nat.log 2 n + ℓ + 4

/-- Binary seed length of the expander-walk Feistel permutation stage. -/
@[expose] def clyFeistelSeedLen (n ℓ : ℕ) : ℕ :=
  feistelWalkSeedLen (3 * clyModerateRadius n ℓ) (Nat.log 2 n) (clyFeistelWalkSteps n ℓ)

/-- Binary seed length of the `k`-wise coordinate sampling stage. -/
@[expose] def clyKwiseSeedLen (n ℓ : ℕ) : ℕ :=
  2 * (ℓ + 1) * clyKwiseChunkWidth n ℓ

/-- Binary seed length of the moderate-shrinkage hash stage. -/
@[expose] def clyModerateSeedLen (n ℓ : ℕ) : ℕ :=
  clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ

/-- Total binary seed length of the explicit CLY22 Theorem 3.9 hash family `clyFinalHashB2`. -/
@[expose] def clyFinalSeedLen (n ℓ : ℕ) : ℕ :=
  clyModerateSeedLen n ℓ + expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ

@[simp, scoped grind =]
theorem clyModerateSeedLen_eq (n ℓ : ℕ) :
    clyModerateSeedLen n ℓ = clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ := rfl

@[simp, scoped grind =]
theorem clyFinalSeedLen_eq (n ℓ : ℕ) :
    clyFinalSeedLen n ℓ =
      clyModerateSeedLen n ℓ + expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ := rfl

/-- Explicit `O(ℓ * (Nat.log 2 n) ^ 3)` upper bound on `clyFinalSeedLen n ℓ`. -/
theorem clyFinalSeedLen_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * (Nat.log 2 n) ^ 3 := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hℓL2 : ℓ ≤ L ^ 2 := hℓ_ub.trans (Nat.div_le_self _ _)
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
  have hfeist : clyFeistelSeedLen n ℓ ≤ 6292336 * ℓ * L ^ 3 := by
    change 2 * (3 * (3 * (48 * ℓ * L ^ 2)) * L) +
        4 * (2 * (8192 * (L + 3) * (48 * ℓ * L ^ 2) + ℓ + 1)) ≤ 6292336 * ℓ * L ^ 3
    have hL3_le : L + 3 ≤ 2 * L := by omega
    have h1 : (L + 3) * (48 * ℓ * L ^ 2) ≤ (2 * L) * (48 * ℓ * L ^ 2) :=
      Nat.mul_le_mul_right _ hL3_le
    nlinarith [Nat.mul_le_mul_left ℓ hL3]
  have hkwise : clyKwiseSeedLen n ℓ ≤ 8 * ℓ * L ^ 3 := by
    change 2 * (ℓ + 1) * (2 * L + ℓ + 4) ≤ 8 * ℓ * L ^ 3
    have h1 : 2 * (ℓ + 1) ≤ 4 * ℓ := by omega
    have h2 : 2 * L + ℓ + 4 ≤ 2 * L ^ 3 := by
      have : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have := Nat.mul_le_mul h1 h2
    linarith
  have hexpw : expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ ≤ 16 * ℓ * L ^ 3 := by
    have hmb : clyModerateWidth n + clyModerateWidth n ≤ n := by
      have hL2 : 2 ≤ L ^ 2 := by nlinarith
      have hdiv : clyModerateWidth n * L ^ 2 ≤ n := Nat.div_mul_le_self n _
      nlinarith [Nat.mul_le_mul_left (clyModerateWidth n) hL2]
    have hlog : Nat.log 2 (10 * (clyModerateWidth n + clyModerateWidth n) + 1) ≤ L + 5 := by
      have hle : 10 * (clyModerateWidth n + clyModerateWidth n) + 1 ≤ 11 * n := by omega
      exact (Nat.log_mono_right hle).trans (by nat_log)
    have hle := expwSeedLen_le (clyModerateWidth n + clyModerateWidth n) ℓ
    nlinarith [Nat.mul_le_mul_left ℓ hL3, Nat.le_mul_of_pos_left L (by omega : 0 < ℓ)]
  have hsum : clyFinalSeedLen n ℓ = clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ +
      expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ := rfl
  rw [hsum]
  dsimp only [L] at hfeist hkwise hexpw
  linarith

/-- Product bound `clyFinalSeedLen n ℓ * LL ≤ 5500 * L ^ 5`, showing `clyFinalSeedLen n ℓ = o(L^5)`.
-/
theorem clyFinalSeedLen_mul_logLog_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    clyFinalSeedLen n ℓ * Nat.log 2 (Nat.log 2 n) ≤ 5500 * (Nat.log 2 n) ^ 5 := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hs := clyFinalSeedLen_le hn hℓ1 hℓ_ub
  have hmul : ℓ * (1280 * LL) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
  have h1280 : 1280 * (clyFinalSeedLen n ℓ * LL) ≤ 1280 * (5500 * L ^ 5) := by
    calc 1280 * (clyFinalSeedLen n ℓ * LL)
        = clyFinalSeedLen n ℓ * (1280 * LL) := by ring
      _ ≤ (7000000 * ℓ * L ^ 3) * (1280 * LL) := Nat.mul_le_mul_right _ hs
      _ = 7000000 * (ℓ * (1280 * LL)) * L ^ 3 := by ring
      _ ≤ 7000000 * L ^ 2 * L ^ 3 := by gcongr
      _ = 7000000 * L ^ 5 := by ring
      _ ≤ 1280 * (5500 * L ^ 5) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h1280 (by decide)

/-- **Asymptotic seed-length bound (`o(log ^ 5 n)`):** for any output-length sequence `ℓ` eventually
satisfying `1 ≤ ℓ n ≤ clyPolylogMaxOutputLength n`, the binary seed length `clyFinalSeedLen n (ℓ n)`
is `o((Nat.log 2 n) ^ 5)`. -/
theorem clyFinalSeedLen_isLittleO_log_pow_five {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (ℓ n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (5500 / c)
  let N₀ := max (2 ^ 128) (2 ^ (2 ^ max K 7))
  filter_upwards [hℓ, Filter.eventually_ge_atTop N₀] with n ⟨hℓ1, hℓub⟩ hn
  have hn128 : 2 ^ 128 ≤ n := (le_max_left _ _).trans hn
  have hnK : 2 ^ (2 ^ max K 7) ≤ n := (le_max_right _ _).trans hn
  have hL_ge : 2 ^ max K 7 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hnK
  have hLL_ge : max K 7 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by decide) hL_ge
  have hLL_pos : (0 : ℝ) < (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    exact_mod_cast (show 0 < Nat.log 2 (Nat.log 2 n) by omega)
  have hbound : (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) ≤
      5500 * (Nat.log 2 n : ℝ) ^ 5 := by
    exact_mod_cast clyFinalSeedLen_mul_logLog_le hn128 hℓ1 hℓub
  have h5500 : (5500 : ℝ) ≤ c * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    have hK_le : (K : ℝ) ≤ (Nat.log 2 (Nat.log 2 n) : ℝ) := by
      exact_mod_cast (le_max_left K 7).trans hLL_ge
    have h1 : 5500 / c < (Nat.log 2 (Nat.log 2 n) : ℝ) := hK.trans_le hK_le
    linarith [(div_lt_iff₀ hc).mp h1]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hmul : (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) ≤
      (c * (Nat.log 2 n : ℝ) ^ 5) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    calc (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ)
        ≤ 5500 * (Nat.log 2 n : ℝ) ^ 5 := hbound
      _ ≤ (c * (Nat.log 2 (Nat.log 2 n) : ℝ)) * (Nat.log 2 n : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h5500 (by positivity)
      _ = (c * (Nat.log 2 n : ℝ) ^ 5) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hLL_pos

/-! #### Numerical parameter & error lemmas for `clyModerateHashB2` and `clyFinalHashB2` -/

private theorem detector_radius_le {L LL ℓ : ℕ} (hLL : 7 ≤ LL)
    (hℓ : ℓ ≤ L ^ 2 / (1280 * LL)) :
    128 * (48 * ℓ * L ^ 2) ≤ L ^ 4 := by
  have h := (Nat.mul_le_mul_right _ hℓ).trans (Nat.div_mul_le_self (L ^ 2) (1280 * LL))
  have h1 := Nat.mul_le_mul_left ℓ (show 128 * 48 ≤ 1280 * LL by omega)
  nlinarith [Nat.mul_le_mul_right (L ^ 2) (h1.trans h)]

private theorem pow_sixteen_mul_le_two_pow {L : ℕ} (hL : 128 ≤ L) :
    (96 * (L ^ 4) ^ 2) ^ 2 ≤ 2 ^ L := by
  have hmain : ∀ k, 128 ≤ k → 9216 * k ^ 16 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hratio : (m + 1) ^ 16 ≤ 2 * m ^ 16 := by
        have h1 : 128 * (m + 1) ≤ 129 * m := by omega
        have h2 : (128 * (m + 1)) ^ 16 ≤ (129 * m) ^ 16 := Nat.pow_le_pow_left h1 16
        rw [mul_pow, mul_pow] at h2
        have h3 : 129 ^ 16 ≤ 2 * 128 ^ 16 := by decide
        have h4 : 128 ^ 16 * (m + 1) ^ 16 ≤ 128 ^ 16 * (2 * m ^ 16) := by
          calc 128 ^ 16 * (m + 1) ^ 16 ≤ 129 ^ 16 * m ^ 16 := h2
            _ ≤ (2 * 128 ^ 16) * m ^ 16 := Nat.mul_le_mul_right _ h3
            _ = 128 ^ 16 * (2 * m ^ 16) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by decide)
      calc 9216 * (m + 1) ^ 16 ≤ 9216 * (2 * m ^ 16) := Nat.mul_le_mul_left _ hratio
        _ = 2 * (9216 * m ^ 16) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have heq : (96 * (L ^ 4) ^ 2) ^ 2 = 9216 * L ^ 16 := by ring
  rw [heq]
  exact hmain L hL

private theorem pow_four_mul_le_two_pow_half {L : ℕ} (hL : 128 ≤ L) :
    288 * L ^ 4 ≤ 2 ^ (L - (L / 2 + 2)) := by
  have h1 := pow_sixteen_mul_le_two_pow hL
  have hsq : (288 * L ^ 4) ^ 2 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
    apply Nat.pow_le_pow_left
    have hL4 : 3 ≤ L ^ 4 := by
      have : 128 ≤ L ^ 4 := le_trans hL (Nat.le_self_pow (by decide) L)
      omega
    nlinarith
  have h2 : (288 * L ^ 4) ^ 2 * 2 ^ 6 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
    have : 288 ^ 2 * 64 ≤ 96 ^ 2 * 128 ^ 8 := by decide
    have hL8 : 128 ^ 8 ≤ L ^ 8 := Nat.pow_le_pow_left hL 8
    calc (288 * L ^ 4) ^ 2 * 2 ^ 6 = (288 ^ 2 * 64) * L ^ 8 := by ring
      _ ≤ (96 ^ 2 * 128 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ this
      _ ≤ (96 ^ 2 * L ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL8)
      _ = (96 * (L ^ 4) ^ 2) ^ 2 := by ring
  have h3 : (288 * L ^ 4) ^ 2 * 2 ^ 6 ≤ 2 ^ (2 * (L - (L / 2 + 2))) * 2 ^ 6 := by
    refine (h2.trans h1).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4 := Nat.le_of_mul_le_mul_right h3 (by decide : 0 < 2 ^ 6)
  rw [Nat.pow_mul'] at h4
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h4

/-- Total-variation bound per walk step for `vertexFeistelPerm` under the CLY22 moderate-hash
parameters (`≤ 1 / 16`). -/
theorem cly_feistel_step_dist_le {n ℓ p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ : ℓ ≤ clyPolylogMaxOutputLength n) (hnp2 : n < p ^ 2) (hp_ub : p ≤ 2 * Nat.sqrt n) :
    let L := Nat.log 2 n
    let r := clyModerateRadius n ℓ
    (3 * ((3 * r : ℕ) : ℝ)) * p / (2 ^ L : ℝ) +
      2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 1 / 16 := by
  intro L r
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ Nat.log 2 L := by nat_log
  have h2L : 2 ^ L ≤ n := by nat_log
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hr : 128 * r ≤ L ^ 4 := detector_radius_le hLL hℓ
  have hrL4 : r ≤ L ^ 4 := by omega
  have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by nlinarith)
  have htermA : (3 * ((3 * r : ℕ) : ℝ)) * p / (2 ^ L : ℝ) ≤ 1 / 32 := by
    have hsqrt : Nat.sqrt n ≤ 2 ^ (L / 2 + 1) := by
      by_contra h
      push Not at h
      have hsq : 2 ^ (2 * (L / 2 + 1)) < Nat.sqrt n * Nat.sqrt n := by
        rw [Nat.pow_mul', sq]
        exact Nat.mul_lt_mul'' h h
      have hle : n < 2 ^ (2 * (L / 2 + 1)) :=
        hnlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact not_lt_of_ge (Nat.sqrt_le n) (hle.trans hsq)
    have hp2 : p ≤ 2 ^ (L / 2 + 2) := by
      have := hp_ub.trans (Nat.mul_le_mul_left 2 hsqrt)
      simpa [pow_succ'] using this
    have hnat : 32 * (9 * r * p) ≤ 2 ^ L := by
      have h1 : 288 * L ^ 4 ≤ 2 ^ (L - (L / 2 + 2)) := pow_four_mul_le_two_pow_half hL
      calc 32 * (9 * r * p) = 288 * r * p := by ring
        _ ≤ 288 * L ^ 4 * 2 ^ (L / 2 + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 288 hrL4) hp2
        _ ≤ 2 ^ (L - (L / 2 + 2)) * 2 ^ (L / 2 + 2) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hcast : (32 * (9 * r * p) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    cast_linarith
  have htermBC : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 1 / 32 := by
    have hch : (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow r 2
    have hdiv : (r.choose 2 : ℝ) / p ^ 2 ≤ (r.choose 2 : ℝ) / p :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
    have hnat : 96 * r ^ 2 ≤ p := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine le_trans ?_ hnp2.le
      have h1 : (96 * (L ^ 4) ^ 2) ^ 2 ≤ 2 ^ L := pow_sixteen_mul_le_two_pow hL
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left hrL4 2)) 2).trans
        (h1.trans h2L)
    have h3 : 3 * (r : ℝ) ^ 2 / p ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num), one_mul]
      cast_linarith only [hnat]
    have hsum : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 3 * (r : ℝ) ^ 2 / p := by
      have hadd : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p = 3 * (r.choose 2 : ℝ) / p := by
        ring
      have h1 : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤
          3 * (r.choose 2 : ℝ) / p := by linarith
      exact h1.trans (by gcongr)
    exact hsum.trans h3
  linarith

/-- Spectral walk-error tail bound for `clyFeistelWalkSteps`: the `t`-step decay term is at most
`Real.exp (-ℓ / 20480)`. -/
theorem cly_feistel_walk_error_le {n ℓ p : ℕ} (hp2_ub : p ^ 2 ≤ 4 * n) :
    (1 - (1 : ℝ) / 16384) ^ clyFeistelWalkSteps n ℓ *
        Real.sqrt ((p ^ 2 : ℝ) ^ clyModerateRadius n ℓ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  let L := Nat.log 2 n
  let r := clyModerateRadius n ℓ
  let t := clyFeistelWalkSteps n ℓ
  change (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤ Real.exp (-(ℓ : ℝ) / 20480)
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hp2_lt : p ^ 2 ≤ 2 ^ (L + 3) := by
    have : 4 * n ≤ 4 * 2 ^ (L + 1) := Nat.mul_le_mul_left 4 hnlt.le
    calc p ^ 2 ≤ 4 * n := hp2_ub
      _ ≤ 4 * 2 ^ (L + 1) := this
      _ = 2 ^ (L + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
  have hsqrt : Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤ Real.exp (((L + 3) * r : ℝ) / 2) := by
    have h1 : (p ^ 2 : ℝ) ^ r ≤ (2 : ℝ) ^ ((L + 3) * r) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp2_lt) r
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2 : ℝ) ^ ((L + 3) * r) ≤ Real.exp (((L + 3) * r : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ ((L + 3) * r) ≤ (Real.exp 1) ^ ((L + 3) * r) :=
            pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (((L + 3) * r : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    have h4 : Real.sqrt (Real.exp (((L + 3) * r : ℕ) : ℝ)) =
        Real.exp (((L + 3) * r : ℝ) / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    exact (Real.sqrt_le_sqrt (h1.trans h3)).trans_eq h4
  have hpow : (1 - (1 : ℝ) / 16384) ^ t ≤ Real.exp (-(t : ℝ) / 16384) := by
    have h1 : 1 - (1 : ℝ) / 16384 ≤ Real.exp (-(1 : ℝ) / 16384) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 16384)]
    calc (1 - (1 : ℝ) / 16384) ^ t ≤ (Real.exp (-(1 : ℝ) / 16384)) ^ t :=
          pow_le_pow_left₀ (by norm_num) h1 t
      _ = Real.exp (-(t : ℝ) / 16384) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  calc (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r)
      ≤ Real.exp (-(t : ℝ) / 16384) * Real.exp (((L + 3) * r : ℝ) / 2) :=
        mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-(t : ℝ) / 16384 + ((L + 3) * r : ℝ) / 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
        apply Real.exp_le_exp.mpr
        have ht_eq : (t : ℝ) = 8192 * ((L : ℝ) + 3) * r + ℓ + 1 := by
          dsimp only [t, clyFeistelWalkSteps, L, r]; push_cast; ring
        rw [ht_eq]
        have : (0 : ℝ) ≤ ℓ := by positivity
        linarith

private theorem cly_kwise_error_le {n ℓ q : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) (hq_ub : q ≤ 2 * n) :
    2 * ((1 : ℝ) / 2) ^ (ℓ + 1) +
      (2 * (ℓ + 1) : ℝ) * q / (2 ^ clyKwiseChunkWidth n ℓ : ℝ) ≤
      2 * Real.exp (-(ℓ : ℝ) / 20480) := by
  let L := Nat.log 2 n
  have hL : 128 ≤ L := by nat_log
  have hℓL2 : ℓ ≤ L ^ 2 := hℓ_ub.trans (Nat.div_le_self _ _)
  have h2n : 2 * n ≤ 2 ^ (L + 2) := by nat_log
  have hfirst : 2 * ((1 : ℝ) / 2) ^ (ℓ + 1) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    rw [pow_succ', ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      one_div, inv_pow, neg_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
  have hsecond : (2 * (ℓ + 1) : ℝ) * q / (2 ^ clyKwiseChunkWidth n ℓ : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
    have hcoeff : 2 * (ℓ + 1) ≤ 2 ^ L := by
      have h1 : 4 * L ^ 2 ≤ 2 ^ L := by
        have h16 := pow_sixteen_mul_le_two_pow hL
        have hL2 : L ^ 2 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
          have : L ^ 2 ≤ L ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
          have heq : (96 * (L ^ 4) ^ 2) ^ 2 = 9216 * L ^ 16 := by ring
          omega
        have : 4 * L ^ 2 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
          have : L ^ 2 ≤ L ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
          have heq : (96 * (L ^ 4) ^ 2) ^ 2 = 9216 * L ^ 16 := by ring
          omega
        exact this.trans h16
      nlinarith
    have hprod : 2 * (ℓ + 1) * q ≤ 2 ^ (2 * L + 2) := by
      calc 2 * (ℓ + 1) * q ≤ 2 ^ L * (2 * n) := Nat.mul_le_mul hcoeff hq_ub
        _ ≤ 2 ^ L * 2 ^ (L + 2) := Nat.mul_le_mul_left _ h2n
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hdiv : (2 * (ℓ + 1) : ℝ) * q / (2 ^ (2 * L + ℓ + 4) : ℝ) ≤ ((2 : ℝ) ^ ℓ)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hcast : (2 * (ℓ + 1) : ℝ) * q ≤ (2 : ℝ) ^ (2 * L + 2) := by exact_mod_cast hprod
      have hpow : (2 : ℝ) ^ (2 * L + 2) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * L + ℓ + 4) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hpow
    have hinv : ((2 : ℝ) ^ ℓ)⁻¹ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
    exact hdiv.trans hinv
  linarith

private theorem cly_moderate_params {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ) :
    let m := clyModerateWidth n
    let d := clyModerateDegree n
    let g := clyModerateGirth n
    let p := Cslib.bertrandPrime (Nat.sqrt n)
    let q := Cslib.bertrandPrime n
    0 < m ∧ m + m ≤ n ∧ 3 ≤ g ∧
      p.Prime ∧ n < p ^ 2 ∧ p ^ 2 ≤ 4 * n ∧ p ≤ 2 * Nat.sqrt n ∧
      q.Prime ∧ n < q ∧ q ≤ 2 * n ∧
      m ≤ q ∧ 12 * (ℓ + 1) * n ≤ m * clyModerateRadius n ℓ ∧
      p ^ 2 ≤ d * m / 2 ∧ (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
  intro m d g p q
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hpos : 0 < n := by positivity
  have hL4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hlo : m * L ^ 2 ≤ n := Nat.div_mul_le_self n _
  have hhi : n < m * L ^ 2 + L ^ 2 := Nat.lt_div_mul_add (by positivity)
  have hn2 : n ≤ 2 * (m * L ^ 2) := by nlinarith
  have hmb : m + m ≤ n := by nlinarith [Nat.mul_le_mul_left m (show 2 ≤ L ^ 2 by nlinarith)]
  obtain ⟨hp_prime, hsqrt_lt, hp_ub⟩ := Cslib.bertrandPrime_spec (Nat.sqrt_pos.mpr hpos).ne'
  obtain ⟨hq_prime, hn_lt_q, hq_ub⟩ := Cslib.bertrandPrime_spec hpos.ne'
  have hnp2 : n < p ^ 2 :=
    (Nat.lt_succ_sqrt n).trans_le (by simpa only [sq] using Nat.mul_le_mul hsqrt_lt hsqrt_lt)
  have hp2_ub : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
    have := Nat.sqrt_le n; nlinarith)
  have hbr : 12 * (ℓ + 1) * n ≤ m * clyModerateRadius n ℓ := by
    change 12 * (ℓ + 1) * n ≤ m * (48 * ℓ * L ^ 2)
    have := Nat.mul_le_mul (show 12 * (ℓ + 1) ≤ 24 * ℓ by omega) hn2
    nlinarith only [this]
  have hEdm : p ^ 2 ≤ d * m / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    change p ^ 2 * 2 ≤ (8 * L ^ 2 + 8) * m
    nlinarith
  have hball : (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
    apply sharp_ball_bound hn
    · change 2 * (8 * L ^ 2 + 8) + 1 ≤ 32 * L ^ 2; nlinarith
    · exact Nat.add_le_add_right
        (Nat.div_le_div_left (by omega : 8 * LL ≤ 16 * LL) (by omega : 0 < 8 * LL)) 1
  exact ⟨hm_pos, hmb, Nat.le_add_left 3 _, hp_prime, hnp2, hp2_ub, hp_ub,
    hq_prime, hn_lt_q, hq_ub, (Nat.div_le_self n _).trans hn_lt_q.le, hbr, hEdm, hball⟩

private theorem clyModerate_small_prob_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    let m := clyModerateWidth n
    let d := clyModerateDegree n
    let g := clyModerateGirth n
    let p := Cslib.bertrandPrime (Nat.sqrt n)
    let r := clyModerateRadius n ℓ
    let L := Nat.log 2 n
    let t := clyFeistelWalkSteps n ℓ
    have hP := cly_moderate_params hn hℓ1
    have : NeZero p := ⟨hP.2.2.2.1.pos.ne'⟩
    ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString (clyFeistelSeedLen n ℓ) |
          IsEulerianEdgeSet (greedyHighGirthEdgeMap m d g (p ^ 2) hP.1)
            (S.image fun i => (finSqEquiv p).symm (feistelWalkPerm p (3 * r) L t u
              (finSqEquiv p (Fin.castLE hP.2.2.2.2.1.le i))))} : ℝ) /
        Fintype.card (BitString (clyFeistelSeedLen n ℓ)) ≤
      (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) := by
  intro m d g p r L t hP _ S hSne hSr
  obtain ⟨hm_pos, _, hg3, hp_prime, hnp2, hp2_ub, hp_ub, _, _, _, _, _, hEdm, hball⟩ := hP
  have : Fact p.Prime := ⟨hp_prime⟩
  have hG := greedyHighGirthEdges_spec hm_pos hg3 hball hEdm
  have hδ := cly_feistel_step_dist_le hn hℓ_ub hnp2 hp_ub
  have hwalk := feistelWalkPerm_eulerian_prob_le (p := p) (r_bound := r) (rPoly := 3 * r)
    (chunk := L) (t := t) (finSqEquiv p) hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2
    (hSne.map (f := Fin.castLEEmb hnp2.le)) (by rwa [card_map]) le_rfl hδ
  simp only [Finset.map_eq_image, Finset.image_image, Fin.coe_castLEEmb, Function.comp_def] at hwalk
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ Nat.log 2 L := by nat_log
  have hmul : ℓ * (1280 * Nat.log 2 L) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
  obtain ⟨hle, hexp⟩ := detector_girth_bounds (by omega : 2 ≤ L)
    (by omega : 0 < 16 * Nat.log 2 L) ((Nat.mul_le_mul_left ℓ (by omega)).trans hmul)
  have ht1 : 1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
    refine detector_error_le hn hle hexp ?_
    have hr4 : 128 * r ≤ L ^ 4 := detector_radius_le hLL hℓ_ub
    have h4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
    have h2r : 2 * r ≤ n := by nlinarith
    change n < p ^ 2 at hnp2
    omega
  have ht2 : (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := cly_feistel_walk_error_le (ℓ := ℓ) hp2_ub
  exact hwalk.trans
    ((add_le_add ht1 ht2).trans_eq (show _ = 2 * Real.exp (-(ℓ : ℝ) / 20480) by ring))

private theorem clyModerate_large_prob_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ∀ z : BitString n, clyModerateRadius n ℓ < weight z →
      (#{w : BitString (clyKwiseSeedLen n ℓ) | ∀ j : Fin (clyModerateWidth n),
          z (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
            (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega) w j) =
            false} : ℝ) /
        Fintype.card (BitString (clyKwiseSeedLen n ℓ)) ≤
      (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) := by
  intro z hz
  obtain ⟨_, _, _, _, _, _, _, hq_prime, hn_lt_q, hq_ub, hmq, hbr, _, _⟩ :=
    cly_moderate_params hn hℓ1
  have : Fact (Cslib.bertrandPrime n).Prime := ⟨hq_prime⟩
  have hkw := kwiseBitsCoord_miss_prob_le (n := n) (b := clyModerateWidth n)
    (q := Cslib.bertrandPrime n) (m_ind := ℓ + 1) (chunk := clyKwiseChunkWidth n ℓ)
    (r := clyModerateRadius n ℓ) (by omega) hmq hn_lt_q.le hq_ub hz.le hbr
  push_cast at hkw
  exact hkw.trans (cly_kwise_error_le hn hℓ1 hℓ_ub hq_ub)

/-- **Explicit binary-seeded moderate-shrinkage `B₂` hash family:** combines
`greedyHighGirthEdges`, `feistelWalkPerm`, and `kwiseBitsCoord` into an `ExplicitHashB2` family of
size `2 * n`, output length `2 * (n / L ^ 2)`, binary seed length `clyModerateSeedLen n ℓ`, and
collision probability at most `2 * Real.exp (-ℓ / 20480)`. -/
noncomputable def clyModerateHashB2 (n ℓ : ℕ) (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ExplicitHashB2 n (clyModerateWidth n + clyModerateWidth n) (clyModerateSeedLen n ℓ) (2 * n)
      ⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ :=
  match cly_moderate_params hn hℓ1 with
  | ⟨hm_pos, _, hg3, hp_prime, hnp2, _, _, _, _, _, _, _, hEdm, hball⟩ =>
    let _ : NeZero (Cslib.bertrandPrime (Nat.sqrt n)) := ⟨hp_prime.pos.ne'⟩
    let hG := greedyHighGirthEdges_spec hm_pos hg3 hball hEdm
    let e := finSqEquiv (Cslib.bertrandPrime (Nat.sqrt n))
    explicitIncidenceHashB2 (r := clyModerateRadius n ℓ) (by omega)
      (greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n) (clyModerateGirth n)
        (Cslib.bertrandPrime (Nat.sqrt n) ^ 2) hm_pos)
      hG.2.2.2.2.2
      (fun s i => e.symm (feistelWalkPerm (Cslib.bertrandPrime (Nat.sqrt n))
        (3 * clyModerateRadius n ℓ) (Nat.log 2 n) (clyFeistelWalkSteps n ℓ) s
        (e (Fin.castLE hnp2.le i))))
      (fun s => e.symm.injective.comp ((feistelWalkPerm _ _ _ _ s).injective.comp
        (e.injective.comp (Fin.castLE_injective hnp2.le))))
      (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
        (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega))
      ⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩
      (clyModerate_small_prob_le hn hℓ1 hℓ_ub)
      (clyModerate_large_prob_le hn hℓ1 hℓ_ub)

private theorem clyFinal_err_le (ℓ : ℕ) :
    (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) +
        ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩ ≤
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ := by
  apply NNReal.coe_le_coe.mp
  change 2 * Real.exp (-(ℓ : ℝ) / 20480) + (1 - (1 : ℝ) / 20480) ^ ℓ ≤
    3 * Real.exp (-(ℓ : ℝ) / 20480)
  linarith [expanderWalk_error_le ℓ]

/-- **Explicit CLY22 Construction 5 / Theorem 3.9 `B₂` hash family:**
composes `clyModerateHashB2` with `explicitExpanderWalkHashB2`, achieving concrete binary seed type
`BitString (clyFinalSeedLen n ℓ)` with `clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * L ^ 3 = o(L ^ 5)`,
`B₂` circuit size `≤ 2 * n + 2 * (n / L ^ 2) * ℓ + 1`, and collision probability
`≤ 3 * Real.exp (-ℓ / 20480)`. -/
noncomputable def clyFinalHashB2 (n ℓ : ℕ) (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ExplicitHashB2 n ℓ (clyFinalSeedLen n ℓ)
      (2 * n + 2 * clyModerateWidth n * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ :=
  ((explicitExpanderWalkHashB2 (clyModerateWidth n + clyModerateWidth n) ℓ hℓ1).comp
    (clyModerateHashB2 n ℓ hn hℓ1 hℓ_ub)).weaken
    (by rw [← two_mul (clyModerateWidth n), ← Nat.add_assoc])
    (clyFinal_err_le ℓ)

/-! #### Uniform executable evaluators & `ComputableInPolyTime` certificates -/

/-- Executable evaluator for `clyModerateHashB2`: computes `greedyHighGirthEdges`, maps each input
index via `feistelWalkPermEval`, computes the `m` incidence parities, and appends the `m`
`k`-wise sampled coordinates. -/
@[expose] def clyModerateHashEval (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  let L := Nat.log 2 n
  let m := clyModerateWidth n
  let d := clyModerateDegree n
  let g := clyModerateGirth n
  let p := Cslib.bertrandPrime (Nat.sqrt n)
  let q := Cslib.bertrandPrime n
  let rPoly := 3 * clyModerateRadius n ℓ
  let t := clyFeistelWalkSteps n ℓ
  let sF := clyFeistelSeedLen n ℓ
  let seedF := seed.take sF
  let seedK := seed.drop sF
  let edges := greedyHighGirthEdges m d g (p ^ 2)
  let pMax := max p 1
  let mMax := max m 1
  let mappedEdges : List (ℕ × ℕ) := (List.range n).map fun i =>
    let uv := feistelWalkPermEval p rPoly L t seedF (i / pMax, i % pMax)
    edges.getD (uv.1 * p + uv.2) (0, 0)
  let out1 : List Bool := (List.range m).map fun v =>
    (List.range n).foldl (fun acc i =>
      let e := mappedEdges.getD i (0, 0)
      let inc := (e.1 % mMax == v) || (e.2 % mMax == v)
      xor acc (inc && x.getD i false)) false
  let coeffs := extractKwiseCoeffs (2 * (ℓ + 1)) (clyKwiseChunkWidth n ℓ) seedK
  let out2 : List Bool := (List.range m).map fun j =>
    x.getD ((Polynomial.evalCoeffListMod q j coeffs) % max n 1) false
  out1 ++ out2

/-- Executable evaluator for the full CLY22 Theorem 3.9 hash family `clyFinalHashB2`. -/
@[expose] def clyFinalHashEval (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  let sMod := clyModerateSeedLen n ℓ
  let mid := clyModerateHashEval n ℓ (seed.take sMod) x
  expwHashEval (clyModerateWidth n + clyModerateWidth n) ℓ (seed.drop sMod) mid

/-- Output length of `clyModerateHashEval` is `2 * clyModerateWidth n`. -/
@[simp, scoped grind =]
theorem length_clyModerateHashEval (n ℓ : ℕ) (seed x : List Bool) :
    (clyModerateHashEval n ℓ seed x).length = clyModerateWidth n + clyModerateWidth n := by
  simp [clyModerateHashEval]

/-- Output length of `clyFinalHashEval` is `ℓ`. -/
@[simp, scoped grind =]
theorem length_clyFinalHashEval (n ℓ : ℕ) (seed x : List Bool) :
    (clyFinalHashEval n ℓ seed x).length = ℓ := by
  simp [clyFinalHashEval, length_expwHashEval]

/-- Folding `xor` over `List.range n` with predicate `P` agrees with `parityOn`. -/
theorem foldl_xor_range_eq_parityOn {n : ℕ} (P : Fin n → Bool) (x : BitString n) :
    (List.range n).foldl (fun acc i => xor acc (if h : i < n then P ⟨i, h⟩ && x ⟨i, h⟩ else false))
      false = parityOn (Finset.univ.filter fun i : Fin n => P i = true) x := by
  have haux (k : ℕ) (hk : k ≤ n) :
      (List.range k).foldl
        (fun acc i => xor acc (if h : i < n then P ⟨i, h⟩ && x ⟨i, h⟩ else false)) false =
        decide (Odd (Finset.univ.filter fun i : Fin n =>
          i.val < k ∧ P i = true ∧ x i = true).card) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), dite_eq_left hk']
      have hsplit :
          (Finset.univ.filter fun i : Fin n => i.val < k + 1 ∧ P i = true ∧ x i = true) =
            (Finset.univ.filter fun i : Fin n => i.val < k ∧ P i = true ∧ x i = true) ∪
              (if P ⟨k, hk'⟩ = true ∧ x ⟨k, hk'⟩ = true then {⟨k, hk'⟩} else ∅) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_union]
        by_cases h : i.val = k
        · have hi : i = ⟨k, hk'⟩ := Fin.ext h
          subst hi
          split_ifs with hp <;> simp [hp]
        · split_ifs with hp <;> simp [Fin.ext_iff, h] <;> omega
      rw [hsplit]
      by_cases hp : P ⟨k, hk'⟩ = true ∧ x ⟨k, hk'⟩ = true
      · simp only [hp, and_self, ↓reduceIte]
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin n => i.val < k ∧ P i = true ∧ x i = true)
            {⟨k, hk'⟩} := by
          rw [disjoint_singleton_right]
          simp
        rw [card_union_of_disjoint hdisj, card_singleton]
        simp only [Bool.and_self, Bool.xor_true, Nat.odd_add_one,
          ← Nat.not_even_iff_odd, decide_not, Bool.not_not]
      · simp only [hp, ↓reduceIte, union_empty]
        have hbf : (P ⟨k, hk'⟩ && x ⟨k, hk'⟩) = false := by
          cases h1 : P ⟨k, hk'⟩ <;> cases h2 : x ⟨k, hk'⟩ <;> simp_all
        rw [hbf, Bool.xor_false]
  rw [haux n le_rfl]
  simp only [parityOn, Nat.odd_iff]
  exact congrArg (fun S : Finset (Fin n) => decide (S.card % 2 = 1)) (by ext i; simp)

private theorem take_ofFn_bitStringAddEquiv {s₁ s₂ : ℕ} (s : BitString (s₁ + s₂)) :
    (List.ofFn s).take s₁ = List.ofFn (bitStringAddEquiv s₁ s₂ s).1 := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [List.getElem_take, bitStringAddEquiv]

private theorem drop_ofFn_bitStringAddEquiv {s₁ s₂ : ℕ} (s : BitString (s₁ + s₂)) :
    (List.ofFn s).drop s₁ = List.ofFn (bitStringAddEquiv s₁ s₂ s).2 := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [List.getElem_drop, bitStringAddEquiv]

/-- Pointwise agreement for the incidence-parity half of `clyModerateHashEval`. -/
theorem clyModerateOut1_getElem_eq {n m d g p r L t : ℕ} (hm_pos : 0 < m)
    [NeZero p] (hnp2 : n < p ^ 2)
    (s1 : BitString (feistelWalkSeedLen (3 * r) L t)) (x : BitString n) (v : Fin m) :
    let mappedEdges : List (ℕ × ℕ) := (List.range n).map fun i =>
      let uv := feistelWalkPermEval p (3 * r) L t (List.ofFn s1) (i / max p 1, i % max p 1)
      (greedyHighGirthEdges m d g (p ^ 2)).getD (uv.1 * p + uv.2) (0, 0)
    (List.range n).foldl (fun acc i =>
      let e := mappedEdges.getD i (0, 0)
      xor acc (((e.1 % max m 1 == v.val) || (e.2 % max m 1 == v.val)) &&
        (List.ofFn x).getD i false)) false =
      parityOn (Finset.univ.filter fun i : Fin n =>
        v ∈ greedyHighGirthEdgeMap m d g (p ^ 2) hm_pos
          ((finSqEquiv p).symm (feistelWalkPerm p (3 * r) L t s1
            (finSqEquiv p (Fin.castLE hnp2.le i))))) x := by
  intro mappedEdges
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let edgeMap := greedyHighGirthEdgeMap m d g (p ^ 2) hm_pos
  let label : Fin n → Fin (p ^ 2) := fun i =>
    (finSqEquiv p).symm (feistelWalkPerm p (3 * r) L t s1 (finSqEquiv p (Fin.castLE hnp2.le i)))
  let P : Fin n → Bool := fun i => decide (v ∈ edgeMap (label i))
  have hstep_eq (i : ℕ) (hi : i < n) :
      let e := mappedEdges.getD i (0, 0)
      (((e.1 % max m 1 == v.val) || (e.2 % max m 1 == v.val)) && (List.ofFn x).getD i false) =
        (P ⟨i, hi⟩ && x ⟨i, hi⟩) := by
    have hxget : (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
        Option.getD_some, List.getElem_ofFn]
    have heget : mappedEdges.getD i (0, 0) =
        (greedyHighGirthEdges m d g (p ^ 2)).getD (label ⟨i, hi⟩).val (0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mappedEdges, hi]),
        Option.getD_some]
      simp only [mappedEdges, List.getElem_map, List.getElem_range]
      have hmaxp : max p 1 = p := Nat.max_eq_left hp_pos
      rw [hmaxp]
      have hcast := feistelWalkPermEval_cast_eq (p := p) (3 * r) L t s1 (i / p, i % p)
      have hlt := feistelWalkPermEval_lt p (3 * r) L t (List.ofFn s1) (i / p, i % p)
      rw [hmaxp] at hlt
      congr 1
      dsimp only [label, finSqEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      simp only [Fin.val_castLE]
      have hpair :
          feistelWalkPerm p (3 * r) L t s1 ((i / p : ZMod p), (i % p : ZMod p)) =
            (((feistelWalkPermEval p (3 * r) L t (List.ofFn s1) (i / p, i % p)).1 : ZMod p),
             ((feistelWalkPermEval p (3 * r) L t (List.ofFn s1) (i / p, i % p)).2 : ZMod p)) :=
        hcast.symm
      rw [hpair, ZMod.val_natCast_of_lt hlt.1, ZMod.val_natCast_of_lt hlt.2]
    dsimp only
    rw [hxget, heget, Nat.max_eq_left hm_pos]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [P, edgeMap, greedyHighGirthEdgeMap, Sym2.mem_iff, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, Fin.ext_iff]
    tauto
  have hgen (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ acc : Bool,
      l.foldl (fun acc i =>
        let e := mappedEdges.getD i (0, 0)
        xor acc (((e.1 % max m 1 == v.val) || (e.2 % max m 1 == v.val)) &&
          (List.ofFn x).getD i false)) acc =
      l.foldl (fun acc i =>
        xor acc (if h : i < n then P ⟨i, h⟩ && x ⟨i, h⟩ else false)) acc := by
    induction l with
    | nil => intro _; rfl
    | cons i is ih =>
      intro acc
      have hi : i < n := hl i List.mem_cons_self
      simp only [List.foldl_cons, dite_eq_left hi]
      rw [hstep_eq i hi]
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
  rw [hgen (List.range n) (fun _ h => List.mem_range.mp h) false, foldl_xor_range_eq_parityOn]
  exact congrArg (fun S => parityOn S x) (by ext i; simp [P, edgeMap, label])

/-- Pointwise agreement: `clyModerateHashEval` agrees with `(clyModerateHashB2 ...).circuit s`. -/
theorem ofList_clyModerateHashEval_eq_eval {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (s : BitString (clyModerateSeedLen n ℓ)) (x : BitString n) :
    clyModerateHashEval n ℓ (List.ofFn s) (List.ofFn x) =
      List.ofFn (((clyModerateHashB2 n ℓ hn hℓ1 hℓ_ub).circuit s).eval fullInterpretation x) := by
  let m := clyModerateWidth n
  let d := clyModerateDegree n
  let g := clyModerateGirth n
  let p := Cslib.bertrandPrime (Nat.sqrt n)
  let q := Cslib.bertrandPrime n
  let r := clyModerateRadius n ℓ
  let L := Nat.log 2 n
  let t := clyFeistelWalkSteps n ℓ
  let sF := clyFeistelSeedLen n ℓ
  let sK := clyKwiseSeedLen n ℓ
  let s' : BitString (sF + sK) := s
  let s1 : BitString sF := (bitStringAddEquiv sF sK s').1
  let s2 : BitString sK := (bitStringAddEquiv sF sK s').2
  obtain ⟨hm_pos, _, _, hp_prime, hnp2, _, _, hq_prime, _, _, _, _, _, _⟩ :=
    cly_moderate_params hn hℓ1
  have hp_pos : 0 < p := hp_prime.pos
  have hq_pos : 0 < q := hq_prime.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have : NeZero q := ⟨hq_pos.ne'⟩
  have htake : (List.ofFn s).take sF = List.ofFn s1 := take_ofFn_bitStringAddEquiv s'
  have hdrop : (List.ofFn s).drop sF = List.ofFn s2 := drop_ofFn_bitStringAddEquiv s'
  have heval :
      ((clyModerateHashB2 n ℓ hn hℓ1 hℓ_ub).circuit s).eval fullInterpretation x =
        Fin.append
          (fun v : Fin m =>
            parityOn (Finset.univ.filter fun i : Fin n =>
              v ∈ greedyHighGirthEdgeMap m d g (p ^ 2) hm_pos
                ((finSqEquiv p).symm (feistelWalkPerm p (3 * r) L t
                  s1 (finSqEquiv p (Fin.castLE hnp2.le i))))) x)
          (fun j : Fin m =>
            x (kwiseBitsCoord (n := n) (b := m) (k := 2 * (ℓ + 1))
              (chunk := clyKwiseChunkWidth n ℓ) q (by omega) s2 j)) := by
    unfold clyModerateHashB2 explicitIncidenceHashB2
    dsimp only
    rw [eval_b2CircuitAppendCoords]
    congr 1
    exact (incidenceDetCircuit _ _ _ _).prop.1 x
  rw [heval, List.ofFn_fin_append]
  unfold clyModerateHashEval
  dsimp only
  rw [htake, hdrop]
  congr 1
  · apply List.ext_getElem (by simp [m])
    intro v hv₁ hv₂
    simp only [List.length_map, List.length_range] at hv₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact clyModerateOut1_getElem_eq hm_pos hnp2 s1 x ⟨v, hv₁⟩
  · apply List.ext_getElem (by simp [m])
    intro j hj₁ hj₂
    simp only [List.length_map, List.length_range] at hj₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hcoord :
        Polynomial.evalCoeffListMod q j
            (extractKwiseCoeffs (2 * (ℓ + 1)) (clyKwiseChunkWidth n ℓ) (List.ofFn s2)) %
          max n 1 =
          (kwiseBitsCoord (n := n) (b := m) (k := 2 * (ℓ + 1))
            (chunk := clyKwiseChunkWidth n ℓ) q (by omega) s2 ⟨j, hj₁⟩).val :=
      kwiseBitsCoordEval_eq (n := n) (b := m) (q := q) (k := 2 * (ℓ + 1))
        (chunk := clyKwiseChunkWidth n ℓ) (by omega) s2 ⟨j, hj₁⟩
    change (List.ofFn x).getD
        (Polynomial.evalCoeffListMod q j
          (extractKwiseCoeffs (2 * (ℓ + 1)) (clyKwiseChunkWidth n ℓ) (List.ofFn s2)) %
          max n 1) false = _
    rw [hcoord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_ofFn]

/-- Pointwise agreement: `clyFinalHashEval` agrees with `(clyFinalHashB2 ...).circuit s`. -/
theorem ofList_clyFinalHashEval_eq_eval {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (s : BitString (clyFinalSeedLen n ℓ)) (x : BitString n) :
    clyFinalHashEval n ℓ (List.ofFn s) (List.ofFn x) =
      List.ofFn (((clyFinalHashB2 n ℓ hn hℓ1 hℓ_ub).circuit s).eval fullInterpretation x) := by
  let sM := clyModerateSeedLen n ℓ
  let sE := expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ
  have htake : (List.ofFn s).take sM = List.ofFn (bitStringAddEquiv sM sE s).1 :=
    take_ofFn_bitStringAddEquiv s
  have hdrop : (List.ofFn s).drop sM = List.ofFn (bitStringAddEquiv sM sE s).2 :=
    drop_ofFn_bitStringAddEquiv s
  have hofList (l : List Bool) (hl : l.length = ℓ) : List.ofFn (ofList ℓ l) = l := by
    apply List.ext_getElem (by simp [hl])
    intro i hi₁ hi₂
    simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  unfold clyFinalHashEval
  dsimp only
  rw [htake, hdrop, ofList_clyModerateHashEval_eq_eval hn hℓ1 hℓ_ub]
  rw [← hofList _ (length_expwHashEval _ _ _ _), ofList_expwHashEval_eq_eval hℓ1]
  simp only [clyFinalHashB2, ExplicitHashB2.weaken, ExplicitHashB2.comp, Circuit.eval_comp]
  rfl

section FinalHashPolyTime

open ComputableInPolyTime

/-- Unary integer square root is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_unary_sqrt :
    ComputableInPolyTime Nat.sqrt encUnary encUnary := by
  have h : ComputableInPolyTime Nat.sqrt encUnary encNat := binary_sqrt.comp (by polytime)
  exact binary_to_unary_bounded h (by polytime) Nat.sqrt_le_self

/-- `clyModerateWidth` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateWidth :
    ComputableInPolyTime clyModerateWidth encUnary encUnary := by
  polytime [clyModerateWidth]

/-- `clyModerateDegree` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateDegree :
    ComputableInPolyTime clyModerateDegree encUnary encUnary := by
  polytime [clyModerateDegree]

/-- `clyModerateGirth` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateGirth :
    ComputableInPolyTime clyModerateGirth encUnary encUnary := by
  polytime [clyModerateGirth]

/-- `clyModerateRadius` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateRadius :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyModerateRadius p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyModerateRadius]

/-- `clyFeistelWalkSteps` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFeistelWalkSteps :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyFeistelWalkSteps p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyFeistelWalkSteps]

/-- `clyFeistelSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFeistelSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyFeistelSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyFeistelSeedLen, feistelWalkSeedLen, feistelWalkVertexWidth]

/-- `clyKwiseChunkWidth` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyKwiseChunkWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyKwiseChunkWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyKwiseChunkWidth]

/-- `clyKwiseSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyKwiseSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyKwiseSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyKwiseSeedLen]

/-- `clyModerateSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyModerateSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyModerateSeedLen]

/-- `extractKwiseCoeffs` is computable in polynomial time on unary `(k, chunk)` and bit-list `seed`.
-/
@[fun_prop]
theorem computableInPolyTime_extractKwiseCoeffs :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => extractKwiseCoeffs q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encBits) (encList encNat) := by
  let EIn := encProd (encProd encUnary encUnary) encBits
  have hlsb : ComputableInPolyTime lsbValue encBits encNat := by
    have : lsbValue = fun w => binaryValue w.reverse := funext lsbValue_eq_binaryValue_reverse
    rw [this]
    polytime
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        lsbValue ((p.1.2.drop (p.2 * p.1.1.2)).take p.1.1.2))
      (encProd EIn encUnary) encNat :=
    hlsb.comp (bitsTakeWithInput (bitsDropWithInput (by polytime) (by polytime)) (by polytime))
  unfold extractKwiseCoeffs
  exact mapWith (encP := EIn) (encA := encUnary) (encB := encNat) hstep id'
    (range.comp (by polytime))

/-- Computing the Feistel-permuted edge list in `clyModerateHashEval` is polynomial-time. -/
theorem computableInPolyTime_clyModerateMappedEdges :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        let n := q.1.1
        let ℓ := q.1.2
        let L := Nat.log 2 n
        let m := clyModerateWidth n
        let d := clyModerateDegree n
        let g := clyModerateGirth n
        let p := Cslib.bertrandPrime (Nat.sqrt n)
        let rPoly := 3 * clyModerateRadius n ℓ
        let t := clyFeistelWalkSteps n ℓ
        let seedF := q.2.1.take (clyFeistelSeedLen n ℓ)
        let edges := greedyHighGirthEdges m d g (p ^ 2)
        let pMax := max p 1
        (List.range n).map fun i =>
          let uv := feistelWalkPermEval p rPoly L t seedF (i / pMax, i % pMax)
          edges.getD (uv.1 * p + uv.2) (0, 0))
      encExplicitHashInput
      (encList (encProd encUnary encUnary)) := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  let EEdge := encProd encUnary encUnary
  let EPar := encProd
    (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits)
    (encList EEdge)
  let parFn1 : (ℕ × ℕ) × (List Bool × List Bool) →
      (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) := fun q =>
    (((Cslib.bertrandPrime (Nat.sqrt q.1.1), 3 * clyModerateRadius q.1.1 q.1.2),
      (Nat.log 2 q.1.1, clyFeistelWalkSteps q.1.1 q.1.2)),
     q.2.1.take (clyFeistelSeedLen q.1.1 q.1.2))
  have hpar1 : ComputableInPolyTime parFn1 EIn
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits) := by
    polytime [parFn1]
  have hG : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        greedyHighGirthEdges (clyModerateWidth q.1.1) (clyModerateDegree q.1.1)
          (clyModerateGirth q.1.1) (Cslib.bertrandPrime (Nat.sqrt q.1.1) ^ 2))
      EIn (encList EEdge) :=
    computableInPolyTime_greedyHighGirthEdges.comp (by
      polytime : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          ((clyModerateWidth q.1.1, clyModerateDegree q.1.1),
           (clyModerateGirth q.1.1, Cslib.bertrandPrime (Nat.sqrt q.1.1) ^ 2)))
        EIn (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)))
  have hpar : ComputableInPolyTime (fun q => (parFn1 q,
      greedyHighGirthEdges (clyModerateWidth q.1.1) (clyModerateDegree q.1.1)
        (clyModerateGirth q.1.1) (Cslib.bertrandPrime (Nat.sqrt q.1.1) ^ 2))) EIn EPar :=
    hpar1.prod hG
  have hstep : ComputableInPolyTime
      (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List (ℕ × ℕ)) × ℕ) =>
        let p := s.1.1.1.1.1
        let uv := feistelWalkPermEval p s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.1.2
          (s.2 / max p 1, s.2 % max p 1)
        s.1.2.getD (uv.1 * p + uv.2) (0, 0))
      (encProd EPar encUnary) EEdge := by
    let ES := encProd EPar encUnary
    have hpMaxS : ComputableInPolyTime
        (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List (ℕ × ℕ)) × ℕ) => max s.1.1.1.1.1 1)
        ES encUnary := by polytime
    have hxy : ComputableInPolyTime
        (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List (ℕ × ℕ)) × ℕ) =>
          (s.2 / max s.1.1.1.1.1 1, s.2 % max s.1.1.1.1.1 1))
        ES (encProd encNat encNat) :=
      (unary_to_binary.comp (by polytime)).prod (unary_to_binary.comp (by polytime))
    have huv := computableInPolyTime_feistelWalkPermEval.comp ((by polytime : ComputableInPolyTime
      (fun s : (((((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List (ℕ × ℕ)) × ℕ) => s.1.1) ES _).prod hxy)
    have huU := binary_to_unary_bounded ((fst _ _).comp huv) hpMaxS fun s =>
      (feistelWalkPermEval_lt _ _ _ _ _ _).1.le
    have hvU := binary_to_unary_bounded ((snd _ _).comp huv) hpMaxS fun s =>
      (feistelWalkPermEval_lt _ _ _ _ _ _).2.le
    exact listGetDWithInput (by polytime) (by polytime) (0, 0)
  exact mapWith (encP := EPar) (encA := encUnary) (encB := EEdge) hstep hpar
    (range.comp (by polytime))

/-- Computing the incidence-parity half of `clyModerateHashEval` is polynomial-time. -/
theorem computableInPolyTime_clyModerateOut1 :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ) =>
        let m := clyModerateWidth q.1.1.1
        let mMax := max m 1
        (List.range m).map fun v =>
          (List.range q.1.1.1).foldl (fun acc i =>
            let e := q.2.getD i (0, 0)
            let inc := (e.1 % mMax == v) || (e.2 % mMax == v)
            xor acc (inc && q.1.2.2.getD i false)) false)
      (encProd encExplicitHashInput (encList (encProd encUnary encUnary)))
      encBits := by
  let EBase := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  let EEdge := encProd encUnary encUnary
  let EIn := encProd EBase (encList EEdge)
  have hinner : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ)) × ℕ =>
        let mMax := max (clyModerateWidth s.1.1.1.1) 1
        (List.range s.1.1.1.1).foldl (fun acc i =>
          let e := s.1.2.getD i (0, 0)
          let inc := (e.1 % mMax == s.2) || (e.2 % mMax == s.2)
          xor acc (inc && s.1.1.2.2.getD i false)) false)
      (encProd EIn encUnary) encBool := by
    let ES := encProd EIn encUnary
    have hstep : ComputableInPolyTime
        (fun u : (((((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ)) × ℕ) × Bool) × ℕ =>
          let mMax := max (clyModerateWidth u.1.1.1.1.1.1) 1
          let e := u.1.1.1.2.getD u.2 (0, 0)
          let inc := (e.1 % mMax == u.1.1.2) || (e.2 % mMax == u.1.1.2)
          xor u.1.2 (inc && u.1.1.1.1.2.2.getD u.2 false))
        (encProd (encProd ES encBool) encUnary) encBool := by
      let EU := encProd (encProd ES encBool) encUnary
      have he : ComputableInPolyTime
          (fun u : (((((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ)) × ℕ) × Bool) × ℕ =>
            u.1.1.1.2.getD u.2 (0, 0)) EU EEdge :=
        listGetDWithInput (by polytime) (by polytime) (0, 0)
      have hx : ComputableInPolyTime
          (fun u : (((((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ)) × ℕ) × Bool) × ℕ =>
            u.1.1.1.1.2.2.getD u.2 false) EU encBool :=
        bitsGetDWithInput (by polytime) (by polytime) false
      polytime
    refine foldlWith (encA := encUnary) (encB := encBool) (encL := encList encUnary) (encP := ES)
      (step := fun s acc i =>
        let mMax := max (clyModerateWidth s.1.1.1.1) 1
        let e := s.1.2.getD i (0, 0)
        xor acc (((e.1 % mMax == s.2) || (e.2 % mMax == s.2)) && s.1.1.2.2.getD i false))
      id' (range.comp (by polytime)) (const false) hstep
      (B := fun _ => 1) (.const 1) fun _ _ _ => by simp
  have hrange : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × List (ℕ × ℕ) =>
        List.range (clyModerateWidth q.1.1.1)) EIn (encList encUnary) :=
    range.comp (by polytime)
  have hmap := mapWith (encP := EIn) (encA := encUnary) (encB := encBool) hinner id' hrange
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- Computing the `k`-wise coordinate-sampling half of `clyModerateHashEval` is polynomial-time. -/
theorem computableInPolyTime_clyModerateOut2 :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        let n := q.1.1
        let ℓ := q.1.2
        let m := clyModerateWidth n
        let qPrime := Cslib.bertrandPrime n
        let seedK := q.2.1.drop (clyFeistelSeedLen n ℓ)
        let coeffs := extractKwiseCoeffs (2 * (ℓ + 1)) (clyKwiseChunkWidth n ℓ) seedK
        (List.range m).map fun j =>
          q.2.2.getD ((Polynomial.evalCoeffListMod qPrime j coeffs) % max n 1) false)
      encExplicitHashInput encBits := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  let EPar := encProd (encProd (encProd encUnary encUnary) (encList encNat)) encBits
  have hcoeff : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        extractKwiseCoeffs (2 * (q.1.2 + 1)) (clyKwiseChunkWidth q.1.1 q.1.2)
          (q.2.1.drop (clyFeistelSeedLen q.1.1 q.1.2))) EIn (encList encNat) :=
    computableInPolyTime_extractKwiseCoeffs.comp (by
      polytime : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          ((2 * (q.1.2 + 1), clyKwiseChunkWidth q.1.1 q.1.2),
           q.2.1.drop (clyFeistelSeedLen q.1.1 q.1.2)))
        EIn (encProd (encProd encUnary encUnary) encBits))
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        (((q.1.1, Cslib.bertrandPrime q.1.1),
          extractKwiseCoeffs (2 * (q.1.2 + 1)) (clyKwiseChunkWidth q.1.1 q.1.2)
            (q.2.1.drop (clyFeistelSeedLen q.1.1 q.1.2))),
         q.2.2)) EIn EPar :=
    (((by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => (q.1.1, Cslib.bertrandPrime q.1.1))
      EIn (encProd encUnary encUnary)).prod hcoeff).prod (by polytime))
  have hstep : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × List Bool) × ℕ) =>
        s.1.2.getD ((Polynomial.evalCoeffListMod s.1.1.1.2 s.2 s.1.1.2) % max s.1.1.1.1 1) false)
      (encProd EPar encUnary) encBool := by
    let ES := encProd EPar encUnary
    have hnMaxU : ComputableInPolyTime
        (fun s : ((((ℕ × ℕ) × List ℕ) × List Bool) × ℕ) => max s.1.1.1.1 1) ES encUnary := by
      polytime
    have hcoordB : ComputableInPolyTime
        (fun s : ((((ℕ × ℕ) × List ℕ) × List Bool) × ℕ) =>
          (Polynomial.evalCoeffListMod s.1.1.1.2 s.2 s.1.1.2) % max s.1.1.1.1 1) ES encNat :=
      binary_mod'
        (evalCoeffListMod (unary_to_binary.comp (by polytime)) (unary_to_binary.comp (by polytime))
          (by polytime))
        (unary_to_binary.comp hnMaxU)
    have hcoordU := binary_to_unary_bounded hcoordB hnMaxU fun s =>
      (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le
    exact bitsGetDWithInput (by polytime) hcoordU false
  have hrange : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => List.range (clyModerateWidth q.1.1))
      EIn (encList encUnary) :=
    range.comp (by polytime)
  have hmap := mapWith (encP := EPar) (encA := encUnary) (encB := encBool) hstep hpar hrange
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- `clyModerateHashEval` is computable in uniform polynomial time on unary `(n, ℓ)` and bit-lists
`(seed, x)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateHashEval :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyModerateHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits := by
  have hout1 := computableInPolyTime_clyModerateOut1.comp
    (id'.prod computableInPolyTime_clyModerateMappedEdges)
  exact bitsAppend hout1 computableInPolyTime_clyModerateOut2

/-- `clyFinalHashEval` is computable in uniform polynomial time on unary `(n, ℓ)` and bit-lists
`(seed, x)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFinalHashEval :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  have hsMod : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyModerateSeedLen q.1.1 q.1.2) EIn encUnary :=
    by polytime
  have hnl : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.1) EIn (encProd encUnary encUnary) :=
    by polytime
  have hseed : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.2.1) EIn encBits := by polytime
  have hx : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.2.2) EIn encBits := by polytime
  have hml : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        (clyModerateWidth q.1.1 + clyModerateWidth q.1.1, q.1.2))
      EIn (encProd encUnary encUnary) := by polytime
  have hmid := computableInPolyTime_clyModerateHashEval.comp
    (hnl.prod ((bitsTakeWithInput hseed hsMod).prod hx))
  have hfin := computableInPolyTime_expwHashEval.comp
    (hml.prod ((bitsDropWithInput hseed hsMod).prod hmid))
  convert hfin using 1
  funext q
  unfold clyFinalHashEval
  rfl

end FinalHashPolyTime

/-! #### Main Theorem: CLY22 Theorem 3.9 -/

/-- **CLY22 Theorem 3.9 (explicit polylogarithmic-seed almost-universal `B₂` hash family):**
for every output-length sequence `ℓ : ℕ → ℕ` eventually satisfying
`1 ≤ ℓ n ≤ clyPolylogMaxOutputLength n` (`L ^ 2 / (1280 * LL)`), there is a uniform,
polynomial-time computable (`ComputableInPolyTime`) binary-seeded almost-universal `B₂` hash
family with:
1. Seed length `clyFinalSeedLen n (ℓ n) ≤ 7000000 * ℓ n * (Nat.log 2 n) ^ 3`, hence
   `o((Nat.log 2 n) ^ 5)`.
2. `B₂` circuit size at most `2 * n + 2 * (n / L ^ 2) * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1`.
3. Collision probability at most `3 * Real.exp (-(ℓ n : ℝ) / 20480)`.
4. Exact pointwise agreement between `clyFinalHashEval` and the `B₂` circuits. -/
theorem asymptotic_clyFinalHashB2_theorem39 {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (ℓ n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) ∧
    ∀ᶠ n in Filter.atTop,
      let L := Nat.log 2 n
      let LL := Nat.log 2 L
      clyFinalSeedLen n (ℓ n) ≤ 7000000 * ℓ n * L ^ 3 ∧
      2 * n + 2 * clyModerateWidth n * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1 ∧
      ∃ H : ExplicitHashB2 n (ℓ n) (clyFinalSeedLen n (ℓ n))
          (2 * n + 2 * clyModerateWidth n * ℓ n + 1)
          ⟨3 * Real.exp (-(ℓ n : ℝ) / 20480), by positivity⟩,
        ∀ (s : BitString (clyFinalSeedLen n (ℓ n))) (x : BitString n),
          clyFinalHashEval n (ℓ n) (List.ofFn s) (List.ofFn x) =
            List.ofFn ((H.circuit s).eval fullInterpretation x) := by
  refine ⟨computableInPolyTime_clyFinalHashEval, clyFinalSeedLen_isLittleO_log_pow_five hℓ, ?_⟩
  filter_upwards [hℓ, Filter.eventually_ge_atTop (2 ^ 128)] with n ⟨hℓ1, hℓub⟩ hn
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hmul : ℓ n * (64 * LL) ≤ L ^ 2 := by
    have h := (Nat.mul_le_mul_right _ hℓub).trans (Nat.div_mul_le_self (L ^ 2) (1280 * LL))
    exact (Nat.mul_le_mul_left (ℓ n) (by omega : 64 * LL ≤ 1280 * LL)).trans h
  have hsize : 2 * n + 2 * clyModerateWidth n * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hdiv := sharp_hash_overhead_le n (by omega : 0 < LL) hmul
    exact Nat.add_le_add_right (Nat.add_le_add_left hdiv _) 1
  exact ⟨clyFinalSeedLen_le hn hℓ1 hℓub, hsize, clyFinalHashB2 n (ℓ n) hn hℓ1 hℓub,
    fun s x => ofList_clyFinalHashEval_eq_eval hn hℓ1 hℓub s x⟩

end CLYFinalHash

end Cslib.MCSP.SharpMagnification
