/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
public import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogPerm
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polylogarithmic-Seed `2n + o(n)` Almost-Universal `B₂` Hash Family (CLY22 §3)

This module combines the iterated 3-round Feistel permutation family (`PolylogPerm.lean`),
`k`-wise independent polynomial coordinate sampling (`kwiseSample_miss_prob_le`), and the
expander-walk linear hash family (`ExpanderWalkHash.lean`) to construct an unconditional linear
`AlmostUniversalHashB2` family with **simultaneously** `2n + n / (32 * log log n) + 1` `B₂`
circuit size, `exp(-Ω(log² n / log log n))` collision probability, and `polylog(n)` seed length:

1. **`kwiseSampleCoord` & `kwiseSample_miss_prob_le`:**
   Sampling `b` coordinates `(polynomialHash key (j : ZMod q)).val % n` using a `2 * m_ind`-wise
   independent polynomial over `ZMod q` (`n ≤ q ≤ 2 * n`) hits every weight-`r` nonzero vector
   with failure probability at most `2 * (1 / 2) ^ m_ind` when `12 * m_ind * n ≤ b * r`.
2. **`exists_polylogModerateHashB2`:**
   Instantiating the high-girth 1-detector with iterated 3-round Luby–Rackoff permutations over
   `ZMod p × ZMod p` (`n ≤ p ^ 2`) and `kwiseSampleCoord` yields a `B₂` hash of circuit size at
   most `2 * n` and explicit `poly(p, q)` seed cardinality `p ^ (9 * r * t) * q ^ (2 * m_ind)`.
3. **`exists_polylogSharpHashB2_logSq`:**
   Composing with `exists_expanderWalkHashB2_seed_le` gives, for all `n ≥ 2 ^ 128` and
   `ℓ = L ^ 2 / (1280 * LL)` (`L = Nat.log 2 n`, `LL = Nat.log 2 L`), an unconditional
   `AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)` family of collision probability at most
   `5 * Real.exp (-ℓ / 20480)` and seed cardinality at most `2 ^ (4 * L ^ 7)`.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability Finset Fintype
open scoped ENNReal NNReal BigOperators

section KWiseSampler

/-- Sample `b` coordinates in `Fin n` using a degree-`< k` polynomial hash over `ZMod q`. -/
def kwiseSampleCoord {n b q k : ℕ} (hn : 0 < n) [Fact q.Prime] (key : Fin k → ZMod q)
    (j : Fin b) : Fin n :=
  ⟨(polynomialHash key (j.val : ZMod q)).val % n, Nat.mod_lt _ hn⟩

private theorem card_sampleDomain {b q : ℕ} [Fact q.Prime] (hbq : b ≤ q) :
    ((Finset.univ : Finset (Fin b)).image fun j : Fin b => (j.val : ZMod q)).card = b := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j₁.isLt hbq),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j₂.isLt hbq)] at hv
    exact Fin.ext hv

open Classical in
private theorem expect_sampleIndicator {n q : ℕ} [Fact q.Prime] (hnq : n ≤ q) (z : BitString n) :
    (𝔼 y : ZMod q, if hy : y.val < n then (if z ⟨y.val, hy⟩ = true then (1 : ℝ) else 0) else 0) =
      (weight z : ℝ) / q := by
  have hcard : #{y : ZMod q | ∃ hy : y.val < n, z ⟨y.val, hy⟩ = true} = weight z := by
    refine Finset.card_bij (fun y hy => ⟨y.val, (mem_filter.mp hy).2.choose⟩) ?_ ?_ ?_
    · intro y hy; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.choose_spec⟩
    · intro y₁ _ y₂ _ h; exact ZMod.val_injective q (congrArg Fin.val h)
    · intro i hi
      have hlt : ((i.val : ZMod q)).val < n := by
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hnq)]; exact i.isLt
      refine ⟨(i.val : ZMod q), mem_filter.mpr ⟨mem_univ _, hlt, ?_⟩, ?_⟩
      · convert (mem_filter.mp hi).2 using 2
        exact Fin.ext (ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hnq))
      · exact Fin.ext (ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hnq))
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have hsum : (∑ y : ZMod q,
        if hy : y.val < n then (if z ⟨y.val, hy⟩ = true then (1 : ℝ) else 0) else 0) =
      (weight z : ℝ) := by
    rw [← hcard]
    have hboole : (#{y : ZMod q | ∃ hy : y.val < n, z ⟨y.val, hy⟩ = true} : ℝ) =
        ∑ y : ZMod q, if ∃ hy : y.val < n, z ⟨y.val, hy⟩ = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hboole]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y.val < n <;> simp [hy]
  rw [hsum]

/-- **Randomness-efficient coordinate sampling:** using a `2 * m_ind`-wise independent polynomial
over `ZMod q` (`b ≤ q`, `n ≤ q ≤ 2 * n`), `b` sampled coordinates miss a weight-`r` string
(`12 * m_ind * n ≤ b * r`) with probability at most `2 * (1 / 2) ^ m_ind`. -/
theorem kwiseSample_miss_prob_le {n b q m_ind r : ℕ} (hn : 0 < n) (hm : 1 ≤ m_ind)
    [Fact q.Prime] (hbq : b ≤ q) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) {z : BitString n}
    (hr : r ≤ weight z) (hbr : 12 * m_ind * n ≤ b * r) :
    ((Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false).card : ℝ) /
      (Fintype.card (Fin (2 * m_ind) → ZMod q) : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m_ind := by
  classical
  let R : Finset (ZMod q) := (Finset.univ : Finset (Fin b)).image fun j : Fin b => (j.val : ZMod q)
  let g : ZMod q → ZMod q → ℝ := fun _ y =>
    if hy : y.val < n then (if z ⟨y.val, hy⟩ = true then 1 else 0) else 0
  let μ : ℝ := ∑ x ∈ R, (𝔼 y : ZMod q, g x y)
  have hμ_eq : μ = (b : ℝ) * ((weight z : ℝ) / q) := by
    have hexp : ∀ x, (𝔼 y : ZMod q, g x y) = (weight z : ℝ) / q := fun x =>
      expect_sampleIndicator hnq z
    simp only [μ, R, hexp, Finset.sum_const, card_sampleDomain hbq, nsmul_eq_mul]
  have hμ_ge : 6 * (m_ind : ℝ) ≤ μ := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le hn hnq)
    have hbr_real : 12 * (m_ind : ℝ) * n ≤ b * (weight z : ℝ) := by
      have h1 : 12 * m_ind * n ≤ b * weight z := hbr.trans (Nat.mul_le_mul_left b hr)
      exact_mod_cast h1
    rw [hμ_eq, mul_div_assoc', le_div_iff₀ hq_pos]
    calc 6 * (m_ind : ℝ) * q ≤ 6 * (m_ind : ℝ) * (2 * n) := by gcongr; exact_mod_cast hq2n
      _ = 12 * (m_ind : ℝ) * n := by ring
      _ ≤ b * (weight z : ℝ) := hbr_real
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  have h6 : 6 * (m_ind : ℝ) * μ ≤ μ ^ 2 := by nlinarith
  have hconc := dens_abs_sum_sub_expect_le_two_pow hm
    (isKWiseIndependentHash_polynomialHash (2 * m_ind) (F := ZMod q)) R g
    (fun _ _ y => by by_cases hy : y.val < n <;> simp [g, hy]; split_ifs <;> norm_num)
    le_rfl hμ_pos le_rfl h6
  have hsub : (Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false) ⊆
      Finset.univ.filter fun key =>
        μ ≤ |∑ x ∈ R, (g x (polynomialHash key x) - 𝔼 y : ZMod q, g x y)| := by
    intro key hkey
    rw [mem_filter] at hkey ⊢
    refine ⟨mem_univ _, ?_⟩
    have hzero : ∑ x ∈ R, g x (polynomialHash key x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hj := hkey.2 j
      dsimp only [g]
      split_ifs with hy hz
      · have hmod : (polynomialHash key (j.val : ZMod q)).val % n =
            (polynomialHash key (j.val : ZMod q)).val := Nat.mod_eq_of_lt hy
        have heq : kwiseSampleCoord hn key j = ⟨_, hy⟩ := Fin.ext hmod
        rw [← heq, hj] at hz; cases hz
      · rfl
      · rfl
    rw [Finset.sum_sub_distrib, hzero, zero_sub, abs_neg, abs_of_pos hμ_pos]
  have hdens : (dens (Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false) : ℝ) ≤
      (dens (Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        μ ≤ |∑ x ∈ R, (g x (polynomialHash key x) - 𝔼 y : ZMod q, g x y)|) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  have hcast : ((Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false).card : ℝ) /
      (Fintype.card (Fin (2 * m_ind) → ZMod q) : ℝ) =
      (dens (Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false) : ℝ) := by
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  exact hcast.trans_le (hdens.trans hconc)

end KWiseSampler

section ModeratePolylogHash

open Classical in
private theorem exists_detCircuit_p2 {n p m : ℕ} (hn : 1 ≤ n) [Fact p.Prime] (hnp2 : n ≤ p ^ 2)
    {G : SimpleGraph (Fin m)} (hcard : G.edgeFinset.card = p ^ 2) {rPoly t : ℕ} :
    ∃ (edgeMap : Fin (p ^ 2) → Sym2 (Fin m))
      (e : Fin (p ^ 2) ≃ ZMod p × ZMod p)
      (detRows : (Fin t → Fin 3 → Fin rPoly → ZMod p) → Fin m → Finset (Fin n))
      (detCircuit : (Fin t → Fin 3 → Fin rPoly → ZMod p) → Circuit (fullSignature 2 Bool) n m),
      Function.Injective edgeMap ∧ (∀ e', edgeMap e' ∈ G.edgeSet) ∧
      (∀ ks v i, i ∈ detRows ks v ↔
        v ∈ edgeMap (e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 i))))) ∧
      (∀ ks, (detCircuit ks).Computes fullInterpretation
          (fun x v => parityOn (detRows ks v) x) ∧ (detCircuit ks).size ≤ 2 * n) := by
  let edgeEquiv : Fin (p ^ 2) ≃ G.edgeFinset :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact hcard.symm)
  let edgeMap : Fin (p ^ 2) → Sym2 (Fin m) := fun e' => (edgeEquiv e').val
  have hinj : Function.Injective edgeMap := fun e₁ e₂ h => edgeEquiv.injective (Subtype.ext h)
  have hmem : ∀ e', edgeMap e' ∈ G.edgeSet := fun e' =>
    SimpleGraph.mem_edgeFinset.mp (edgeEquiv e').prop
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq])
  let detRows : (Fin t → Fin 3 → Fin rPoly → ZMod p) → Fin m → Finset (Fin n) := fun ks v =>
    Finset.univ.filter fun i =>
      v ∈ edgeMap (e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 i))))
  have hrow_sum : ∀ ks, ∑ v : Fin m, (detRows ks v).card = 2 * n := fun ks => by
    simp only [detRows, Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin n,
        (∑ v : Fin m, if v ∈ edgeMap (e.symm (feistel3IterPerm p rPoly t ks
          (e (Fin.castLE hnp2 i)))) then 1 else 0) = 2 := fun i => by
      rcases heq : edgeMap (e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 i))))
        with ⟨a, b⟩
      have hadj := G.mem_edgeSet.mp (heq ▸ hmem _)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      refine Finset.card_eq_two.mpr ⟨a, b, hadj.ne, ?_⟩
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact Sym2.mem_iff
    simp [h2, mul_comm]
  have hrow_ne : ∀ ks, ∃ v : Fin m, (detRows ks v).Nonempty := fun ks => by
    let i₀ : Fin n := ⟨0, hn⟩
    rcases heq : edgeMap (e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 i₀))))
      with ⟨a, b⟩
    exact ⟨a, i₀, mem_filter.mpr ⟨mem_univ _, by rw [heq]; exact Sym2.mem_mk_left _ _⟩⟩
  have detExists : ∀ ks, ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation (fun x v => parityOn (detRows ks v) x) ∧ c.size ≤ 2 * n :=
    fun ks => exists_b2Circuit_multiParity_le_of_sum_le (detRows ks) (hrow_ne ks) (hrow_sum ks).le
  refine ⟨edgeMap, e, detRows, fun ks => Classical.choose (detExists ks), hinj, hmem,
    fun ks v i => by simp [detRows], fun ks => Classical.choose_spec (detExists ks)⟩

private theorem append_parity_coord_eq_iff {n m b : ℕ} (rows : Fin m → Finset (Fin n))
    (coord : Fin b → Fin n) (x y : BitString n) :
    (Fin.append (fun v => parityOn (rows v) x) (fun j => x (coord j)) =
      Fin.append (fun v => parityOn (rows v) y) (fun j => y (coord j))) ↔
      ((∀ v : Fin m, parityOn (rows v) (x + y) = false) ∧
        ∀ j : Fin b, (x + y) (coord j) = false) := by
  rw [funext_iff]
  refine ⟨fun h => ⟨fun v => ?_, fun j => ?_⟩, ?_⟩
  · have hv := h (Fin.castAdd b v); simp only [Fin.append_left] at hv
    rw [parityOn_add, hv, Bool.xor_self]
  · have hj := h (Fin.natAdd m j); simp only [Fin.append_right] at hj
    change x (coord j) + y (coord j) = false; rw [hj, BooleanRing.add_self]; rfl
  · rintro ⟨h1, h2⟩ idx
    cases idx using Fin.addCases with
    | left v =>
      simp only [Fin.append_left]
      have hv := h1 v; rw [parityOn_add] at hv
      generalize parityOn (rows v) x = a at hv ⊢
      generalize parityOn (rows v) y = c at hv ⊢
      cases a <;> cases c <;> simp_all
    | right j =>
      simp only [Fin.append_right]
      have hj : x (coord j) + y (coord j) = false := h2 j
      generalize x (coord j) = a at hj ⊢
      generalize y (coord j) = c at hj ⊢
      cases a <;> cases c <;> simp_all

open Classical in
private theorem polylogModerate_coll_iff {n m b m_ind p rPoly t q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hn : 0 < n) (hnp2 : n ≤ p ^ 2) (e : Fin (p ^ 2) ≃ ZMod p × ZMod p)
    (edgeMap : Fin (p ^ 2) → Sym2 (Fin m))
    (detRows : (Fin t → Fin 3 → Fin rPoly → ZMod p) → Fin m → Finset (Fin n))
    (detCircuit : (Fin t → Fin 3 → Fin rPoly → ZMod p) → Circuit (fullSignature 2 Bool) n m)
    (hdet : ∀ ks, (detCircuit ks).Computes fullInterpretation
      (fun x v => parityOn (detRows ks v) x))
    (hrows : ∀ ks v i, i ∈ detRows ks v ↔
      v ∈ edgeMap (e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 i)))))
    (x y : BitString n) (ks : Fin t → Fin 3 → Fin rPoly → ZMod p)
    (key : Fin (2 * m_ind) → ZMod q) :
    let S_x : Finset (Fin (p ^ 2)) :=
      (Finset.univ.filter fun i : Fin n => (x + y) i = true).map (Fin.castLEEmb hnp2)
    (b2CircuitAppendCoords (detCircuit ks) (kwiseSampleCoord (b := b) hn key)).eval
        fullInterpretation x =
        (b2CircuitAppendCoords (detCircuit ks) (kwiseSampleCoord (b := b) hn key)).eval
          fullInterpretation y ↔
      IsEulerianEdgeSet edgeMap
          (S_x.image fun j => e.symm (feistel3IterPerm p rPoly t ks (e j))) ∧
        ∀ j : Fin b, (x + y) (kwiseSampleCoord hn key j) = false := by
  intro S_x
  rw [eval_b2CircuitAppendCoords, eval_b2CircuitAppendCoords, hdet ks x, hdet ks y,
    append_parity_coord_eq_iff]
  rw [isEulerianEdgeSet_iff]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  let π := fun j : Fin (p ^ 2) => e.symm (feistel3IterPerm p rPoly t ks (e j))
  have hπinj : Function.Injective fun i : Fin n => π (Fin.castLE hnp2 i) := by
    intro a b h
    have h1 : e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 a))) =
        e.symm (feistel3IterPerm p rPoly t ks (e (Fin.castLE hnp2 b))) := h
    exact Fin.castLE_injective hnp2
      (e.injective ((feistel3IterPerm p rPoly t ks).injective (e.symm.injective h1)))
  have himg : (S_x.image π).filter (fun ed => v ∈ edgeMap ed) =
      (detRows ks v |>.filter fun i => (x + y) i = true).image
        fun i => π (Fin.castLE hnp2 i) := by
    ext ed
    simp only [mem_filter, mem_image, S_x, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, ⟨i, hi, rfl⟩, rfl⟩, hv⟩
      exact ⟨i, ⟨(hrows ks v i).mpr hv, hi⟩, rfl⟩
    · rintro ⟨i, ⟨hi_det, hi_z⟩, rfl⟩
      exact ⟨⟨_, ⟨i, hi_z, rfl⟩, rfl⟩, (hrows ks v i).mp hi_det⟩
  have hbij : ((S_x.image π).filter fun ed => v ∈ edgeMap ed).card =
      #{i ∈ detRows ks v | (x + y) i = true} := by
    rw [himg, Finset.card_image_of_injective _ hπinj]
  have hpar_iff : parityOn (detRows ks v) (x + y) = false ↔
      Even #{i ∈ detRows ks v | (x + y) i = true} := by
    simp only [parityOn, decide_eq_false_iff_not, Nat.even_iff]
    have hlt := Nat.mod_lt #{i ∈ detRows ks v | (x + y) i = true} (by decide : 0 < 2)
    constructor <;> intro <;> omega
  rw [hpar_iff, ← hbij]

open Classical in
private theorem polylogModerate_coll_div_le {n m b g r t m_ind p q : ℕ}
    (hn : 1 ≤ n) (hm_ind : 1 ≤ m_ind) (ht : 1 ≤ t) (hg : 3 ≤ g)
    [Fact p.Prime] [Fact q.Prime] (hnp2 : n ≤ p ^ 2) (hbq : b ≤ q) (hnq : n ≤ q)
    (hq2n : q ≤ 2 * n) (hbr : 12 * m_ind * n ≤ b * r)
    {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) (edgeMap : Fin (p ^ 2) → Sym2 (Fin m))
    (hinj : Function.Injective edgeMap) (hmem : ∀ e', edgeMap e' ∈ G.edgeSet)
    (detRows : (Fin t → Fin 3 → Fin (3 * r) → ZMod p) → Fin m → Finset (Fin n))
    (detCircuit : (Fin t → Fin 3 → Fin (3 * r) → ZMod p) → Circuit (fullSignature 2 Bool) n m)
    (hdet : ∀ ks, (detCircuit ks).Computes fullInterpretation
      (fun x v => parityOn (detRows ks v) x))
    (hrows : ∀ ks v i, i ∈ detRows ks v ↔
      v ∈ edgeMap (e.symm (feistel3IterPerm p (3 * r) t ks (e (Fin.castLE hnp2 i)))))
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun s :
          (Fin t → Fin 3 → Fin (3 * r) → ZMod p) × (Fin (2 * m_ind) → ZMod q) =>
        (b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord (b := b) hn s.2)).eval
            fullInterpretation x =
          (b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord (b := b) hn s.2)).eval
            fullInterpretation y).card : ℝ) /
        (Fintype.card ((Fin t → Fin 3 → Fin (3 * r) → ZMod p) ×
          (Fin (2 * m_ind) → ZMod q)) : ℝ) ≤
      (1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ t) +
        2 * ((1 : ℝ) / 2) ^ m_ind := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (x + y) i = true
  let S_x : Finset (Fin (p ^ 2)) := S₀.map (Fin.castLEEmb hnp2)
  have hS0_ne : S₀.Nonempty := xorSupport_nonempty hxy
  have hSx_ne : S_x.Nonempty := Finset.Nonempty.map (f := Fin.castLEEmb hnp2) hS0_ne
  let Kseed := Fin t → Fin 3 → Fin (3 * r) → ZMod p
  let Qseed := Fin (2 * m_ind) → ZMod q
  have hK_pos : (0 : ℝ) < Fintype.card Kseed := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℝ) < Fintype.card Qseed := Nat.cast_pos.mpr Fintype.card_pos
  let collSet := Finset.univ.filter fun s : Kseed × Qseed =>
    (b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord (b := b) hn s.2)).eval
        fullInterpretation x =
      (b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord (b := b) hn s.2)).eval
        fullInterpretation y
  change (collSet.card : ℝ) / _ ≤ _
  by_cases hkr : S_x.card ≤ r
  · let D_set := Finset.univ.filter fun ks : Kseed =>
      IsEulerianEdgeSet edgeMap (S_x.image fun j => e.symm (feistel3IterPerm p (3 * r) t ks (e j)))
    have hcard_le : collSet.card ≤ D_set.card * Fintype.card Qseed := by
      have hsub : collSet ⊆ D_set ×ˢ (Finset.univ : Finset Qseed) := fun s hs =>
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          ((polylogModerate_coll_iff hn hnp2 e edgeMap detRows detCircuit hdet hrows x y s.1 s.2).mp
            (mem_filter.mp hs).2).1⟩, mem_univ _⟩
      simpa only [card_product, card_univ] using card_le_card hsub
    have hdiv : (collSet.card : ℝ) / (Fintype.card (Kseed × Qseed) : ℝ) ≤
        (D_set.card : ℝ) / (Fintype.card Kseed : ℝ) := by
      rw [Fintype.card_prod]; push_cast
      rw [div_le_div_iff₀ (mul_pos hK_pos hQ_pos) hK_pos]; cast_nlinarith [hcard_le]
    have heul := feistel3IterPerm_eulerian_prob_le e hcyc hg hinj hmem hSx_ne ht hkr le_rfl
    exact hdiv.trans (heul.trans (le_add_of_nonneg_right (by positivity)))
  · have hS0_ge : r ≤ S₀.card := by
      rw [Finset.card_map] at hkr; exact le_of_not_ge hkr
    let W_set := Finset.univ.filter fun key : Qseed =>
      ∀ j : Fin b, (x + y) (kwiseSampleCoord hn key j) = false
    have hcard_le : collSet.card ≤ Fintype.card Kseed * W_set.card := by
      have hsub : collSet ⊆ (Finset.univ : Finset Kseed) ×ˢ W_set := fun s hs =>
        mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          ((polylogModerate_coll_iff hn hnp2 e edgeMap detRows detCircuit hdet hrows x y s.1 s.2).mp
            (mem_filter.mp hs).2).2⟩⟩
      simpa only [card_product, card_univ] using card_le_card hsub
    have hdiv : (collSet.card : ℝ) / (Fintype.card (Kseed × Qseed) : ℝ) ≤
        (W_set.card : ℝ) / (Fintype.card Qseed : ℝ) := by
      rw [Fintype.card_prod]; push_cast
      rw [div_le_div_iff₀ (mul_pos hK_pos hQ_pos) hQ_pos]; cast_nlinarith [hcard_le]
    exact hdiv.trans ((kwiseSample_miss_prob_le hn hm_ind hbq hnq hq2n hS0_ge hbr).trans
      (le_add_of_nonneg_left (by positivity)))

open Classical in
/-- **CLY22 polylog-seed moderate-shrinkage `B₂` hash family:**
combining a high-girth 1-detector with iterated 3-round Luby–Rackoff permutations over
`ZMod p × ZMod p` (`n ≤ p ^ 2`) and `k`-wise independent coordinate sampling over `ZMod q` gives
an unconditional `B₂` almost-universal hash of size `2 * n` and `p ^ (9 * r * t) * q ^ (2 * m_ind)`
seeds. -/
theorem exists_polylogModerateHashB2 {n m b d g r t m_ind p q : ℕ}
    (hn : 1 ≤ n) (hm_ind : 1 ≤ m_ind) (ht : 1 ≤ t) (hg : 3 ≤ g)
    [Fact p.Prime] [Fact q.Prime] (hnp2 : n ≤ p ^ 2) (hbq : b ≤ q) (hnq : n ≤ q)
    (hq2n : q ≤ 2 * n) (hbr : 12 * m_ind * n ≤ b * r) (hEdm : p ^ 2 ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) :
    ∃ H : AlmostUniversalHashB2 n (m + b) (2 * n)
        ⟨(1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
          (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ t) +
          2 * ((1 : ℝ) / 2) ^ m_ind, by positivity⟩,
      @Fintype.card H.seed H.fintype = p ^ (9 * r * t) * q ^ (2 * m_ind) := by
  obtain ⟨G, hcard, _, hcyc⟩ := exists_highGirth_simpleGraph hg hball hEdm
  obtain ⟨edgeMap, e, detRows, detCircuit, hinj, hmem, hrows, hdet⟩ :=
    exists_detCircuit_p2 hn hnp2 hcard (rPoly := 3 * r) (t := t)
  let Seed := (Fin t → Fin 3 → Fin (3 * r) → ZMod p) × (Fin (2 * m_ind) → ZMod q)
  refine ⟨{
    seed := Seed
    circuit := fun s => b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord hn s.2)
    size_le := fun s => (size_b2CircuitAppendCoords _ _).symm ▸ (hdet s.1).2
    universal := IsUniversalHash.of_card_div_le fun x y hxy =>
      polylogModerate_coll_div_le hn hm_ind ht hg hnp2 hbq hnq hq2n hbr hcyc
        e edgeMap hinj hmem detRows detCircuit (fun ks => (hdet ks).1) hrows hxy }, ?_⟩
  simp only [Seed, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card, ← pow_mul]
  congr 1; congr 1; ring

end ModeratePolylogHash

section PolylogSharpHash

private theorem sixteen_mul_add_sixteen_le_two_pow :
    ∀ k : ℕ, 7 ≤ k → 16 * k + 16 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk7 : k + 1 = 7
    · rw [hk7]; norm_num
    · have ih := sixteen_mul_add_sixteen_le_two_pow k (by omega)
      have h2k : 16 ≤ 2 ^ k := (by omega : 16 ≤ 16 * k + 16).trans ih
      rw [pow_succ']
      omega

private theorem twentyfour_mul_le_two_pow_add :
    ∀ k : ℕ, 7 ≤ k → 24 * k ≤ 2 ^ k + 40
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk7 : k + 1 = 7
    · rw [hk7]; norm_num
    · have ih := twentyfour_mul_le_two_pow_add k (by omega)
      rw [pow_succ']
      omega

private theorem log_polylog_params {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    128 ≤ L ∧ 7 ≤ LL ∧ 16 * LL + 16 ≤ L ∧ 2 ^ L ≤ n ∧ n < 2 ^ (L + 1) ∧
      L < 2 ^ (LL + 1) ∧ 1 ≤ ℓ := by
  intro L LL ℓ
  have hL : 128 ≤ L := by
    simpa [Nat.log_pow (by decide : 1 < 2) 128] using Nat.log_mono_right (b := 2) hn
  have hLL : 7 ≤ LL := by
    simpa [Nat.log_pow (by decide : 1 < 2) 7] using Nat.log_mono_right (b := 2) hL
  have h2LL : 2 ^ LL ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hlin : 16 * LL + 16 ≤ L := (sixteen_mul_add_sixteen_le_two_pow LL hLL).trans h2LL
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hLlt : L < 2 ^ (LL + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have h80 : 1280 * LL ≤ 80 * L := by
    change 16 * LL + 16 ≤ L at hlin; omega
  have hL80 : 80 * L ≤ L ^ 2 := by
    change 128 ≤ L at hL; nlinarith
  have h1280 : 1280 * LL ≤ L ^ 2 := h80.trans hL80
  have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by change 7 ≤ LL at hLL; omega)).mpr (by
    simpa using h1280)
  exact ⟨hL, hLL, hlin, h2L, hnlt, hLlt, hℓ⟩

private theorem four_L4_le_n {n : ℕ} (hn : 2 ^ 128 ≤ n) : 4 * (Nat.log 2 n) ^ 4 ≤ n := by
  let L := Nat.log 2 n; let LL := Nat.log 2 L
  obtain ⟨_, hLL, hlin, h2L, _, hLlt, _⟩ := log_polylog_params hn
  change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hL4 : L ^ 4 < 2 ^ (4 * LL + 4) := by
    calc L ^ 4 < (2 ^ (LL + 1)) ^ 4 := Nat.pow_lt_pow_left hLlt (by decide)
      _ = 2 ^ (4 * LL + 4) := by rw [← pow_mul]; ring_nf
  calc 4 * L ^ 4 ≤ 4 * 2 ^ (4 * LL + 4) := Nat.mul_le_mul_left 4 hL4.le
    _ = 2 ^ (4 * LL + 6) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := h2L

private theorem exp_div_20480_le_two_pow (ℓ : ℕ) :
    Real.exp ((ℓ : ℝ) / 20480) ≤ (2 : ℝ) ^ ℓ := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  have h1 : Real.exp (1 / 20480 : ℝ) ≤ 2 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 20480 ≤ 1 / 2)).trans hexp_half
  calc Real.exp ((ℓ : ℝ) / 20480) = (Real.exp (1 / 20480 : ℝ)) ^ ℓ := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le h1 ℓ

private theorem polylog_ball_bound {n p : ℕ} (hn : 2 ^ 128 ≤ n) (hp2 : p ^ 2 ≤ 4 * n) :
    let L := Nat.log 2 n; let LL := Nat.log 2 L
    let m := n / L ^ 2; let d := 8 * L ^ 2 + 8; let g := L / (16 * LL) + 3
    p ^ 2 ≤ d * m / 2 ∧ (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
  intro L LL m d g
  obtain ⟨hL, hLL, hlin, h2L, _, hLlt, _⟩ := log_polylog_params hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hL4 : 4 * L ^ 4 ≤ n := four_L4_le_n hn
  have hm_ge : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide); nlinarith)
  have hEdm : p ^ 2 ≤ d * m / 2 := by
    have hrem := Nat.mod_lt n (by nlinarith : 0 < L ^ 2)
    have hdiv := Nat.div_add_mod n (L ^ 2)
    change L ^ 2 * m + n % L ^ 2 = n at hdiv
    have h8 : d * m = 8 * (L ^ 2 * m) + 8 * m := by dsimp [d]; ring
    omega
  have hL2 : L ^ 2 < 2 ^ (2 * LL + 2) := by
    calc L ^ 2 < (2 ^ (LL + 1)) ^ 2 := Nat.pow_lt_pow_left hLlt (by decide)
      _ = 2 ^ (2 * LL + 2) := by rw [← pow_mul]; ring_nf
  have hbase : 2 * d + 1 ≤ 2 ^ (2 * LL + 7) := by
    have h32 : 2 * d + 1 ≤ 32 * L ^ 2 := by dsimp [d]; nlinarith
    have hpow : 2 ^ (2 * LL + 7) = 32 * 2 ^ (2 * LL + 2) := by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]; ring_nf
    exact h32.trans (hpow ▸ Nat.mul_le_mul_left 32 hL2.le)
  have hexp : (2 * LL + 7) * (L / (16 * LL) + 1) + (2 * LL + 3) ≤ L := by
    have hmul : (2 * LL + 7) * (L / (16 * LL)) ≤ (3 * LL) * (L / (16 * LL)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h16 : 16 * ((3 * LL) * (L / (16 * LL))) ≤ 3 * L := by
      calc 16 * ((3 * LL) * (L / (16 * LL))) = 3 * (16 * LL * (L / (16 * LL))) := by ring
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (Nat.mul_div_le L (16 * LL))
    have h316 : (2 * LL + 7) * (L / (16 * LL)) ≤ 3 * L / 16 :=
      hmul.trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by linarith))
    have hmul_add : (2 * LL + 7) * (L / (16 * LL) + 1) =
        (2 * LL + 7) * (L / (16 * LL)) + (2 * LL + 7) := by ring
    have hdiv316 : 16 * (3 * L / 16) ≤ 3 * L := Nat.mul_div_le (3 * L) 16
    omega
  have hm_pow : 2 ^ (L - (2 * LL + 3)) ≤ m / 2 := by
    have h2L2 : 2 * L ^ 2 ≤ 2 ^ (2 * LL + 3) := by
      rw [show 2 ^ (2 * LL + 3) = 2 * 2 ^ (2 * LL + 2) by rw [pow_succ']]
      exact Nat.mul_le_mul_left 2 hL2.le
    have hsub : 2 * L ^ 2 * 2 ^ (L - (2 * LL + 3)) ≤ n := by
      calc 2 * L ^ 2 * 2 ^ (L - (2 * LL + 3)) ≤ 2 ^ (2 * LL + 3) * 2 ^ (L - (2 * LL + 3)) :=
            Nat.mul_le_mul_right _ h2L2
        _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
        _ ≤ n := h2L
    rw [show m = n / L ^ 2 from rfl, Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by nlinarith)]
    linarith
  have hball : (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
    calc (2 * d + 1) ^ (g - 2) ≤ (2 ^ (2 * LL + 7)) ^ (L / (16 * LL) + 1) := by
          dsimp [g]; exact Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((2 * LL + 7) * (L / (16 * LL) + 1)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (L - (2 * LL + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m / 2 := hm_pow
  exact ⟨hEdm, hball⟩

private theorem polylog_term1_le {n p : ℕ} (hn : 2 ^ 128 ≤ n) (hnp2 : n ≤ p ^ 2) :
    let L := Nat.log 2 n; let LL := Nat.log 2 L; let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2; let g := L / (16 * LL) + 3
    1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r g
  obtain ⟨hL, hLL, hlin, h2L, _, hLlt, _⟩ := log_polylog_params hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hL4 : 4 * L ^ 4 ≤ n := four_L4_le_n hn
  have hr_le : r ≤ n / 2 := by
    have hq : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
    have h48 : 48 * 14 ≤ 1280 * LL := by omega
    have h1 : 48 * ℓ * L ^ 2 * 14 ≤ L ^ 4 := by
      calc 48 * ℓ * L ^ 2 * 14 = (48 * 14) * ℓ * L ^ 2 := by ring
        _ ≤ (1280 * LL * ℓ) * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h48)
        _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ (by linarith)
        _ = L ^ 4 := by ring
    omega
  let α := (g - 1) / 2
  have hdivL : L / (16 * LL) ≤ L := Nat.div_le_self _ _
  have hα_pos : 1 ≤ α := by
    dsimp [α, g]; generalize L / (16 * LL) = t; omega
  have hα_le : α ≤ L := by
    dsimp [α, g]; generalize L / (16 * LL) = t at hdivL ⊢; omega
  have hℓ_exp : ℓ ≤ (L / 2) * α := by
    have hα_lb : L < 32 * LL * α := by
      have hdiv := Nat.lt_div_mul_add (a := L) (b := 32 * LL) (by omega)
      have hq : L / (32 * LL) + 1 ≤ α := by
        dsimp [α, g]
        have heq : 32 * LL = 16 * LL * 2 := by ring
        rw [heq, ← Nat.div_div_eq_div_mul]; omega
      nlinarith
    have h3L : L ≤ 3 * (L / 2) := by omega
    have hℓ_mul : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
    have hprod : L ^ 2 ≤ (L / 2) * α * (1280 * LL) := by
      calc L ^ 2 = L * L := by ring
        _ ≤ 3 * (L / 2) * (32 * LL * α) := Nat.mul_le_mul h3L hα_lb.le
        _ = 96 * ((L / 2) * α * LL) := by ring
        _ ≤ 1280 * ((L / 2) * α * LL) := Nat.mul_le_mul_right _ (by decide)
        _ = (L / 2) * α * (1280 * LL) := by ring
    exact Nat.le_of_mul_le_mul_right (hℓ_mul.trans hprod) (by omega)
  have hnr : 2 ^ (L - 1) ≤ p ^ 2 - r + α := by
    have h2L1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ']; congr 1; omega
    omega
  have ha_div : (2 : ℝ) ^ (L / 2) ≤ ((p ^ 2 - r + α : ℕ) : ℝ) / α := by
    have hexp_le : L / 2 + (LL + 1) ≤ L - 1 := by omega
    have hpow_nat : 2 ^ (L / 2) * α ≤ p ^ 2 - r + α :=
      (Nat.mul_le_mul_left _ (hα_le.trans hLlt.le)).trans
        ((pow_add 2 (L / 2) (LL + 1)).symm ▸ (Nat.pow_le_pow_right (by decide) hexp_le).trans hnr)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < α)]
    exact_mod_cast hpow_nat
  have hpow_choose : (2 : ℝ) ^ ℓ ≤ ((p ^ 2 - r + α).choose α : ℝ) := by
    calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((L / 2) * α) := pow_le_pow_right₀ (by norm_num) hℓ_exp
      _ = ((2 : ℝ) ^ (L / 2)) ^ α := by rw [pow_mul]
      _ ≤ (((p ^ 2 - r + α : ℕ) : ℝ) / α) ^ α := pow_le_pow_left₀ (by positivity) ha_div α
      _ ≤ ((p ^ 2 - r + α).choose α : ℝ) := Cslib.div_pow_le_choose (Nat.le_add_left _ _)
  rw [show -(ℓ : ℝ) / 20480 = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((exp_div_20480_le_two_pow ℓ).trans hpow_choose)

private theorem polylog_feistel_term_le {n p : ℕ} (hn : 2 ^ 128 ≤ n) (hnp2 : n < p ^ 2) :
    let L := Nat.log 2 n; let LL := Nat.log 2 L; let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r
  obtain ⟨hL, hLL, hlin, h2L, _, hLlt, _⟩ := log_polylog_params hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have h128r : 128 * r ≤ L ^ 4 := by
    have hq : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
    have h48 : 48 * 128 ≤ 1280 * LL := by omega
    calc 128 * r = (48 * 128) * ℓ * L ^ 2 := by dsimp [r]; ring
      _ ≤ (1280 * LL * ℓ) * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h48)
      _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ (by linarith)
      _ = L ^ 4 := by ring
  have hr_pow : r < 2 ^ (4 * LL - 3) := by
    have hL4 : L ^ 4 < 2 ^ (4 * LL + 4) := by
      calc L ^ 4 < (2 ^ (LL + 1)) ^ 4 := Nat.pow_lt_pow_left hLlt (by decide)
        _ = 2 ^ (4 * LL + 4) := by rw [← pow_mul]; ring_nf
    have hpow_eq : 2 ^ (4 * LL + 4) = 128 * 2 ^ (4 * LL - 3) := by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]; congr 1; omega
    omega
  have h3r2 : 3 * r ^ 2 < 2 ^ (8 * LL - 4) := by
    have hsq : r ^ 2 < (2 ^ (4 * LL - 3)) ^ 2 := Nat.pow_lt_pow_left hr_pow (by decide)
    have hpow2 : (2 ^ (4 * LL - 3)) ^ 2 = 2 ^ (8 * LL - 6) := by rw [← pow_mul]; congr 1; omega
    have hpow4 : 2 ^ (8 * LL - 4) = 4 * 2 ^ (8 * LL - 6) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
    nlinarith
  have hp_ge : 2 ^ (L / 2) < p := by
    have hpow2 : (2 ^ (L / 2)) ^ 2 ≤ n := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h2L
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le p) (hpow2.trans_lt hnp2)
  have h24 : 24 * LL ≤ L + 40 :=
    (twentyfour_mul_le_two_pow_add LL hLL).trans
      (Nat.add_le_add_right (Nat.pow_log_le_self 2 (by omega : L ≠ 0)) 40)
  have hexp_le : 8 * LL - 4 + L / 16 ≤ L / 2 := by omega
  have hbase_nat : 3 * r ^ 2 * 2 ^ (L / 16) ≤ p :=
    (Nat.mul_le_mul_right _ h3r2.le).trans ((pow_add 2 (8 * LL - 4) (L / 16)).symm ▸
      (Nat.pow_le_pow_right (by decide) hexp_le).trans hp_ge.le)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hp_ge)
  have hbase_real : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2) ≤
      ((2 : ℝ) ^ (L / 16))⁻¹ := by
    have hch : 2 * r.choose 2 ≤ r ^ 2 := by
      rw [Nat.choose_two_right]; exact (Nat.mul_div_le (r * (r - 1)) 2).trans (by
        nlinarith [Nat.sub_le r 1])
    have hpp2 : (r.choose 2 : ℝ) / p ^ 2 ≤ (r.choose 2 : ℝ) / p :=
      div_le_div_of_nonneg_left (by positivity) hp_pos (by
        have h1p : 1 ≤ p := hp_ge.le.trans' Nat.one_le_two_pow
        cast_nlinarith)
    have h6 : 6 * (r.choose 2 : ℝ) ≤ 3 * (r ^ 2 : ℝ) := by
      exact_mod_cast (by nlinarith : 6 * r.choose 2 ≤ 3 * r ^ 2)
    have hstep1 : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2) ≤
        3 * (r ^ 2 : ℝ) / p := by
      have : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2) ≤
          2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p) := by gcongr
      have hdiv3 : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p) =
          (6 * (r.choose 2 : ℝ)) / p := by ring
      exact (this.trans_eq hdiv3).trans (div_le_div_of_nonneg_right h6 hp_pos.le)
    have hstep2 : 3 * (r ^ 2 : ℝ) / p ≤ ((2 : ℝ) ^ (L / 16))⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hp_pos (by positivity), one_mul]
      exact_mod_cast hbase_nat
    exact hstep1.trans hstep2
  have hpow_L : (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L ≤
      ((2 : ℝ) ^ ℓ)⁻¹ := by
    have hL16 : ℓ ≤ L / 16 * L := by
      have hq : L ^ 2 / (1280 * LL) ≤ L ^ 2 / 1280 :=
        Nat.div_le_div_left (by omega : 1280 ≤ 1280 * LL) (by positivity)
      have hle : L ^ 2 / 1280 ≤ L / 16 * L := by
        have h18 : L ≤ 18 * (L / 16) := by omega
        refine Nat.div_le_of_le_mul ?_
        nlinarith [Nat.mul_le_mul_right L h18, Nat.zero_le (L / 16 * L)]
      exact hq.trans hle
    calc (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L
        ≤ (((2 : ℝ) ^ (L / 16))⁻¹) ^ L := pow_le_pow_left₀ (by positivity) hbase_real L
      _ = ((2 : ℝ) ^ (L / 16 * L))⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ ((2 : ℝ) ^ ℓ)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hL16)
  calc (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L
      ≤ 1 * ((2 : ℝ) ^ ℓ)⁻¹ := mul_le_mul (by norm_num) hpow_L (by positivity) (by norm_num)
    _ = 1 / (2 : ℝ) ^ ℓ := by rw [one_mul, inv_eq_one_div]
    _ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
        rw [show -(ℓ : ℝ) / 20480 = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (exp_div_20480_le_two_pow ℓ)

private theorem polylog_seed_bound {n p q m b : ℕ} (hn : 2 ^ 128 ≤ n)
    (hp_ub : p ≤ 2 * Nat.sqrt n) (hq_ub : q ≤ 2 * n) (hmb : m + b ≤ n) :
    let L := Nat.log 2 n; let LL := Nat.log 2 L; let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    p ^ (9 * r * L) * q ^ (2 * (ℓ + 1)) * 2 ^ (4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ) ≤
      2 ^ (4 * L ^ 7) := by
  intro L LL ℓ r
  obtain ⟨hL, hLL, hlin, _, hnlt, _, _⟩ := log_polylog_params hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin
  change n < 2 ^ (L + 1) at hnlt
  have hℓ_le : ℓ ≤ L ^ 2 / 8960 :=
    Nat.div_le_div_left (by omega : 8960 ≤ 1280 * LL) (by positivity)
  have hp_pow : p ≤ 2 ^ L := by
    have hp2_le : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
      have := Nat.sqrt_le n; nlinarith)
    have h4n : 4 * n < 2 ^ (L + 3) := by
      calc 4 * n < 4 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hnlt (by decide)
        _ = 2 ^ (L + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
    have hsq : p ^ 2 < (2 ^ L) ^ 2 := by
      rw [← pow_mul]
      exact (hp2_le.trans_lt h4n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq).le
  have h9rt : 9 * r * L ≤ L ^ 6 := by
    have hq : L ^ 2 / 8960 * 8960 ≤ L ^ 2 := Nat.div_mul_le_self _ _
    have hℓ_mul : ℓ * 8960 ≤ L ^ 2 := (Nat.mul_le_mul_right 8960 hℓ_le).trans hq
    have h9 : 9 * r ≤ L ^ 4 := by
      calc 9 * r = (9 * 48 * ℓ) * L ^ 2 := by dsimp [r]; ring
        _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = L ^ 4 := by ring
    calc 9 * r * L ≤ L ^ 4 * L := Nat.mul_le_mul_right L h9
      _ ≤ L ^ 4 * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = L ^ 6 := by ring
  have hp_term : p ^ (9 * r * L) ≤ 2 ^ (L ^ 7) := by
    calc p ^ (9 * r * L) ≤ (2 ^ L) ^ (L ^ 6) := by gcongr; exact Nat.one_le_two_pow
      _ = 2 ^ (L ^ 7) := by rw [← pow_mul, show L * L ^ 6 = L ^ 7 by ring]
  have hq_pow : q ≤ 2 ^ (L + 2) :=
    hq_ub.trans ((Nat.mul_le_mul_left 2 hnlt.le).trans (by rw [← pow_succ']))
  have hq_exp : (L + 2) * (2 * (ℓ + 1)) ≤ L ^ 7 := by
    have h2l : 2 * (ℓ + 1) ≤ L ^ 2 := by
      have hq : L ^ 2 / 8960 * 8960 ≤ L ^ 2 := Nat.div_mul_le_self _ _
      nlinarith
    have hL5 : L + 2 ≤ L ^ 5 := by
      have hL2 : L ≤ L ^ 2 := by nlinarith
      have hL4 : L ^ 2 ≤ L ^ 4 := by nlinarith
      nlinarith
    calc (L + 2) * (2 * (ℓ + 1)) ≤ L ^ 5 * L ^ 2 := Nat.mul_le_mul hL5 h2l
      _ = L ^ 7 := by ring
  have hq_term : q ^ (2 * (ℓ + 1)) ≤ 2 ^ (L ^ 7) := by
    calc q ^ (2 * (ℓ + 1)) ≤ (2 ^ (L + 2)) ^ (2 * (ℓ + 1)) := Nat.pow_le_pow_left hq_pow _
      _ = 2 ^ ((L + 2) * (2 * (ℓ + 1))) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (L ^ 7) := Nat.pow_le_pow_right (by decide) hq_exp
  have hew_exp : 4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ ≤ L ^ 7 := by
    have h10 : 10 * (m + b) ≤ 2 ^ (L + 5) := by
      calc 10 * (m + b) ≤ 10 * n := Nat.mul_le_mul_left 10 hmb
        _ ≤ 16 * 2 ^ (L + 1) := by nlinarith [hnlt.le]
        _ = 2 ^ (L + 5) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
    have hlog : Nat.log 2 (10 * (m + b)) ≤ L + 5 := by
      simpa [Nat.log_pow (by decide : 1 < 2) (L + 5)] using Nat.log_mono_right (b := 2) h10
    have hℓ_bound : ℓ ≤ L ^ 2 := Nat.div_le_self _ _
    have hL4 : L ^ 2 ≤ L ^ 4 := by nlinarith
    have hL6 : L ^ 4 ≤ L ^ 6 := by nlinarith
    have hL7 : L * L ^ 2 ≤ L ^ 7 := by nlinarith
    nlinarith
  calc p ^ (9 * r * L) * q ^ (2 * (ℓ + 1)) * 2 ^ (4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ)
      ≤ 2 ^ (L ^ 7) * 2 ^ (L ^ 7) * 2 ^ (L ^ 7) := by gcongr
    _ = 2 ^ (3 * L ^ 7) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (4 * L ^ 7) := Nat.pow_le_pow_right (by decide) (by omega)

open Classical in
/-- **CLY22 polylogarithmic-seed sharp `B₂` hash family (fixed `n`):**
for every `n ≥ 2 ^ 128`, with `L = Nat.log 2 n`, `LL = Nat.log 2 L`, and `ℓ = L ^ 2 / (1280 * LL)`,
there exists an `AlmostUniversalHashB2` family (not yet proved explicit/uniform in `n`) of `B₂`
circuit size at most `2 * n + n / (32 * LL) + 1`, collision probability at most
`5 * Real.exp (-ℓ / 20480)`, and seed cardinality at most `2 ^ (4 * L ^ 7)`.
Note that `5 * Real.exp (-ℓ / 20480) < 1` holds once `ℓ > 20480 * log 5` (e.g., `L ≥ 25000`). -/
theorem exists_polylogSharpHashB2_logSq {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    ∃ H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩,
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) := by
  intro L LL ℓ
  obtain ⟨hL, hLL, hlin, _, _, _, hℓ⟩ := log_polylog_params hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 16 * LL + 16 ≤ L at hlin; change 1 ≤ ℓ at hℓ
  have hsqrt_pos : Nat.sqrt n ≠ 0 := Nat.ne_of_gt (Nat.sqrt_pos.mpr (by omega))
  obtain ⟨p, hp_prime, hsqrt_lt, hp_ub⟩ := Nat.bertrand (Nat.sqrt n) hsqrt_pos
  obtain ⟨q, hq_prime, hn_lt_q, hq_ub⟩ := Nat.bertrand n (by omega)
  have _hp : Fact p.Prime := ⟨hp_prime⟩; have _hq : Fact q.Prime := ⟨hq_prime⟩
  have hnp2 : n < p ^ 2 :=
    (Nat.lt_succ_sqrt n).trans_le (by rw [sq]; exact Nat.mul_le_mul hsqrt_lt hsqrt_lt)
  have hp2_ub : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
    have := Nat.sqrt_le n; nlinarith)
  let m := n / L ^ 2; let b := n / L ^ 2; let d := 8 * L ^ 2 + 8
  let g := L / (16 * LL) + 3; let r := 48 * ℓ * L ^ 2; let m_ind := ℓ + 1
  have hL4 : 4 * L ^ 4 ≤ n := four_L4_le_n hn
  have hm_ge : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide); nlinarith)
  have hmb : m + b ≤ n := by
    have hq1 : m * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hL2 : 2 ≤ L ^ 2 := by nlinarith
    have : m + b = 2 * m := by ring
    nlinarith
  have hbq : b ≤ q := (Nat.div_le_self n _).trans hn_lt_q.le
  have hbr : 12 * m_ind * n ≤ b * r := by
    have hbn : n ≤ 2 * (b * L ^ 2) := by
      have hrem := Nat.mod_lt n (by nlinarith : 0 < L ^ 2)
      have hdiv := Nat.div_add_mod n (L ^ 2)
      change L ^ 2 * b + n % L ^ 2 = n at hdiv
      have hb : L ^ 2 ≤ b := hm_ge
      have hb1 : 1 ≤ b := le_trans (by nlinarith) hb
      nlinarith [Nat.mul_le_mul_left (L ^ 2) hb1]
    have hm_le : m_ind ≤ 2 * ℓ := by dsimp [m_ind]; omega
    calc 12 * m_ind * n ≤ 12 * (2 * ℓ) * (2 * (b * L ^ 2)) := by gcongr
      _ = b * r := by dsimp [r]; ring
  obtain ⟨hEdm, hball⟩ := polylog_ball_bound hn hp2_ub
  obtain ⟨H₁, hH₁_seed⟩ := exists_polylogModerateHashB2 (by omega) (by omega)
    (by omega : 1 ≤ L) (Nat.le_add_left 3 _ : 3 ≤ g) hnp2.le hbq hn_lt_q.le hq_ub hbr hEdm hball
  obtain ⟨H₂, hH₂_seed⟩ := exists_expanderWalkHashB2_seed_le (m + b) ℓ hℓ
  have hsize : 2 * n + ((m + b) * ℓ + 1) ≤ 2 * n + n / (32 * LL) + 1 := by
    have hq1 : m * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hq2 : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
    have hprod : (m + b) * ℓ * (32 * LL) ≤ n := by
      calc (m + b) * ℓ * (32 * LL) = m * (ℓ * (64 * LL)) := by dsimp [b]; ring
        _ ≤ m * (ℓ * (1280 * LL)) := by gcongr; omega
        _ ≤ m * L ^ 2 := Nat.mul_le_mul_left _ hq2
        _ ≤ n := hq1
    have hdiv : (m + b) * ℓ ≤ n / (32 * LL) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 32 * LL)).mpr hprod
    omega
  have herr : ((((1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L) +
        2 * ((1 : ℝ) / 2) ^ m_ind) + (1 - (1 : ℝ) / 20480) ^ ℓ)) ≤
      5 * Real.exp (-(ℓ : ℝ) / 20480) := by
    have ht1 := polylog_term1_le hn hnp2.le; have ht2 := polylog_feistel_term_le hn hnp2
    have ht3 : 2 * ((1 : ℝ) / 2) ^ m_ind ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
      have hm_eq : 2 * ((1 : ℝ) / 2) ^ m_ind = 1 / (2 : ℝ) ^ ℓ := by
        dsimp [m_ind]; rw [pow_succ', one_div_pow]; ring
      rw [hm_eq, show -(ℓ : ℝ) / 20480 = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (exp_div_20480_le_two_pow ℓ)
    have ht4 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
      have h1 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ (Real.exp (-(1 : ℝ) / 20480)) ^ ℓ :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 20480)]) ℓ
      rwa [← Real.exp_natCast_mul, show (ℓ : ℝ) * (-1 / 20480) = -(ℓ : ℝ) / 20480 by ring] at h1
    linarith [Real.exp_pos (-(ℓ : ℝ) / 20480)]
  refine ⟨(H₂.comp H₁).weaken hsize (NNReal.coe_le_coe.mp herr), ?_⟩
  refine ((AlmostUniversalHashB2.card_seed_weaken _ hsize _).trans
    (AlmostUniversalHashB2.card_seed_comp H₂ H₁)).trans_le ?_
  exact (Nat.mul_le_mul hH₁_seed.le hH₂_seed).trans (polylog_seed_bound hn hp_ub hq_ub hmb)

end PolylogSharpHash

end Cslib.MCSP.SharpMagnification
