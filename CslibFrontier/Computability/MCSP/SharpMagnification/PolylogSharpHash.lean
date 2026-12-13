/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogPerm
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Probability.KWiseIndependent.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed-length sharp hash with a polylogarithmic seed

A step after CLY22 (not that theorem). The detector uses polynomial Feistel permutations
and limited-independence coordinate samples. Composing with an expander walk gives a
nonuniform hash at each sufficiently large input length. The seed has at most
`4 ⌊log₂ n⌋^7` bits and the collision factor is strictly below one.
The explicit, asymptotic construction remains open (#14011).

## Main results

* `exists_polylogSharpHashB2_logSq` gives the gate, seed and error bounds simultaneously.
* `polylogSharp_collision_lt_one` proves non-vacuity over the entire admitted range.


## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability Finset Fintype
open scoped ENNReal NNReal BigOperators
open Cslib.Crypto.LubyRackoff

section KWiseSampler

/-- Sample `b` coordinates in `Fin n` using a degree-`< k` polynomial hash over `ZMod q`. -/
private def kwiseSampleCoord {n b q k : ℕ} (hn : 0 < n) [Fact q.Prime] (key : Fin k → ZMod q)
    (j : Fin b) : Fin n :=
  ⟨(polynomialHash key (j.val : ZMod q)).val % n, Nat.mod_lt _ hn⟩

private theorem cast_injective {b q : ℕ} [Fact q.Prime] (hbq : b ≤ q) :
    Function.Injective (fun i : Fin b => (i.val : ZMod q)) := by
  intro i j h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hbq),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hbq)] at hv
  exact Fin.ext hv

/-- **Randomness-efficient coordinate sampling:** using a `2 * m_ind`-wise independent polynomial
over `ZMod q` (`b ≤ q`, `n ≤ q ≤ 2 * n`), `b` sampled coordinates miss a weight-`r` string
(`12 * m_ind * n ≤ b * r`) with probability at most `2 * (1 / 2) ^ m_ind`. -/
private theorem kwiseSample_miss_prob_le {n b q m_ind r : ℕ} (hn : 0 < n)
    [Fact q.Prime] (hbq : b ≤ q) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) {z : BitString n}
    (hr : r ≤ weight z) (hbr : 12 * m_ind * n ≤ b * r) :
    ((Finset.univ.filter fun key : Fin (2 * m_ind) → ZMod q =>
        ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false).card : ℝ) /
      (Fintype.card (Fin (2 * m_ind) → ZMod q) : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m_ind := by
  rw [← Finset.nnratCast_dens]
  by_cases hm : 1 ≤ m_ind
  case neg =>
    rw [show m_ind = 0 by omega, pow_zero, mul_one]
    exact le_trans (by exact_mod_cast Finset.dens_le_one : _ ≤ (1 : ℝ)) (by norm_num)
  classical
  let R : Finset (ZMod q) := (Finset.univ : Finset (Fin b)).image fun j : Fin b => (j.val : ZMod q)
  let ones := (Finset.univ.filter fun i => z i = true).image fun i => (i.val : ZMod q)
  let g := fun (_ y : ZMod q) => if y ∈ ones then (1 : ℝ) else 0
  let μ : ℝ := ∑ x ∈ R, (𝔼 y : ZMod q, g x y)
  have hμ_eq : μ = (b : ℝ) * ((weight z : ℝ) / q) := by
    have hc : #ones = weight z := card_image_of_injective _ (cast_injective hnq)
    have hR : #R = b := (card_image_of_injective _ (cast_injective hbq)).trans (Finset.card_fin b)
    simp only [μ, g, Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter,
      univ_inter, hc, ZMod.card, Finset.sum_const, nsmul_eq_mul, hR]
  have hμ_ge : 6 * (m_ind : ℝ) ≤ μ := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le hn hnq)
    rw [hμ_eq, mul_div_assoc', le_div_iff₀ hq_pos]
    have hnat : 6 * m_ind * q ≤ b * weight z := by
      refine le_trans ?_ (hbr.trans (Nat.mul_le_mul_left b hr))
      nlinarith [Nat.mul_le_mul_left m_ind hq2n]
    exact_mod_cast hnat
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  have h6 : 6 * (m_ind : ℝ) * μ ≤ μ ^ 2 := by nlinarith
  have hconc := dens_abs_sum_sub_expect_le_two_pow hm
    (isKWiseIndependentHash_polynomialHash (2 * m_ind) (F := ZMod q)) R g
    (fun _ _ y => by
      unfold g
      split <;> norm_num)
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
      apply ite_eq_right
      intro hmem
      obtain ⟨i, hi, he⟩ := mem_image.mp hmem
      have heq : kwiseSampleCoord hn key j = i := by
        apply Fin.ext
        simp only [kwiseSampleCoord, ← he, ZMod.val_natCast_of_lt (i.isLt.trans_le hnq),
          Nat.mod_eq_of_lt i.isLt]
      have hj := hkey.2 j
      rw [heq, (mem_filter.mp hi).2] at hj
      contradiction
    rw [Finset.sum_sub_distrib, hzero, zero_sub, abs_neg, abs_of_pos hμ_pos]
  exact (NNRat.cast_le.mpr (dens_le_dens hsub)).trans hconc

end KWiseSampler

section ModeratePolylogHash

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
    (hn : 1 ≤ n) (ht : 1 ≤ t)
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
    have hdiv := card_div_prod_le_of_mul collSet _ hcard_le
    have heul := feistel3IterPerm_eulerian_prob_le e hcyc hinj hmem hSx_ne ht hkr le_rfl
    exact hdiv.trans (heul.trans (le_add_of_nonneg_right (by positivity)))
  · have hS0_ge : r ≤ S₀.card := by
      rw [Finset.card_map] at hkr
      exact le_of_not_ge hkr
    let W_set := Finset.univ.filter fun key : Qseed =>
      ∀ j : Fin b, (x + y) (kwiseSampleCoord hn key j) = false
    have hcard_le : collSet.card ≤ Fintype.card Kseed * W_set.card := by
      have hsub : collSet ⊆ (Finset.univ : Finset Kseed) ×ˢ W_set := fun s hs =>
        mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          ((polylogModerate_coll_iff hn hnp2 e edgeMap detRows detCircuit hdet hrows x y s.1 s.2).mp
            (mem_filter.mp hs).2).2⟩⟩
      simpa only [card_product, card_univ] using card_le_card hsub
    have hdiv := card_div_prod_le_of_mul_left collSet _ hcard_le
    exact hdiv.trans ((kwiseSample_miss_prob_le hn hbq hnq hq2n hS0_ge hbr).trans
      (le_add_of_nonneg_left (by positivity)))

open Classical in
/-- A step after CLY22 (not that theorem). The explicit construction is open (#14011).
Combining a high-girth 1-detector with iterated 3-round Luby–Rackoff permutations over
`ZMod p × ZMod p` (`n ≤ p ^ 2`) and `k`-wise independent coordinate sampling over `ZMod q` gives
an unconditional `B₂` almost-universal hash of size `2 * n` and `p ^ (9 * r * t) * q ^ (2 * m_ind)`
seeds. -/
private theorem exists_polylogModerateHashB2 {n m b d g r t m_ind p q : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hg : 3 ≤ g)
    [Fact p.Prime] [Fact q.Prime] (hnp2 : n ≤ p ^ 2) (hbq : b ≤ q) (hnq : n ≤ q)
    (hq2n : q ≤ 2 * n) (hbr : 12 * m_ind * n ≤ b * r) (hEdm : p ^ 2 ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) :
    ∃ H : AlmostUniversalHashB2 n (m + b) (2 * n)
        ⟨(1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
          (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ t) +
          2 * ((1 : ℝ) / 2) ^ m_ind, by positivity⟩,
      @Fintype.card H.seed H.fintype = p ^ (9 * r * t) * q ^ (2 * m_ind) := by
  obtain ⟨G, hcard, _, hcyc⟩ := exists_highGirth_simpleGraph hg hball hEdm
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq])
  obtain ⟨edgeMap, detRows, detCircuit, hinj, hmem, hrows, hdet⟩ :=
    exists_incidence_detCircuit hn hcard (fun ks i =>
      e.symm (feistel3IterPerm p (3 * r) t ks (e (Fin.castLE hnp2 i))))
  let Seed := (Fin t → Fin 3 → Fin (3 * r) → ZMod p) × (Fin (2 * m_ind) → ZMod q)
  refine ⟨{
    seed := Seed
    circuit := fun s => b2CircuitAppendCoords (detCircuit s.1) (kwiseSampleCoord hn s.2)
    size_le := fun s => (size_b2CircuitAppendCoords _ _).symm ▸ (hdet s.1).2
    universal := IsUniversalHash.of_card_div_le fun x y hxy =>
      polylogModerate_coll_div_le hn ht hnp2 hbq hnq hq2n hbr hcyc
        e edgeMap hinj hmem detRows detCircuit (fun ks => (hdet ks).1) hrows hxy }, ?_⟩
  simp only [Seed, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card, ← pow_mul]
  congr 1
  congr 1
  ring

end ModeratePolylogHash

section PolylogSharpHash

private theorem log_scale {L : ℕ} (hL : 32768 ≤ L) : 2048 * Nat.log 2 L ≤ L := by
  have grow (k : ℕ) (hk : 15 ≤ k) : 2048 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  exact (grow _ (Nat.le_log_of_pow_le (by decide) hL)).trans
    (Nat.pow_log_le_self _ (by omega))

private theorem polylog_length_le {L : ℕ} (hL : 32768 ≤ L) :
    40960 ≤ L ^ 2 / (1280 * Nat.log 2 L) := by
  let k := Nat.log 2 L
  have hk : 15 ≤ k := Nat.le_log_of_pow_le (by decide) hL
  have hlin : 2048 * k ≤ L := log_scale hL
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  change 40960 * (1280 * k) ≤ L ^ 2
  nlinarith [Nat.mul_le_mul hlin hL]

/-- At every admitted length the collision factor is strictly smaller than one. -/
theorem polylogSharp_collision_lt_one {n : ℕ} (hn : 32768 ≤ Nat.log 2 n) :
    let L := Nat.log 2 n
    let ℓ : ℕ := L ^ 2 / (1280 * Nat.log 2 L)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 := by
  intro L ℓ
  have hL : 32768 ≤ L := hn
  have h : 40960 ≤ ℓ := polylog_length_le hL
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have he : 5 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine he.trans_le (Real.exp_le_exp.mpr ?_)
  linarith [show (40960 : ℝ) ≤ ℓ by exact_mod_cast h]

private theorem detector_radius {L LL : ℕ} (hLL : 7 ≤ LL) :
    128 * (48 * (L ^ 2 / (1280 * LL)) * L ^ 2) ≤ L ^ 4 := by
  have h := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
  have := Nat.mul_le_mul_left (L ^ 2 / (1280 * LL)) (show 128 * 48 ≤ 1280 * LL by omega)
  nlinarith [Nat.mul_le_mul_right (L ^ 2) (this.trans h)]

private theorem polylog_term1_le {n p : ℕ} (hn : 2 ^ 128 ≤ n) (hnp2 : n ≤ p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    let α := (L / (16 * LL) + 3 - 1) / 2
    1 / (((p ^ 2 - r + α).choose α : ℕ) : ℝ) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r α
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hα : α = L / (32 * LL) + 1 := by
    unfold α
    rw [show 32 * LL = 16 * LL * 2 by ring, ← Nat.div_div_eq_div_mul L (16 * LL) 2]
    generalize L / (16 * LL) = t
    omega
  have hpos : 1 ≤ α := hα.symm ▸ Nat.succ_pos _
  have hle : α ≤ L := by
    rw [hα]
    exact Nat.div_lt_self (by omega) (by omega)
  refine detector_error_le hn hpos hle ?_ ?_
  · have hleft : L ≤ 3 * (L / 2) := by omega
    have hright : L ≤ 32 * LL * α := by
      rw [hα, Nat.mul_succ, Nat.mul_comm (32 * LL) (L / _)]
      exact (Nat.lt_div_mul_add (by omega : 0 < 32 * LL)).le
    have hm : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 1280 * LL)
    change ℓ * _ ≤ L / 2 * α * _
    nlinarith [Nat.mul_le_mul hleft hright, Nat.zero_le (L / 2 * α * LL)]
  · have hr : 128 * r ≤ L ^ 4 := detector_radius hLL
    have := four_mul_log_pow_four_le hn
    unfold L at *
    omega

private theorem polylog_feistel_term_le {n p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hlarge : 32768 ≤ Nat.log 2 n) (hnp2 : n < p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ r
  change 32768 ≤ L at hlarge
  have hLL : 15 ≤ LL := by nat_log
  have hlin : 2048 * LL ≤ L := log_scale hlarge
  have hr : r ≤ L ^ 4 := by
    have : 128 * r ≤ L ^ 4 := detector_radius (by omega : 7 ≤ LL)
    omega
  have hbase : 3 * r ^ 2 * 2 ^ (L / 16) ≤ p := by
    have hLlt : L < 2 ^ (LL + 1) := by nat_log
    have h2L : 2 ^ L ≤ n := by nat_log
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine le_trans ?_ hnp2.le
    nat_log
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by nlinarith)
  have hstep : 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2) ≤
      ((2 : ℝ) ^ (L / 16))⁻¹ := by
    have hch : 2 * r.choose 2 ≤ r ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ _).trans (by nlinarith [Nat.sub_le r 1])
    have hch' : 2 * (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hch
    have hd : (r.choose 2 : ℝ) / p ^ 2 ≤ (r.choose 2 : ℝ) / p :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
    refine le_trans (b := 3 * (r : ℝ) ^ 2 / p) ?_ ?_
    · calc
        _ ≤ 2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p) := by gcongr
        _ = 3 * (2 * (r.choose 2 : ℝ)) / p := by ring
        _ ≤ _ := by gcongr
    · rw [← one_div, div_le_div_iff₀ (by linarith : 0 < (p : ℝ)) (by positivity), one_mul]
      exact_mod_cast hbase
  have hℓ : ℓ ≤ L / 16 * L := by
    have h := Nat.div_mul_le_self (L ^ 2) (1280 * LL)
    have h1 := Nat.mul_le_mul_left ℓ (show 32 ≤ 1280 * LL by omega)
    nlinarith [Nat.mul_le_mul_right L (show L ≤ 32 * (L / 16) by omega), h1.trans h]
  rw [neg_div, Real.exp_neg]
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
  refine (pow_le_pow_left₀ (by positivity) hstep L).trans ?_
  rw [inv_pow, ← pow_mul]
  exact inv_anti₀ (Real.exp_pos _) ((real_exp_div_le_two_pow ℓ).trans
    (pow_le_pow_right₀ (by norm_num) hℓ))

private theorem polylog_seed_bound {n p q m b : ℕ} (hn : 2 ^ 128 ≤ n)
    (hp_ub : p ≤ 2 * Nat.sqrt n) (hq_ub : q ≤ 2 * n) (hmb : m + b ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let r := 48 * ℓ * L ^ 2
    p ^ (9 * r * L) * q ^ (2 * (ℓ + 1)) * 2 ^ (4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ) ≤
      2 ^ (4 * L ^ 7) := by
  intro L LL ℓ r
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hp : p ≤ 2 ^ (L + 2) := by
    refine hp_ub.trans ((Nat.mul_le_mul_left 2 (Nat.sqrt_le_self n)).trans ?_)
    nat_log
  have hq : q ≤ 2 ^ (L + 2) := by nat_log
  have hℓ : ℓ ≤ L ^ 2 := Nat.div_le_self _ _
  have hr : 128 * r ≤ L ^ 4 := detector_radius hLL
  have ha : (L + 2) * (9 * r * L) ≤ L ^ 7 := by
    have := Nat.mul_le_mul (show L + 2 ≤ L ^ 2 by nlinarith)
      (Nat.mul_le_mul_right L (show 9 * r ≤ L ^ 4 by omega))
    nlinarith only [this]
  have hb : (L + 2) * (2 * (ℓ + 1)) ≤ L ^ 7 := by
    have h5 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlow : 2 * (ℓ + 1) ≤ L ^ 3 := by nlinarith [Nat.mul_le_mul_right (L ^ 2) hL]
    have := Nat.mul_le_mul (show L + 2 ≤ L ^ 2 by nlinarith) (hlow.trans h5)
    nlinarith only [this]
  have hc : 4 * (Nat.log 2 (10 * (m + b)) + 1) + 4 * ℓ ≤ L ^ 7 := by
    have hlog : Nat.log 2 (10 * (m + b)) ≤ L + 5 := by nat_log
    have h3 : L ^ 3 ≤ L ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_right (L ^ 2) hL]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left hp (9 * r * L)) (Nat.pow_le_pow_left hq (2 * (ℓ + 1))))).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem moderate_parameters {n p ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hp : p ^ 2 ≤ 4 * n)
    (hℓ : 1 ≤ ℓ) :
    let L := Nat.log 2 n
    let m := n / L ^ 2
    m + m ≤ n ∧ 12 * (ℓ + 1) * n ≤ m * (48 * ℓ * L ^ 2) ∧
      p ^ 2 ≤ (8 * L ^ 2 + 8) * m / 2 := by
  intro L m
  have hL : 128 ≤ L := by nat_log
  have hL4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
  have hm : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hlo : m * L ^ 2 ≤ n := Nat.div_mul_le_self n _
  have hhi : n < m * L ^ 2 + L ^ 2 := Nat.lt_div_mul_add (by positivity)
  have hn' : n ≤ 2 * (m * L ^ 2) := by nlinarith
  have h2 : 2 ≤ L ^ 2 := by nlinarith
  refine ⟨by nlinarith [Nat.mul_le_mul_left m h2], ?_, ?_⟩
  · have := Nat.mul_le_mul (show 12 * (ℓ + 1) ≤ 24 * ℓ by omega) hn'
    nlinarith only [this]
  · rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith

private theorem polylog_error {n p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hlarge : 32768 ≤ Nat.log 2 n) (hnp2 : n < p ^ 2) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := L ^ 2 / (1280 * LL)
    let g := L / (16 * LL) + 3
    let r := 48 * ℓ * L ^ 2
    let m_ind := ℓ + 1
    ((((1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2)) ^ L) +
        2 * ((1 : ℝ) / 2) ^ m_ind) + (1 - (1 : ℝ) / 20480) ^ ℓ)) ≤
      5 * Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL ℓ g r m_ind
  have ht1 := polylog_term1_le hn hnp2.le
  have ht2 := polylog_feistel_term_le hn hlarge hnp2
  have ht3 : 2 * ((1 : ℝ) / 2) ^ m_ind ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    have hm_eq : 2 * ((1 : ℝ) / 2) ^ m_ind = 1 / (2 : ℝ) ^ ℓ := by
      dsimp [m_ind]
      rw [pow_succ', one_div_pow]
      ring
    rw [hm_eq, show -(ℓ : ℝ) / 20480 = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
  have ht4 := expanderWalk_error_le ℓ
  linarith [Real.exp_pos (-(ℓ : ℝ) / 20480)]

open Classical in
/-- A step after CLY22 (not that theorem). At each fixed length we obtain a hash with
polylogarithmic seed length and collision factor below one. Explicit uniform evaluation
and the asymptotic endpoints remain open (#14011). -/
theorem exists_polylogSharpHashB2_logSq {n : ℕ} (hn : 32768 ≤ Nat.log 2 n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩,
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) := by
  intro L LL ℓ
  refine ⟨polylogSharp_collision_lt_one hn, ?_⟩
  have hlarge : 32768 ≤ L := hn
  have hℓ : 1 ≤ ℓ := le_trans (by decide) (polylog_length_le hlarge)
  have hn : 2 ^ 128 ≤ n := by
    have hpos : n ≠ 0 := by
      rintro rfl
      simp at hn
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 128 ≤ L)).trans
      (Nat.pow_log_le_self _ hpos)
  have hLL : 7 ≤ LL := by nat_log
  have hsqrt_pos : Nat.sqrt n ≠ 0 := Nat.ne_of_gt (Nat.sqrt_pos.mpr (by omega))
  obtain ⟨p, hp_prime, hsqrt_lt, hp_ub⟩ := Nat.bertrand (Nat.sqrt n) hsqrt_pos
  obtain ⟨q, hq_prime, hn_lt_q, hq_ub⟩ := Nat.bertrand n (by omega)
  have _hp : Fact p.Prime := ⟨hp_prime⟩
  have _hq : Fact q.Prime := ⟨hq_prime⟩
  have hnp2 : n < p ^ 2 :=
    (Nat.lt_succ_sqrt n).trans_le (by simpa only [sq] using Nat.mul_le_mul hsqrt_lt hsqrt_lt)
  have hp2_ub : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
    have := Nat.sqrt_le n
    nlinarith)
  let m := n / L ^ 2
  let b := n / L ^ 2
  let d := 8 * L ^ 2 + 8
  let g := L / (16 * LL) + 3
  obtain ⟨hmb, hbr, hEdm⟩ := moderate_parameters hn hp2_ub hℓ
  have hbq : b ≤ q := (Nat.div_le_self n _).trans hn_lt_q.le
  have hball : (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
    apply sharp_ball_bound hn
    · change 2 * (8 * L ^ 2 + 8) + 1 ≤ 32 * L ^ 2
      nlinarith
    · exact Nat.add_le_add_right (Nat.div_le_div_left (by omega : 8 * LL ≤ 16 * LL)
        (by omega : 0 < 8 * LL)) 1
  obtain ⟨H₁, hH₁_seed⟩ := exists_polylogModerateHashB2 (by omega)
    (by omega : 1 ≤ L) (Nat.le_add_left 3 _ : 3 ≤ g) hnp2.le hbq hn_lt_q.le hq_ub hbr hEdm hball
  obtain ⟨H₂, hH₂_seed⟩ := exists_expanderWalkHashB2_seed_le (m + b) ℓ hℓ
  have hsize : 2 * n + ((m + b) * ℓ + 1) ≤ 2 * n + n / (32 * LL) + 1 := by
    have hq1 : m * L ^ 2 ≤ n := Nat.div_mul_le_self _ _
    have hq2 : ℓ * (1280 * LL) ≤ L ^ 2 := Nat.div_mul_le_self _ _
    have hdiv : (m + b) * ℓ ≤ n / (32 * LL) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      unfold b
      change (m + m) * ℓ * (32 * LL) ≤ n
      nlinarith [Nat.mul_le_mul_left m hq2, Nat.zero_le (m * ℓ * LL)]
    omega
  have herr := polylog_error hn hlarge hnp2
  refine ⟨(H₂.comp H₁).weaken hsize (NNReal.coe_le_coe.mp herr), ?_⟩
  refine ((AlmostUniversalHashB2.card_seed_weaken _ hsize _).trans
    (AlmostUniversalHashB2.card_seed_comp H₂ H₁)).trans_le ?_
  exact (Nat.mul_le_mul hH₁_seed.le hH₂_seed).trans (polylog_seed_bound hn hp_ub hq_ub hmb)

end PolylogSharpHash

end Cslib.MCSP.SharpMagnification
