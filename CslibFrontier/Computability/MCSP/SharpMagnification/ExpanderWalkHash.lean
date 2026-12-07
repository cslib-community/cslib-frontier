/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expander-Walk Linear Hash and Full CLY22 `2n + O(n / log log n)` Magnification

This module completes the unconditional construction of CLY22's linear
`2n + O(n / log log n)`-size `exp(-Ω(log² n / log log n))`-almost-universal `B₂` hash family
(Chen, Li, and Yang, CCC 2022, ECCC TR22-086, Constructions 4–5 and Theorems 1.1 & 3.9), and
instantiates the sharp hardness magnification bridges in `SharpMagnification.lean` without any
abstract hash hypothesis:

1. **Expander-walk linear hash `Hexpw` (`exists_expanderWalkHashB2`, CLY22 Lemma 3.5):**
   Combining an AGHP `1/10`-biased powering space
   (`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`) with a walk on the lazy `16`-regular
   shear-translation expander `(Cslib.RotationMap.shearTranslation (2 ^ w)).lazy` yields an
   `AlmostUniversalHashB2 n ℓ (n * ℓ + 1) ((1 - 1 / 20480) ^ ℓ)` family.
2. **Composed sharp hash (`exists_sharpAlmostUniversalHashB2`,
   `exists_sharpAlmostUniversalHashB2_logSq`):**
   Composing `exists_moderateHashB2` (`HighGirthDetector.lean`) with `exists_expanderWalkHashB2`
   via `AlmostUniversalHashB2.comp` yields, for all `n ≥ 2 ^ 128` and `ℓ = L ^ 2 / (64 * LL)`
   (`L = Nat.log 2 n`, `LL = Nat.log 2 L`), a linear `AlmostUniversalHashB2 n ℓ` family of `B₂`
   circuit size at most `2 * n + n / (32 * LL) + 1` and collision probability at most
   `3 * Real.exp (-ℓ / 20480)`.
3. **Unconditional sharp magnification (`exists_hard_hashedImage_of_hard_probabilisticB2_sharp`,
   `exists_hard_hashedObstruction_of_isB2Obstruction_sharp`, `mcspSquare_sharp_magnification`):**
   Direct instantiations of `SharpMagnification.lean`'s contrapositive magnification theorems at the
   unconditional `2n + O(n / log log n)` circuit-size threshold.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.RotationMap Cslib.Probability
open Cslib.MCSP.Restrictions Finset
open scoped NNReal

section ExpanderWalkHash

open Classical in
private theorem dens_mask_parityOn_le_of_smallBias {n w : ℕ}
    (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (hw : 10 * n ≤ 2 ^ w) (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (Finset.dens (Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      parityOn S (g (e v)) = false) : ℝ) ≤ 3 / 5 := by
  let B := Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
    parityOn S (g (e v)) = false
  have hbias := (abs_le.mp (hg S hS)).2
  rw [bias_uniformOfFintype_map, Fintype.expect_equiv e.symm
    (fun s => chi ℝ S (g s)) (fun v => chi ℝ S (g (e v))) (fun s => by simp)] at hbias
  have hchi_eq : ∀ v : ZMod (2 ^ w) × ZMod (2 ^ w),
      chi ℝ S (g (e v)) = 2 * (if v ∈ B then (1 : ℝ) else 0) - 1 := by
    intro v
    rw [chi_eq_signVal_parityOn]
    cases hpar : parityOn S (g (e v)) <;> simp [B, hpar]
    norm_num
  have hexp : Finset.univ.expect (fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      chi ℝ S (g (e v))) = 2 * (Finset.dens B : ℝ) - 1 := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (2 ^ w) × ZMod (2 ^ w)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    simp_rw [hchi_eq]
    rw [Finset.expect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    rw [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
    simp only [div_eq_inv_mul]
    rw [mul_sub, inv_mul_cancel₀ hcard_pos.ne']
    ring
  have h10 : ((n - 1 : ℕ) / 2 ^ w : ℝ) ≤ 1 / 10 := by
    have hpow : (0 : ℝ) < 2 ^ w := by positivity
    rw [div_le_iff₀ hpow]
    have hle : ((n - 1 : ℕ) : ℝ) * 10 ≤ (2 ^ w : ℝ) := by
      have : (n - 1) * 10 ≤ 2 ^ w := by omega
      exact_mod_cast this
    linarith
  change (Finset.dens B : ℝ) ≤ 3 / 5
  rw [hexp] at hbias
  linarith

open Classical in
private theorem expanderWalk_coll_div_le {n w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (hw : 10 * n ≤ 2 ^ w) (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    (rows : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Fin ℓ → Finset (Fin n))
    (hrows : rows = fun p j => Finset.univ.filter fun i =>
      g (e ((shearTranslation (2 ^ w)).lazy.walkAt p j.val)) i = true)
    (circOfSeed : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ p, (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x))
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y).card : ℝ) /
      (Fintype.card ((ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))) : ℝ) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
  subst hrows
  let z : BitString n := x + y
  let S : Finset (Fin n) := Finset.univ.filter fun i => z i = true
  have hS_ne : S.Nonempty := xorSupport_nonempty hxy
  let mask := g ∘ e
  let G := (shearTranslation (2 ^ w)).lazy
  let B : Finset (ZMod (2 ^ w) × ZMod (2 ^ w)) :=
    Finset.univ.filter fun v => parityOn S (mask v) = false
  have hcoll_eq : ∀ p,
      ((circOfSeed p).eval fullInterpretation x = (circOfSeed p).eval fullInterpretation y) ↔
      (∀ i ≤ ℓ - 1, G.walkAt p i ∈ B) := by
    intro p
    rw [hcirc p x, hcirc p y, funext_iff]
    dsimp only
    constructor
    · intro h i hi
      have hpar_z : parityOn {k | g (e (G.walkAt p i)) k = true} z = false := by
        have hj := h ⟨i, by omega⟩
        change parityOn {k | g (e (G.walkAt p i)) k = true} (x + y) = false
        rw [parityOn_add, hj, Bool.xor_self]
      have hswap : parityOn S (mask (G.walkAt p i)) =
          parityOn {k | g (e (G.walkAt p i)) k = true} z := by
        rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
        rfl
      exact mem_filter.mpr ⟨mem_univ _, hswap.trans hpar_z⟩
    · intro h j
      have hv := mem_filter.mp (h j.val (by omega))
      have hswap : parityOn {k | g (e (G.walkAt p j.val)) k = true} z =
          parityOn S (mask (G.walkAt p j.val)) := by
        rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
        rfl
      have hpar_z : parityOn {k | g (e (G.walkAt p j.val)) k = true} (x + y) = false :=
        hswap.trans hv.2
      rw [parityOn_add] at hpar_z
      cases h1 : parityOn {k | g (e (G.walkAt p j.val)) k = true} x <;>
        cases h2 : parityOn {k | g (e (G.walkAt p j.val)) k = true} y <;> simp_all
  have hB : (Finset.dens B : ℝ) ≤ 3 / 5 := dens_mask_parityOn_le_of_smallBias g hg hw e hS_ne
  have hwalk := G.dens_filter_forall_walkAt_mem_le_pow (B := fun _ => B) (μ := 3 / 5)
    (fun _ => hB) (by norm_num) (ℓ - 1)
  have hspec := spectralExpansion_lazy_shearTranslation_le (2 ^ w)
  have hstep : (3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5) ≤ 1 - 1 / 20480 := by linarith
  have hpow_le : ((3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5)) ^ ((ℓ - 1) + 1) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
    rw [show (ℓ - 1) + 1 = ℓ by omega]
    exact pow_le_pow_left₀ (by have := G.spectralExpansion_nonneg; positivity) hstep ℓ
  have hfilt : (Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y) =
      Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact hcoll_eq p
  rw [show ((Finset.univ.filter fun p => _).card : ℝ) / _ =
      (Finset.dens (Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B) : ℝ) by
    rw [hfilt, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]]
  exact hwalk.trans hpow_le

open Classical in
/-- Expander-walk linear `B₂` almost-universal hash family together with its polylogarithmic
seed cardinality bound `2 ^ (4 * (Nat.log 2 (10 * n) + 1) + 4 * ℓ)`. -/
theorem exists_expanderWalkHashB2_seed_le (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ H : AlmostUniversalHashB2 n ℓ (n * ℓ + 1)
        ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩,
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * (Nat.log 2 (10 * n) + 1) + 4 * ℓ) := by
  let w : ℕ := Nat.log 2 (10 * n) + 1
  have hw_ne : w ≠ 0 := Nat.succ_ne_zero _
  have hw_lt : 10 * n < 2 ^ w := Nat.lt_pow_succ_log_self (by omega) (10 * n)
  have _inst : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hw_ne
  let e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w) :=
    Fintype.equivOfCardEq (by
      simp [Fintype.card_prod, ZMod.card, Fintype.card_bool, two_mul, pow_add])
  let G := (shearTranslation (2 ^ w)).lazy
  let Seed := (ZMod (2 ^ w) × ZMod (2 ^ w)) × (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))
  let rows : Seed → Fin ℓ → Finset (Fin n) := fun p j =>
    Finset.univ.filter fun i => g (e (G.walkAt p j.val)) i = true
  let circOfSeed : Seed → Circuit (fullSignature 2 Bool) n ℓ := fun p =>
    Classical.choose (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  have hcirc_spec : ∀ p,
      (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x) ∧
        (circOfSeed p).size ≤ n * ℓ + 1 :=
    fun p => Classical.choose_spec (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  refine ⟨{
    seed := Seed
    circuit := circOfSeed
    size_le := fun p => (hcirc_spec p).2
    universal := isUniversalHash_uniform_of_card_div_le fun x y hxy =>
      expanderWalk_coll_div_le hℓ hw_lt.le g hg e rows rfl
        circOfSeed (fun p => (hcirc_spec p).1) hxy }, ?_⟩
  have hcard : Fintype.card Seed = 2 ^ (2 * w + 4 * (ℓ - 1)) := by
    simp only [Seed, Fintype.card_prod, Fintype.card_pi, Fintype.card_sum, Fintype.card_bool,
      ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (4 * 2 + 4 * 2 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  rw [hcard]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Classical in
/-- CLY22 Construction 4 & Lemma 3.5: expander-walk linear almost-universal hash family of `B₂`
circuit size at most `n * ℓ + 1` and collision probability at most `(1 - 1 / 20480) ^ ℓ`. -/
theorem exists_expanderWalkHashB2 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nonempty (AlmostUniversalHashB2 n ℓ (n * ℓ + 1)
      ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩) :=
  let ⟨H, _⟩ := exists_expanderWalkHashB2_seed_le n ℓ hℓ
  ⟨H⟩

end ExpanderWalkHash

section ComposedSharpHash

/-- Non-asymptotic composition of `exists_moderateHashB2` and `exists_expanderWalkHashB2`
(CLY22 Theorem 3.9). -/
theorem exists_sharpAlmostUniversalHashB2_of_params {n m b d g r ℓ : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hg : 3 ≤ g) (hEdm : n ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (hℓ : 1 ≤ ℓ) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + ((m + b) * ℓ + 1))
      ⟨1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        Real.exp (-(b * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ,
        add_nonneg (add_nonneg (by positivity) (by positivity)) (pow_nonneg (by norm_num) ℓ)⟩) := by
  obtain ⟨H₁⟩ := exists_moderateHashB2 hn hb hbn hg hEdm hball (r := r)
  obtain ⟨H₂⟩ := exists_expanderWalkHashB2 (m + b) ℓ hℓ
  exact ⟨(H₂.comp H₁).weaken le_rfl (le_of_eq (NNReal.eq rfl))⟩

private theorem prod_range_sub_eq_factorial :
    ∀ b : ℕ, ∏ j ∈ Finset.range b, (b - j) = b.factorial
  | 0 => by simp
  | b + 1 => by
    rw [Finset.prod_range_succ' (fun j => b + 1 - j) b, Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    simpa [Nat.succ_sub_succ] using prod_range_sub_eq_factorial b

private theorem nat_pow_le_pow_mul_choose {a b : ℕ} (hba : b ≤ a) :
    a ^ b ≤ b ^ b * a.choose b := by
  have hpt : ∀ j ∈ Finset.range b, (b - j) * a ≤ b * (a - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : j ≤ b := hj.le
    have hj2 : j ≤ a := hj1.trans hba
    zify [hj1, hj2]
    nlinarith
  have hprod := Finset.prod_le_prod (s := Finset.range b) hpt
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, prod_range_sub_eq_factorial, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hmul : b.factorial * a ^ b ≤ b.factorial * (b ^ b * a.choose b) := by
    calc
      b.factorial * a ^ b = b.factorial * a ^ b := rfl
      _ ≤ b ^ b * (b.factorial * a.choose b) := hprod
      _ = b.factorial * (b ^ b * a.choose b) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos b)

/-- Lower bound on binomial coefficients: `(a / b) ^ b ≤ a.choose b` for `1 ≤ b ≤ a`. -/
theorem real_div_pow_le_choose {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ((a : ℝ) / b) ^ b ≤ (a.choose b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ b := by positivity
  rw [div_pow, div_le_iff₀ hb_pos, mul_comm]
  exact_mod_cast nat_pow_le_pow_mul_choose hba

private theorem seven_mul_add_fifteen_le_two_pow :
    ∀ k : ℕ, 7 ≤ k → 7 * k + 15 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk7 : k + 1 = 7
    · rw [hk7]; norm_num
    · have ih := seven_mul_add_fifteen_le_two_pow k (by omega)
      have hlt : k < 2 ^ k := Nat.lt_pow_self (a := 2) (by decide)
      have h2k : 7 ≤ 2 ^ k := by omega
      rw [pow_succ']
      omega

private theorem log_params_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    128 ≤ L ∧ 7 ≤ LL ∧ 7 * LL + 15 ≤ L ∧ 2 ^ L ≤ n ∧ L < 2 ^ (LL + 1) := by
  intro L LL
  have hL : 128 ≤ L := by
    simpa [Nat.log_pow (by decide : 1 < 2) 128] using Nat.log_mono_right (b := 2) hn
  have hLL : 7 ≤ LL := by
    simpa [Nat.log_pow (by decide : 1 < 2) 7] using Nat.log_mono_right (b := 2) hL
  have h2LL : 2 ^ LL ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hlin : 7 * LL + 15 ≤ L := (seven_mul_add_fifteen_le_two_pow LL hLL).trans h2LL
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLlt : L < 2 ^ (LL + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  exact ⟨hL, hLL, hlin, h2L, hLlt⟩

private theorem pow_two_log_pow_lt {L LL : ℕ} (k : ℕ) (hk : k ≠ 0) (hLlt : L < 2 ^ (LL + 1)) :
    L ^ k < 2 ^ (k * LL + k) := by
  calc
    L ^ k < (2 ^ (LL + 1)) ^ k := Nat.pow_lt_pow_left hLlt hk
    _ = 2 ^ (k * LL + k) := by rw [← pow_mul]; ring_nf

private theorem four_mul_log_pow_four_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    4 * (Nat.log 2 n) ^ 4 ≤ n := by
  set L := Nat.log 2 n
  set LL := Nat.log 2 L
  obtain ⟨_, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hL4 := pow_two_log_pow_lt 4 (by decide) hLlt
  have h4pow : 4 * 2 ^ (4 * LL + 4) = 2 ^ (4 * LL + 6) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
  calc
    4 * L ^ 4 ≤ 4 * 2 ^ (4 * LL + 4) := Nat.mul_le_mul_left 4 hL4.le
    _ = 2 ^ (4 * LL + 6) := h4pow
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := h2L

private theorem sharp_r_le_half {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    2 * ℓ * (Nat.log 2 n) ^ 2 ≤ n / 2 := by
  set L := Nat.log 2 n
  set LL := Nat.log 2 L
  change ℓ ≤ L ^ 2 / (64 * LL) at hℓ_ub
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hℓ_mul : ℓ * (64 * LL) ≤ L ^ 2 := by
    calc
      ℓ * (64 * LL) ≤ (L ^ 2 / (64 * LL)) * (64 * LL) := Nat.mul_le_mul_right _ hℓ_ub
      _ ≤ L ^ 2 := Nat.div_mul_le_self _ _
  have hℓ_le : ℓ ≤ L ^ 2 := by
    have h64 : 1 ≤ 64 * LL := by omega
    calc
      ℓ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * (64 * LL) := Nat.mul_le_mul_left _ h64
      _ ≤ L ^ 2 := hℓ_mul
  have h4r : 2 * (2 * ℓ * L ^ 2) ≤ n := by
    have hL4 := four_mul_log_pow_four_le hn
    calc
      2 * (2 * ℓ * L ^ 2) = 4 * ℓ * L ^ 2 := by ring
      _ ≤ 4 * L ^ 2 * L ^ 2 := by gcongr
      _ = 4 * L ^ 4 := by ring
      _ ≤ n := hL4
  omega

private theorem sharp_ball_bound {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    (2 * (2 * L ^ 2 + 2) + 1) ^ (L / (8 * LL) + 3 - 2) ≤ (n / L ^ 2) / 2 := by
  intro L LL
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hL2 := pow_two_log_pow_lt 2 (by decide) hLlt
  have hbase : 2 * (2 * L ^ 2 + 2) + 1 ≤ 2 ^ (2 * LL + 5) := by
    have h1 : 1 ≤ L ^ 2 := by nlinarith
    have h8 : 2 * (2 * L ^ 2 + 2) + 1 ≤ 8 * L ^ 2 := by nlinarith
    have hpow : 2 ^ (2 * LL + 5) = 8 * 2 ^ (2 * LL + 2) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; ring_nf
    exact h8.trans (hpow ▸ Nat.mul_le_mul_left 8 hL2.le)
  have hexp : (2 * LL + 5) * (L / (8 * LL) + 1) + (2 * LL + 3) ≤ L := by
    have h1 : 2 * LL + 5 ≤ 3 * LL := by omega
    have hmul : (2 * LL + 5) * (L / (8 * LL)) ≤ (3 * LL) * (L / (8 * LL)) :=
      Nat.mul_le_mul_right _ h1
    have hdiv : 8 * ((3 * LL) * (L / (8 * LL))) ≤ 3 * L := by
      calc
        8 * ((3 * LL) * (L / (8 * LL))) = 3 * (8 * LL * (L / (8 * LL))) := by ring
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (Nat.mul_div_le L (8 * LL))
    have h38 : (2 * LL + 5) * (L / (8 * LL)) ≤ 3 * L / 8 :=
      hmul.trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by linarith))
    have hmul_add : (2 * LL + 5) * (L / (8 * LL) + 1) =
        (2 * LL + 5) * (L / (8 * LL)) + (2 * LL + 5) := by ring
    have hdiv38 : 8 * (3 * L / 8) ≤ 3 * L := Nat.mul_div_le (3 * L) 8
    omega
  have hm_pow : 2 ^ (L - (2 * LL + 3)) ≤ (n / L ^ 2) / 2 := by
    have h2L2 : 2 * L ^ 2 ≤ 2 ^ (2 * LL + 3) := by
      rw [show 2 ^ (2 * LL + 3) = 2 * 2 ^ (2 * LL + 2) by rw [pow_succ']]
      exact Nat.mul_le_mul_left 2 hL2.le
    have hsub : 2 * L ^ 2 * 2 ^ (L - (2 * LL + 3)) ≤ n := by
      calc
        2 * L ^ 2 * 2 ^ (L - (2 * LL + 3))
          ≤ 2 ^ (2 * LL + 3) * 2 ^ (L - (2 * LL + 3)) := Nat.mul_le_mul_right _ h2L2
        _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
        _ ≤ n := h2L
    have hL2_pos : 0 < L ^ 2 * 2 := by nlinarith
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le hL2_pos]
    linarith
  have hpow_g : (2 * (2 * L ^ 2 + 2) + 1) ^ (L / (8 * LL) + 3 - 2) ≤
      2 ^ (L - (2 * LL + 3)) := by
    calc
      (2 * (2 * L ^ 2 + 2) + 1) ^ (L / (8 * LL) + 3 - 2)
        ≤ (2 ^ (2 * LL + 5)) ^ (L / (8 * LL) + 1) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((2 * LL + 5) * (L / (8 * LL) + 1)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (L - (2 * LL + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hpow_g.trans hm_pow

private theorem sharp_alpha_ell_bounds {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let α := (L / (8 * LL) + 3 - 1) / 2
    1 ≤ α ∧ α ≤ L ∧ ℓ ≤ (L / 2) * α := by
  intro L LL α
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change ℓ ≤ L ^ 2 / (64 * LL) at hℓ_ub
  set q := L / (8 * LL)
  have hα_def : α = (q + 2) / 2 := rfl
  have hα_pos : 1 ≤ α := by
    rw [hα_def, Nat.le_div_iff_mul_le (by decide)]
    exact Nat.le_add_left 2 q
  have hα_le_L : α ≤ L := by
    have hq : q ≤ L := Nat.div_le_self L (8 * LL)
    rw [hα_def]; omega
  have hα_div : L ≤ 16 * LL * α := by
    have hdiv := Nat.lt_div_mul_add (a := L) (b := 8 * LL) (by omega)
    change L < q * (8 * LL) + 8 * LL at hdiv
    have hα_ge : q + 1 ≤ 2 * α := by rw [hα_def]; omega
    nlinarith
  have hℓ_exp : ℓ ≤ (L / 2) * α := by
    have hℓ_mul : ℓ * (64 * LL) ≤ L ^ 2 :=
      (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
    have hLhalf : L - 1 ≤ 2 * (L / 2) := by omega
    have hL1 : L - 1 + 1 = L := by omega
    have hhalf : ℓ * (32 * LL) ≤ L ^ 2 / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [hℓ_mul])
    have hdiv2 : L ^ 2 / 2 ≤ (L - 1) * L := Nat.div_le_of_le_mul (by nlinarith)
    have hLhalf2 : (L - 1) * L ≤ 2 * (L / 2) * (16 * LL * α) := Nat.mul_le_mul hLhalf hα_div
    have h32 : ℓ * (32 * LL) ≤ (L / 2) * α * (32 * LL) := by linarith [hhalf, hdiv2, hLhalf2]
    exact Nat.le_of_mul_le_mul_right h32 (by omega)
  exact ⟨hα_pos, hα_le_L, hℓ_exp⟩

private theorem real_exp_div_le_two_pow (ℓ : ℕ) : Real.exp ((ℓ : ℝ) / 20480) ≤ (2 : ℝ) ^ ℓ := by
  have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    Real.exp ((ℓ : ℝ) / 20480) ≤ Real.exp ((ℓ : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ ℓ := by positivity
      linarith
    _ = (Real.exp (1 / 2 : ℝ)) ^ ℓ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 ℓ

private theorem sharp_error_term1_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL g r
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  let α := (g - 1) / 2
  obtain ⟨hα_pos, hα_le_L, hℓ_exp⟩ := sharp_alpha_ell_bounds hn hℓ_ub
  have hrn : r ≤ n / 2 := sharp_r_le_half hn hℓ_ub
  have hnr : 2 ^ (L - 1) ≤ n - r + α := by
    have h2L1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ']; congr 1; omega
    omega
  have ha_div : (2 : ℝ) ^ (L / 2) ≤ ((n - r + α : ℕ) : ℝ) / α := by
    have hexp_le : L / 2 + (LL + 1) ≤ L - 1 := by omega
    have hpow_nat : 2 ^ (L / 2) * α ≤ n - r + α :=
      (Nat.mul_le_mul_left _ (hα_le_L.trans hLlt.le)).trans
        ((pow_add 2 (L / 2) (LL + 1)).symm ▸ (Nat.pow_le_pow_right (by decide) hexp_le).trans hnr)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < α)]
    exact_mod_cast hpow_nat
  have hpow_choose : (2 : ℝ) ^ ℓ ≤ ((n - r + α).choose α : ℝ) := by
    calc
      (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((L / 2) * α) := pow_le_pow_right₀ (by norm_num) hℓ_exp
      _ = ((2 : ℝ) ^ (L / 2)) ^ α := by rw [pow_mul]
      _ ≤ (((n - r + α : ℕ) : ℝ) / α) ^ α := pow_le_pow_left₀ (by positivity) ha_div α
      _ ≤ ((n - r + α).choose α : ℝ) := real_div_pow_le_choose hα_pos (Nat.le_add_left _ _)
  rw [show (-(ℓ : ℝ) / 20480) = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((real_exp_div_le_two_pow ℓ).trans hpow_choose)

private theorem sharp_error_terms_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let m := n / L ^ 2
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
      Real.exp (-(m * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ ≤
      3 * Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL m g r
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have ht3 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    have h1 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ (Real.exp (-(1 : ℝ) / 20480)) ^ ℓ :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 20480)]) ℓ
    rwa [← Real.exp_natCast_mul, show (ℓ : ℝ) * (-1 / 20480) = -(ℓ : ℝ) / 20480 by ring] at h1
  have ht2 : Real.exp (-(m * r : ℝ) / (2 * n)) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    apply Real.exp_le_exp.mpr
    have hm_lower : n ≤ 2 * (m * L ^ 2) := by
      have hdiv_mod := Nat.div_add_mod n (L ^ 2)
      have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
      change L ^ 2 * m + n % L ^ 2 = n at hdiv_mod
      nlinarith
    have hmr_n : ℓ * n ≤ 2 * (m * r) := by
      calc
        ℓ * n ≤ ℓ * (2 * (m * L ^ 2)) := Nat.mul_le_mul_left ℓ hm_lower
        _ = m * r := by dsimp only [r]; ring
        _ ≤ 2 * (m * r) := by omega
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith [hmr_n, show (0 : ℝ) < n by positivity]
  have ht1 := sharp_error_term1_le hn hℓ_ub
  linarith

open Classical in
/-- **CLY22 Theorem 3.9 (explicit `2n + o(n)` almost-universal `B₂` hash family):**
for every `n ≥ 2 ^ 128` and output length `1 ≤ ℓ ≤ L ^ 2 / (64 * LL)` (where `L = Nat.log 2 n`
and `LL = Nat.log 2 L`), there exists an unconditional `AlmostUniversalHashB2` family of `B₂`
circuit size `2 * n + 2 * (n / L ^ 2) * ℓ + 1` and collision probability
`3 * Real.exp (-ℓ / 20480)`. -/
theorem exists_sharpAlmostUniversalHashB2 {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + 2 * (n / (Nat.log 2 n) ^ 2) * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  let m := n / L ^ 2
  let b := n / L ^ 2
  let d := 2 * L ^ 2 + 2
  let g := L / (8 * LL) + 3
  let r := 2 * ℓ * L ^ 2
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hbn : b ≤ n := Nat.div_le_self n (L ^ 2)
  have hEdm : n ≤ d * m / 2 := by
    have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
    have hdiv := Nat.div_add_mod n (L ^ 2)
    change L ^ 2 * m + n % L ^ 2 = n at hdiv
    have hdm : d * m = 2 * L ^ 2 * m + 2 * m := by dsimp only [d]; ring
    have h2n : 2 * n ≤ d * m := by nlinarith
    omega
  have hg3 : 3 ≤ g := Nat.le_add_left 3 (L / (8 * LL))
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_of_params
    (by omega) (by nlinarith) hbn hg3 hEdm (sharp_ball_bound hn) hℓ (r := r)
  have hsize_eq : 2 * n + ((m + b) * ℓ + 1) = 2 * n + 2 * (n / L ^ 2) * ℓ + 1 := by
    dsimp only [m, b]; ring
  exact ⟨H.weaken hsize_eq.le (NNReal.coe_le_coe.mp (sharp_error_terms_le hn hℓ_ub))⟩

/-- **CLY22 Theorem 1.1 instantiation at `ℓ = L ^ 2 / (64 * LL)`:**
unconditional linear `AlmostUniversalHashB2` family of `B₂` circuit size at most
`2 * n + n / (32 * LL) + 1` and super-polynomially small collision probability
`3 * Real.exp (-ℓ / 20480)`. -/
theorem exists_sharpAlmostUniversalHashB2_logSq {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  have hℓ_pos : 1 ≤ ℓ := by
    dsimp only [ℓ]
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2 hn hℓ_pos le_rfl
  have hsize : 2 * n + 2 * (n / L ^ 2) * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hq1 : (n / L ^ 2) * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hq2 : ℓ * (64 * LL) ≤ L ^ 2 := Nat.div_mul_le_self (L ^ 2) (64 * LL)
    have hprod : 2 * (n / L ^ 2) * ℓ * (32 * LL) ≤ n := by
      calc
        2 * (n / L ^ 2) * ℓ * (32 * LL) = (n / L ^ 2) * (ℓ * (64 * LL)) := by ring
        _ ≤ (n / L ^ 2) * L ^ 2 := Nat.mul_le_mul_left _ hq2
        _ ≤ n := hq1
    have hdiv : 2 * (n / L ^ 2) * ℓ ≤ n / (32 * LL) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 32 * LL)).mpr hprod
    exact Nat.add_le_add (Nat.add_le_add_left hdiv _) le_rfl
  exact ⟨H.weaken hsize le_rfl⟩

end ComposedSharpHash

section UnconditionalMagnification

/-- **Unconditional CLY22 Theorem 4.1 contrapositive core at `2n + n / (32 * log log n) + 1`:**
if a `S`-sparse function `f : BitString n → Bool` (`n ≥ 2 ^ 128`) has no `ProbabilisticB2Circuit`
of size `2 * n + n / (32 * LL) + 1 + sizeD` with one-sided error `≤ S * (3 * exp (-ℓ / 20480))`,
then some `ℓ`-bit hashed image of `f` requires De Morgan circuits of size strictly greater than
`sizeD`. -/
theorem exists_hard_hashedImage_of_hard_probabilisticB2_sharp {n sizeD S : ℕ} (hn : 2 ^ 128 ≤ n)
    {f : BitString n → Bool} (hSparse : (acceptingTables f).card ≤ S)
    (hHard :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit n (2 * n + n / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hv⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard
  exact ⟨H, v, hv⟩

/-- **Unconditional CLY22 Theorem 4.5 explicit-obstruction bootstrapping:**
any `IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target` (`n ≥ 2 ^ 128`) with
`|S| * (|S| - 1) * (3 * exp (-ℓ / 20480)) < 1` forces an `ℓ`-bit hashed obstruction target of
`B₂` and De Morgan circuit complexity strictly greater than `sizeD`. -/
theorem exists_hard_hashedObstruction_of_isB2Obstruction_sharp {n sizeD : ℕ} (hn : 2 ^ 128 ≤ n)
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (hObs :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target)
    (hEps :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (64 * LL)
      ((S.card * (S.card - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hB2, hDM⟩ := exists_seed_hashedObstruction_hard H hObs hEps
  exact ⟨H, v, hB2, hDM⟩

/-- **Unconditional `mcspSquare` sharp magnification at `2N + N / (32 * log m) + 1`:**
for truth-table length `N = 2 ^ m` (`m ≥ 128`), if `mcspSquare m` has no `ProbabilisticB2Circuit`
of size `2 * 2 ^ m + 2 ^ m / (32 * Nat.log 2 m) + 1 + sizeD` within one-sided error
`2 ^ descriptionBitBound m * (3 * Real.exp (-ℓ / 20480))`, then some `ℓ`-bit hashed slice
(`ℓ = m ^ 2 / (64 * Nat.log 2 m)`) has De Morgan complexity strictly greater than `sizeD`. -/
theorem mcspSquare_sharp_magnification {m sizeD : ℕ} (hm : 128 ≤ m)
    (hHard :
      let LL : ℕ := Nat.log 2 m
      let ℓ : ℕ := m ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P (mcspSquare m)
          (((2 ^ descriptionBitBound m : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity Boolean.interpretation (single (hashedImage (mcspSquare m) H v)) := by
  have hn : 2 ^ 128 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
  have helper : ∀ (L : ℕ), L = Nat.log 2 (2 ^ m) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
         ¬ ComputesWithOneSidedError P (mcspSquare m)
           (((2 ^ descriptionBitBound m : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
           ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
         sizeD < complexity Boolean.interpretation (single (hashedImage (mcspSquare m) H v))) := by
    intro L hL hHardL
    subst hL
    exact exists_hard_hashedImage_of_hard_probabilisticB2_sharp hn
      (card_accepting_mcspSquare_le m) hHardL
  exact helper m hlog.symm hHard

end UnconditionalMagnification

end Cslib.MCSP.SharpMagnification
