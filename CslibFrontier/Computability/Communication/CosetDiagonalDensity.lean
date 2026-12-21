/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KRWUniversal
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coset Diagonal-Density Collapse for Deterministic Protocols on `KW_f ⋄_{KRW} U_n`

This file proves the diagonal-density collapse for deterministic two-party communication protocols
solving the hybrid Karchmer–Wigderson / universal-relation composition `KWUniversalCompose f n`
(`CslibFrontier/Computability/Communication/KRWUniversal.lean`, advancing `#40` on spine
`nc1-depth-krw`).

Given a non-constant outer function `f : BooleanFunction m` and any `(a, b)` with `f a = true` and
`f b = false`, let `S = {r : Fin m | a r ≠ b r}` be the non-empty set of differing outer
coordinates. Partitioning the diagonal block space `Fin m → BitString n` into `2 ^ (n * (m - 1))`
XOR-cosets of the diagonal subgroup on `S` (shifting all coordinates in `S` simultaneously by a
common `t : BitString n` while fixing coordinates outside `S`), any two distinct elements `Z, Z'` in
the same coset satisfy `Z r ≠ Z' r` for every `r ∈ S` and `Z r = Z' r` for every `r ∉ S`, so the
pair `((a, Z), (b, Z'))` satisfies the consistency promise of `KWUniversalCompose f n`.

Consequently, for every leaf `ℓ` of a deterministic protocol `p` solving `KWUniversalCompose f n`,
with output `(i, j) = p.leafOutput ℓ`:

* If `a i = b i`, each coset meets `diagLeafFiber p a b ℓ` in at most `1` point, giving
  `#(diagLeafFiber p a b ℓ) ≤ 2 ^ (n * (m - 1))` (density `≤ 2 ^ (-n)`).
* If `a i ≠ b i`, each coset meets `diagLeafFiber p a b ℓ` in at most `2` points (by pigeonhole
  on the single bit `Z i j : Bool`), giving `#(diagLeafFiber p a b ℓ) ≤ 2 * 2 ^ (n * (m - 1))`
  (density `≤ 2 ^ (-(n - 1))`).

It follows immediately that on a uniform diagonal input `Z ~ Unif(Fin m → BitString n)`, every leaf
has probability at most `2 ^ (-(n - 1))`, the transcript Shannon entropy is at least `n - 1`, and
`p` has at least `2 ^ (n - 1)` leaves (depth at least `n - 1`).

## Main definitions

* `Cslib.Communication.diagLeafFiber`: the set of diagonal block tuples `Z : Fin m → BitString n`
  on which `p` reaches leaf `ℓ` on inputs `((a, Z), (b, Z))`.
* `Cslib.Communication.diagLeafDist`: the leaf distribution of `p` on `((a, Z), (b, Z))` for
  uniform `Z : Fin m → BitString n`.

## Main results

* `Cslib.Communication.card_diagLeafFiber_le_of_eq`: exact `2 ^ (n * (m - 1))` bound when
  `a (p.leafOutput ℓ).1 = b (p.leafOutput ℓ).1`.
* `Cslib.Communication.card_diagLeafFiber_le_of_ne`: exact `2 * 2 ^ (n * (m - 1))` bound for
  every leaf.
* `Cslib.Communication.diagLeafDist_le_inv_two_pow_of_eq`,
  `Cslib.Communication.diagLeafDist_le_inv_two_pow_sub_one`: uniform diagonal leaf probability
  bounds (`≤ 2 ^ (-n)` when `a i = b i`, and `≤ 2 ^ (-(n - 1))` for all leaves).
* `Cslib.Communication.entropy_diagLeafDist_bind_of_sensitivity`: original mixture entropy bound
  `n - log₂(1 + q)` when each outer coordinate differs with probability at most `q`.
* `Cslib.Communication.sub_one_le_entropy_diagLeafDist`: uniform diagonal transcript Shannon
  entropy is at least `n - 1` (the single-pair `q = 1` specialization).
* `Cslib.Communication.two_pow_sub_one_le_leafCount_of_kwUniversalCompose`,
  `Cslib.Communication.sub_one_le_depth_of_kwUniversalCompose`: unconditional leaf-count
  (`2 ^ (n - 1) ≤ p.leafCount`) and depth (`n - 1 ≤ p.depth`) lower bounds.
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section CosetDiagonalDensity

variable {m n : ℕ}

/-- The diagonal fiber of leaf `ℓ` of protocol `p` at outer pair `(a, b)`: all block tuples
`Z : Fin m → BitString n` on which `p` reaches leaf `ℓ` on input `((a, Z), (b, Z))`. -/
def diagLeafFiber
    (p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n))
    (a b : BitString m) (ℓ : Fin p.leafCount) : Finset (Fin m → BitString n) :=
  Finset.univ.filter fun Z => p.leaf (a, Z) (b, Z) = ℓ

/-- The leaf distribution reached by `p` on `((a, Z), (b, Z))` for uniform
`Z : Fin m → BitString n`. -/
noncomputable def diagLeafDist
    (p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n))
    (a b : BitString m) : PMF (Fin p.leafCount) :=
  (PMF.uniformOfFintype (Fin m → BitString n)).map fun Z => p.leaf (a, Z) (b, Z)

/-- Relative to a fixed differing outer index `r₀`, the coset projection `cosetKey a b r₀ Z`
records `Z r` unchanged for `a r = b r`, and the XOR-difference `Z r + Z r₀` for `a r ≠ b r`. -/
private def cosetKey (a b : BitString m) (r₀ : Fin m) (Z : Fin m → BitString n) :
    {r : Fin m // r ≠ r₀} → BitString n :=
  fun r => if a r.val = b r.val then Z r.val else Z r.val + Z r₀

/-- Any two distinct block tuples `Z, Z'` sharing the same `cosetKey a b r₀` agree on all
coordinates where `a r = b r` and differ on all coordinates where `a r ≠ b r`. -/
private theorem coset_diff_and_eq {a b : BitString m} {r₀ : Fin m} (hr₀ : a r₀ ≠ b r₀)
    {Z Z' : Fin m → BitString n} (hkey : cosetKey a b r₀ Z = cosetKey a b r₀ Z') (hne : Z ≠ Z') :
    (∀ r : Fin m, a r = b r → Z r = Z' r) ∧ (∀ r : Fin m, a r ≠ b r → Z r ≠ Z' r) := by
  have heq_agree : ∀ r : Fin m, a r = b r → Z r = Z' r := by
    intro r hr
    have hne_r : r ≠ r₀ := fun h => hr₀ (h ▸ hr)
    have h := congrFun hkey ⟨r, hne_r⟩
    simpa only [cosetKey, ite_eq_left hr] using h
  have hshift_eq : ∀ r : Fin m, a r ≠ b r → Z r + Z r₀ = Z' r + Z' r₀ := by
    intro r hr
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      funext j
      exact (Bool.xor_self (Z r j)).trans (Bool.xor_self (Z' r j)).symm
    · have h := congrFun hkey ⟨r, hrr₀⟩
      simpa only [cosetKey, ite_eq_right hr] using h
  have hr₀_ne : Z r₀ ≠ Z' r₀ := by
    intro heq₀
    apply hne
    funext r
    by_cases hr : a r = b r
    · exact heq_agree r hr
    · have hs := hshift_eq r hr
      rw [heq₀] at hs
      exact add_right_cancel hs
  refine ⟨heq_agree, fun r hr heq_r => hr₀_ne ?_⟩
  have hs := hshift_eq r hr
  rw [heq_r] at hs
  exact add_left_cancel hs

/-- Cardinality of the coset-key space `{r : Fin m // r ≠ r₀} → BitString n` is
`2 ^ (n * (m - 1))`. -/
private theorem card_cosetKey_space (r₀ : Fin m) :
    Fintype.card ({r : Fin m // r ≠ r₀} → BitString n) = 2 ^ (n * (m - 1)) := by
  have hbit : Fintype.card (BitString n) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsub : Fintype.card {r : Fin m // r ≠ r₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Fintype.card_fun, hbit, hsub, ← pow_mul]

/-- Rectangle cross-evaluation: if `Z` and `Z'` both lie in `diagLeafFiber p a b ℓ`, then
`p.run (a, Z) (b, Z') = p.leafOutput ℓ`. -/
private theorem run_eq_leafOutput_of_mem_diagLeafFiber
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    {a b : BitString m} {ℓ : Fin p.leafCount} {Z Z' : Fin m → BitString n}
    (hZ : Z ∈ diagLeafFiber p a b ℓ) (hZ' : Z' ∈ diagLeafFiber p a b ℓ) :
    p.run (a, Z) (b, Z') = p.leafOutput ℓ := by
  have hA : (a, Z) ∈ p.leafAlice ℓ :=
    (Protocol.leaf_eq_iff.mp (Finset.mem_filter.mp hZ).2).1
  have hB : (b, Z') ∈ p.leafBob ℓ :=
    (Protocol.leaf_eq_iff.mp (Finset.mem_filter.mp hZ').2).2
  exact Protocol.run_eq_leafOutput hA hB

/-- **Case 1 of coset diagonal-density collapse (`a i = b i`):** if `p` solves
`KWUniversalCompose f n` on `f⁻¹(true) × f⁻¹(false)` and leaf `ℓ` outputs `(i, j)` with
`a i = b i`, then `diagLeafFiber p a b ℓ` has cardinality at most `2 ^ (n * (m - 1))`. -/
theorem card_diagLeafFiber_le_of_eq {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    {a b : BitString m} (ha : f a = true) (hb : f b = false)
    (ℓ : Fin p.leafCount) (hagree : a (p.leafOutput ℓ).1 = b (p.leafOutput ℓ).1) :
    (diagLeafFiber p a b ℓ).card ≤ 2 ^ (n * (m - 1)) := by
  have hab : a ≠ b := fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb))
  have hex : ∃ r₀ : Fin m, a r₀ ≠ b r₀ := by
    by_contra h; push Not at h; exact hab (funext h)
  obtain ⟨r₀, hr₀⟩ := hex
  have hinj : Set.InjOn (cosetKey a b r₀) (diagLeafFiber p a b ℓ : Set (Fin m → BitString n)) := by
    intro Z hZ Z' hZ' hkey
    by_contra hne
    obtain ⟨hce, hcd⟩ := coset_diff_and_eq hr₀ hkey hne
    have hsol := (kwUniversalCompose_iff.mp (hp (a, Z) ha (b, Z') hb)) ⟨ha, hb, hcd⟩
    rw [run_eq_leafOutput_of_mem_diagLeafFiber (Finset.mem_coe.mp hZ)
      (Finset.mem_coe.mp hZ')] at hsol
    have hZi : Z (p.leafOutput ℓ).1 = Z' (p.leafOutput ℓ).1 := hce _ hagree
    exact hsol (congrFun hZi (p.leafOutput ℓ).2)
  calc (diagLeafFiber p a b ℓ).card
      = ((diagLeafFiber p a b ℓ).image (cosetKey a b r₀)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({r : Fin m // r ≠ r₀} → BitString n) := Finset.card_le_univ _
    _ = 2 ^ (n * (m - 1)) := card_cosetKey_space r₀

/-- **Case 2 of coset diagonal-density collapse:** for every leaf `ℓ` of a deterministic protocol
`p` solving `KWUniversalCompose f n` on `f⁻¹(true) × f⁻¹(false)`, `diagLeafFiber p a b ℓ` has
cardinality at most `2 * 2 ^ (n * (m - 1))`. -/
theorem card_diagLeafFiber_le_of_ne {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    {a b : BitString m} (ha : f a = true) (hb : f b = false)
    (ℓ : Fin p.leafCount) :
    (diagLeafFiber p a b ℓ).card ≤ 2 * 2 ^ (n * (m - 1)) := by
  have hab : a ≠ b := fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb))
  have hex : ∃ r₀ : Fin m, a r₀ ≠ b r₀ := by
    by_contra h; push Not at h; exact hab (funext h)
  obtain ⟨r₀, hr₀⟩ := hex
  let proj : (Fin m → BitString n) → ({r : Fin m // r ≠ r₀} → BitString n) × Bool :=
    fun Z => (cosetKey a b r₀ Z, Z (p.leafOutput ℓ).1 (p.leafOutput ℓ).2)
  have hinj : Set.InjOn proj (diagLeafFiber p a b ℓ : Set (Fin m → BitString n)) := by
    intro Z hZ Z' hZ' hproj
    by_contra hne
    have hkey : cosetKey a b r₀ Z = cosetKey a b r₀ Z' := congrArg Prod.fst hproj
    have hbit : Z (p.leafOutput ℓ).1 (p.leafOutput ℓ).2 =
        Z' (p.leafOutput ℓ).1 (p.leafOutput ℓ).2 := congrArg Prod.snd hproj
    obtain ⟨_, hcd⟩ := coset_diff_and_eq hr₀ hkey hne
    have hsol := (kwUniversalCompose_iff.mp (hp (a, Z) ha (b, Z') hb)) ⟨ha, hb, hcd⟩
    rw [run_eq_leafOutput_of_mem_diagLeafFiber (Finset.mem_coe.mp hZ)
      (Finset.mem_coe.mp hZ')] at hsol
    exact hsol hbit
  calc (diagLeafFiber p a b ℓ).card
      = ((diagLeafFiber p a b ℓ).image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (({r : Fin m // r ≠ r₀} → BitString n) × Bool) := Finset.card_le_univ _
    _ = 2 ^ (n * (m - 1)) * 2 := by
        rw [Fintype.card_prod, card_cosetKey_space r₀, Fintype.card_bool]
    _ = 2 * 2 ^ (n * (m - 1)) := mul_comm _ _

/-- Exact probability mass of leaf `ℓ` under `diagLeafDist p a b`. -/
theorem diagLeafDist_apply_toReal
    (p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n))
    (a b : BitString m) (ℓ : Fin p.leafCount) :
    (diagLeafDist p a b ℓ).toReal =
      ((diagLeafFiber p a b ℓ).card : ℝ) / (2 : ℝ) ^ (n * m) := by
  classical
  have hcard : Fintype.card (Fin m → BitString n) = 2 ^ (n * m) := by
    have hbit : Fintype.card (BitString n) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Fintype.card_fun, hbit, Fintype.card_fin, ← pow_mul]
  have hfilt :
      (Finset.univ.filter fun Z : Fin m → BitString n => ℓ = p.leaf (a, Z) (b, Z)) =
        diagLeafFiber p a b ℓ := by
    ext Z
    simp only [diagLeafFiber, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  have hmass : diagLeafDist p a b ℓ =
      ((diagLeafFiber p a b ℓ).card : ℝ≥0∞) * (Fintype.card (Fin m → BitString n) : ℝ≥0∞)⁻¹ := by
    rw [diagLeafDist, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ← Finset.sum_filter, hfilt, Finset.sum_const,
      nsmul_eq_mul]
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- **Diagonal density bound (Case 1, `a i = b i`):** every leaf outputting a coordinate `i` with
`a i = b i` has diagonal probability at most `((2 : ℝ) ^ n)⁻¹`. -/
theorem diagLeafDist_le_inv_two_pow_of_eq {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    {a b : BitString m} (ha : f a = true) (hb : f b = false)
    (ℓ : Fin p.leafCount) (hagree : a (p.leafOutput ℓ).1 = b (p.leafOutput ℓ).1) :
    (diagLeafDist p a b ℓ).toReal ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact Bool.noConfusion (ha.symm.trans ((Subsingleton.elim a b) ▸ hb))
  rw [diagLeafDist_apply_toReal]
  have hle : ((diagLeafFiber p a b ℓ).card : ℝ) ≤ (2 : ℝ) ^ (n * (m - 1)) := by
    exact_mod_cast card_diagLeafFiber_le_of_eq hp ha hb ℓ hagree
  have hpow : (2 : ℝ) ^ (n * m) = (2 : ℝ) ^ (n * (m - 1)) * (2 : ℝ) ^ n := by
    rw [← pow_add]
    congr 1
    have : n * (m - 1) + n = n * m := by
      calc n * (m - 1) + n = n * (m - 1) + n * 1 := by ring
        _ = n * (m - 1 + 1) := (Nat.mul_add _ _ _).symm
        _ = n * m := by rw [Nat.sub_add_cancel hm]
    exact this.symm
  rw [hpow, div_le_iff₀ (by positivity)]
  calc ((diagLeafFiber p a b ℓ).card : ℝ)
      ≤ (2 : ℝ) ^ (n * (m - 1)) := hle
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (n * (m - 1)) * (2 : ℝ) ^ n) := by
        field_simp

/-- **Uniform diagonal leaf probability bound (min-entropy `≥ n - 1`):** every leaf has diagonal
probability at most `((2 : ℝ) ^ (n - 1))⁻¹`. -/
theorem diagLeafDist_le_inv_two_pow_sub_one {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    {a b : BitString m} (ha : f a = true) (hb : f b = false)
    (ℓ : Fin p.leafCount) :
    (diagLeafDist p a b ℓ).toReal ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact Bool.noConfusion (ha.symm.trans ((Subsingleton.elim a b) ▸ hb))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub, pow_zero, inv_one]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ ℓ)
  rw [diagLeafDist_apply_toReal]
  have hle : ((diagLeafFiber p a b ℓ).card : ℝ) ≤ 2 * (2 : ℝ) ^ (n * (m - 1)) := by
    exact_mod_cast card_diagLeafFiber_le_of_ne hp ha hb ℓ
  have hpow : (2 : ℝ) ^ (n * m) = 2 * (2 : ℝ) ^ (n * (m - 1)) * (2 : ℝ) ^ (n - 1) := by
    have hsplit : n * m = n * (m - 1) + (n - 1) + 1 := by
      have h1 : n * (m - 1) + n = n * m := by
        calc n * (m - 1) + n = n * (m - 1) + n * 1 := by ring
          _ = n * (m - 1 + 1) := (Nat.mul_add _ _ _).symm
          _ = n * m := by rw [Nat.sub_add_cancel hm]
      omega
    rw [hsplit, pow_succ, pow_add]
    ring
  rw [hpow, div_le_iff₀ (by positivity)]
  calc ((diagLeafFiber p a b ℓ).card : ℝ)
      ≤ 2 * (2 : ℝ) ^ (n * (m - 1)) := hle
    _ = ((2 : ℝ) ^ (n - 1))⁻¹ * (2 * (2 : ℝ) ^ (n * (m - 1)) * (2 : ℝ) ^ (n - 1)) := by
        field_simp

/-- **Mixture diagonal Shannon entropy lower bound (original):** given a finite distribution `μ`
over outer pairs `(a k, b k)` supported on `f⁻¹(true) × f⁻¹(false)` whose coordinate-flip
probability is at most `q` at every outer coordinate `i : Fin m`, the marginal diagonal leaf
distribution `μ.bind (fun k => diagLeafDist p (a k) (b k))` has Shannon entropy at least
`n - log₂(1 + q)`. Each leaf pays the factor-of-two penalty (`2 ^ (-(n - 1))` vs `2 ^ (-n)`) only
on outer pairs differing at its output coordinate; no correctness assumption is imposed on diagonal
inputs. -/
theorem entropy_diagLeafDist_bind_of_sensitivity {K : Type*} [Fintype K]
    {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    (μ : PMF K) {a b : K → BitString m}
    (ha : ∀ k ∈ μ.support, f (a k) = true) (hb : ∀ k ∈ μ.support, f (b k) = false) {q : ℝ}
    (hq : ∀ i, (∑ k, if a k i = b k i then 0 else (μ k).toReal) ≤ q) :
    (n : ℝ) - Real.logb 2 (1 + q) ≤
      entropy (μ.bind fun k => diagLeafDist p (a k) (b k)) := by
  let ν := fun k => diagLeafDist p (a k) (b k)
  rw [entropy_eq_sum_surprisal]
  refine Probability.PMF.le_sum_toReal_mul_of_support (μ.bind ν) fun ℓ hℓ => ?_
  let i := (p.leafOutput ℓ).1
  have hn : 1 ≤ n := Fin.pos (p.leafOutput ℓ).2
  have hq0 : 0 ≤ q := (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity).trans (hq i)
  have hpow : ((2 : ℝ) ^ (n - 1))⁻¹ = 2 * ((2 : ℝ) ^ n)⁻¹ := by
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [h2]
    field_simp
  have hmass : (μ.bind ν ℓ).toReal ≤ (1 + q) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [Probability.PMF.bind_apply_toReal]
    calc
      _ ≤ ∑ k, ((μ k).toReal + if a k i = b k i then 0 else (μ k).toReal) *
          ((2 : ℝ) ^ n)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k ∈ μ.support
        · by_cases he : a k i = b k i
          · rw [ite_eq_left he, add_zero]
            exact mul_le_mul_of_nonneg_left
              (diagLeafDist_le_inv_two_pow_of_eq hp (ha k hk) (hb k hk) ℓ he) ENNReal.toReal_nonneg
          · rw [ite_eq_right he, ← mul_two, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((diagLeafDist_le_inv_two_pow_sub_one hp (ha k hk) (hb k hk) ℓ).trans_eq hpow)
              ENNReal.toReal_nonneg
        · simp only [(μ.apply_eq_zero_iff k).mpr hk, ENNReal.toReal_zero, zero_mul, ite_self,
            add_zero, le_rfl]
      _ ≤ _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Probability.PMF.sum_toReal]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hq i)) (by positivity)
  have hpos : 0 < (μ.bind ν ℓ).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hℓ) (PMF.apply_ne_top _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hmass
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  change _ ≤ surprisal (μ.bind ν) ℓ
  rw [surprisal]
  linarith

/-- **Uniform diagonal Shannon entropy lower bound:** for every `(a, b) ∈ f⁻¹(true) × f⁻¹(false)`
and every deterministic protocol `p` solving `KWUniversalCompose f n`, the Shannon entropy of
the leaf reached on uniform diagonal inputs `((a, Z), (b, Z))` is at least `n - 1`. -/
theorem sub_one_le_entropy_diagLeafDist {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false})
    {a b : BitString m} (ha : f a = true) (hb : f b = false) :
    ((n - 1 : ℕ) : ℝ) ≤ entropy (diagLeafDist p a b) := by
  have hn : 1 ≤ n := Fin.pos (p.leafOutput ⟨0, p.leafCount_pos⟩).2
  have h := entropy_diagLeafDist_bind_of_sensitivity hp (PMF.pure ()) (a := fun _ => a)
    (b := fun _ => b) (fun _ _ => ha) (fun _ _ => hb) (q := 1) fun i => by
      simp only [Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one]
      split_ifs <;> norm_num
  rw [PMF.pure_bind, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.logb_self_eq_one (by norm_num)] at h
  simpa only [Nat.cast_sub hn, Nat.cast_one] using h

/-- Non-vacuity and strict-gain witness: on `OR₂` (`m = 2`, `n = 2`) with a uniform mixture over
two disjoint sensitive pairs (`q = 1 / 2`), an explicit protocol solves `KWUniversalCompose f 2`
and `entropy_diagLeafDist_bind_of_sensitivity` gives `2 - log₂(3/2) > 1`, strictly improving the
single-pair bound `n - 1 = 1`. -/
private example :
    ∃ (f : BooleanFunction 2)
      (p : Protocol (BitString 2 × (Fin 2 → BitString 2)) (BitString 2 × (Fin 2 → BitString 2))
        (Fin 2 × Fin 2))
      (a b : Fin 2 → BitString 2),
      p.Solves (KWUniversalCompose f 2) {u | f u.1 = true} {v | f v.1 = false} ∧
      ((2 - 1 : ℕ) : ℝ) < (2 : ℝ) - Real.logb 2 (1 + (1 / 2 : ℝ)) ∧
      (2 : ℝ) - Real.logb 2 (1 + (1 / 2 : ℝ)) ≤
        entropy ((PMF.uniformOfFintype (Fin 2)).bind fun k => diagLeafDist p (a k) (b k)) := by
  let f : BooleanFunction 2 := fun x => x 0 || x 1
  let blockProto : Fin 2 →
      Protocol (BitString 2 × (Fin 2 → BitString 2)) (BitString 2 × (Fin 2 → BitString 2))
        (Fin 2 × Fin 2) := fun i =>
    .alice (fun u => u.2 i 0)
      (.bob (fun v => v.2 i 0) (.output (i, 1)) (.output (i, 0)))
      (.bob (fun v => v.2 i 0) (.output (i, 0)) (.output (i, 1)))
  let p : Protocol (BitString 2 × (Fin 2 → BitString 2)) (BitString 2 × (Fin 2 → BitString 2))
      (Fin 2 × Fin 2) :=
    .alice (fun u => u.1 0) (blockProto 1) (blockProto 0)
  have hblock : ∀ (i : Fin 2) (u v : BitString 2 × (Fin 2 → BitString 2)), u.2 i ≠ v.2 i →
      DiffersAt (u.2 ((blockProto i).run u v).1) (v.2 ((blockProto i).run u v).1)
        ((blockProto i).run u v).2 := by
    intro i u v hne
    simp only [blockProto, Protocol.run]
    cases h0 : u.2 i 0 <;> cases h1 : v.2 i 0 <;>
      simp only [Bool.cond_false, Bool.cond_true, differsAt_iff]
    · exact fun heq => hne (funext fun j => by fin_cases j <;> simp [h0, h1, heq])
    · simp [h0, h1]
    · simp [h0, h1]
    · exact fun heq => hne (funext fun j => by fin_cases j <;> simp [h0, h1, heq])
  have hp : p.Solves (KWUniversalCompose f 2) {u | f u.1 = true} {v | f v.1 = false} := by
    intro u _ v _
    rw [kwUniversalCompose_iff]
    rintro ⟨hu', hv', hcons⟩
    simp only [f, Bool.or_eq_false_iff] at hv'
    cases hu0 : u.1 0 with
    | true =>
      simpa only [p, Protocol.run, hu0, Bool.cond_true] using
        hblock 0 u v (hcons 0 (by rw [hu0, hv'.1]; decide))
    | false =>
      simp only [f, hu0, Bool.false_or] at hu'
      simpa only [p, Protocol.run, hu0, Bool.cond_false] using
        hblock 1 u v (hcons 1 (by rw [hu', hv'.2]; decide))
  let a : Fin 2 → BitString 2 := fun k i => decide (i = k)
  let b : Fin 2 → BitString 2 := fun _ _ => false
  refine ⟨f, p, a, b, hp, ?_, ?_⟩
  · have hlt : Real.logb 2 (1 + (1 / 2 : ℝ)) < 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    norm_num
    linarith
  · refine entropy_diagLeafDist_bind_of_sensitivity hp (PMF.uniformOfFintype (Fin 2))
      (fun k _ => by fin_cases k <;> decide) (fun _ _ => rfl) fun i => ?_
    fin_cases i <;> simp [a, b, PMF.uniformOfFintype_apply]

/-- **Leaf-count lower bound:** every deterministic protocol solving `KWUniversalCompose f n` for
a non-constant outer function `f` has at least `2 ^ (n - 1)` leaves. -/
theorem two_pow_sub_one_le_leafCount_of_kwUniversalCompose {f : BooleanFunction m}
    (hf₁ : ∃ a, f a = true) (hf₀ : ∃ b, f b = false)
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false}) :
    2 ^ (n - 1) ≤ p.leafCount := by
  obtain ⟨a, ha⟩ := hf₁
  obtain ⟨b, hb⟩ := hf₀
  have hsum : (1 : ℝ) ≤ (p.leafCount : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
    calc (1 : ℝ) = ∑ ℓ : Fin p.leafCount, (diagLeafDist p a b ℓ).toReal :=
          (Probability.PMF.sum_toReal (diagLeafDist p a b)).symm
      _ ≤ ∑ _ℓ : Fin p.leafCount, ((2 : ℝ) ^ (n - 1))⁻¹ :=
          Finset.sum_le_sum fun ℓ _ => diagLeafDist_le_inv_two_pow_sub_one hp ha hb ℓ
      _ = (p.leafCount : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hreal : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (p.leafCount : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_right hsum (show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) by positivity)
    simpa [mul_assoc, inv_mul_cancel₀ (show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity)] using hmul
  exact_mod_cast hreal

/-- **Communication depth lower bound:** every deterministic protocol solving
`KWUniversalCompose f n` for a non-constant outer function `f` has depth at least `n - 1`. -/
theorem sub_one_le_depth_of_kwUniversalCompose {f : BooleanFunction m}
    (hf₁ : ∃ a, f a = true) (hf₀ : ∃ b, f b = false)
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) {u | f u.1 = true} {v | f v.1 = false}) :
    n - 1 ≤ p.depth := by
  have h1 := two_pow_sub_one_le_leafCount_of_kwUniversalCompose hf₁ hf₀ hp
  have h2 := p.leafCount_le_two_pow_depth
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans h2)

end CosetDiagonalDensity

end Cslib.Communication
