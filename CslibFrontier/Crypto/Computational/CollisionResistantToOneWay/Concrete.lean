/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Card

/-!
# Concrete Security Transfers and Single-Inversion Bounds for Collision-Resistant to One-Way

This module develops concrete-security `Game.SuccWithin` transfers and information-theoretic
collision lower bounds over `CslibFrontier/Crypto/Computational/CollisionResistantToOneWay.lean`.

## Main definitions

* `Cslib.Crypto.CollisionResistantToOneWay.WithinPolyClock`: explicit `(c, d)` polynomial halting
  clock class `c * (n + m + 1) ^ d` over `ComputesInTime`.
* `Cslib.Crypto.CollisionResistantToOneWay.preimageCollisionFinder`: one-query collision finder
  from an arbitrary preimage solver `k → H k x → ProbComp (List Bool)`.

## Main results

* `Cslib.Crypto.CollisionResistantToOneWay.computesInTimeOn_sampleList`: `BitString.sampleList m`
  halts explicitly within `m + 1` steps via `uniformListMachine`.
* `Cslib.Crypto.CollisionResistantToOneWay.computesInTime_finder`,
  `Cslib.Crypto.CollisionResistantToOneWay.withinTimeUpTo_finder`: halting runtime realizations for
  the collision finder `finder`.
* `Cslib.Crypto.CollisionResistantToOneWay.succWithin_inversionGame_keyDigest_of_collisionGame`,
  `Cslib.Crypto.CollisionResistantToOneWay.succWithin_inversionGame_keyDigest_of_withinPolyClock`:
  concrete `Game.SuccWithin` CR-to-OWF reductions with additive preimage loss
  `(1 / 2 : ℝ≥0) ^ (m / 3)`.
* `Cslib.Crypto.CollisionResistantToOneWay.succProbability_collisionGame_finder_ge`,
  `Cslib.Crypto.CollisionResistantToOneWay.not_succWithin_collisionGame_of_inverter`: single-call
  inversion-to-collision lower bound and concrete `SuccWithin` refutation over arbitrary `{Within}`
  admitting `finder`.
* `Cslib.Crypto.CollisionResistantToOneWay.exists_isCollision_of_card_lt`,
  `Cslib.Crypto.CollisionResistantToOneWay.exists_isCollision_of_length_lt`,
  `Cslib.Crypto.CollisionResistantToOneWay.succProbability_eq_preimage_le`,
  `Cslib.Crypto.CollisionResistantToOneWay.succProbability_collision_preimageFinder_key_ge`,
  `Cslib.Crypto.CollisionResistantToOneWay.succProbability_collisionGame_of_preimageInverter_ge`,
  `Cslib.Crypto.CollisionResistantToOneWay.not_succWithin_collisionGame_of_preimageInverter`:
  Pigeonhole collision existence and fiber-counting preimage collision lower bounds for any
  compressing hash function.
-/

@[expose] public section

namespace Cslib.Crypto.CollisionResistantToOneWay

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Explicit Halting Runtime Certificates -/

/-- Uniform bit-string sampling `BitString.sampleList m` halts explicitly within `m + 1` steps
on the unary encoding of `m`. -/
theorem computesInTimeOn_sampleList :
    ComputesInTimeOn encUnary encBits (fun m => m + 1) BitString.sampleList := by
  refine ⟨0, Unit, inferInstance, Turing.MultiTapePTM.uniformListMachine, fun m => ?_⟩
  have hlen : (encUnary m).length = m := by simp only [encUnary_apply, List.length_replicate]
  refine ⟨?_, ?_⟩
  · rw [BitString.eval_sampleList, encBits, Function.Embedding.coe_refl, PMF.map_id]
    simpa only [hlen] using (Turing.MultiTapePTM.eval_uniformListMachine (encUnary m)).symm
  · have hh := Turing.MultiTapePTM.uniformListMachine_halted (encUnary m)
    rw [hlen] at hh
    exact hh

/-- Every `IsPPT` adversary paired with a polynomial-time hash family yields a `ComputesInTime`
halting clock for `finder H adversary r` with polynomially bounded step schedule. -/
theorem computesInTime_finder {H : List Bool → List Bool → List Bool} {adversary : Inverter}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hadversary : IsPPT encBits adversary) (r : ℕ) :
    ∃ t : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      ComputesInTime (encProd encBits encBits) t (finder H adversary r) :=
  isPPT_iff_exists_polyBounded_computesInTime.mp (isPPT_finder hH hadversary r)

/-- Polynomial-time `H` and `IsPPT` inverter realize `finder H adversary r` within
`Game.WithinTimeUpTo` at every parameter `n` and input-length bound `auxLen`. -/
theorem withinTimeUpTo_finder {H : List Bool → List Bool → List Bool} {adversary : Inverter}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hadversary : IsPPT encBits adversary) (r : ℕ) (auxLen : ℕ → ℕ) :
    ∃ t : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      ∀ n, Game.WithinTimeUpTo (encProd encBits encBits) auxLen n
        ((Finset.range (auxLen n + 1)).sup (t n)) (finder H adversary r) := by
  obtain ⟨t, htPoly, htComp⟩ := computesInTime_finder hH hadversary r
  refine ⟨t, htPoly, fun n => ⟨t, fun m hm => ?_, htComp⟩⟩
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-! ### Concrete `Game.SuccWithin` CR → OWF Reductions -/

/-- General concrete CR-to-OWF reduction in `Game.SuccWithin`: if `(H k m).length = k.length`
and `collisionGame H` has concrete bound `δc` under `WithinCol`, then `inversionGame (keyDigest H)`
has concrete bound `δc (m / 3) (mapRes m r) + (1 / 2) ^ (m / 3)` under any `WithinInv` whose
instances map into `WithinCol` via `finder`. -/
theorem succWithin_inversionGame_keyDigest_of_collisionGame
    {ResCol ResInv : Type*} {WithinCol : ℕ → ResCol → CollisionFinder → Prop}
    {WithinInv : ℕ → ResInv → Inverter → Prop}
    {H : List Bool → List Bool → List Bool}
    (hLen : ∀ key message : List Bool, (H key message).length = key.length)
    {δc : ℕ → ResCol → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n)) WithinCol δc)
    (mapRes : ℕ → ResInv → ResCol)
    (hreduce : ∀ m res inv, WithinInv m res inv →
      WithinCol (m / 3) (mapRes m res) (finder H inv (m % 3))) :
    Game.SuccWithin
      (fun inv m => ProbComp.eval (inversionGame (keyDigest H) inv m))
      WithinInv
      (fun m res => δc (m / 3) (mapRes m res) + (1 / 2 : ℝ≥0) ^ (m / 3)) := by
  intro m res inv hInv
  have hm : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
  have hr : m % 3 < 3 := Nat.mod_lt m (by decide)
  have hle := succProbability_inversionGame_le hLen inv (m / 3) (m % 3) hr
  rw [hm] at hle
  exact hle.trans (add_le_add (hCR (m / 3) (mapRes m res) (finder H inv (m % 3))
    (hreduce m res inv hInv)) le_rfl)

/-- Concrete `(c, d)` polynomial halting clock class `c * (n + m + 1) ^ d` over
`ComputesInTime`. -/
def WithinPolyClock {β : Type} (output : β ↪ List Bool) (_n : ℕ) (cd : ℕ × ℕ)
    (program : ℕ → List Bool → ProbComp β) : Prop :=
  ComputesInTime output (fun k m => cd.1 * (k + m + 1) ^ cd.2) program

/-- Every `WithinPolyClock` program is uniformly strict `IsPPT`. -/
theorem isPPT_of_withinPolyClock {β : Type} {output : β ↪ List Bool} {n : ℕ} {cd : ℕ × ℕ}
    {program : ℕ → List Bool → ProbComp β} (h : WithinPolyClock output n cd program) :
    IsPPT output program :=
  h.isPPT (PolyBounded.of_forall_le cd.1 cd.2 fun _ => le_rfl)

/-- Every `IsPPT` program satisfies `WithinPolyClock` for some polynomial clock `(c, d)`. -/
theorem exists_withinPolyClock_of_isPPT {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → ProbComp β} (h : IsPPT output program) :
    ∃ cd : ℕ × ℕ, ∀ n, WithinPolyClock output n cd program := by
  obtain ⟨t, ht, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp h
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨(c, d), fun _ => hcomp.mono fun k m => hle (k, m)⟩

/-- Concrete CR-to-OWF reduction in `Game.SuccWithin` for polynomial halting clocks: when
`H` is polynomial-time and `(H k m).length = k.length`, any uniform `Game.SuccWithin` bound
`δc (m / 3)` on `WithinPolyClock` collision finders transfers to `WithinPolyClock` inverters of
`keyDigest H` with additive error `(1 / 2) ^ (m / 3)`. -/
theorem succWithin_inversionGame_keyDigest_of_withinPolyClock
    {H : List Bool → List Bool → List Bool}
    (hLen : ∀ key message : List Bool, (H key message).length = key.length)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {δc : ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinPolyClock (encProd encBits encBits)) (fun n _ => δc n)) :
    Game.SuccWithin
      (fun inv m => ProbComp.eval (inversionGame (keyDigest H) inv m))
      (WithinPolyClock encBits)
      (fun m _ => δc (m / 3) + (1 / 2 : ℝ≥0) ^ (m / 3)) := by
  intro m _ inv hInv
  have hm : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
  have hr : m % 3 < 3 := Nat.mod_lt m (by decide)
  obtain ⟨cdCol, hCol⟩ := exists_withinPolyClock_of_isPPT
    (isPPT_finder hH (isPPT_of_withinPolyClock hInv) (m % 3))
  have hle := succProbability_inversionGame_le hLen inv (m / 3) (m % 3) hr
  rw [hm] at hle
  exact hle.trans (add_le_add (hCR (m / 3) cdCol _ (hCol (m / 3))) le_rfl)

/-! ### Single-Inversion Collision Lower Bounds and Refutations -/

/-- Single-call inversion-to-collision lower bound: for any inverter `inv` at `3 * n + r` (`r < 3`),
`finder H inv r` (which queries `inv` once) finds a collision with probability at least
`Pr[inversionGame (keyDigest H) inv (3 * n + r)] - (1 / 2) ^ n`. -/
theorem succProbability_collisionGame_finder_ge
    {H : List Bool → List Bool → List Bool}
    (hLen : ∀ key message : List Bool, (H key message).length = key.length)
    (inv : Inverter) (n r : ℕ) (hr : r < 3) :
    Game.succProbability (ProbComp.eval (inversionGame (keyDigest H) inv (3 * n + r))) -
        (1 / 2 : ℝ≥0) ^ n ≤
      Game.succProbability
        (ProbComp.eval (collisionGame H (fun _ _ => true) (finder H inv r) n)) :=
  tsub_le_iff_right.mpr (succProbability_inversionGame_le hLen inv n r hr)

/-- Concrete `Game.SuccWithin` refutation via a single-call inverter: if an inverter `inv`
achieves success probability strictly exceeding `ε + (1 / 2) ^ n` on `keyDigest H` at `3 * n + r`,
and `finder H inv r` is admitted by `Within n res`, then `H` cannot satisfy
`Game.SuccWithin (collisionGame H)` at bound `ε`. -/
theorem not_succWithin_collisionGame_of_inverter {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinder → Prop}
    {H : List Bool → List Bool → List Bool}
    (hLen : ∀ key message : List Bool, (H key message).length = key.length)
    {inv : Inverter} {n r : ℕ} {res : Resource} {ε : ℝ≥0}
    (hr : r < 3)
    (hWithin : Within n res (finder H inv r))
    (hAdv : ε + (1 / 2 : ℝ≥0) ^ n <
      Game.succProbability (ProbComp.eval (inversionGame (keyDigest H) inv (3 * n + r)))) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
      Within (fun _ _ => ε) := by
  intro hSucc
  have hBound := hSucc n res (finder H inv r) hWithin
  have hInv := succProbability_inversionGame_le hLen inv n r hr
  exact not_lt_of_ge (hInv.trans (add_le_add hBound le_rfl)) hAdv

/-! ### Pigeonhole and Fiber-Counting Collision Lower Bounds for Compressing Hashes -/

/-- Pigeonhole collision existence: for any fixed key `k` and finite codomain `cod` of size
`< 2 ^ lenIn` containing all digests of `lenIn`-bit strings, `H k` has a valid collision of
`lenIn`-bit strings. -/
theorem exists_isCollision_of_card_lt (H : List Bool → List Bool → List Bool)
    (n lenIn : ℕ) (k : List Bool) (cod : Finset (List Bool))
    (hmap : ∀ x : List Bool, x.length = lenIn → H k x ∈ cod)
    (hcard : cod.card < 2 ^ lenIn) :
    ∃ x₁ x₂ : List Bool, x₁.length = lenIn ∧ x₂.length = lenIn ∧
      isCollision H (fun _ _ => true) n k x₁ x₂ = true := by
  let f : BitString lenIn → List Bool := fun b => H k (List.ofFn b)
  have hf : ∀ b ∈ (Finset.univ : Finset (BitString lenIn)), f b ∈ cod := fun b _ =>
    hmap (List.ofFn b) (List.length_ofFn (f := b))
  have hlt : cod.card < (Finset.univ : Finset (BitString lenIn)).card := by
    simpa only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool] using hcard
  obtain ⟨b₁, _, b₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hf
  refine ⟨List.ofFn b₁, List.ofFn b₂, List.length_ofFn, List.length_ofFn, ?_⟩
  simp only [isCollision_eq_true_iff, true_and, ne_eq]
  exact ⟨fun h => hne (List.ofFn_injective h), heq⟩

/-- Length-compression collision existence: whenever every `lenIn`-bit input maps under `H k` to a
string of exact length `lenOut < lenIn`, a valid collision of `lenIn`-bit strings exists. -/
theorem exists_isCollision_of_length_lt (H : List Bool → List Bool → List Bool)
    (n lenIn lenOut : ℕ) (k : List Bool) (hlt : lenOut < lenIn)
    (hOut : ∀ x : List Bool, x.length = lenIn → (H k x).length = lenOut) :
    ∃ x₁ x₂ : List Bool, x₁.length = lenIn ∧ x₂.length = lenIn ∧
      isCollision H (fun _ _ => true) n k x₁ x₂ = true := by
  let cod : Finset (List Bool) := (BitString.enumList lenOut).toFinset
  refine exists_isCollision_of_card_lt H n lenIn k cod (fun x hx => ?_) ?_
  · rw [List.mem_toFinset, BitString.mem_enumList]
    exact hOut x hx
  · calc cod.card ≤ (BitString.enumList lenOut).length := List.toFinset_card_le _
      _ = 2 ^ lenOut := BitString.length_enumList lenOut
      _ < 2 ^ lenIn := Nat.pow_lt_pow_right (by decide) hlt

private theorem sum_pmf_le_one_ennreal {β : Type} {f : β → List Bool}
    (hf : Function.Injective f) (μ : PMF (List Bool)) (s : Finset β) :
    ∑ b ∈ s, μ (f b) ≤ 1 := by
  calc ∑ b ∈ s, μ (f b)
      = ∑ y ∈ s.image f, μ y := (Finset.sum_image fun a _ b _ h => hf h).symm
    _ ≤ ∑' y, μ y := sum_le_tsum (s.image f)
    _ = 1 := PMF.tsum_coe μ

private theorem eval_eq_preimage_ennreal (H : List Bool → List Bool → List Bool)
    (lenIn : ℕ) (k : List Bool) (cod : Finset (List Bool))
    (hmap : ∀ x : List Bool, x.length = lenIn → H k x ∈ cod)
    (solve : List Bool → List Bool → ProbComp (List Bool)) :
    (ProbComp.eval (do
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return decide (y = x))) true ≤ ((cod.card : ℝ≥0) / 2 ^ lenIn : ℝ≥0) := by
  have huniform : ProbComp.eval (BitString.sampleList lenIn) =
      (PMF.uniformOfFintype (BitString lenIn)).map List.ofFn := by
    rw [BitString.eval_sampleList]; rfl
  have hcard : Fintype.card (BitString lenIn) = 2 ^ lenIn := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool]
  have heval : (ProbComp.eval (do
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return decide (y = x))) true =
      ((2 ^ lenIn : ℝ≥0∞))⁻¹ *
        ∑ b : BitString lenIn, (ProbComp.eval (solve k (H k (List.ofFn b)))) (List.ofFn b) := by
    simp only [ProbComp.eval_bind, huniform, ProbComp.eval_pure, PMF.bind_map, PMF.bind_apply,
      PMF.uniformOfFintype_apply, hcard, Nat.cast_pow, Nat.cast_ofNat, tsum_fintype,
      ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun b _ => ?_)
    have hinner : ∀ x : List Bool,
        (∑' y : List Bool, (ProbComp.eval (solve k (H k x))) y *
          (PMF.pure (decide (y = x))) true) =
        (ProbComp.eval (solve k (H k x))) x := fun x => by
      have hite : ∀ y : List Bool,
          (ProbComp.eval (solve k (H k x))) y * (PMF.pure (decide (y = x))) true =
            if y = x then (ProbComp.eval (solve k (H k x))) x else 0 := fun y => by
        by_cases hyx : y = x
        · subst hyx; simp [PMF.pure_apply]
        · simp [PMF.pure_apply, hyx]
      simp only [hite, tsum_ite_eq]
    exact hinner (List.ofFn b)
  have hfiber : ∑ b : BitString lenIn,
      (ProbComp.eval (solve k (H k (List.ofFn b)))) (List.ofFn b) ≤ cod.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => H k (List.ofFn b))
      (fun b _ => hmap (List.ofFn b) List.length_ofFn)]
    calc ∑ z ∈ cod, ∑ b ∈ Finset.univ with H k (List.ofFn b) = z,
            (ProbComp.eval (solve k (H k (List.ofFn b)))) (List.ofFn b)
        = ∑ z ∈ cod, ∑ b ∈ Finset.univ with H k (List.ofFn b) = z,
            (ProbComp.eval (solve k z)) (List.ofFn b) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b hb => ?_
          rw [(Finset.mem_filter.mp hb).2]
      _ ≤ ∑ z ∈ cod, (1 : ℝ≥0∞) := Finset.sum_le_sum fun z _ =>
          sum_pmf_le_one_ennreal List.ofFn_injective (ProbComp.eval (solve k z)) _
      _ = cod.card := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [heval, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), div_eq_mul_inv, mul_comm,
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr

/-- Fiber-counting exact-preimage bound: for any key `k`, finite codomain `cod` containing
`{H k x | x.length = lenIn}`, and preimage solver `solve : List Bool → List Bool → ProbComp`, a
single query `solve k (H k x)` on uniform `x ← BitString.sampleList lenIn` outputs `x` itself with
probability at most `cod.card / 2 ^ lenIn`. -/
theorem succProbability_eq_preimage_le (H : List Bool → List Bool → List Bool)
    (lenIn : ℕ) (k : List Bool) (cod : Finset (List Bool))
    (hmap : ∀ x : List Bool, x.length = lenIn → H k x ∈ cod)
    (solve : List Bool → List Bool → ProbComp (List Bool)) :
    Game.succProbability (ProbComp.eval (do
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return decide (y = x))) ≤ (cod.card : ℝ≥0) / 2 ^ lenIn := by
  have h := ENNReal.toNNReal_mono ENNReal.coe_ne_top
    (eval_eq_preimage_ennreal H lenIn k cod hmap solve)
  rwa [ENNReal.toNNReal_coe] at h

/-- One-query collision finder constructed from a preimage solver `solve : k → H k x → List Bool`:
samples `x ← BitString.sampleList lenIn`, asks `solve k (H k x)` for a candidate preimage `y`, and
outputs `(x, y)`. -/
noncomputable def preimageCollisionFinder (H : List Bool → List Bool → List Bool) (lenIn : ℕ)
    (solve : List Bool → List Bool → ProbComp (List Bool)) : CollisionFinder :=
  fun _ k => do
    let x ← BitString.sampleList lenIn
    let y ← solve k (H k x)
    return (x, y)

private theorem key_preimage_union_ennreal (H : List Bool → List Bool → List Bool)
    (n lenIn : ℕ) (k : List Bool) (cod : Finset (List Bool))
    (hmap : ∀ x : List Bool, x.length = lenIn → H k x ∈ cod)
    (solve : List Bool → List Bool → ProbComp (List Bool)) :
    (ProbComp.eval (do
        let x ← BitString.sampleList lenIn
        let y ← solve k (H k x)
        return (y.length == lenIn) && (H k y == H k x))) true ≤
      (ProbComp.eval (do
        let pair ← preimageCollisionFinder H lenIn solve n k
        return isCollision H (fun _ _ => true) n k pair.1 pair.2)) true +
      ((cod.card : ℝ≥0) / 2 ^ lenIn : ℝ≥0) := by
  let samplePair : ProbComp (List Bool × List Bool) := do
    let x ← BitString.sampleList lenIn
    let y ← solve k (H k x)
    return (x, y)
  have hlen : ∀ pair ∈ (ProbComp.eval samplePair).support, pair.1.length = lenIn := by
    intro pair hpair
    simp only [samplePair, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpair
    obtain ⟨x, hx, _, _, rfl⟩ := hpair
    exact BitString.length_of_mem_support_uniformList hx
  have hunion :
      ((ProbComp.eval samplePair).map fun p => (p.2.length == lenIn) && (H k p.2 == H k p.1))
          true ≤
        ((ProbComp.eval samplePair).map fun p =>
          isCollision H (fun _ _ => true) n k p.1 p.2) true +
        ((ProbComp.eval samplePair).map fun p => decide (p.2 = p.1)) true := by
    simp only [PMF.map_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun p => ?_
    by_cases hmem : p ∈ (ProbComp.eval samplePair).support
    · by_cases hval : ((p.2.length == lenIn) && (H k p.2 == H k p.1)) = true
      · simp only [hval, ↓reduceIte]
        have hxLen : p.1.length = lenIn := hlen p hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at hval
        by_cases hyx : p.2 = p.1
        · simp only [hyx, decide_true, ↓reduceIte]; exact le_add_self
        · have hcol : isCollision H (fun _ _ => true) n k p.1 p.2 = true := by
            simp only [isCollision_eq_true_iff, true_and, ne_eq]
            exact ⟨Ne.symm hyx, hval.2.symm⟩
          simp only [hcol, ↓reduceIte]; exact le_self_add
      · simp only [Bool.eq_false_iff.mpr hval, Bool.true_eq_false, ↓reduceIte]; exact bot_le
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp only [hmem, ite_self, add_zero, le_refl]
  have hL : (ProbComp.eval (do
        let x ← BitString.sampleList lenIn
        let y ← solve k (H k x)
        return (y.length == lenIn) && (H k y == H k x))) =
      (ProbComp.eval samplePair).map fun p => (p.2.length == lenIn) && (H k p.2 == H k p.1) := by
    simp only [samplePair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hR₁ : (ProbComp.eval (do
        let pair ← preimageCollisionFinder H lenIn solve n k
        return isCollision H (fun _ _ => true) n k pair.1 pair.2)) =
      (ProbComp.eval samplePair).map fun p => isCollision H (fun _ _ => true) n k p.1 p.2 := by
    simp only [preimageCollisionFinder, samplePair, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  have hR₂ : (ProbComp.eval (do
        let x ← BitString.sampleList lenIn
        let y ← solve k (H k x)
        return decide (y = x))) =
      (ProbComp.eval samplePair).map fun p => decide (p.2 = p.1) := by
    simp only [samplePair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [← hL, ← hR₁, ← hR₂] at hunion
  exact hunion.trans (add_le_add le_rfl (eval_eq_preimage_ennreal H lenIn k cod hmap solve))

/-- Keywise preimage-inverter collision lower bound: for fixed key `k`, if every `lenIn`-bit
digest `H k x` falls into a finite codomain `cod` and `solve k (H k x)` finds a `lenIn`-bit
preimage of `H k x` with probability at least `p`, then `preimageCollisionFinder H lenIn solve`
succeeds under key `k` with probability at least `p - cod.card / 2 ^ lenIn`. -/
theorem succProbability_collision_preimageFinder_key_ge
    (H : List Bool → List Bool → List Bool) (n lenIn : ℕ) (k : List Bool)
    (cod : Finset (List Bool))
    (hmap : ∀ x : List Bool, x.length = lenIn → H k x ∈ cod)
    (solve : List Bool → List Bool → ProbComp (List Bool)) {p : ℝ≥0}
    (hp : p ≤ Game.succProbability (ProbComp.eval (do
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return (y.length == lenIn) && (H k y == H k x)))) :
    p - (cod.card : ℝ≥0) / 2 ^ lenIn ≤
      Game.succProbability (ProbComp.eval (do
        let pair ← preimageCollisionFinder H lenIn solve n k
        return isCollision H (fun _ _ => true) n k pair.1 pair.2)) := by
  refine tsub_le_iff_right.mpr (hp.trans ?_)
  have h := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩)
    (key_preimage_union_ennreal H n lenIn k cod hmap solve)
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at h
  exact h

/-- Full-experiment preimage-inverter collision lower bound: if every `n`-bit key `k` maps
`lenIn`-bit inputs into at most `M` digests and `solve` returns a valid `lenIn`-bit preimage with
probability at least `p` under uniform `k ← BitString.sampleList n`,
`x ← BitString.sampleList lenIn`,
then `preimageCollisionFinder H lenIn solve` wins `collisionGame` with probability at least
`p - M / 2 ^ lenIn`. -/
theorem succProbability_collisionGame_of_preimageInverter_ge
    (H : List Bool → List Bool → List Bool) (n lenIn M : ℕ)
    (cod : List Bool → Finset (List Bool))
    (hmap : ∀ k ∈ (ProbComp.eval (BitString.sampleList n)).support,
      ∀ x : List Bool, x.length = lenIn → H k x ∈ cod k)
    (hcard : ∀ k ∈ (ProbComp.eval (BitString.sampleList n)).support, (cod k).card ≤ M)
    (solve : List Bool → List Bool → ProbComp (List Bool)) {p : ℝ≥0}
    (hp : p ≤ Game.succProbability (ProbComp.eval (do
      let k ← BitString.sampleList n
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return (y.length == lenIn) && (H k y == H k x)))) :
    p - (M : ℝ≥0) / 2 ^ lenIn ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (preimageCollisionFinder H lenIn solve) n)) := by
  refine tsub_le_iff_right.mpr (hp.trans ?_)
  have henn :
      (ProbComp.eval (do
        let k ← BitString.sampleList n
        let x ← BitString.sampleList lenIn
        let y ← solve k (H k x)
        return (y.length == lenIn) && (H k y == H k x))) true ≤
      (ProbComp.eval
        (collisionGame H (fun _ _ => true) (preimageCollisionFinder H lenIn solve) n)) true +
        (((M : ℝ≥0) / 2 ^ lenIn : ℝ≥0) : ℝ≥0∞) := by
    have hconst : (((M : ℝ≥0) / 2 ^ lenIn : ℝ≥0) : ℝ≥0∞) =
        ∑' k : List Bool, (ProbComp.eval (BitString.sampleList n)) k *
          (((M : ℝ≥0) / 2 ^ lenIn : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst]
    simp only [collisionGame, ProbComp.eval_bind, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ (ProbComp.eval (BitString.sampleList n)).support
    · rw [← mul_add]
      have hkey := key_preimage_union_ennreal H n lenIn k (cod k) (hmap k hk) solve
      have hkey' :
          (ProbComp.eval (do
              let x ← BitString.sampleList lenIn
              let y ← solve k (H k x)
              return (y.length == lenIn) && (H k y == H k x))) true ≤
            (ProbComp.eval (do
              let pair ← preimageCollisionFinder H lenIn solve n k
              return isCollision H (fun _ _ => true) n k pair.1 pair.2)) true +
            (((M : ℝ≥0) / 2 ^ lenIn : ℝ≥0) : ℝ≥0∞) :=
        hkey.trans (add_le_add le_rfl (by gcongr; exact hcard k hk))
      simpa only [ProbComp.eval_bind, PMF.bind_apply] using mul_le_mul_right hkey' _
    · rw [PMF.mem_support_iff, not_not] at hk
      simp only [hk, zero_mul, add_zero, le_refl]
  have hle := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩) henn
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at hle
  exact hle

/-- Concrete `Game.SuccWithin` refutation via a single-query preimage inverter: if every `n`-bit
key maps `lenIn`-bit inputs into at most `M` digests and `solve` succeeds with probability
`> ε + M / 2 ^ lenIn`, then no scheme satisfying `Within n res (preimageCollisionFinder ...)`
can satisfy `Game.SuccWithin (collisionGame H)` at bound `ε`. -/
theorem not_succWithin_collisionGame_of_preimageInverter {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinder → Prop}
    (H : List Bool → List Bool → List Bool) {n lenIn M : ℕ} {res : Resource} {ε : ℝ≥0}
    (cod : List Bool → Finset (List Bool))
    (hmap : ∀ k ∈ (ProbComp.eval (BitString.sampleList n)).support,
      ∀ x : List Bool, x.length = lenIn → H k x ∈ cod k)
    (hcard : ∀ k ∈ (ProbComp.eval (BitString.sampleList n)).support, (cod k).card ≤ M)
    (solve : List Bool → List Bool → ProbComp (List Bool))
    (hWithin : Within n res (preimageCollisionFinder H lenIn solve))
    (hp : ε + (M : ℝ≥0) / 2 ^ lenIn < Game.succProbability (ProbComp.eval (do
      let k ← BitString.sampleList n
      let x ← BitString.sampleList lenIn
      let y ← solve k (H k x)
      return (y.length == lenIn) && (H k y == H k x)))) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
      Within (fun _ _ => ε) := by
  intro hSucc
  have hBound := hSucc n res (preimageCollisionFinder H lenIn solve) hWithin
  have hge := succProbability_collisionGame_of_preimageInverter_ge H n lenIn M cod hmap hcard
    solve (p := Game.succProbability _) le_rfl
  have hlt : ε < Game.succProbability (ProbComp.eval
      (collisionGame H (fun _ _ => true) (preimageCollisionFinder H lenIn solve) n)) :=
    lt_of_lt_of_le (lt_tsub_iff_right.mpr hp) hge
  exact not_lt_of_ge hBound hlt

end Cslib.Crypto.CollisionResistantToOneWay
