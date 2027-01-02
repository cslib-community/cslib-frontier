/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementGame
public import CslibFrontier.Foundations.Data.Nat.Radix.Digit
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete agreement samplers: affine lines and injective `D`-tuples

This module constructs concrete instantiations of `Cslib.PCP.AgreementSampler` from
`AgreementGame.lean`:

1. **Affine-line agreement samplers** ([Moshkovitz2015], Lemma 4.3): a unified finite-field
   construction powering both `affineLineSamplerField F m` (arbitrary finite field `F`, `n = |F|^m`)
   and the executable prime-field realization `affineLineSampler p m` over `(ZMod p)^m` packed via
   `Cslib.Radix.baseDigits` and `ofDigitsList`, together with the fuel-capped tuple generator
   `affineLineTuplesCapped`.
2. **Unrestricted bi-regular injective `D`-tuple sampler** (`injTuples`, `injectiveTupleSampler`):
   works for arbitrary `2 ≤ D ≤ n` with zero prime-power restriction on `n`, matching the
   uniformly-random `D`-subset collision density bound.

## Main definitions

* `Cslib.PCP.affineLineSamplerField`: affine-line sampler over an arbitrary finite field `F`.
* `Cslib.PCP.ofDigitsList`, `Cslib.PCP.affineLinePoint`, `Cslib.PCP.affineLineTuples`,
  `Cslib.PCP.affineLineTuplesCapped`, `Cslib.PCP.affineLineSampler`: executable prime-field
  affine-line sampler over `(ZMod p)^m`.
* `Cslib.PCP.injTuples`, `Cslib.PCP.injectiveTupleSampler`: unrestricted executable injective
  `D`-tuple agreement sampler for arbitrary `2 ≤ D ≤ n`.

## Main results

* `Cslib.PCP.affineLineSamplerField_tuples_length`, `Cslib.PCP.affineLineSamplerField_leftDeg`,
  `Cslib.PCP.affineLineSamplerField_pairDeg`: interface equations for `affineLineSamplerField`.
* `Cslib.PCP.affineLineTuplesCapped_eq_uncapped`, `Cslib.PCP.length_affineLineTuples`: exact
  uncapped equality and length for executable prime-field affine-line tuples.
* `Cslib.PCP.mem_injTuples_iff`, `Cslib.PCP.nodup_injTuples`, `Cslib.PCP.length_injTuples`,
  `Cslib.PCP.countP_mem_injTuples`, `Cslib.PCP.countP_pair_injTuples`: exact regularity and
  pair-collision degree theorems for `injTuples`.

## References

Reuses in-repo radix utilities by Karn Seth, Phillipp Schoppmann, Rasoul, and Samuel Schlesinger
(`CslibFrontier.Foundations.Data.Nat.Radix.Digit`) and `AgreementGame.lean` (Samuel Schlesinger).

* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Section 4.1, Lemma 4.3)
-/

public section

open scoped Finset BigOperators

namespace Cslib.PCP

/-! ### Affine-line agreement samplers ([Moshkovitz2015], Lemma 4.3) -/

private def affineLineTuplesOf {F : Type*} [Field F] {m n : ℕ}
    (e : (Fin m → F) ≃ Fin n) (fList : List F) (vList nzList : List (Fin m → F)) :
    List (List ℕ) :=
  vList.flatMap fun x => nzList.map fun v => fList.map fun t => (e (x + t • v)).val

private theorem countP_affineLineTuplesOf {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (e : (Fin m → F) ≃ Fin n) (fList : List F) (vList nzList : List (Fin m → F))
    (hv : vList.Nodup ∧ ∀ x, x ∈ vList) (hnz : nzList.Nodup ∧ ∀ v, v ∈ nzList ↔ v ≠ 0)
    (P : List ℕ → Bool) :
    (affineLineTuplesOf e fList vList nzList).countP P =
      ∑ x : Fin m → F, ∑ v ∈ (Finset.univ : Finset (Fin m → F)).erase 0,
        if P (fList.map fun t => (e (x + t • v)).val) then 1 else 0 := by
  have hv_set : vList.toFinset = Finset.univ := by ext x; simp [hv.2 x]
  rw [affineLineTuplesOf, List.countP_flatMap, ← List.sum_toFinset _ hv.1, hv_set]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_def]
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnz.1.filter _), Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext v
  simp [hnz.2 v]

private theorem affineLineTuplesOf_leftDeg {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (e : (Fin m → F) ≃ Fin n) (fList : List F) (vList nzList : List (Fin m → F))
    (hf : fList.Nodup ∧ ∀ t : F, t ∈ fList) (hv : vList.Nodup ∧ ∀ x, x ∈ vList)
    (hnz : nzList.Nodup ∧ ∀ v, v ∈ nzList ↔ v ≠ 0) {i : ℕ} (hi : i < n) :
    (affineLineTuplesOf e fList vList nzList).countP (fun T => decide (i ∈ T)) =
      Fintype.card F * (Fintype.card (Fin m → F) - 1) := by
  classical
  let w : Fin m → F := e.symm ⟨i, hi⟩
  rw [countP_affineLineTuplesOf e fList vList nzList hv hnz, Finset.sum_comm]
  have hinner : ∀ v ∈ (Finset.univ : Finset (Fin m → F)).erase 0,
      (∑ x : Fin m → F,
        if decide (i ∈ fList.map fun t => (e (x + t • v)).val) then 1 else 0) =
      Fintype.card F := fun v hv0 => by
    have hv_ne : v ≠ 0 := (Finset.mem_erase.1 hv0).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have heq : Finset.univ.filter (fun x : Fin m → F =>
          decide (i ∈ fList.map fun t => (e (x + t • v)).val) = true) =
        (Finset.univ : Finset F).image fun t => w - t • v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, List.mem_map,
        Finset.mem_image]
      refine ⟨fun ⟨t, _, ht⟩ =>
          ⟨t, (eq_sub_of_add_eq (e.injective (Fin.ext (ht.trans (by simp [w]))))).symm⟩,
        fun ⟨t, hx⟩ => ⟨t, hf.2 t, by rw [← hx, sub_add_cancel]; simp [w]⟩⟩
    rw [heq, Finset.card_image_of_injective _ fun t₁ t₂ h => by
      have h0 : (t₁ - t₂) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact sub_right_inj.1 h
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv_ne), Finset.card_univ]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul, mul_comm]

private theorem affineLineTuplesOf_pairDeg {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (e : (Fin m → F) ≃ Fin n) (fList : List F) (vList nzList : List (Fin m → F))
    (hv : vList.Nodup ∧ ∀ x, x ∈ vList) (hnz : nzList.Nodup ∧ ∀ v, v ∈ nzList ↔ v ≠ 0)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (affineLineTuplesOf e fList vList nzList).countP (fun T => decide (i ∈ T ∧ j ∈ T)) ≤
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  let w₁ : Fin m → F := e.symm ⟨i, hi⟩
  let w₂ : Fin m → F := e.symm ⟨j, hj⟩
  rw [countP_affineLineTuplesOf e fList vList nzList hv hnz, ← Finset.sum_product']
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  let g : F × F → (Fin m → F) × (Fin m → F) := fun p =>
    let v := (p.2 - p.1)⁻¹ • (w₂ - w₁)
    (w₁ - p.1 • v, v)
  have hsub : ((Finset.univ : Finset (Fin m → F)) ×ˢ (Finset.univ.erase 0)).filter (fun q =>
      decide (i ∈ (fList.map fun t => (e (q.1 + t • q.2)).val) ∧
        j ∈ (fList.map fun t => (e (q.1 + t • q.2)).val)) = true) ⊆
      (Finset.univ : Finset F).offDiag.image g := fun ⟨x, v⟩ hq => by
    simp only [Finset.mem_filter, decide_eq_true_eq, List.mem_map] at hq
    obtain ⟨_, ⟨t₁, _, ht₁⟩, ⟨t₂, _, ht₂⟩⟩ := hq
    have e₁ : x + t₁ • v = w₁ := e.injective (Fin.ext (ht₁.trans (by simp [w₁])))
    have e₂ : x + t₂ • v = w₂ := e.injective (Fin.ext (ht₂.trans (by simp [w₂])))
    have hne : t₁ ≠ t₂ := fun h => hij (ht₁.symm.trans ((by rw [h] : _ = _).trans ht₂))
    have hdiff : (t₂ - t₁) • v = w₂ - w₁ := by rw [sub_smul, ← e₁, ← e₂]; abel
    have hv_eq : v = (t₂ - t₁)⁻¹ • (w₂ - w₁) := by
      rw [← hdiff, inv_smul_smul₀ (sub_ne_zero.2 hne.symm)]
    exact Finset.mem_image.2 ⟨(t₁, t₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
      hne⟩, Prod.ext (by dsimp only [g]; rw [← hv_eq, ← e₁, add_sub_cancel_right]) hv_eq.symm⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <|
    le_of_eq (by rw [Finset.offDiag_card, Finset.card_univ, ← Nat.mul_sub_one])

private theorem affineLineTuplesOf_length {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (e : (Fin m → F) ≃ Fin n) (fList : List F) (vList nzList : List (Fin m → F))
    (hv : vList.Nodup ∧ ∀ x, x ∈ vList) (hnz : nzList.Nodup ∧ ∀ v, v ∈ nzList ↔ v ≠ 0) :
    (affineLineTuplesOf e fList vList nzList).length = n * (n - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hn_eq : n = Fintype.card (Fin m → F) := by
    simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
  have hv_len : vList.length = n := by
    rw [← List.toFinset_card_of_nodup hv.1, hn_eq]
    have : vList.toFinset = Finset.univ := by ext x; simp [hv.2 x]
    rw [this, Finset.card_univ]
  have hnz_len : nzList.length = n - 1 := by
    rw [← List.toFinset_card_of_nodup hnz.1, hn_eq]
    have : nzList.toFinset = (Finset.univ : Finset (Fin m → F)).erase 0 := by
      ext v
      simp [hnz.2 v]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [affineLineTuplesOf, List.length_flatMap, List.map_const', List.sum_replicate,
    hv_len, hnz_len]

private def affineLineSamplerOf {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hm : 1 ≤ m) (e : (Fin m → F) ≃ Fin n)
    (fList : List F) (vList nzList : List (Fin m → F))
    (hf : fList.Nodup ∧ ∀ t : F, t ∈ fList) (hv : vList.Nodup ∧ ∀ x, x ∈ vList)
    (hnz : nzList.Nodup ∧ ∀ v, v ∈ nzList ↔ v ≠ 0) :
    AgreementSampler n (Fintype.card F) where
  tuples := affineLineTuplesOf e fList vList nzList
  leftDeg := Fintype.card F * (n - 1)
  pairDeg := Fintype.card F * (Fintype.card F - 1)
  tuples_nonempty := by
    rw [affineLineTuplesOf_length e fList vList nzList hv hnz]
    have hn2 : 2 ≤ n := by
      have hn_eq : n = Fintype.card (Fin m → F) := by
        simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
      rw [hn_eq, Fintype.card_fun, Fintype.card_fin]
      exact (Nat.succ_le_of_lt Fintype.one_lt_card).trans (Nat.le_self_pow (by omega : m ≠ 0) _)
    exact Nat.mul_pos (by omega) (by omega)
  tuple_length := fun T hT => by
    have hf_len : fList.length = Fintype.card F := by
      rw [← List.toFinset_card_of_nodup hf.1]
      have : fList.toFinset = Finset.univ := by ext t; simp [hf.2 t]
      rw [this, Finset.card_univ]
    simp only [affineLineTuplesOf, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨_, _, _, _, rfl⟩ := hT
    simp [hf_len]
  tuple_nodup := fun T hT => by
    simp only [affineLineTuplesOf, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨x, _, v, hv_mem, rfl⟩ := hT
    have hv0 : v ≠ 0 := (hnz.2 v).1 hv_mem
    refine hf.1.map fun t₁ t₂ heq => ?_
    have h1 : x + t₁ • v = x + t₂ • v := e.injective (Fin.ext heq)
    have h2 : (t₁ - t₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  tuple_lt := fun T hT i hi => by
    simp only [affineLineTuplesOf, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨_, _, _, _, rfl⟩ := hT
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
    exact (e _).isLt
  leftDeg_spec := fun i hi => by
    have hn_eq : n = Fintype.card (Fin m → F) := by
      simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
    rw [affineLineTuplesOf_leftDeg e fList vList nzList hf hv hnz hi, hn_eq]
  pairDeg_spec := fun i hi j hj hij =>
    affineLineTuplesOf_pairDeg e fList vList nzList hv hnz hi hj hij
  pairDeg_mul_le := by
    rw [affineLineTuplesOf_length e fList vList nzList hv hnz]
    exact le_of_eq (by ring)

/-- General finite-field affine-line agreement sampler ([Moshkovitz2015], Lemma 4.3): over any
finite field `F` of size `D = |F|` and dimension `m ≥ 1` (`n = D^m`), all `n (n - 1)` affine lines
form an `AgreementSampler n D`. -/
noncomputable def affineLineSamplerField (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 1 ≤ m) : AgreementSampler (Fintype.card (Fin m → F)) (Fintype.card F) :=
  affineLineSamplerOf hm (Fintype.equivFin (Fin m → F))
    (Finset.univ : Finset F).toList
    (Finset.univ : Finset (Fin m → F)).toList
    ((Finset.univ : Finset (Fin m → F)).erase 0).toList
    ⟨Finset.nodup_toList _, fun t => Finset.mem_toList.2 (Finset.mem_univ t)⟩
    ⟨Finset.nodup_toList _, fun x => Finset.mem_toList.2 (Finset.mem_univ x)⟩
    ⟨Finset.nodup_toList _, fun v => by simp⟩

/-- Tuple count of `affineLineSamplerField F m hm` equals `|F^m| * (|F^m| - 1)`. -/
@[simp, scoped grind =]
theorem affineLineSamplerField_tuples_length (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 1 ≤ m) :
    (affineLineSamplerField F m hm).tuples.length =
      Fintype.card (Fin m → F) * (Fintype.card (Fin m → F) - 1) :=
  affineLineTuplesOf_length _ _ _ _
    ⟨Finset.nodup_toList _, fun x => Finset.mem_toList.2 (Finset.mem_univ x)⟩
    ⟨Finset.nodup_toList _, fun v => by simp⟩

/-- Single-element degree of `affineLineSamplerField F m hm`. -/
@[simp, scoped grind =]
theorem affineLineSamplerField_leftDeg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 1 ≤ m) :
    (affineLineSamplerField F m hm).leftDeg =
      Fintype.card F * (Fintype.card (Fin m → F) - 1) := by rfl

/-- Pair-collision degree of `affineLineSamplerField F m hm`. -/
@[simp, scoped grind =]
theorem affineLineSamplerField_pairDeg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 1 ≤ m) :
    (affineLineSamplerField F m hm).pairDeg =
      Fintype.card F * (Fintype.card F - 1) := by rfl

/-! ### Executable prime-field affine-line sampler over `(ZMod p)^m` -/

/-- Little-endian base-`B` digit assembly matching `Nat.ofDigits` via `List.foldl`. -/
def ofDigitsList (B : ℕ) (ds : List ℕ) : ℕ :=
  ds.reverse.foldl (fun acc d => acc * B + d) 0

/-- Defining equation for `ofDigitsList`. -/
@[scoped grind =]
theorem ofDigitsList_eq (B : ℕ) (ds : List ℕ) :
    ofDigitsList B ds = ds.reverse.foldl (fun acc d => acc * B + d) 0 := by rfl

/-- `ofDigitsList B ds` agrees with Mathlib's `Nat.ofDigits B ds`. -/
theorem ofDigitsList_eq_ofDigits (B : ℕ) (ds : List ℕ) :
    ofDigitsList B ds = Nat.ofDigits B ds := by
  induction ds with
  | nil => simp [ofDigitsList_eq]
  | cons d ds ih =>
    rw [ofDigitsList_eq, List.reverse_cons, List.foldl_concat, Nat.ofDigits_cons,
      ← ofDigitsList_eq, ih]
    ring

/-- Executable affine-line evaluation `x + t * v` in `(ZMod p)^m` packed in base `p`. -/
def affineLinePoint (p m x v t : ℕ) : ℕ :=
  ofDigitsList p
    (((Cslib.Radix.baseDigits p m x).zip (Cslib.Radix.baseDigits p m v)).map fun q =>
      (q.1 + t * q.2) % p)

/-- Defining equation for `affineLinePoint`. -/
theorem affineLinePoint_eq (p m x v t : ℕ) :
    affineLinePoint p m x v t =
      ofDigitsList p
        (((Cslib.Radix.baseDigits p m x).zip (Cslib.Radix.baseDigits p m v)).map fun q =>
          (q.1 + t * q.2) % p) := by rfl

/-- Executable affine-line tuples over `(ZMod p)^m` (`p` prime, `n = p ^ m`), capped by `M`. -/
def affineLineTuplesCapped (p m M : ℕ) : List (List ℕ) :=
  let n := min M (p ^ m)
  (List.range n).flatMap fun x =>
    (List.range (n - 1)).map fun v =>
      (List.range p).map fun t => min M (affineLinePoint p m x (v + 1) t)

/-- Defining equation for `affineLineTuplesCapped`. -/
theorem affineLineTuplesCapped_eq (p m M : ℕ) :
    affineLineTuplesCapped p m M =
      let n := min M (p ^ m)
      (List.range n).flatMap fun x =>
        (List.range (n - 1)).map fun v =>
          (List.range p).map fun t => min M (affineLinePoint p m x (v + 1) t) := by rfl

/-- Uncapped executable affine-line tuples over `(ZMod p)^m`. -/
def affineLineTuples (p m : ℕ) : List (List ℕ) :=
  (List.range (p ^ m)).flatMap fun x =>
    (List.range (p ^ m - 1)).map fun v =>
      (List.range p).map fun t => affineLinePoint p m x (v + 1) t

/-- Defining equation for `affineLineTuples`. -/
theorem affineLineTuples_eq (p m : ℕ) :
    affineLineTuples p m =
      (List.range (p ^ m)).flatMap fun x =>
        (List.range (p ^ m - 1)).map fun v =>
          (List.range p).map fun t => affineLinePoint p m x (v + 1) t := by rfl

/-- Number of affine lines in `affineLineTuples p m` equals `p ^ m * (p ^ m - 1)`. -/
@[simp, scoped grind =]
theorem length_affineLineTuples (p m : ℕ) :
    (affineLineTuples p m).length = p ^ m * (p ^ m - 1) := by
  rw [affineLineTuples_eq]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem affineLinePoint_lt {p : ℕ} (hp : 0 < p) (m x v t : ℕ) :
    affineLinePoint p m x v t < p ^ m := by
  rw [affineLinePoint_eq, ofDigitsList_eq_ofDigits]
  let ds := ((Cslib.Radix.baseDigits p m x).zip (Cslib.Radix.baseDigits p m v)).map fun q =>
    (q.1 + t * q.2) % p
  have hlen : ds.length = m := by simp [ds]
  have hlt := Nat.ofDigits_lt_base_pow_length_of_pos ds fun d hd => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ hp
  rwa [hlen] at hlt

/-- `affineLineTuplesCapped p m M` agrees with `affineLineTuples p m` whenever `p ^ m ≤ M`. -/
theorem affineLineTuplesCapped_eq_uncapped {p m M : ℕ} (hp : 0 < p) (hM : p ^ m ≤ M) :
    affineLineTuplesCapped p m M = affineLineTuples p m := by
  rw [affineLineTuplesCapped_eq, affineLineTuples_eq, Nat.min_eq_right hM]
  refine List.flatMap_congr fun x _ => List.map_congr_left fun v _ =>
    List.map_congr_left fun t _ =>
      Nat.min_eq_right ((affineLinePoint_lt hp m x (v + 1) t).le.trans hM)

private def vecEquivFin (p m : ℕ) [NeZero p] : (Fin m → ZMod p) ≃ Fin (p ^ m) where
  toFun v := ⟨Nat.ofDigits p (List.ofFn fun i => (v i).val),
    Nat.ofDigits_ofFn_lt _ fun _ => ZMod.val_lt _⟩
  invFun i j := (((Cslib.Radix.baseDigits p m i.val).getD j.val 0 : ℕ) : ZMod p)
  left_inv v := funext fun i => by
    dsimp only
    rw [Cslib.Radix.getD_baseDigits i.isLt,
      Nat.ofDigits_ofFn_div_mod _ (fun j => ZMod.val_lt (v j)) i, ZMod.natCast_zmod_val]
  right_inv i := Fin.ext <| Nat.eq_of_div_pow_mod_eq (Nat.ofDigits_ofFn_lt _ fun _ => ZMod.val_lt _)
    i.isLt fun j hj => by
      rw [Nat.ofDigits_ofFn_div_mod _ (fun _ => ZMod.val_lt _) ⟨j, hj⟩]
      dsimp only
      rw [ZMod.val_natCast, Cslib.Radix.getD_baseDigits hj, Nat.mod_mod]

private theorem affineLineTuplesOf_zmod_eq (p m : ℕ) [Fact p.Prime] :
    affineLineTuplesOf (vecEquivFin p m) ((List.range p).map Nat.cast)
      ((List.range (p ^ m)).map fun x => fun j : Fin m =>
        (((Cslib.Radix.baseDigits p m x).getD j.val 0 : ℕ) : ZMod p))
      ((List.range (p ^ m - 1)).map fun v => fun j : Fin m =>
        (((Cslib.Radix.baseDigits p m (v + 1)).getD j.val 0 : ℕ) : ZMod p)) =
      affineLineTuples p m := by
  simp only [affineLineTuplesOf, affineLineTuples_eq, List.flatMap_map, List.map_map,
    Function.comp_def]
  refine List.flatMap_congr fun x _ => List.map_congr_left fun v _ =>
    List.map_congr_left fun t _ => ?_
  simp only [vecEquivFin, Equiv.coe_fn_mk, affineLinePoint_eq, ofDigitsList_eq_ofDigits]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < m := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← List.getD_eq_getElem _ 0
        (by simpa using hi' : i < (Cslib.Radix.baseDigits p m x).length),
    ← List.getD_eq_getElem _ 0
        (by simpa using hi' : i < (Cslib.Radix.baseDigits p m (v + 1)).length),
    ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]

private theorem affineLineTuples_spec (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    ∃ H : AgreementSampler (p ^ m) p,
      H.tuples = affineLineTuples p m ∧ H.leftDeg = p * (p ^ m - 1) ∧ H.pairDeg = p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := vecEquivFin p m
  let natToVec : ℕ → Fin m → ZMod p := fun x j =>
    (((Cslib.Radix.baseDigits p m x).getD j.val 0 : ℕ) : ZMod p)
  have hinv_lt {x : ℕ} (hx : x < p ^ m) : (e (natToVec x)).val = x :=
    congrArg Fin.val (e.apply_symm_apply ⟨x, hx⟩)
  have h0_eq : (e 0).val = 0 :=
    Nat.eq_of_div_pow_mod_eq (e 0).isLt (Nat.pow_pos hp.pos) fun i _ => by simp [e, vecEquivFin]
  let hbase := affineLineSamplerOf hm e ((List.range p).map Nat.cast)
    ((List.range (p ^ m)).map natToVec) ((List.range (p ^ m - 1)).map fun v => natToVec (v + 1))
    ⟨List.nodup_range.map_on fun a ha b hb h => by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 ha),
          Nat.mod_eq_of_lt (List.mem_range.1 hb)] using congrArg ZMod.val h,
      fun t => List.mem_map.2 ⟨t.val, List.mem_range.2 (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩⟩
    ⟨List.nodup_range.map_on fun a ha b hb h => by
        simpa [hinv_lt (List.mem_range.1 ha), hinv_lt (List.mem_range.1 hb)] using
          congrArg (fun v => (e v).val) h,
      fun x => List.mem_map.2 ⟨(e x).val, List.mem_range.2 (e x).isLt, e.symm_apply_apply x⟩⟩
    ⟨List.nodup_range.map_on fun a ha b hb h => by
        have := congrArg (fun v => (e v).val) h
        rw [hinv_lt (by have := List.mem_range.1 ha; omega),
          hinv_lt (by have := List.mem_range.1 hb; omega)] at this
        omega,
      fun v => by
        simp only [List.mem_map, List.mem_range]
        refine ⟨fun ⟨u, hu, heq⟩ h0 => by
          have := congrArg (fun w => (e w).val) (heq.trans h0)
          rw [hinv_lt (by omega), h0_eq] at this
          omega, fun hne => ?_⟩
        have hpos : (e v).val ≠ 0 := fun h0 => hne (e.injective (Fin.ext (h0.trans h0_eq.symm)))
        refine ⟨(e v).val - 1, by have := (e v).isLt; omega, ?_⟩
        have heq : (⟨(e v).val - 1 + 1, by have := (e v).isLt; omega⟩ : Fin (p ^ m)) = e v :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos))
        exact (congrArg e.symm heq).trans (e.symm_apply_apply v)⟩
  have hEq : hbase.tuples = affineLineTuples p m := affineLineTuplesOf_zmod_eq p m
  have hEq' : affineLineTuplesOf e ((List.range p).map Nat.cast)
      ((List.range (p ^ m)).map natToVec)
      ((List.range (p ^ m - 1)).map fun v => natToVec (v + 1)) = affineLineTuples p m := hEq
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  exact ⟨{ tuples := affineLineTuples p m, leftDeg := p * (p ^ m - 1), pairDeg := p * (p - 1),
           tuples_nonempty := hEq ▸ hbase.tuples_nonempty,
           tuple_length := by simpa [hEq, hcard] using hbase.tuple_length,
           tuple_nodup := hEq ▸ hbase.tuple_nodup, tuple_lt := hEq ▸ hbase.tuple_lt,
           leftDeg_spec := by
             simpa [hEq', hcard, hbase, affineLineSamplerOf] using hbase.leftDeg_spec,
           pairDeg_spec := by
             simpa [hEq', hcard, hbase, affineLineSamplerOf] using hbase.pairDeg_spec,
           pairDeg_mul_le := by
             simpa [hEq', hcard, hbase, affineLineSamplerOf] using hbase.pairDeg_mul_le },
         rfl, rfl, rfl⟩

/-- Executable prime-field affine-line agreement sampler `AgreementSampler (p ^ m) p` for any prime
`p` and dimension `m ≥ 1`, whose `.tuples` list is literally `affineLineTuples p m`. -/
def affineLineSampler (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) : AgreementSampler (p ^ m) p where
  tuples := affineLineTuples p m
  leftDeg := p * (p ^ m - 1)
  pairDeg := p * (p - 1)
  tuples_nonempty := let ⟨H, h1, _, _⟩ := affineLineTuples_spec p m hp hm; h1 ▸ H.tuples_nonempty
  tuple_length := let ⟨H, h1, _, _⟩ := affineLineTuples_spec p m hp hm; h1 ▸ H.tuple_length
  tuple_nodup := let ⟨H, h1, _, _⟩ := affineLineTuples_spec p m hp hm; h1 ▸ H.tuple_nodup
  tuple_lt := let ⟨H, h1, _, _⟩ := affineLineTuples_spec p m hp hm; h1 ▸ H.tuple_lt
  leftDeg_spec := let ⟨H, h1, h2, _⟩ := affineLineTuples_spec p m hp hm; h1 ▸ h2 ▸ H.leftDeg_spec
  pairDeg_spec := let ⟨H, h1, _, h3⟩ := affineLineTuples_spec p m hp hm; h1 ▸ h3 ▸ H.pairDeg_spec
  pairDeg_mul_le :=
    let ⟨H, h1, _, h3⟩ := affineLineTuples_spec p m hp hm; h1 ▸ h3 ▸ H.pairDeg_mul_le

/-- Defining equation for `(affineLineSampler p m hp hm).tuples`. -/
@[simp, scoped grind =]
theorem affineLineSampler_tuples (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    (affineLineSampler p m hp hm).tuples = affineLineTuples p m := by rfl

/-- Single-element degree of `affineLineSampler p m hp hm`. -/
@[simp, scoped grind =]
theorem affineLineSampler_leftDeg (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    (affineLineSampler p m hp hm).leftDeg = p * (p ^ m - 1) := by rfl

/-- Pair-collision degree of `affineLineSampler p m hp hm`. -/
@[simp, scoped grind =]
theorem affineLineSampler_pairDeg (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    (affineLineSampler p m hp hm).pairDeg = p * (p - 1) := by rfl

/-! ### Unrestricted bi-regular injective `D`-tuple agreement sampler -/

/-- Unrestricted executable enumeration of all length-`k` duplicate-free tuples in `[0, n)`. -/
def injTuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 =>
    (injTuples n k).flatMap fun ts =>
      ((List.range n).filter fun x => decide (x ∉ ts)).map fun x => x :: ts

/-- Base defining equation `injTuples n 0 = [[]]`. -/
@[simp, scoped grind =]
theorem injTuples_zero (n : ℕ) : injTuples n 0 = [[]] := by rfl

/-- Step defining equation for `injTuples n (k + 1)`. -/
theorem injTuples_succ (n k : ℕ) :
    injTuples n (k + 1) =
      (injTuples n k).flatMap fun ts =>
        ((List.range n).filter fun x => decide (x ∉ ts)).map fun x => x :: ts := by rfl

/-- Exact membership characterization of `injTuples n k`. -/
theorem mem_injTuples_iff {n k : ℕ} {ts : List ℕ} :
    ts ∈ injTuples n k ↔ ts.length = k ∧ ts.Nodup ∧ ∀ x ∈ ts, x < n := by
  induction k generalizing ts with
  | zero => rw [injTuples_zero, List.mem_singleton]; cases ts <;> simp
  | succ k ih =>
    rw [injTuples_succ, List.mem_flatMap]
    constructor
    · rintro ⟨rest, hrest, hmem⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
      obtain ⟨hx_lt, hx_not⟩ := List.mem_filter.1 hx
      obtain ⟨hlen, hnd, hlt⟩ := ih.1 hrest
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨of_decide_eq_true hx_not, hnd⟩, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [List.mem_range.1 hx_lt, hlt y hy]
    · rintro ⟨hlen, hnd, hlt⟩
      cases ts with
      | nil => simp at hlen
      | cons x rest =>
        obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.1 hnd
        exact ⟨rest, ih.2 ⟨by simpa using hlen, hnd',
            fun y hy => hlt y (List.mem_cons_of_mem _ hy)⟩,
          List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_range.2 (hlt x (List.mem_cons_self ..)),
            decide_eq_true hx_not⟩, rfl⟩⟩

/-- `injTuples n k` contains no duplicate tuples. -/
theorem nodup_injTuples (n k : ℕ) : (injTuples n k).Nodup := by
  induction k with
  | zero => simp [injTuples_zero]
  | succ k ih =>
    rw [injTuples_succ, List.nodup_flatMap]
    refine ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => (List.cons.inj h).1,
      ih.imp_of_mem fun {_ _} _ _ hne _ h1 h2 => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, _, heq⟩ := List.mem_map.1 h2
    exact hne (List.cons.inj heq).2.symm

/-- Length of `injTuples n k` equals `Nat.descFactorial n k`. -/
@[simp, scoped grind =]
theorem length_injTuples (n k : ℕ) : (injTuples n k).length = Nat.descFactorial n k := by
  induction k with
  | zero => simp [injTuples_zero]
  | succ k ih =>
    rw [injTuples_succ, List.length_flatMap, Nat.descFactorial_succ, mul_comm, ← ih]
    have hmap : ∀ ts ∈ injTuples n k,
        (((List.range n).filter fun x => decide (x ∉ ts)).map fun x => x :: ts).length = n - k := by
      intro ts hts
      obtain ⟨hlen, hnd, hlt⟩ := mem_injTuples_iff.1 hts
      rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have heq : ((List.range n).filter fun x => decide (x ∉ ts)).toFinset =
          Finset.range n \ ts.toFinset := by
        ext x
        simp [Finset.mem_sdiff, List.mem_toFinset]
      have hsub : ts.toFinset ⊆ Finset.range n := fun x hx =>
        Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_range,
        List.toFinset_card_of_nodup hnd, hlen]
    rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul]

private theorem descFactorial_eq_mul_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.descFactorial n k = n * Nat.descFactorial (n - 1) (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_one_sub_one]
  clear hk
  induction k' with
  | zero => simp
  | succ k' ih =>
    rw [Nat.descFactorial_succ (n' + 1) (k' + 1), Nat.descFactorial_succ n' k', ih (by omega)]
    have : n' + 1 - (k' + 1) = n' - k' := by omega
    rw [this]
    ring

private theorem countP_injTuples_perm {n k : ℕ} (σ : Equiv.Perm ℕ)
    (hσ : ∀ x, x < n ↔ σ x < n) (p : List ℕ → Bool) :
    (injTuples n k).countP (fun ts => p (ts.map σ)) = (injTuples n k).countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_injTuples n k).filter _),
    ← List.toFinset_card_of_nodup ((nodup_injTuples n k).filter _)]
  refine Finset.card_bij (fun ts _ => ts.map σ) (fun ts hts => ?_)
    (fun _ _ _ _ h => List.map_injective_iff.2 σ.injective h) (fun ts hts => ?_)
  · obtain ⟨hmem, hp⟩ := List.mem_filter.1 (List.mem_toFinset.1 hts)
    obtain ⟨hlen, hnd, hlt⟩ := mem_injTuples_iff.1 hmem
    refine List.mem_toFinset.2 (List.mem_filter.2 ⟨mem_injTuples_iff.2
      ⟨by simp [hlen], hnd.map σ.injective, fun y hy => ?_⟩, hp⟩)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hσ x).1 (hlt x hx)
  · obtain ⟨hmem, hp⟩ := List.mem_filter.1 (List.mem_toFinset.1 hts)
    obtain ⟨hlen, hnd, hlt⟩ := mem_injTuples_iff.1 hmem
    refine ⟨ts.map σ.symm, List.mem_toFinset.2 (List.mem_filter.2 ⟨mem_injTuples_iff.2
      ⟨by simp [hlen], hnd.map σ.symm.injective, fun y hy => ?_⟩, ?_⟩), by simp [List.map_map]⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hσ _).2 (by simpa using hlt x hx)
    · simpa [List.map_map] using hp

/-- Exact single-element degree of `injTuples n D`: every `i < n` belongs to
`D * Nat.descFactorial (n - 1) (D - 1)` tuples. -/
theorem countP_mem_injTuples {n D i : ℕ} (hi : i < n) :
    (injTuples n D).countP (fun T => decide (i ∈ T)) = D * Nat.descFactorial (n - 1) (D - 1) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp [injTuples_zero]
  by_cases hDn : D ≤ n
  · have hconst : ∀ j < n, (injTuples n D).countP (fun T => decide (j ∈ T)) =
        (injTuples n D).countP (fun T => decide (i ∈ T)) := fun j hj => by
      have h := countP_injTuples_perm (n := n) (k := D) (Equiv.swap i j) (fun x => by
        by_cases h1 : x = i
        · subst h1; simp [hi, hj]
        · by_cases h2 : x = j
          · subst h2; simp [hi, hj]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]) (fun T => decide (j ∈ T))
      rw [← h]
      symm
      refine List.countP_congr fun T _ => by
        let σ := Equiv.swap i j
        have hiff : i ∈ T ↔ j ∈ T.map σ := by
          rw [← Equiv.swap_apply_left i j]
          exact (List.mem_map_of_injective σ.injective).symm
        simp [σ, hiff]
    have hsum : ∑ j ∈ Finset.range n, (injTuples n D).countP (fun T => decide (j ∈ T)) =
        D * (injTuples n D).length := by
      have h1 : ∀ j ∈ Finset.range n, (injTuples n D).countP (fun T => decide (j ∈ T)) =
          ((injTuples n D).toFinset.filter fun T => j ∈ T).card := fun j _ => by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((nodup_injTuples n D).filter _)]
        congr 1
        ext T
        simp [List.mem_toFinset]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ T ∈ (injTuples n D).toFinset,
          (∑ j ∈ Finset.range n, if j ∈ T then 1 else 0) = D :=
        fun T hT => by
          obtain ⟨hlen, hnd, hlt⟩ := mem_injTuples_iff.1 (List.mem_toFinset.1 hT)
          rw [← Finset.card_filter]
          have : (Finset.range n).filter (· ∈ T) = T.toFinset := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
            exact ⟨fun h => h.2, fun hj => ⟨hlt j hj, hj⟩⟩
          rw [this, List.toFinset_card_of_nodup hnd, hlen]
      rw [Finset.sum_congr rfl h2, Finset.sum_const,
        List.toFinset_card_of_nodup (nodup_injTuples n D), smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j hj => hconst j (Finset.mem_range.1 hj), Finset.sum_const,
      Finset.card_range, smul_eq_mul, length_injTuples, descFactorial_eq_mul_pred hD hDn] at hsum
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by linarith)
  · have hnil : injTuples n D = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_injTuples, Nat.descFactorial_of_lt (by omega)])
    rw [hnil, Nat.descFactorial_of_lt (by omega : n - 1 < D - 1)]
    simp

private theorem countP_pair_injTuples_const {n D i₁ j₁ : ℕ} (hn : 2 ≤ n)
    (hi₁ : i₁ < n) (hj₁ : j₁ < n) (hne : i₁ ≠ j₁) :
    (injTuples n D).countP (fun T => decide (i₁ ∈ T ∧ j₁ ∈ T)) =
      (injTuples n D).countP (fun T => decide (0 ∈ T ∧ 1 ∈ T)) := by
  let σ₁ := Equiv.swap i₁ 0
  let σ₂ := Equiv.swap (σ₁ j₁) 1
  let σ := σ₁.trans σ₂
  have hσ₁ : ∀ x, x < n ↔ σ₁ x < n := fun x => by
    by_cases h1 : x = i₁
    · subst h1; simp [σ₁, hi₁, show 0 < n by omega]
    · by_cases h2 : x = 0
      · subst h2; simp [σ₁, hi₁, show 0 < n by omega]
      · simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hσ₁j_lt : σ₁ j₁ < n := (hσ₁ j₁).1 hj₁
  have hσ₁j_ne0 : σ₁ j₁ ≠ 0 := fun h =>
    hne (σ₁.injective (h.trans (Equiv.swap_apply_left i₁ 0).symm)).symm
  have hσ₂ : ∀ x, x < n ↔ σ₂ x < n := fun x => by
    by_cases h1 : x = σ₁ j₁
    · subst h1; simp [σ₂, hσ₁j_lt, show 1 < n by omega]
    · by_cases h2 : x = 1
      · subst h2; simp [σ₂, hσ₁j_lt, show 1 < n by omega]
      · simp [σ₂, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hσ_i : σ i₁ = 0 := by
    simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁j_ne0.symm (by decide)
  have hσ_j : σ j₁ = 1 := by simp [σ, σ₂]
  rw [← countP_injTuples_perm (n := n) (k := D) σ (fun x => (hσ₁ x).trans (hσ₂ _))
    (fun T => decide (0 ∈ T ∧ 1 ∈ T))]
  refine List.countP_congr fun T _ => by
    simp only [← hσ_i, ← hσ_j, List.mem_map_of_injective σ.injective]

/-- Exact pair-collision degree of `injTuples n D`: every distinct `i ≠ j < n` belongs to
`D * (D - 1) * Nat.descFactorial (n - 2) (D - 2)` tuples. -/
theorem countP_pair_injTuples {n D i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (injTuples n D).countP (fun T => decide (i ∈ T ∧ j ∈ T)) =
      D * (D - 1) * Nat.descFactorial (n - 2) (D - 2) := by
  by_cases hD : 2 ≤ D
  · by_cases hDn : D ≤ n
    · have hsum : ∑ p ∈ (Finset.range n).offDiag,
          (injTuples n D).countP (fun T => decide (p.1 ∈ T ∧ p.2 ∈ T)) =
          D * (D - 1) * (injTuples n D).length := by
        have h1 : ∀ p ∈ (Finset.range n).offDiag,
            (injTuples n D).countP (fun T => decide (p.1 ∈ T ∧ p.2 ∈ T)) =
            ((injTuples n D).toFinset.filter fun T => p.1 ∈ T ∧ p.2 ∈ T).card := fun p _ => by
          rw [List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup ((nodup_injTuples n D).filter _)]
          congr 1
          ext T
          simp [List.mem_toFinset]
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        have h2 : ∀ T ∈ (injTuples n D).toFinset,
            (∑ p ∈ (Finset.range n).offDiag, if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0) = D * (D - 1) :=
          fun T hT => by
            obtain ⟨hlen, hnd, hlt⟩ := mem_injTuples_iff.1 (List.mem_toFinset.1 hT)
            rw [← Finset.card_filter]
            have : (Finset.range n).offDiag.filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
                T.toFinset.offDiag := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range, List.mem_toFinset]
              exact ⟨fun ⟨⟨_, _, hne⟩, ha, hb⟩ => ⟨ha, hb, hne⟩,
                fun ⟨ha, hb, hne⟩ => ⟨⟨hlt a ha, hlt b hb, hne⟩, ha, hb⟩⟩
            rw [this, Finset.offDiag_card, List.toFinset_card_of_nodup hnd, hlen, Nat.mul_sub_one]
        rw [Finset.sum_congr rfl h2, Finset.sum_const,
          List.toFinset_card_of_nodup (nodup_injTuples n D), smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun p hp =>
        countP_pair_injTuples_const (by omega) (Finset.mem_range.1 (Finset.mem_offDiag.1 hp).1)
          (Finset.mem_range.1 (Finset.mem_offDiag.1 hp).2.1) (Finset.mem_offDiag.1 hp).2.2,
        Finset.sum_const, Finset.offDiag_card, Finset.card_range, smul_eq_mul,
        length_injTuples] at hsum
      have hdesc : Nat.descFactorial n D = n * (n - 1) * Nat.descFactorial (n - 2) (D - 2) := by
        rw [descFactorial_eq_mul_pred (by omega) hDn,
          descFactorial_eq_mul_pred (by omega) (by omega), show n - 1 - 1 = n - 2 by omega,
          show D - 1 - 1 = D - 2 by omega]
        ring
      rw [(Nat.mul_sub_one n n).symm, hdesc] at hsum
      rw [countP_pair_injTuples_const (by omega) hi hj hij]
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n - 1)) (by linarith)
    · have hnil : injTuples n D = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_injTuples, Nat.descFactorial_of_lt (by omega)])
      rw [hnil, Nat.descFactorial_of_lt (by omega : n - 2 < D - 2)]
      simp
  · have hD0 : D * (D - 1) = 0 := by rcases D with _ | _ | _ <;> simp at hD ⊢
    rw [hD0, zero_mul, List.countP_eq_zero]
    intro T hT hdec
    obtain ⟨hiT, hjT⟩ := of_decide_eq_true hdec
    have hlen : T.length = D := (mem_injTuples_iff.1 hT).1
    rcases T with _ | ⟨x, _ | ⟨y, ts⟩⟩
    · simp at hiT
    · exact hij ((List.mem_singleton.1 hiT).trans (List.mem_singleton.1 hjT).symm)
    · simp at hlen
      omega

/-- Unrestricted bi-regular injective `D`-tuple agreement sampler on `[0, n)` for any `2 ≤ D ≤ n`.
Works for arbitrary `n` without requiring `n` to be a prime power `D^m`. -/
def injectiveTupleSampler (n D : ℕ) (hD : 2 ≤ D) (hDn : D ≤ n) : AgreementSampler n D where
  tuples := injTuples n D
  leftDeg := D * Nat.descFactorial (n - 1) (D - 1)
  pairDeg := D * (D - 1) * Nat.descFactorial (n - 2) (D - 2)
  tuples_nonempty := by rw [length_injTuples]; exact Nat.descFactorial_pos.2 hDn
  tuple_length := fun _ hT => (mem_injTuples_iff.1 hT).1
  tuple_nodup := fun _ hT => (mem_injTuples_iff.1 hT).2.1
  tuple_lt := fun _ hT => (mem_injTuples_iff.1 hT).2.2
  leftDeg_spec := fun _ hi => countP_mem_injTuples hi
  pairDeg_spec := fun _ hi _ hj hij => (countP_pair_injTuples hi hj hij).le
  pairDeg_mul_le := by
    have hdesc : Nat.descFactorial n D = n * (n - 1) * Nat.descFactorial (n - 2) (D - 2) := by
      rw [descFactorial_eq_mul_pred (by omega) hDn,
        descFactorial_eq_mul_pred (by omega) (by omega), show n - 1 - 1 = n - 2 by omega,
        show D - 1 - 1 = D - 2 by omega]
      ring
    rw [length_injTuples, hdesc]
    exact le_of_eq (by ring)

/-- Defining equation for `(injectiveTupleSampler n D hD hDn).tuples`. -/
@[simp, scoped grind =]
theorem injectiveTupleSampler_tuples (n D : ℕ) (hD : 2 ≤ D) (hDn : D ≤ n) :
    (injectiveTupleSampler n D hD hDn).tuples = injTuples n D := by rfl

/-- Single-element degree of `injectiveTupleSampler n D hD hDn`. -/
@[simp, scoped grind =]
theorem injectiveTupleSampler_leftDeg (n D : ℕ) (hD : 2 ≤ D) (hDn : D ≤ n) :
    (injectiveTupleSampler n D hD hDn).leftDeg = D * Nat.descFactorial (n - 1) (D - 1) := by rfl

/-- Pair-collision degree of `injectiveTupleSampler n D hD hDn`. -/
@[simp, scoped grind =]
theorem injectiveTupleSampler_pairDeg (n D : ℕ) (hD : 2 ≤ D) (hDn : D ≤ n) :
    (injectiveTupleSampler n D hD hDn).pairDeg =
      D * (D - 1) * Nat.descFactorial (n - 2) (D - 2) := by rfl

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Non-vacuity check: executable prime-field affine-line sampler on `F_2^2` (`n = 4, D = 2`).
private example :
    let H := affineLineSampler 2 2 (by decide) (by decide)
    H.tuples.length = 12 ∧ H.leftDeg = 6 ∧ H.pairDeg = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [affineLineSampler_tuples]; decide
  · rw [affineLineSampler_leftDeg]; rfl
  · rw [affineLineSampler_pairDeg]

-- Non-vacuity check: unrestricted injective-tuple sampler on `n = 3, D = 2` (non-prime-power `n`).
private example :
    let H := injectiveTupleSampler 3 2 (by decide) (by decide)
    H.tuples.length = 6 ∧ H.leftDeg = 4 ∧ H.pairDeg = 2 := by
  refine ⟨?_, rfl, rfl⟩
  rw [injectiveTupleSampler_tuples]
  decide

end Cslib.PCP
