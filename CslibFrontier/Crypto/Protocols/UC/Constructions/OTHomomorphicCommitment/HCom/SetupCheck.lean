/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.LinearMask
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# GF(2) Linear Algebra, Greedy Pairing, and Soundness Bounds for OT-Based `fHCom`

This module provides the elementary GF(2) combinatorics and finite-probability lemmas used by the
unconditional `fotFixedLen → fHCom` UC realization:

* **List-indexed XOR and linear-check algebra** (`xorList`, `linVec`, `dotMain`, `checkVal`):
  connects `UC.xorBits` on committed slot tables with `BitString` dot products and proves exact
  linearity across `listXor` and OT selection.
* **Affine GF(2) solution spaces** (`linSol`, `uniform_linSol_map_add`,
  `uniform_linSol_disintegrate`): exact translation invariance and 1-bit conditioning for the
  zero-error honest-committer (`0 ∉ C`) simulation.
* **Strict majority, greedy pairing, and soundness bounds** (`strictMajorityVec`,
  `exists_disjoint_pairs_of_count_le`, `badChallenges_measure_le`,
  `uniform_affSet_split`, `toOuterMeasure_affSet_match_eq`, `closeTo_bind_right_tsum`): proves that
  among `4 * κ` difference vectors either a unique strict-majority vector appears at least
  `2 * κ + 1` times or `κ` pairwise-disjoint differing pairs exist, yielding setup separation error
  `≤ κ * 2⁻¹ ^ κ` and exact `2⁻¹ ^ |S|` guessing probability on untouched uniform coordinates.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.xorList`, `linVec`, `dotMain`, `checkVal`: GF(2) linear opening
  and setup-check evaluations.
* `Cslib.Crypto.Protocols.UC.HCom.linSol`: finite affine GF(2) solution set.
* `Cslib.Crypto.Protocols.UC.HCom.strictMajorityVec`: computable strict-majority finder.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.linVec_dotProduct_ofList`,
  `Cslib.Crypto.Protocols.UC.HCom.checkVal_select`, `xorList_select`: GF(2) linearity laws.
* `Cslib.Crypto.Protocols.UC.HCom.uniform_linSol_map_add`,
  `Cslib.Crypto.Protocols.UC.HCom.uniform_linSol_disintegrate`: exact affine-space laws.
* `Cslib.Crypto.Protocols.UC.HCom.strictMajorityVec_eq_some_iff`,
  `Cslib.Crypto.Protocols.UC.HCom.exists_disjoint_pairs_of_count_le`,
  `Cslib.Crypto.Protocols.UC.HCom.badChallenges_measure_le`: majority/pairing dichotomy and setup
  soundness.
* `Cslib.Crypto.Protocols.UC.HCom.uniform_affSet_split`,
  `Cslib.Crypto.Protocols.UC.HCom.toOuterMeasure_affSet_match_eq`,
  `Cslib.Crypto.Protocols.UC.HCom.closeTo_bind_right_tsum`: lazy coordinate sampling and variable
  budget `CloseTo` chaining.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### List-indexed XOR, linear indicator vectors, and setup-check evaluations -/

/-- XOR of the entries of bit-list `v` at indices `ids` (missing indices default to `false`). -/
@[expose] def xorList (v : List Bool) (ids : List ℕ) : Bool :=
  ids.foldl (fun acc id => acc ^^ v.getD id false) false

private theorem foldl_xorList_init (v : List Bool) (init : Bool) (ids : List ℕ) :
    ids.foldl (fun acc id => acc ^^ v.getD id false) init = (init ^^ xorList v ids) := by
  induction ids generalizing init with
  | nil => simp [xorList]
  | cons id rest ih =>
    simp only [xorList, List.foldl_cons, Bool.false_xor]
    rw [ih, ih (v.getD id false)]
    cases init <;> cases v.getD id false <;> cases xorList v rest <;> rfl

@[simp] theorem xorList_nil (v : List Bool) : xorList v [] = false := rfl

theorem xorList_cons (v : List Bool) (id : ℕ) (ids : List ℕ) :
    xorList v (id :: ids) = (v.getD id false ^^ xorList v ids) := by
  simp only [xorList, List.foldl_cons, Bool.false_xor]
  exact foldl_xorList_init v (v.getD id false) ids

theorem xorList_append (v : List Bool) (l₁ l₂ : List ℕ) :
    xorList v (l₁ ++ l₂) = (xorList v l₁ ^^ xorList v l₂) := by
  simp only [xorList, List.foldl_append]
  exact foldl_xorList_init v _ l₂

theorem xorList_congr {v₁ v₂ : List Bool} {ids : List ℕ}
    (h : ∀ id ∈ ids, v₁.getD id false = v₂.getD id false) :
    xorList v₁ ids = xorList v₂ ids := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    rw [xorList_cons, xorList_cons, h id (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem xorList_eq_xorBits (v : List Bool) (ids : List ℕ) :
    xorList v ids = xorBits (fun id => some (v.getD id false)) ids := rfl

theorem xorList_listXor_pair {L : ℕ} (a b : List Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < L) :
    xorList (listXor L [a, b]) ids = (xorList a ids ^^ xorList b ids) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have hid : id < L := hids id (List.mem_cons_self ..)
    have hget : (listXor L [a, b]).getD id false = (a.getD id false ^^ b.getD id false) :=
      getD_listXor_pair L a b id hid
    rw [xorList_cons, xorList_cons, xorList_cons, hget,
      ih fun x hx => hids x (List.mem_cons_of_mem _ hx)]
    cases a.getD id false <;> cases b.getD id false <;> cases xorList a rest <;>
      cases xorList b rest <;> rfl

theorem xorList_select {L : ℕ} (m₀ m₁ : List Bool) (δ : Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < L) :
    xorList (if δ then m₁ else m₀) ids =
      (xorList m₀ ids ^^ (δ && xorList (listXor L [m₀, m₁]) ids)) := by
  rw [xorList_listXor_pair m₀ m₁ hids]
  cases δ
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases xorList m₀ ids <;> cases xorList m₁ ids <;> rfl

/-- GF(2) indicator vector of index list `ids` in `BitString c` (coordinate `i` is the parity of
occurrences of `i.val` in `ids`). -/
@[expose] def linVec (c : ℕ) (ids : List ℕ) : BitString c :=
  ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc) 0

private theorem foldl_linVec_init (c : ℕ) (init : BitString c) (ids : List ℕ) :
    ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc) init =
      init + linVec c ids := by
  induction ids generalizing init with
  | nil => simp [linVec]
  | cons id rest ih =>
    simp only [linVec, List.foldl_cons]
    split_ifs with h
    · rw [zero_add, ih, ih (Pi.single ⟨id, h⟩ true), add_assoc]
    · exact ih init

@[simp] theorem linVec_nil (c : ℕ) : linVec c [] = 0 := rfl

theorem linVec_cons (c id : ℕ) (ids : List ℕ) :
    linVec c (id :: ids) =
      (if h : id < c then Pi.single ⟨id, h⟩ true else 0) + linVec c ids := by
  by_cases h : id < c
  · simp only [linVec, List.foldl_cons, h, ↓reduceDIte, zero_add]
    exact foldl_linVec_init c (Pi.single ⟨id, h⟩ true) ids
  · simp only [linVec, List.foldl_cons, h, ↓reduceDIte, zero_add]

theorem linVec_dotProduct {c : ℕ} (v : BitString c) {ids : List ℕ} (hids : ∀ id ∈ ids, id < c) :
    linVec c ids ⬝ᵥ v = xorList (List.ofFn v) ids := by
  induction ids with
  | nil => simp [linVec, Bool.zero_eq_false]
  | cons id rest ih =>
    have hid : id < c := hids id (List.mem_cons_self ..)
    rw [linVec_cons, dite_eq_left_of_eq_true (eq_true hid), add_dotProduct, single_dotProduct,
      xorList_cons, ih fun x hx => hids x (List.mem_cons_of_mem _ hx)]
    simp [Bool.add_eq_xor, Bool.mul_eq_and, hid]

theorem linVec_dotProduct_ofList {c : ℕ} (w : List Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    linVec c ids ⬝ᵥ ofList c w = xorList w ids := by
  rw [linVec_dotProduct (ofList c w) hids]
  refine xorList_congr fun id hid => ?_
  have hlt := hids id hid
  simp [ofList, hlt]

theorem linVec_dotProduct_eq_xorBits {c : ℕ} (bits : ℕ → Option Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    linVec c ids ⬝ᵥ (fun i : Fin c => (bits i.val).getD false) = xorBits bits ids := by
  rw [linVec_dotProduct _ hids]
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have hid := hids id (List.mem_cons_self ..)
    rw [xorList_cons]
    have hxb : xorBits bits (id :: rest) = ((bits id).getD false ^^ xorBits bits rest) := by
      simpa [xorBits] using xorBits_append bits [id] rest
    rw [hxb, ← ih fun x hx => hids x (List.mem_cons_of_mem _ hx)]
    simp [hid]

theorem linVec_apply_of_notMem {c : ℕ} {ids : List ℕ} {i : Fin c} (hi : i.val ∉ ids) :
    linVec c ids i = false := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    rw [linVec_cons, Pi.add_apply, ih fun h => hi (List.mem_cons_of_mem _ h)]
    have hne : i.val ≠ id := fun h => hi (h ▸ List.mem_cons_self ..)
    split_ifs with h
    · have hfin : i ≠ ⟨id, h⟩ := fun hf => hne (congrArg Fin.val hf)
      simp [Pi.single_eq_of_ne hfin]
    · simp

/-- Main-coordinate GF(2) dot product of the first `c` bits of `e` and `v`. -/
@[expose] def dotMain (c : ℕ) (e v : List Bool) : Bool :=
  ofList c e ⬝ᵥ ofList c v

/-- Setup linear check evaluation at mask index `t`: `v[c + t] ⊕ (e ⬝ᵥ v|_{< c})`. -/
@[expose] def checkVal (c t : ℕ) (e v : List Bool) : Bool :=
  v.getD (c + t) false ^^ dotMain c e v

theorem ofList_listXor_pair_le {c L : ℕ} (h : c ≤ L) (a b : List Bool) :
    ofList c (listXor L [a, b]) = ofList c a + ofList c b := by
  funext i
  have hi : i.val < L := Nat.lt_of_lt_of_le i.isLt h
  simp only [ofList, Pi.add_apply, Bool.add_eq_xor]
  exact getD_listXor_pair L a b i.val hi

theorem checkVal_listXor_pair {c κ t : ℕ} (ht : t < κ) (e a b : List Bool) :
    checkVal c t e (listXor (c + κ) [a, b]) = (checkVal c t e a ^^ checkVal c t e b) := by
  have hget : (listXor (c + κ) [a, b]).getD (c + t) false =
      (a.getD (c + t) false ^^ b.getD (c + t) false) :=
    getD_listXor_pair (c + κ) a b (c + t) (by omega)
  have hdot : dotMain c e (listXor (c + κ) [a, b]) = (dotMain c e a ^^ dotMain c e b) := by
    simp only [dotMain, ofList_listXor_pair_le (Nat.le_add_right c κ), dotProduct_add,
      Bool.add_eq_xor]
  simp only [checkVal, hget, hdot]
  cases a.getD (c + t) false <;> cases b.getD (c + t) false <;> cases dotMain c e a <;>
    cases dotMain c e b <;> rfl

theorem checkVal_select {c κ t : ℕ} (ht : t < κ) (e m₀ m₁ : List Bool) (δ : Bool) :
    checkVal c t e (if δ then m₁ else m₀) =
      (checkVal c t e m₀ ^^ (δ && checkVal c t e (listXor (c + κ) [m₀, m₁]))) := by
  rw [checkVal_listXor_pair ht]
  cases δ
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases checkVal c t e m₀ <;> cases checkVal c t e m₁ <;> rfl

/-! ### Affine GF(2) solution spaces `linSol` -/

/-- Set of `c`-bit vectors satisfying all GF(2) linear equations `(a, t)` in `eqs`. -/
@[expose] def linSol (c : ℕ) (eqs : List (BitString c × Bool)) : Finset (BitString c) :=
  Finset.univ.filter fun x => eqs.all fun p => p.1 ⬝ᵥ x == p.2

@[simp] theorem mem_linSol_iff {c : ℕ} {eqs : List (BitString c × Bool)} {x : BitString c} :
    x ∈ linSol c eqs ↔ ∀ p ∈ eqs, p.1 ⬝ᵥ x = p.2 := by
  simp [linSol]

@[simp] theorem linSol_nil (c : ℕ) : linSol c [] = Finset.univ := by
  ext x; simp

theorem linSol_cons {c : ℕ} (a : BitString c) (b : Bool) (eqs : List (BitString c × Bool)) :
    linSol c ((a, b) :: eqs) = (linSol c eqs).filter fun x => a ⬝ᵥ x = b := by
  ext x
  simp [and_comm]

theorem linSol_shift {c : ℕ} (eqs : List (BitString c × Bool)) (y : BitString c) :
    (linSol c eqs).image (· + y) =
      linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))) := by
  ext z
  simp only [Finset.mem_image, mem_linSol_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨x, hx, rfl⟩ p hp
    rw [dotProduct_add, hx p hp, Bool.add_eq_xor]
  · intro hz
    refine ⟨z + y, fun p hp => ?_, by rw [add_assoc, add_self_bitString, add_zero]⟩
    rw [dotProduct_add, hz p hp, Bool.add_eq_xor]
    cases p.2 <;> cases p.1 ⬝ᵥ y <;> rfl

theorem linSol_shift_nonempty {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (y : BitString c) :
    (linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y)))).Nonempty := by
  rw [← linSol_shift]
  exact h.image _

theorem uniform_linSol_map_add {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (y : BitString c) :
    (PMF.uniformOfFinset (linSol c eqs) h).map (· + y) =
      PMF.uniformOfFinset (linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))))
        (linSol_shift_nonempty h y) := by
  have hinj : Function.Injective (fun x : BitString c => x + y) := fun x₁ x₂ h12 => by
    have := congrArg (· + y) h12
    simpa [add_assoc, add_self_bitString] using this
  have hcard : (linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y)))).card =
      (linSol c eqs).card := by
    rw [← linSol_shift, Finset.card_image_of_injective _ hinj]
  ext z
  rw [PMF.map_apply, PMF.uniformOfFinset_apply, hcard]
  rw [tsum_eq_single (z + y)]
  · have hmem : z + y ∈ linSol c eqs ↔
        z ∈ linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))) := by
      rw [← linSol_shift, Finset.mem_image]
      constructor
      · intro hx; exact ⟨z + y, hx, by rw [add_assoc, add_self_bitString, add_zero]⟩
      · rintro ⟨x, hx, rfl⟩; simpa [add_assoc, add_self_bitString] using hx
    simp only [PMF.uniformOfFinset_apply, add_assoc, add_self_bitString, add_zero, ↓reduceIte,
      hmem]
    by_cases hz : z ∈ linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))) <;> simp [hz]
  · intro x hx
    have hne : z ≠ x + y := fun hEq => hx (by rw [hEq, add_assoc, add_self_bitString, add_zero])
    simp [hne]

theorem card_linSol_cons_eq {c : ℕ} {eqs : List (BitString c × Bool)} {a : BitString c}
    (h₀ : (linSol c ((a, false) :: eqs)).Nonempty)
    (h₁ : (linSol c ((a, true) :: eqs)).Nonempty) :
    (linSol c ((a, false) :: eqs)).card = (linSol c ((a, true) :: eqs)).card := by
  obtain ⟨x₀, hx₀⟩ := h₀
  obtain ⟨x₁, hx₁⟩ := h₁
  rw [mem_linSol_iff] at hx₀ hx₁
  let d : BitString c := x₀ + x₁
  have hda : a ⬝ᵥ d = true := by
    rw [dotProduct_add, hx₀ (a, false) (List.mem_cons_self ..),
      hx₁ (a, true) (List.mem_cons_self ..)]
    rfl
  have hdeq : ∀ p ∈ eqs, p.1 ⬝ᵥ d = false := fun p hp => by
    rw [dotProduct_add, hx₀ p (List.mem_cons_of_mem _ hp), hx₁ p (List.mem_cons_of_mem _ hp),
      BooleanRing.add_self]
    rfl
  refine Finset.card_bij (fun x _ => x + d) ?_ ?_ ?_
  · intro x hx
    rw [mem_linSol_iff] at hx ⊢
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [dotProduct_add, hx (a, false) (List.mem_cons_self ..), hda]; rfl
    · rw [dotProduct_add, hx p (List.mem_cons_of_mem _ hp), hdeq p hp]; simp [Bool.zero_eq_false]
  · intro x _ y _ hxy
    have := congrArg (· + d) hxy
    simpa [add_assoc, add_self_bitString] using this
  · intro y hy
    refine ⟨y + d, ?_, by rw [add_assoc, add_self_bitString, add_zero]⟩
    rw [mem_linSol_iff] at hy ⊢
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [dotProduct_add, hy (a, true) (List.mem_cons_self ..), hda]; rfl
    · rw [dotProduct_add, hy p (List.mem_cons_of_mem _ hp), hdeq p hp]; simp [Bool.zero_eq_false]

theorem uniform_linSol_disintegrate {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (a : BitString c)
    (h₀ : (linSol c ((a, false) :: eqs)).Nonempty)
    (h₁ : (linSol c ((a, true) :: eqs)).Nonempty) :
    PMF.uniformOfFinset (linSol c eqs) h =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (linSol c ((a, bit) :: eqs)) (by cases bit <;> assumption) := by
  have hcard_eq := card_linSol_cons_eq h₀ h₁
  have hpart : (linSol c eqs).card = 2 * (linSol c ((a, false) :: eqs)).card := by
    have hu : linSol c eqs = linSol c ((a, false) :: eqs) ∪ linSol c ((a, true) :: eqs) := by
      ext x
      simp only [Finset.mem_union, linSol_cons, Finset.mem_filter]
      constructor
      · intro hx
        cases hax : a ⬝ᵥ x
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (linSol c ((a, false) :: eqs)) (linSol c ((a, true) :: eqs)) := by
      refine Finset.disjoint_left.mpr fun x h0 h1 => ?_
      rw [linSol_cons, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1
      cases h1.2
    rw [hu, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]
  have h2inv : ((2 * ((linSol c ((a, false) :: eqs)).card : ℝ≥0∞))⁻¹) =
      (2 : ℝ≥0∞)⁻¹ * ((linSol c ((a, false) :: eqs)).card : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))
  ext x
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFinset_apply,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply,
    PMF.uniformOfFinset_apply, Fintype.card_bool, hpart, ← hcard_eq]
  have hmem_iff (b : Bool) : x ∈ linSol c ((a, b) :: eqs) ↔ x ∈ linSol c eqs ∧ a ⬝ᵥ x = b := by
    rw [linSol_cons, Finset.mem_filter]
  by_cases hx : x ∈ linSol c eqs
  · cases hax : a ⬝ᵥ x
    · have hxf : x ∈ linSol c ((a, false) :: eqs) := (hmem_iff false).mpr ⟨hx, hax⟩
      have hxt : x ∉ linSol c ((a, true) :: eqs) := fun h2 => by
        have := ((hmem_iff true).mp h2).2
        rw [hax] at this
        cases this
      simp only [hx, hxf, hxt, ↓reduceIte, mul_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat, h2inv]
    · have hxt : x ∈ linSol c ((a, true) :: eqs) := (hmem_iff true).mpr ⟨hx, hax⟩
      have hxf : x ∉ linSol c ((a, false) :: eqs) := fun h2 => by
        have := ((hmem_iff false).mp h2).2
        rw [hax] at this
        cases this
      simp only [hx, hxf, hxt, ↓reduceIte, mul_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat, h2inv]
  · have hxf : x ∉ linSol c ((a, false) :: eqs) := fun h2 => hx ((hmem_iff false).mp h2).1
    have hxt : x ∉ linSol c ((a, true) :: eqs) := fun h2 => hx ((hmem_iff true).mp h2).1
    simp [hx, hxf, hxt]

theorem linSol_cons_eq_self_of_empty {c : ℕ} {eqs : List (BitString c × Bool)} {a : BitString c}
    {b : Bool} (hemp : ¬(linSol c ((a, !b) :: eqs)).Nonempty) :
    linSol c ((a, b) :: eqs) = linSol c eqs := by
  ext x
  simp only [linSol_cons, Finset.mem_filter, and_iff_left_iff_imp]
  intro hx
  by_contra hne
  have hnot : a ⬝ᵥ x = !b := by cases hb : b <;> cases ha : a ⬝ᵥ x <;> simp_all
  exact hemp ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hnot⟩⟩

/-! ### Strict majority finder and greedy disjoint pairing -/

/-- Computable strict-majority finder over `P : Fin m → α`: returns `some u` if some value `u`
appears strictly more than `m / 2` times (`m < 2 * count u`), and `none` otherwise. -/
@[expose] def strictMajorityVec {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) : Option α :=
  (List.finRange m).findSome? fun j =>
    if m < 2 * (Finset.univ.filter fun i => P i = P j).card then some (P j) else none

theorem strictMajorityVec_unique {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) {u v : α}
    (hu : m < 2 * (Finset.univ.filter fun i => P i = u).card)
    (hv : m < 2 * (Finset.univ.filter fun i => P i = v).card) : u = v := by
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun i => P i = u)
      (Finset.univ.filter fun i => P i = v) :=
    Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle : (Finset.univ.filter fun i => P i = u).card +
      (Finset.univ.filter fun i => P i = v).card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  omega

theorem strictMajorityVec_eq_some_iff {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) (u : α) :
    strictMajorityVec P = some u ↔ m < 2 * (Finset.univ.filter fun i => P i = u).card := by
  constructor
  · intro h
    rw [strictMajorityVec, List.findSome?_eq_some_iff] at h
    rcases h with ⟨_, j, _, _, hcond, _⟩
    split_ifs at hcond with hlt
    · cases hcond
      exact hlt
  · intro hu
    have hex : ∃ j : Fin m, P j = u := by
      have hpos : 0 < (Finset.univ.filter fun i => P i = u).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    cases hm : strictMajorityVec P with
    | none =>
      obtain ⟨j, rfl⟩ := hex
      rw [strictMajorityVec, List.findSome?_eq_none_iff] at hm
      have hj := hm j (List.mem_finRange j)
      simp [hu] at hj
    | some v =>
      rw [strictMajorityVec, List.findSome?_eq_some_iff] at hm
      rcases hm with ⟨_, j, _, _, hcond, _⟩
      split_ifs at hcond with hlt
      cases hcond
      exact congrArg some (strictMajorityVec_unique P hlt hu)

theorem strictMajorityVec_eq_none_iff {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) :
    strictMajorityVec P = none ↔ ∀ u, 2 * (Finset.univ.filter fun i => P i = u).card ≤ m := by
  constructor
  · intro h u
    by_contra hlt
    have hgt : m < 2 * (Finset.univ.filter fun i => P i = u).card := by omega
    have hs := (strictMajorityVec_eq_some_iff P u).mpr hgt
    rw [h] at hs
    cases hs
  · intro h
    cases hm : strictMajorityVec P with
    | none => rfl
    | some u =>
      have hgt := (strictMajorityVec_eq_some_iff P u).mp hm
      have hle := h u
      omega

private theorem greedy_disjoint_pairs {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α)
    (k : ℕ) (hk : 2 * k ≤ m)
    (hcount : ∀ u, (Finset.univ.filter fun i => P i = u).card ≤ m - 2 * k) :
    ∀ r ≤ k, ∃ (S : Finset (Fin m)) (pairs : Fin r → Fin m × Fin m),
      S.card = 2 * r ∧
      (∀ i, (pairs i).1 ∈ S ∧ (pairs i).2 ∈ S) ∧
      (∀ i, P (pairs i).1 ≠ P (pairs i).2) ∧
      Function.Injective fun p : Fin r × Bool => if p.2 then (pairs p.1).2 else (pairs p.1).1
  | 0, _ => ⟨∅, fun i => Fin.elim0 i, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun ⟨i, _⟩ => Fin.elim0 i⟩
  | r + 1, hr => by
    obtain ⟨S, pairs, hScard, hSmem, hdiff, hinj⟩ :=
      greedy_disjoint_pairs P k hk hcount r (Nat.le_of_succ_le hr)
    let R := Finset.univ \ S
    have hRcard : R.card = m - 2 * r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    have hRpos : 0 < R.card := by omega
    obtain ⟨a, haR⟩ := Finset.card_pos.mp hRpos
    have hexB : ∃ b ∈ R, P b ≠ P a := by
      by_contra hall
      push Not at hall
      have hsub : R ⊆ Finset.univ.filter (fun i => P i = P a) := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hall b hb⟩
      have hle1 : R.card ≤ (Finset.univ.filter fun i => P i = P a).card := Finset.card_le_card hsub
      have hle2 := hcount (P a)
      omega
    obtain ⟨b, hbR, hPba⟩ := hexB
    have hab : a ≠ b := fun h => hPba (h ▸ rfl)
    have haS : a ∉ S := (Finset.mem_sdiff.mp haR).2
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hbR).2
    refine ⟨insert a (insert b S), Fin.snoc pairs (a, b), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hab, haS]), Finset.card_insert_of_notMem hbS,
        hScard]
      omega
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj := hSmem j
        simp [Fin.snoc_castSucc, hj.1, hj.2]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hPba.symm
      · intro j
        simpa [Fin.snoc_castSucc] using hdiff j
    · rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      have hlast : ∀ (j : Fin r) (bj : Bool),
          (if bj then (pairs j).2 else (pairs j).1) ∈ S := fun j bj => by
        cases bj <;> [exact (hSmem j).1; exact (hSmem j).2]
      refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
      · intro hEq
        simp only [Fin.snoc_last] at hEq
        cases b₁ <;> cases b₂
        · rfl
        · exact (hab hEq).elim
        · exact (hab hEq.symm).elim
        · rfl
      · intro hEq
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          exact haS (hEq ▸ hlast j₂ b₂)
        · simp only [↓reduceIte] at hEq
          exact hbS (hEq ▸ hlast j₂ b₂)
      · intro hEq
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          exact haS (hEq.symm ▸ hlast j₁ b₁)
        · simp only [↓reduceIte] at hEq
          exact hbS (hEq.symm ▸ hlast j₁ b₁)
      · intro hEq
        simp only [Fin.snoc_castSucc] at hEq
        have hpair := hinj (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) hEq
        cases hpair
        rfl

/-- **Greedy disjoint pairing:** among `4 * κ` vectors with no strict majority (`count u ≤ 2 * κ`
for every `u`), there exist `κ` pairwise-disjoint pairs `(a r, b r)` with `P (a r) ≠ P (b r)`. -/
theorem exists_disjoint_pairs_of_count_le {κ : ℕ} {α : Type} [DecidableEq α]
    (P : Fin (4 * κ) → α)
    (hcount : ∀ u, (Finset.univ.filter fun i => P i = u).card ≤ 2 * κ) :
    ∃ a b : Fin κ → Fin (4 * κ),
      (∀ r, P (a r) ≠ P (b r)) ∧
      Function.Injective fun p : Fin κ × Bool => if p.2 then b p.1 else a p.1 := by
  have hcount' : ∀ u, (Finset.univ.filter fun i => P i = u).card ≤ 4 * κ - 2 * κ := fun u => by
    have := hcount u; omega
  obtain ⟨_, pairs, _, _, hdiff, hinj⟩ := greedy_disjoint_pairs P κ (by omega) hcount' κ le_rfl
  exact ⟨fun r => (pairs r).1, fun r => (pairs r).2, hdiff, hinj⟩

/-! ### Setup challenge separation bound (`≤ κ * 2⁻¹ ^ κ`) -/

private theorem card_dotProduct_eq_bit {d : ℕ} {w : Fin d → Bool} (hw : w ≠ 0) (b : Bool) :
    (Finset.univ.filter fun x : Fin d → Bool => x ⬝ᵥ w = b).card = 2 ^ (d - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, w j = true := by
    by_contra h
    simp only [not_exists, Bool.not_eq_true] at h
    exact hw (funext h)
  have hcongr : (Finset.univ.filter fun x : Fin d → Bool => x ⬝ᵥ w = b) =
      Finset.univ.filter fun x : Fin d → Bool =>
        Cslib.parityOn (Finset.univ.filter fun i => w i = true) x = b := by
    ext x
    simp [Cslib.BitString.dotProduct_eq_parityOn]
  rw [hcongr, Cslib.card_filter_parityOn_eq ⟨j, by simpa using hj⟩ b, Fintype.card_fin]

private theorem measure_unseparated_pair {κ c : ℕ} {u v : BitString c} (huv : u ≠ v)
    (mDiff : Fin κ → Bool) :
    (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure
        { es | ∀ t : Fin κ, (mDiff t ^^ (es t ⬝ᵥ u)) = (es t ⬝ᵥ v) } =
      (2 : ℝ≥0∞)⁻¹ ^ κ := by
  have hw : u + v ≠ 0 := fun h => huv <| funext fun i => by
    have hi : u i + v i = false := congrFun h i
    cases hui : u i <;> cases hvi : v i <;> simp_all
  have hcpos : 1 ≤ c := by
    by_contra hc0
    have hc : c = 0 := by omega
    subst hc
    exact hw (Subsingleton.elim _ _)
  let F : Finset (Fin κ → BitString c) :=
    Finset.univ.filter fun es => ∀ t : Fin κ, es t ⬝ᵥ (u + v) = mDiff t
  have hset : { es : Fin κ → BitString c |
      ∀ t : Fin κ, (mDiff t ^^ (es t ⬝ᵥ u)) = (es t ⬝ᵥ v) } = (F : Set (Fin κ → BitString c)) := by
    ext es
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun t => ?_
    rw [dotProduct_add, Bool.add_eq_xor]
    cases mDiff t <;> cases es t ⬝ᵥ u <;> cases es t ⬝ᵥ v <;> simp
  have hcard : F.card = (2 ^ (c - 1)) ^ κ := by
    have hpi : F = Fintype.piFinset fun t : Fin κ =>
        Finset.univ.filter fun e : BitString c => e ⬝ᵥ (u + v) = mDiff t := by
      ext es
      simp [F, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset,
      Finset.prod_congr rfl fun t _ => card_dotProduct_eq_bit hw (mDiff t)]
    simp
  rw [hset, PMF.toOuterMeasure_apply_finset]
  have hsum : ∑ es ∈ F, (PMF.uniformOfFintype (Fin κ → BitString c)) es =
      (F.card : ℝ≥0∞) * ((Fintype.card (Fin κ → BitString c) : ℝ≥0∞))⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  rw [hsum, hcard, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin]
  have hpow : (2 ^ c) ^ κ = 2 ^ κ * (2 ^ (c - 1)) ^ κ := by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hcpos]
  rw [hpow]
  push_cast
  have h2ne : ((2 : ℝ≥0∞) ^ (c - 1)) ^ κ ≠ 0 := by positivity
  have h2top : ((2 : ℝ≥0∞) ^ (c - 1)) ^ κ ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp))
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp))),
    mul_left_comm, ENNReal.mul_inv_cancel h2ne h2top, mul_one, ENNReal.inv_pow]

/-- **Setup challenge separation bound:** for `κ` differing pairs `(a r, b r)` and arbitrary mask
differences `maskDiff`, the probability that `κ` independent uniform challenges `es` fail to
separate some pair is at most `κ * 2⁻¹ ^ κ`. -/
theorem badChallenges_measure_le {κ c : ℕ} (P : Fin (4 * κ) → BitString c)
    (maskDiff : Fin (4 * κ) → Fin κ → Bool) (a b : Fin κ → Fin (4 * κ))
    (hdiff : ∀ r, P (a r) ≠ P (b r)) :
    (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure
        { es | ∃ r : Fin κ, ∀ t : Fin κ,
          (maskDiff (a r) t ^^ (es t ⬝ᵥ P (a r))) = (maskDiff (b r) t ^^ (es t ⬝ᵥ P (b r))) } ≤
      (κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
  let Bad (r : Fin κ) : Set (Fin κ → BitString c) :=
    { es | ∀ t : Fin κ,
      ((maskDiff (a r) t ^^ maskDiff (b r) t) ^^ (es t ⬝ᵥ P (a r))) = (es t ⬝ᵥ P (b r)) }
  have hEq : { es : Fin κ → BitString c | ∃ r : Fin κ, ∀ t : Fin κ,
      (maskDiff (a r) t ^^ (es t ⬝ᵥ P (a r))) = (maskDiff (b r) t ^^ (es t ⬝ᵥ P (b r))) } =
      ⋃ r : Fin κ, Bad r := by
    ext es
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Bad]
    refine exists_congr fun r => forall_congr' fun t => ?_
    cases maskDiff (a r) t <;> cases maskDiff (b r) t <;> cases es t ⬝ᵥ P (a r) <;>
      cases es t ⬝ᵥ P (b r) <;> simp
  rw [hEq]
  calc (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure (⋃ r : Fin κ, Bad r)
      ≤ ∑ r : Fin κ, (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure (Bad r) := by
        simpa [tsum_fintype] using
          MeasureTheory.measure_iUnion_le (μ := (PMF.uniformOfFintype _).toOuterMeasure) Bad
    _ = ∑ _r : Fin κ, (2 : ℝ≥0∞)⁻¹ ^ κ :=
        Finset.sum_congr rfl fun r _ => measure_unseparated_pair (hdiff r) _
    _ = (κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by simp

/-! ### Lazy coordinate splitting and exact guessing probability on `affSet` -/

theorem mem_affSet_iff {m : ℕ} {K : Finset (Fin m)} {known Δ : BitString m} :
    Δ ∈ affSet K known ↔ ∀ j ∈ K, Δ j = known j := by
  simp [affSet]

theorem card_affSet {m : ℕ} (K : Finset (Fin m)) (known : BitString m) :
    (affSet K known).card = 2 ^ (m - K.card) := by
  have hpi : affSet K known = Fintype.piFinset fun j : Fin m =>
      if j ∈ K then {known j} else Finset.univ := by
    ext Δ
    simp only [mem_affSet_iff, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ K <;> simp [hj, h]
    · intro h j hj
      simpa [hj] using h j
  rw [hpi, Fintype.card_piFinset]
  have hprod : ∏ j : Fin m, (if j ∈ K then ({known j} : Finset Bool) else Finset.univ).card =
      ∏ j : Fin m, if j ∈ K then 1 else 2 :=
    Finset.prod_congr rfl fun j _ => by by_cases hj : j ∈ K <;> simp [hj]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcomp : (Finset.univ.filter fun j : Fin m => j ∉ K) = Finset.univ \ K := by
    ext j; simp
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Exact probability `2⁻¹ ^ |S|` that a uniform vector conditioned on `affSet K known` matches a
fixed `target` on a disjoint coordinate set `S`. -/
theorem toOuterMeasure_affSet_match_eq {m : ℕ} {K S : Finset (Fin m)} (hdisj : Disjoint K S)
    (known target : BitString m) :
    (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)).toOuterMeasure
        { Δ | ∀ j ∈ S, Δ j = target j } =
      (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  let combined : BitString m := fun j => if j ∈ K then known j else target j
  have hsub : { Δ : BitString m | ∀ j ∈ S, Δ j = target j } ∩ (affSet K known : Set (BitString m)) =
      (affSet (K ∪ S) combined : Set (BitString m)) := by
    ext Δ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_affSet_iff,
      Finset.mem_union, combined]
    constructor
    · rintro ⟨hS, hK⟩ j (hjK | hjS)
      · simp [hjK, hK j hjK]
      · have hjnotK : j ∉ K := Finset.disjoint_right.mp hdisj hjS
        simp [hjnotK, hS j hjS]
    · intro hKS
      refine ⟨fun j hjS => ?_, fun j hjK => ?_⟩
      · have hjnotK : j ∉ K := Finset.disjoint_right.mp hdisj hjS
        simpa [hjnotK] using hKS j (Or.inr hjS)
      · simpa [hjK] using hKS j (Or.inl hjK)
  have hmeas :
      (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)).toOuterMeasure
          { Δ | ∀ j ∈ S, Δ j = target j } =
        (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)).toOuterMeasure
          (affSet (K ∪ S) combined : Set (BitString m)) := by
    rw [← hsub, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun Δ => ?_
    by_cases hK : Δ ∈ affSet K known
    · by_cases hS : ∀ j ∈ S, Δ j = target j
      · have h1 : Δ ∈ ({ Δ : BitString m | ∀ j ∈ S, Δ j = target j } ∩
            (affSet K known : Set (BitString m))) := ⟨hS, hK⟩
        have h2 : Δ ∈ ({ Δ : BitString m | ∀ j ∈ S, Δ j = target j }) := hS
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : Δ ∉ ({ Δ : BitString m | ∀ j ∈ S, Δ j = target j } ∩
            (affSet K known : Set (BitString m))) := fun h => hS h.1
        have h2 : Δ ∉ ({ Δ : BitString m | ∀ j ∈ S, Δ j = target j }) := hS
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · simp only [Set.indicator]
      split_ifs <;> simp [PMF.uniformOfFinset_apply, hK]
  rw [hmeas, PMF.toOuterMeasure_apply_finset]
  have hsubset : affSet (K ∪ S) combined ⊆ affSet K known := fun Δ hΔ => by
    rw [mem_affSet_iff] at hΔ ⊢
    intro j hjK
    simpa [combined, hjK] using hΔ j (Finset.mem_union_left S hjK)
  have hsum : ∑ Δ ∈ affSet (K ∪ S) combined,
      (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)) Δ =
      ((affSet (K ∪ S) combined).card : ℝ≥0∞) * ((affSet K known).card : ℝ≥0∞)⁻¹ := by
    calc ∑ Δ ∈ affSet (K ∪ S) combined,
          (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)) Δ
        = ∑ _Δ ∈ affSet (K ∪ S) combined, ((affSet K known).card : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun Δ hΔ => by simp [PMF.uniformOfFinset_apply, hsubset hΔ]
      _ = ((affSet (K ∪ S) combined).card : ℝ≥0∞) * ((affSet K known).card : ℝ≥0∞)⁻¹ := by
          simp
  rw [hsum, card_affSet, card_affSet, Finset.card_union_of_disjoint hdisj]
  have hle : K.card + S.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hpow : 2 ^ (m - K.card) = 2 ^ S.card * 2 ^ (m - (K.card + S.card)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  have hne : (2 : ℝ≥0∞) ^ (m - (K.card + S.card)) ≠ 0 := by positivity
  have htop : (2 : ℝ≥0∞) ^ (m - (K.card + S.card)) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp))),
    mul_left_comm, ENNReal.mul_inv_cancel hne htop, mul_one, ENNReal.inv_pow]

/-- Split uniform sampling on `affSet K known` by first sampling fresh uniform `w` to fix
coordinates in `S` (disjoint from `K`), then sampling uniformly on `affSet (K ∪ S) ...`. -/
theorem uniform_affSet_split {m : ℕ} {K S : Finset (Fin m)} (hdisj : Disjoint K S)
    (known : BitString m) :
    PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known) =
      (PMF.uniformOfFintype (BitString m)).bind fun w =>
        PMF.uniformOfFinset (affSet (K ∪ S) (fun j => if j ∈ K then known j else w j))
          (affSet_nonempty _ _) := by
  ext Δ
  rw [PMF.uniformOfFinset_apply, PMF.bind_apply, tsum_fintype]
  by_cases hK : Δ ∈ affSet K known
  · simp only [hK, ↓reduceIte]
    have hmem : ∀ w : BitString m,
        Δ ∈ affSet (K ∪ S) (fun j => if j ∈ K then known j else w j) ↔ w ∈ affSet S Δ := by
      intro w
      simp only [mem_affSet_iff, Finset.mem_union]
      constructor
      · intro h j hjS
        have hjnotK : j ∉ K := Finset.disjoint_right.mp hdisj hjS
        simpa [hjnotK] using (h j (Or.inr hjS)).symm
      · intro h j hj
        rcases hj with hjK | hjS
        · simp [hjK, (mem_affSet_iff.mp hK) j hjK]
        · have hjnotK : j ∉ K := Finset.disjoint_right.mp hdisj hjS
          simp [hjnotK, (h j hjS).symm]
    have hsum : ∑ w : BitString m,
        (PMF.uniformOfFintype (BitString m)) w *
          (PMF.uniformOfFinset (affSet (K ∪ S) (fun j => if j ∈ K then known j else w j))
            (affSet_nonempty _ _)) Δ =
        ((affSet S Δ).card : ℝ≥0∞) *
          (((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ *
            ((2 ^ (m - (K.card + S.card)) : ℕ) : ℝ≥0∞)⁻¹) := by
      calc ∑ w : BitString m,
            (PMF.uniformOfFintype (BitString m)) w *
              (PMF.uniformOfFinset (affSet (K ∪ S) (fun j => if j ∈ K then known j else w j))
                (affSet_nonempty _ _)) Δ
          = ∑ w ∈ affSet S Δ,
              ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ *
                ((2 ^ (m - (K.card + S.card)) : ℕ) : ℝ≥0∞)⁻¹ := by
            have hfilt : Finset.univ.filter (fun w => w ∈ affSet S Δ) = affSet S Δ := by
              ext w; simp
            rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, card_affSet,
              Finset.card_union_of_disjoint hdisj]
            by_cases hw : w ∈ affSet S Δ
            · have h1 : Δ ∈ affSet (K ∪ S) (fun j => if j ∈ K then known j else w j) :=
                (hmem w).mpr hw
              simp [hw, h1]
            · have h1 : Δ ∉ affSet (K ∪ S) (fun j => if j ∈ K then known j else w j) :=
                fun h => hw ((hmem w).mp h)
              simp [hw, h1]
        _ = _ := by simp
    rw [hsum, card_affSet, card_affSet, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle : K.card + S.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hpow : 2 ^ m = 2 ^ (m - S.card) * 2 ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : 2 ^ S.card * 2 ^ (m - (K.card + S.card)) = 2 ^ (m - K.card) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    push_cast
    have hne : (2 : ℝ≥0∞) ^ (m - S.card) ≠ 0 := by positivity
    have htop : (2 : ℝ≥0∞) ^ (m - S.card) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    rw [ENNReal.mul_inv (Or.inl hne) (Or.inl htop), ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel hne htop, one_mul,
      ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp)))]
    congr 1
    exact_mod_cast hpow2.symm
  · simp only [hK, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : Δ ∉ affSet (K ∪ S) (fun j => if j ∈ K then known j else w j) := fun hKS =>
      hK (mem_affSet_iff.mpr fun j hjK => by
        simpa [hjK] using (mem_affSet_iff.mp hKS) j (Finset.mem_union_left S hjK))
    simp [PMF.uniformOfFinset_apply, hnot]

/-- Variable-budget `CloseTo` chaining across a shared sampling distribution `μ`. -/
theorem closeTo_bind_right_tsum {α β : Type*} (μ : PMF α) {f g : α → PMF β} {δ : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, CloseTo (f a) (g a) (δ a)) :
    CloseTo (μ.bind f) (μ.bind g) (∑' a, μ a * δ a) := fun E => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h a ha E) zero_le

end Cslib.Crypto.Protocols.UC.HCom
