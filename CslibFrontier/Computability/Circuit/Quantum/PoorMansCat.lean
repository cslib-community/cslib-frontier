/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow quantum `p`-cat states, poor man's cat preparation, and coherent phase-QFT readout

This module provides a unified shallow quantum engine over `Fin p` (for every modulus `p ≥ 2`,
encoded in `b = Nat.clog 2 p` qubits per register) supporting both `QNC⁰/qpoly` (with a `p`-GHZ
advice state) and 2-round advice-free `QNC⁰` protocols (preparing a shifted `p`-cat state in Round 1
and applying an input-independent coherent phase + QFT readout in Round 2).

## Main definitions

* `Cslib.Quantum.bitsToNat`, `Cslib.Quantum.natToBits`, `Cslib.Quantum.regEmb`,
  `Cslib.Quantum.decodeRegs`, `Cslib.Quantum.encodeRegs`: binary register encoding for `Fin p`
  inside `Nat.clog 2 p` qubits and multi-register embeddings.
* `Cslib.Quantum.pRoot`, `Cslib.Quantum.pQftGate`,
  `Cslib.Quantum.pSubGate`, `Cslib.Quantum.pAddGate`, `Cslib.Quantum.pCtrlPhaseGate`: elementary
  bounded-arity unitary gates over `Fin p` (`arity ≤ 2 * Nat.clog 2 p`).
* `Cslib.Quantum.shiftedCatState`, `Cslib.Quantum.pGHzState`: shifted `p`-cat and `p`-GHZ states on
  `n * Nat.clog 2 p` qubits.
* `Cslib.Quantum.poorMansCatLayeredCircuit`, `Cslib.Quantum.poorMansCatCircuit`,
  `Cslib.Quantum.prefixSum`, `Cslib.Quantum.catBasis`, `Cslib.Quantum.postMeasureDataState`,
  `Cslib.Quantum.postDataState`: Round-1 depth-3 1D poor man's `p`-cat preparation circuit on
  `(2 * n - 1) * Nat.clog 2 p` qubits.
* `Cslib.Quantum.catPhaseQftLayeredCircuit`, `Cslib.Quantum.catPhaseQftCircuit`,
  `Cslib.Quantum.tensorInputState`: Round-2 depth-2 input-independent coherent controlled-phase
  and QFT readout circuit on `n + n * Nat.clog 2 p` qubits.

## Main results

* `Cslib.Quantum.exists_monochromatic_subset`: pigeonhole bound extracting a monochromatic subset
  of size `≥ n / |α|`.
* `Cslib.Quantum.norm_shiftedCatState`, `Cslib.Quantum.shiftedCatState_shift`,
  `Cslib.Quantum.shiftedCatState_sub_shift`: unit norm and cyclic shift invariance of shifted
  `p`-cat states.
* `Cslib.Quantum.poorMansCatLayeredCircuit_depth`,
  `Cslib.Quantum.poorMansCatLayeredCircuit_disjoint`,
  `Cslib.Quantum.poorMansCatLayeredCircuit_arity`, `Cslib.Quantum.poorMansCat_eval_zero`,
  `Cslib.Quantum.poorMansCat_bondProb_eq`, `Cslib.Quantum.poorMansCat_bondProb_outOfRange`,
  `Cslib.Quantum.poorMansCat_postDataState`: exact depth-3, wire-disjoint, bounded-arity analysis
  and exact post-measurement shifted `p`-cat state for Round 1.
* `Cslib.Quantum.catPhaseQftLayeredCircuit_depth`,
  `Cslib.Quantum.catPhaseQftLayeredCircuit_disjoint`,
  `Cslib.Quantum.catPhaseQftLayeredCircuit_arity`,
  `Cslib.Quantum.catPhaseQft_measure_inRange_eq_one`,
  `Cslib.Quantum.catPhaseQft_measure_sum_mod_eq`,
  `Cslib.Quantum.catPhaseQft_two_measure_parity`: exact depth-2, wire-disjoint, bounded-arity
  master measurement formula and `p = 2` parity specialization for Round 2.
-/

public section

namespace Cslib.Quantum

open Finset Matrix Cslib.BitString

/-! ### Section 1: Binary register encoding for `Fin p` and pigeonhole helper -/

private theorem p_le_two_pow_clog (p : ℕ) : p ≤ 2 ^ Nat.clog 2 p :=
  Nat.le_pow_clog (by omega) p

theorem one_le_clog_two {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.clog 2 p := by
  have h := p_le_two_pow_clog p
  by_contra hlt
  have h0 : Nat.clog 2 p = 0 := by omega
  rw [h0, pow_zero] at h
  omega

theorem clog_two_two : Nat.clog 2 2 = 1 := by
  decide

/-- Interpret a `b`-bit string in little-endian binary as a natural number `< 2 ^ b`. -/
@[expose] def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ t : Fin b, if v t then 2 ^ t.val else 0

/-- Little-endian `b`-bit binary encoding of a natural number `x`. -/
@[expose] def natToBits (b x : ℕ) : Fin b → Bool :=
  fun t => x.testBit t.val

private theorem bitsToNat_eq_equivFin {b : ℕ} (v : Fin b → Bool) :
    bitsToNat v = (BitString.equivFin b v : ℕ) := by
  rw [bitsToNat, BitString.val_equivFin_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases v t <;> simp

theorem bitsToNat_zero (b : ℕ) : bitsToNat (fun _ : Fin b => false) = 0 := by
  simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, sum_const_zero]

theorem bitsToNat_lt {b : ℕ} (v : Fin b → Bool) : bitsToNat v < 2 ^ b := by
  rw [bitsToNat_eq_equivFin]
  exact (BitString.equivFin b v).isLt

theorem natToBits_bitsToNat {b : ℕ} (v : Fin b → Bool) : natToBits b (bitsToNat v) = v := by
  funext t
  rw [natToBits, bitsToNat_eq_equivFin, BitString.testBit_equivFin]

theorem bitsToNat_natToBits {b x : ℕ} (hx : x < 2 ^ b) : bitsToNat (natToBits b x) = x := by
  have h : natToBits b x = (BitString.equivFin b).symm ⟨x, hx⟩ := by
    funext t
    rw [natToBits, BitString.equivFin_symm_apply]
  rw [bitsToNat_eq_equivFin, h, Equiv.apply_symm_apply]

theorem bitsToNat_eq_iff {b : ℕ} {v₁ v₂ : Fin b → Bool} :
    bitsToNat v₁ = bitsToNat v₂ ↔ v₁ = v₂ :=
  ⟨fun h => by rw [← natToBits_bitsToNat v₁, h, natToBits_bitsToNat], fun h => h ▸ rfl⟩

/-- Embedding of the `i`-th `b`-qubit register inside `k * b` qubits. -/
@[expose] def regEmb (k b : ℕ) (i : Fin k) : Fin b ↪ Fin (k * b) where
  toFun t := ⟨i.val * b + t.val, by
    have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
    have h2 : i.val * b + t.val < i.val * b + b := Nat.add_lt_add_left t.isLt _
    linarith⟩
  inj' t₁ t₂ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem regEmb_apply_val (k b : ℕ) (i : Fin k) (t : Fin b) :
    (regEmb k b i t).val = i.val * b + t.val :=
  rfl

theorem regEmb_disjoint {k b : ℕ} {i j : Fin k} (hij : i ≠ j) (t₁ t₂ : Fin b) :
    regEmb k b i t₁ ≠ regEmb k b j t₂ := by
  intro h
  have hv : i.val * b + t₁.val = j.val * b + t₂.val := congrArg Fin.val h
  have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (i.val + 1) * b ≤ j.val * b := Nat.mul_le_mul_right b hlt
    have : i.val * b + t₁.val < i.val * b + b := Nat.add_lt_add_left t₁.isLt _
    linarith
  · have hle : (j.val + 1) * b ≤ i.val * b := Nat.mul_le_mul_right b hgt
    have : j.val * b + t₂.val < j.val * b + b := Nat.add_lt_add_left t₂.isLt _
    linarith

/-- Decode the `i`-th `b`-qubit register of a `(k * b)`-bit string into a natural number
`< 2 ^ b`. -/
@[expose] def decodeRegs {k b : ℕ} (z : Fin (k * b) → Bool) (i : Fin k) : ℕ :=
  bitsToNat (z ∘ regEmb k b i)

/-- Encode `k` natural numbers into `k` consecutive `b`-qubit registers. -/
@[expose] def encodeRegs (k b : ℕ) (a : Fin k → ℕ) : Fin (k * b) → Bool :=
  fun q =>
    (a ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩).testBit (q.val % b)

theorem encodeRegs_comp_regEmb (k b : ℕ) (a : Fin k → ℕ) (i : Fin k) :
    encodeRegs k b a ∘ regEmb k b i = natToBits b (a i) := by
  funext t
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; have := t.isLt; omega)
  simp only [Function.comp_apply, encodeRegs, regEmb_apply_val, natToBits]
  have hdiv : (i.val * b + t.val) / b = i.val := by
    rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, add_zero]
  have hmod : (i.val * b + t.val) % b = t.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  have hfin : (⟨(i.val * b + t.val) / b,
      Nat.div_lt_of_lt_mul (mul_comm k b ▸ (regEmb k b i t).isLt)⟩ : Fin k) = i :=
    Fin.ext hdiv
  rw [hfin, hmod]

theorem decodeRegs_encodeRegs {k b : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ b) (i : Fin k) :
    decodeRegs (encodeRegs k b a) i = a i := by
  unfold decodeRegs
  rw [encodeRegs_comp_regEmb, bitsToNat_natToBits (ha i)]

theorem encodeRegs_decodeRegs {k b : ℕ} (z : Fin (k * b) → Bool) :
    encodeRegs k b (decodeRegs z) = z := by
  funext q
  have hb : 0 < b := by
    by_contra h
    have h0 : b = 0 := by omega
    have hq : q.val < 0 := Nat.lt_of_lt_of_eq q.isLt (by rw [h0, mul_zero])
    omega
  let i : Fin k := ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩
  let t : Fin b := ⟨q.val % b, Nat.mod_lt _ hb⟩
  have hq : q = regEmb k b i t := Fin.ext (by
    simp only [regEmb_apply_val, i, t]
    exact (Nat.div_add_mod q.val b).symm.trans (by ring))
  rw [hq]
  change (encodeRegs k b (decodeRegs z) ∘ regEmb k b i) t = (z ∘ regEmb k b i) t
  rw [encodeRegs_comp_regEmb, decodeRegs, natToBits_bitsToNat]

theorem encodeRegs_eq_iff {k b : ℕ} {a₁ a₂ : Fin k → ℕ}
    (h₁ : ∀ i, a₁ i < 2 ^ b) (h₂ : ∀ i, a₂ i < 2 ^ b) :
    encodeRegs k b a₁ = encodeRegs k b a₂ ↔ a₁ = a₂ := by
  constructor
  · intro h
    funext i
    rw [← decodeRegs_encodeRegs a₁ h₁ i, h, decodeRegs_encodeRegs a₂ h₂ i]
  · intro h
    rw [h]

/-- Monochromatic pigeonhole principle: for any map `f : Fin n → α` into a nonempty finite type,
some fiber has cardinality at least `n / |α|`. -/
theorem exists_monochromatic_subset {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ}
    (f : Fin n → α) :
    ∃ c : α, n ≤ Fintype.card α * (Finset.univ.filter fun i => f i = c).card := by
  have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (Finset.univ : Finset α)
    (fun a => (Finset.univ.filter fun i => f i = a).card) hne
  refine ⟨c, ?_⟩
  have hsum : ∑ a : α, (Finset.univ.filter fun i => f i = a).card = n := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun a : α => Finset.univ.filter fun i => f i = a) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hab ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  calc n = ∑ a : α, (Finset.univ.filter fun i => f i = a).card := hsum.symm
    _ ≤ ∑ _a : α, (Finset.univ.filter fun i => f i = c).card :=
        Finset.sum_le_sum fun a _ => hc a (Finset.mem_univ a)
    _ = Fintype.card α * (Finset.univ.filter fun i => f i = c).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A bit string `x : BitString n` is supported on `I : Finset (Fin n)` if every `true` bit lies
in `I`. -/
@[expose] def supportedOn {n : ℕ} (I : Finset (Fin n)) (x : BitString n) : Prop :=
  ∀ i : Fin n, x i = true → i ∈ I

instance {n : ℕ} (I : Finset (Fin n)) (x : BitString n) : Decidable (supportedOn I x) :=
  inferInstanceAs (Decidable (∀ i : Fin n, x i = true → i ∈ I))

/-- All `n`-bit strings supported on `I : Finset (Fin n)`. -/
@[expose] def supportedInputs {n : ℕ} (I : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter (supportedOn I)

/-- Embed an `I.card`-bit string onto coordinates `I` via `e : Fin I.card ≃ I`, setting bits
outside `I` to `false`. -/
@[expose] def embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : BitString n :=
  fun i => if h : i ∈ I then w (e.symm ⟨i, h⟩) else false

theorem supportedOn_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : supportedOn I (embedSupport I e w) := by
  intro i hi
  by_contra hnot
  simp only [embedSupport, dite_eq_right hnot, Bool.false_eq_true] at hi

theorem weight_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : BitString.weight (embedSupport I e w) = BitString.weight w := by
  simp only [BitString.weight_eq_sum_toNat, embedSupport]
  have hzero : ∀ i : Fin n, i ∉ I →
      (if h : i ∈ I then w (e.symm ⟨i, h⟩) else false).toNat = 0 := by
    intro i hi
    simp only [dite_eq_right hi, Bool.toNat_false]
  rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi)]
  rw [← Finset.sum_attach I]
  refine Finset.sum_bij (fun a _ => e.symm a) (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => e.symm.injective h)
    (fun j _ => ⟨e j, Finset.mem_attach I (e j), e.symm_apply_apply j⟩) ?_
  intro a _
  simp only [dite_eq_left a.property]

theorem parity_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : Cslib.parity n (embedSupport I e w) = Cslib.parity I.card w := by
  change decide (BitString.weight (embedSupport I e w) % 2 = 1) =
    decide (BitString.weight w % 2 = 1)
  rw [weight_embedSupport]

/-- There are `2 ^ I.card` bit strings of length `n` supported on `I`. -/
theorem card_supportedInputs {n : ℕ} (I : Finset (Fin n)) :
    (supportedInputs I).card = 2 ^ I.card := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hcard : (Finset.univ : Finset (BitString I.card)).card = 2 ^ I.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_nbij' (fun x => fun j : Fin I.card => x (e j).val) (embedSupport I e)
    (fun _ _ => Finset.mem_univ _)
    (fun w _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, supportedOn_embedSupport I e w⟩)
    (fun x hx => ?_) (fun w _ => ?_)
  · have hsup := (Finset.mem_filter.1 hx).2
    funext i
    by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd (hsup i hxi) hi
  · funext j
    simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

/-! ### Section 2: Elementary bounded-arity unitary gates over `Fin p` -/

/-- Primitive `p`-th root-of-unity phase `exp(2πi k / p)`. -/
@[expose] noncomputable def pRoot (p : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ))

@[simp] theorem pRoot_zero (p : ℕ) : pRoot p 0 = 1 := by
  simp only [pRoot, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero]

theorem pRoot_add (p : ℕ) (a b : ℤ) : pRoot p (a + b) = pRoot p a * pRoot p b := by
  unfold pRoot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem star_pRoot (p : ℕ) (a : ℤ) : star (pRoot p a) = pRoot p (-a) := by
  unfold pRoot
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, Int.cast_neg]
  ring

theorem norm_pRoot (p : ℕ) (a : ℤ) : ‖pRoot p a‖ = 1 := by
  unfold pRoot
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem pRoot_mul_self (p : ℕ) (hp : 0 < p) (m : ℤ) : pRoot p ((p : ℤ) * m) = 1 := by
  unfold pRoot
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((p : ℤ) * m : ℤ) : ℂ) / (p : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hpC]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem pRoot_mod (p : ℕ) (hp : 0 < p) (k : ℕ) : pRoot p ((k % p : ℕ) : ℤ) = pRoot p (k : ℤ) := by
  have hk : (k : ℤ) = (p : ℤ) * (k / p : ℕ) + (k % p : ℕ) := by
    exact_mod_cast (Nat.div_add_mod k p).symm
  conv_rhs => rw [hk, pRoot_add, pRoot_mul_self p hp, one_mul]

/-- Orthogonality of `p`-th roots of unity via geometric series. -/
theorem sum_pRoot_mul (p : ℕ) (hp : 0 < p) (d : ℤ) :
    ∑ c : Fin p, pRoot p (d * (c.val : ℤ)) = if (p : ℤ) ∣ d then (p : ℂ) else 0 := by
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hterm : ∀ c : Fin p, pRoot p ((p : ℤ) * m * (c.val : ℤ)) = 1 := fun c => by
      rw [mul_assoc]
      exact pRoot_mul_self p hp (m * (c.val : ℤ))
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · let r : ℂ := pRoot p d
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [show r = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at hr1
      obtain ⟨m, hm⟩ := hr1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcd : (d : ℂ) = ((p : ℤ) * m : ℤ) := by
        have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (p : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          linear_combination hm
        have h2 : (d : ℂ) / (p : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI h1
        have h3 : (d : ℂ) = (p : ℂ) * (m : ℂ) := ((div_eq_iff hpC).mp h2).trans (mul_comm _ _)
        push_cast
        exact h3
      have hd_eq : d = (p : ℤ) * m := Int.cast_injective hcd
      exact hd ⟨m, hd_eq⟩
    have hpow : ∀ c : ℕ, pRoot p (d * (c : ℤ)) = r ^ c := fun c => by
      dsimp only [r]
      unfold pRoot
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hsum : (∑ c : Fin p, pRoot p (d * (c.val : ℤ))) = ∑ c ∈ range p, r ^ c := by
      rw [Fin.sum_univ_eq_sum_range (fun c => pRoot p (d * (c : ℤ)))]
      exact sum_congr rfl fun c _ => hpow c
    rw [hsum]
    have hmul := geom_sum_mul r p
    have hrp : r ^ p = 1 := by
      rw [← hpow p, mul_comm]
      exact pRoot_mul_self p hp d
    rw [hrp, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne)

/-- The `p`-point Quantum Fourier Transform gate embedded in `Nat.clog 2 p` qubits: acts as the
exact `p`-point QFT on computational basis states `< p` and as the identity on states `≥ p`. -/
noncomputable def pQftGate (p : ℕ) (hp : 2 ≤ p) : Gate (Nat.clog 2 p) :=
  ⟨Matrix.of fun y x =>
      if bitsToNat y < p ∧ bitsToNat x < p then
        ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat x : ℕ) : ℤ)
      else if y = x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hp0 : 0 < p := by omega
    have hsqrt : ((Real.sqrt p : ℂ)⁻¹) * star ((Real.sqrt p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
      rw [star_inv₀, show star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) from Complex.conj_ofReal _,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp only [Complex.ofReal_natCast]
    by_cases hy : bitsToNat y < p <;> by_cases hx : bitsToNat x < p
    · have hsub : (∑ z : Fin (Nat.clog 2 p) → Bool,
          (if bitsToNat y < p ∧ bitsToNat z < p then
            ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat z : ℕ) : ℤ)
          else if y = z then 1 else 0) *
          star (if bitsToNat x < p ∧ bitsToNat z < p then
            ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat x * bitsToNat z : ℕ) : ℤ)
          else if x = z then 1 else 0)) =
          ∑ c : Fin p,
            (((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * c.val : ℕ) : ℤ)) *
            star (((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat x * c.val : ℕ) : ℤ)) := by
        rw [← sum_filter_add_sum_filter_not univ (fun z => bitsToNat z < p)]
        have hzero : ∑ z ∈ univ.filter (fun z => ¬ bitsToNat z < p),
            (if bitsToNat y < p ∧ bitsToNat z < p then
              ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat z : ℕ) : ℤ)
            else if y = z then 1 else 0) *
            star (if bitsToNat x < p ∧ bitsToNat z < p then
              ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat x * bitsToNat z : ℕ) : ℤ)
            else if x = z then 1 else 0) = 0 := by
          refine sum_eq_zero fun z hz => ?_
          have hnz : ¬ bitsToNat z < p := (mem_filter.mp hz).2
          have hyz : y ≠ z := fun h => hnz (h ▸ hy)
          simp only [hy, hnz, and_false, ↓reduceIte, hyz, zero_mul]
        rw [hzero, add_zero]
        refine sum_nbij' (fun z => if hz : bitsToNat z < p then ⟨bitsToNat z, hz⟩ else ⟨0, hp0⟩)
          (fun c => natToBits (Nat.clog 2 p) c.val)
          (fun _ _ => mem_univ _)
          (fun c _ => mem_filter.mpr ⟨mem_univ _, by
            rw [bitsToNat_natToBits (lt_of_lt_of_le c.isLt (p_le_two_pow_clog p))]
            exact c.isLt⟩)
          (fun z hz => by
            have hzl : bitsToNat z < p := (mem_filter.mp hz).2
            simp only [hzl, ↓reduceDIte, natToBits_bitsToNat])
          (fun c _ => by
            have hc : bitsToNat (natToBits (Nat.clog 2 p) c.val) = c.val :=
              bitsToNat_natToBits (lt_of_lt_of_le c.isLt (p_le_two_pow_clog p))
            simp only [hc, c.isLt, ↓reduceDIte, Fin.eta])
          (fun z hz => by
            have hzl : bitsToNat z < p := (mem_filter.mp hz).2
            simp only [hy, hx, hzl, and_self, ↓reduceIte, ↓reduceDIte])
      rw [hsub]
      have hterm : ∀ c : Fin p,
          (((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * c.val : ℕ) : ℤ)) *
            star (((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat x * c.val : ℕ) : ℤ)) =
          (p : ℂ)⁻¹ * pRoot p (((bitsToNat y : ℤ) - (bitsToNat x : ℤ)) * (c.val : ℤ)) := fun c => by
        rw [star_mul, star_pRoot]
        calc ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * c.val : ℕ) : ℤ) *
              (pRoot p (-((bitsToNat x * c.val : ℕ) : ℤ)) * star ((Real.sqrt p : ℂ)⁻¹))
            = (((Real.sqrt p : ℂ)⁻¹) * star ((Real.sqrt p : ℂ)⁻¹)) *
                (pRoot p ((bitsToNat y * c.val : ℕ) : ℤ) *
                  pRoot p (-((bitsToNat x * c.val : ℕ) : ℤ))) := by ring
          _ = (p : ℂ)⁻¹ * pRoot p (((bitsToNat y : ℤ) - (bitsToNat x : ℤ)) * (c.val : ℤ)) := by
              rw [hsqrt, ← pRoot_add]
              congr 2
              push_cast
              ring
      simp only [hterm, ← mul_sum, sum_pRoot_mul p hp0]
      have hdvd : ((p : ℤ) ∣ (bitsToNat y : ℤ) - (bitsToNat x : ℤ)) ↔ y = x := by
        rw [← bitsToNat_eq_iff]
        constructor
        · rintro ⟨m, hm⟩
          have h1 : -(p : ℤ) < (bitsToNat y : ℤ) - (bitsToNat x : ℤ) := by omega
          have h2 : (bitsToNat y : ℤ) - (bitsToNat x : ℤ) < (p : ℤ) := by omega
          have hm0 : m = 0 := by nlinarith
          subst hm0
          omega
        · intro h
          rw [h, sub_self]
          exact dvd_zero _
      rw [if_congr hdvd rfl rfl]
      split_ifs
      · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      · exact mul_zero _
    · have hne : y ≠ x := fun h => hx (h ▸ hy)
      rw [ite_eq_right hne]
      refine sum_eq_zero fun z _ => ?_
      by_cases hz : bitsToNat z < p
      · have hxz : x ≠ z := fun h => hx (h ▸ hz)
        simp only [hx, false_and, ↓reduceIte, hxz, star_zero, mul_zero]
      · have hyz : y ≠ z := fun h => hz (h ▸ hy)
        simp only [hz, and_false, ↓reduceIte, hyz, zero_mul]
    · have hne : y ≠ x := fun h => hy (h ▸ hx)
      rw [ite_eq_right hne]
      refine sum_eq_zero fun z _ => ?_
      by_cases hz : bitsToNat z < p
      · have hyz : y ≠ z := fun h => hy (h ▸ hz)
        simp only [hy, false_and, ↓reduceIte, hyz, zero_mul]
      · have hxz : x ≠ z := fun h => hz (h ▸ hx)
        simp only [hz, and_false, ↓reduceIte, hxz, star_zero, mul_zero]
    · have hsimp : ∀ z : Fin (Nat.clog 2 p) → Bool,
          (if bitsToNat y < p ∧ bitsToNat z < p then
            ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat z : ℕ) : ℤ)
          else if y = z then 1 else 0) *
          star (if bitsToNat x < p ∧ bitsToNat z < p then
            ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat x * bitsToNat z : ℕ) : ℤ)
          else if x = z then 1 else 0) =
          if z = y then (if x = y then 1 else 0) else 0 := fun z => by
        simp only [hy, hx, false_and, ↓reduceIte]
        by_cases hzy : z = y
        · subst hzy
          by_cases hxz : x = z <;>
            simp only [hxz, ↓reduceIte, star_one, star_zero, mul_one, mul_zero]
        · have hyz : y ≠ z := Ne.symm hzy
          simp only [hzy, hyz, ↓reduceIte, zero_mul]
      simp only [hsimp, sum_ite_eq', mem_univ, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [hyx, hxy, ↓reduceIte]⟩

theorem pQftGate_apply (p : ℕ) (hp : 2 ≤ p) (y x : Fin (Nat.clog 2 p) → Bool) :
    (pQftGate p hp : Matrix (Fin (Nat.clog 2 p) → Bool) (Fin (Nat.clog 2 p) → Bool) ℂ) y x =
      if bitsToNat y < p ∧ bitsToNat x < p then
        ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat x : ℕ) : ℤ)
      else if y = x then 1 else 0 := by
  rfl

private theorem pQftGate_apply_zero (p : ℕ) (hp : 2 ≤ p) (y : Fin (Nat.clog 2 p) → Bool) :
    (pQftGate p hp : Matrix (Fin (Nat.clog 2 p) → Bool) (Fin (Nat.clog 2 p) → Bool) ℂ)
      y (fun _ => false) =
      if bitsToNat y < p then ((Real.sqrt p : ℂ)⁻¹) else 0 := by
  rw [pQftGate_apply, bitsToNat_zero]
  have hp0 : 0 < p := by omega
  by_cases hy : bitsToNat y < p
  · simp only [hy, hp0, and_self, ↓reduceIte, mul_zero, Nat.cast_zero, pRoot_zero, mul_one]
  · have hne : y ≠ fun _ => false := fun h => hy (by rw [h, bitsToNat_zero]; exact hp0)
    simp only [hy, false_and, ↓reduceIte, hne]

private def twoRegMap (p : ℕ) (f : Fin p → Fin p → Fin p)
    (v : Fin (2 * Nat.clog 2 p) → Bool) : Fin (2 * Nat.clog 2 p) → Bool :=
  if h : decodeRegs v 0 < p ∧ decodeRegs v 1 < p then
    encodeRegs 2 (Nat.clog 2 p)
      ![decodeRegs v 0, (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val]
  else v

private theorem twoRegMap_comp (p : ℕ) (f g : Fin p → Fin p → Fin p)
    (hfg : ∀ a c, g a (f a c) = c) (v : Fin (2 * Nat.clog 2 p) → Bool) :
    twoRegMap p g (twoRegMap p f v) = v := by
  unfold twoRegMap
  by_cases h : decodeRegs v 0 < p ∧ decodeRegs v 1 < p
  · rw [dite_eq_left h]
    set w := encodeRegs 2 (Nat.clog 2 p)
      ![decodeRegs v 0, (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val]
    have hlt : ∀ i : Fin 2,
        (![decodeRegs v 0, (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val] : Fin 2 → ℕ) i <
          2 ^ Nat.clog 2 p := fun i => by
      fin_cases i
      · exact lt_of_lt_of_le h.1 (p_le_two_pow_clog p)
      · exact lt_of_lt_of_le (f _ _).isLt (p_le_two_pow_clog p)
    have hd0 : decodeRegs w 0 = decodeRegs v 0 := decodeRegs_encodeRegs _ hlt 0
    have hd1 : decodeRegs w 1 = (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val :=
      decodeRegs_encodeRegs _ hlt 1
    have h' : decodeRegs w 0 < p ∧ decodeRegs w 1 < p :=
      ⟨by rw [hd0]; exact h.1, by rw [hd1]; exact (f _ _).isLt⟩
    rw [dite_eq_left h']
    have harg : (![decodeRegs w 0, (g ⟨decodeRegs w 0, h'.1⟩ ⟨decodeRegs w 1, h'.2⟩).val] :
        Fin 2 → ℕ) = decodeRegs v := by
      funext i
      fin_cases i
      · exact hd0
      · change (g ⟨decodeRegs w 0, h'.1⟩ ⟨decodeRegs w 1, h'.2⟩).val = decodeRegs v 1
        have hf0 : (⟨decodeRegs w 0, h'.1⟩ : Fin p) = ⟨decodeRegs v 0, h.1⟩ := Fin.ext hd0
        have hf1 : (⟨decodeRegs w 1, h'.2⟩ : Fin p) =
            f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩ :=
          Fin.ext hd1
        rw [hf0, hf1, hfg]
    rw [harg, encodeRegs_decodeRegs]
  · rw [dite_eq_right h, dite_eq_right h]

/-- Construct a classical reversible 2-register permutation on `2 * Nat.clog 2 p` qubits from an
invertible family of maps on `Fin p`, acting as the identity outside `< p × < p`. -/
private def twoRegPerm (p : ℕ) (f g : Fin p → Fin p → Fin p)
    (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c) :
    Equiv.Perm (Fin (2 * Nat.clog 2 p) → Bool) where
  toFun := twoRegMap p f
  invFun := twoRegMap p g
  left_inv := twoRegMap_comp p f g hfg
  right_inv := twoRegMap_comp p g f hgf

private def modSubFin (p : ℕ) (hp : 2 ≤ p) (a c : Fin p) : Fin p :=
  ⟨(c.val + p - a.val) % p, Nat.mod_lt _ (by omega)⟩

private def modAddFin (p : ℕ) (hp : 2 ≤ p) (a c : Fin p) : Fin p :=
  ⟨(c.val + a.val) % p, Nat.mod_lt _ (by omega)⟩

private theorem modAddFin_modSubFin (p : ℕ) (hp : 2 ≤ p) (a c : Fin p) :
    modAddFin p hp a (modSubFin p hp a c) = c := by
  apply Fin.ext
  change ((c.val + p - a.val) % p + a.val) % p = c.val
  have ha := a.isLt
  have hc := c.isLt
  rw [Nat.mod_add_mod, show c.val + p - a.val + a.val = c.val + p by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private theorem modSubFin_modAddFin (p : ℕ) (hp : 2 ≤ p) (a c : Fin p) :
    modSubFin p hp a (modAddFin p hp a c) = c := by
  apply Fin.ext
  change ((c.val + a.val) % p + p - a.val) % p = c.val
  have ha := a.isLt
  have hc := c.isLt
  by_cases hca : c.val + a.val < p
  · rw [Nat.mod_eq_of_lt hca, show c.val + a.val + p - a.val = c.val + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hge : p ≤ c.val + a.val := by omega
    have h1 : (c.val + a.val) % p = c.val + a.val - p := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show c.val + a.val - p + p - a.val = c.val by omega, Nat.mod_eq_of_lt hc]

/-- Classical reversible subtraction gate `|a, c⟩ ↦ |a, (c + p - a) % p⟩` on `2 * Nat.clog 2 p`
qubits (identity outside `< p × < p`). -/
noncomputable def pSubGate (p : ℕ) (hp : 2 ≤ p) : Gate (2 * Nat.clog 2 p) :=
  Gate.ofPerm (twoRegPerm p (modSubFin p hp) (modAddFin p hp)
    (modAddFin_modSubFin p hp) (modSubFin_modAddFin p hp))

/-- Classical reversible addition gate `|a, c⟩ ↦ |a, (c + a) % p⟩` on `2 * Nat.clog 2 p` qubits
(identity outside `< p × < p`). -/
noncomputable def pAddGate (p : ℕ) (hp : 2 ≤ p) : Gate (2 * Nat.clog 2 p) :=
  Gate.ofPerm (twoRegPerm p (modAddFin p hp) (modSubFin p hp)
    (modSubFin_modAddFin p hp) (modAddFin_modSubFin p hp))

/-- Construct a diagonal unitary gate from unit-modulus phases `d : (Fin k → Bool) → ℂ`. -/
private noncomputable def gateOfDiag {k : ℕ} (d : (Fin k → Bool) → ℂ)
    (hd : ∀ x, ‖d x‖ = 1) : Gate k :=
  ⟨Matrix.of fun y x => if y = x then d x else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsimp : ∀ z : Fin k → Bool,
        (if y = z then d z else 0) * star (if x = z then d z else 0) =
          if z = y then (if x = y then d y * star (d y) else 0) else 0 := fun z => by
      by_cases hzy : z = y
      · subst hzy
        by_cases hxz : x = z <;> simp only [hxz, ↓reduceIte, star_zero, mul_zero]
      · have hyz : y ≠ z := Ne.symm hzy
        simp only [hzy, hyz, ↓reduceIte, zero_mul]
    simp only [hsimp, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      have hmul : d y * star (d y) = (‖d y‖ ^ 2 : ℝ) := by
        change d y * (starRingEnd ℂ) (d y) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, hd y, one_pow, Complex.ofReal_one]
    · have hxy : x ≠ y := Ne.symm hyx
      simp only [hyx, hxy, ↓reduceIte]⟩

/-- Controlled diagonal phase gate on `1 + Nat.clog 2 p` qubits: maps
`|x, a⟩ ↦ (if x ∧ bitsToNat a < p then φ a else 1) |x, a⟩`. -/
noncomputable def pCtrlPhaseGate (p : ℕ) (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    Gate (1 + Nat.clog 2 p) :=
  gateOfDiag
    (fun v =>
      let a := bitsToNat (fun t : Fin (Nat.clog 2 p) => v ⟨t.val + 1, by omega⟩)
      if h : v ⟨0, by omega⟩ = true ∧ a < p then φ ⟨a, h.2⟩ else 1)
    (fun v => by
      dsimp only
      split_ifs with h
      · exact hφ ⟨_, h.2⟩
      · exact norm_one)

theorem pCtrlPhaseGate_apply (p : ℕ) (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1)
    (y x : Fin (1 + Nat.clog 2 p) → Bool) :
    (pCtrlPhaseGate p φ hφ : Matrix _ _ ℂ) y x =
      if y = x then
        let a := bitsToNat (fun t : Fin (Nat.clog 2 p) => x ⟨t.val + 1, by omega⟩)
        if h : x ⟨0, by omega⟩ = true ∧ a < p then φ ⟨a, h.2⟩ else 1
      else 0 := by
  rfl

/-! ### Section 3: Shifted `p`-cat state and `p`-GHZ state -/

/-- The shifted `p`-cat state on `n` registers of `Nat.clog 2 p` qubits:
`(1 / √p) ∑_{a : Fin p} |a + s_0 (mod p), …, a + s_{n-1} (mod p)⟩`. -/
@[expose] noncomputable def shiftedCatState (p n : ℕ) (s : Fin n → Fin p) :
    Qubits (n * Nat.clog 2 p) :=
  ((Real.sqrt p : ℂ)⁻¹) •
    ∑ a : Fin p, ket (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p)

/-- The canonical `p`-GHZ state on `n` registers of `Nat.clog 2 p` qubits (`s = 0`). -/
@[expose] noncomputable def pGHzState (p n : ℕ) (hp : 2 ≤ p) : Qubits (n * Nat.clog 2 p) :=
  shiftedCatState p n (fun _ => ⟨0, by omega⟩)

/-- Helper: distinct values of `a : Fin p` yield distinct basis strings when `1 ≤ n`. -/
private theorem shiftedCatBasis_injective {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (s : Fin n → Fin p) :
    Function.Injective (fun a : Fin p =>
      encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p) := by
  intro a₁ a₂ h
  have h0 := congrArg (fun z => decodeRegs z ⟨0, hn⟩) h
  have hlt : ∀ a : Fin p, ∀ i : Fin n, (a.val + (s i).val) % p < 2 ^ Nat.clog 2 p :=
    fun a i => lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (p_le_two_pow_clog p)
  rw [decodeRegs_encodeRegs _ (hlt a₁), decodeRegs_encodeRegs _ (hlt a₂)] at h0
  apply Fin.ext
  have ha₁ := a₁.isLt
  have ha₂ := a₂.isLt
  have hs := (s ⟨0, hn⟩).isLt
  by_cases h1 : a₁.val + (s ⟨0, hn⟩).val < p <;> by_cases h2 : a₂.val + (s ⟨0, hn⟩).val < p
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h0; omega
  · have hge2 : p ≤ a₂.val + (s ⟨0, hn⟩).val := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · have hge1 : p ≤ a₁.val + (s ⟨0, hn⟩).val := by omega
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · have hge1 : p ≤ a₁.val + (s ⟨0, hn⟩).val := by omega
    have hge2 : p ≤ a₂.val + (s ⟨0, hn⟩).val := by omega
    rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at h0
    omega

/-- Helper: squared norm of a sum of distinct computational basis kets equals the cardinality. -/
private theorem norm_sum_ket_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → ι) (hf : Function.Injective f) :
    ‖∑ k : κ, ket (f k)‖ ^ 2 = (Fintype.card κ : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hamp : ∀ y : ι, ‖(∑ k : κ, ket (f k)).ofLp y‖ ^ 2 =
      if ∃ k : κ, f k = y then (1 : ℝ) else 0 := fun y => by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases h : ∃ k : κ, f k = y
    · obtain ⟨k₀, rfl⟩ := h
      rw [ite_eq_left ⟨k₀, rfl⟩, Finset.sum_eq_single k₀]
      · simp only [ket_apply, ↓reduceIte, norm_one, one_pow]
      · intro k _ hk
        have hne : f k₀ ≠ f k := fun heq => hk (hf heq.symm)
        simp only [ket_apply, ite_eq_right hne]
      · intro h; exact absurd (mem_univ k₀) h
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      · simp only [norm_zero, zero_pow two_ne_zero]
      · intro k _
        have hne : y ≠ f k := fun heq => h ⟨k, heq.symm⟩
        simp only [ket_apply, ite_eq_right hne]
  simp only [hamp]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hcard : (univ.filter fun y : ι => ∃ k : κ, f k = y).card = Fintype.card κ := by
    have heq : univ.filter (fun y : ι => ∃ k : κ, f k = y) = univ.image f := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [heq, card_image_of_injective _ hf, card_univ]
  exact_mod_cast hcard

theorem norm_shiftedCatState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (s : Fin n → Fin p) :
    ‖shiftedCatState p n s‖ = 1 := by
  have hsq : ‖shiftedCatState p n s‖ ^ 2 = 1 := by
    unfold shiftedCatState
    rw [norm_smul, mul_pow, norm_sum_ket_sq _ (shiftedCatBasis_injective hp hn s),
      Fintype.card_fin]
    have hnorm : ‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2 = (p : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity)]
    rw [hnorm]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  nlinarith [norm_nonneg (shiftedCatState p n s)]

theorem norm_pGHzState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ‖pGHzState p n hp‖ = 1 :=
  norm_shiftedCatState p n hp hn _

/-- Cyclic shift invariance of `shiftedCatState`: shifting all offsets `s i` by `+c (mod p)` leaves
the state unchanged. -/
theorem shiftedCatState_shift (p n : ℕ) (hp : 2 ≤ p) (s : Fin n → Fin p) (c : Fin p) :
    shiftedCatState p n (fun i => ⟨((s i).val + c.val) % p, Nat.mod_lt _ (by omega)⟩) =
      shiftedCatState p n s := by
  unfold shiftedCatState
  congr 1
  let e : Fin p ≃ Fin p :=
    { toFun := modAddFin p hp c
      invFun := modSubFin p hp c
      left_inv := modSubFin_modAddFin p hp c
      right_inv := modAddFin_modSubFin p hp c }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  funext q
  congr 1
  funext i
  change (a.val + ((s i).val + c.val) % p) % p = ((a.val + c.val) % p + (s i).val) % p
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- Subtracting a constant offset `c` modulo `p` from every coordinate leaves `shiftedCatState`
unchanged (normalizing `s` to `0` on any monochromatic subset `{i | s i = c}`). -/
theorem shiftedCatState_sub_shift (p n : ℕ) (hp : 2 ≤ p) (s : Fin n → Fin p) (c : Fin p) :
    shiftedCatState p n (fun i => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩) =
      shiftedCatState p n s := by
  have h := shiftedCatState_shift p n hp
    (fun i => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩) c
  rw [← h]
  congr 1
  funext i
  exact modAddFin_modSubFin p hp c (s i)

/-! ### Section 4: Round-1 depth-3 1D poor man's `p`-cat circuit -/

/-- Embedding of a pair of distinct `b`-qubit registers `(i₁, i₂)` among `k` registers. -/
private def pairRegEmb (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) : Fin (2 * b) ↪ Fin (k * b) where
  toFun q :=
    if hq : q.val < b then
      regEmb k b i₁ ⟨q.val, hq⟩
    else
      regEmb k b i₂ ⟨q.val - b, by have := q.isLt; omega⟩
  inj' q₁ q₂ h := by
    by_cases h1 : q₁.val < b <;> by_cases h2 : q₂.val < b
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv : q₁.val = q₂.val :=
        congrArg (Fin.val (n := b)) ((regEmb k b i₁).injective h)
      exact Fin.ext hv
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h (regEmb_disjoint hne _ _)
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h (regEmb_disjoint hne.symm _ _)
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv : q₁.val - b = q₂.val - b := congrArg Fin.val ((regEmb k b i₂).injective h)
      exact Fin.ext (by omega)

private theorem pairRegEmb_comp_regEmb_zero (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (pairRegEmb k b i₁ i₂ hne) ∘ (regEmb 2 b 0) = regEmb k b i₁ := by
  funext t
  change (if hq : (regEmb 2 b 0 t).val < b then _ else _) = _
  have hlt : (regEmb 2 b 0 t).val < b := by
    simp only [regEmb_apply_val, Fin.val_zero, zero_mul, zero_add]
    exact t.isLt
  rw [dite_eq_left hlt]
  congr 1
  exact Fin.ext (by simp only [regEmb_apply_val, Fin.val_zero, zero_mul, zero_add])

private theorem pairRegEmb_comp_regEmb_one (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (pairRegEmb k b i₁ i₂ hne) ∘ (regEmb 2 b 1) = regEmb k b i₂ := by
  funext t
  change (if hq : (regEmb 2 b 1 t).val < b then _ else _) = _
  have hnot : ¬ (regEmb 2 b 1 t).val < b := by
    simp only [regEmb_apply_val, Fin.val_one, one_mul]
    omega
  rw [dite_eq_right hnot]
  congr 1
  exact Fin.ext (by simp only [regEmb_apply_val, Fin.val_one, one_mul]; omega)

/-- Data-register embedding (`0 .. n * b - 1`) inside `(2 * n - 1) * b` qubits. -/
@[expose] def catDataEmb (p n : ℕ) :
    Fin (n * Nat.clog 2 p) ↪ Fin ((2 * n - 1) * Nat.clog 2 p) :=
  blockEmb 0 (by
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (by omega))

/-- Bond-register embedding (`n * b .. (2 * n - 1) * b - 1`) inside `(2 * n - 1) * b` qubits. -/
@[expose] def catBondEmb (p n : ℕ) :
    Fin ((n - 1) * Nat.clog 2 p) ↪ Fin ((2 * n - 1) * Nat.clog 2 p) :=
  blockEmb (n * Nat.clog 2 p) (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega))

private noncomputable def poorMansCatLayer1 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (Nat.clog 2 p) (pQftGate p hp)
      (regEmb (2 * n - 1) (Nat.clog 2 p) ⟨i.val, by have := i.isLt; omega⟩)

private noncomputable def poorMansCatLayer2 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange (n - 1)).map fun j =>
    PlacedGate.mk (2 * Nat.clog 2 p) (pSubGate p hp)
      (pairRegEmb (2 * n - 1) (Nat.clog 2 p)
        ⟨j.val, by have := j.isLt; omega⟩
        ⟨n + j.val, by have := j.isLt; omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))

private noncomputable def poorMansCatLayer3 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange (n - 1)).map fun j =>
    PlacedGate.mk (2 * Nat.clog 2 p) (pAddGate p hp)
      (pairRegEmb (2 * n - 1) (Nat.clog 2 p)
        ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨n + j.val, by have := j.isLt; omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))

/-- Round-1 depth-3 1D poor man's `p`-cat layered circuit on `(2 * n - 1) * Nat.clog 2 p` qubits:
Layer 1 prepares uniform superpositions on all `n` data registers, Layer 2 subtracts `data_j` into
`bond_j`, and Layer 3 adds `data_{j+1}` into `bond_j`. -/
noncomputable def poorMansCatLayeredCircuit (p n : ℕ) (hp : 2 ≤ p) :
    List (List (PlacedGate ((2 * n - 1) * Nat.clog 2 p))) :=
  [poorMansCatLayer1 p n hp, poorMansCatLayer2 p n hp, poorMansCatLayer3 p n hp]

/-- Flattened `Cslib.Quantum.Circuit` for `poorMansCatLayeredCircuit`. -/
noncomputable abbrev poorMansCatCircuit (p n : ℕ) (hp : 2 ≤ p) :
    Circuit ((2 * n - 1) * Nat.clog 2 p) :=
  (poorMansCatLayeredCircuit p n hp).flatten

theorem poorMansCatLayeredCircuit_depth (p n : ℕ) (hp : 2 ≤ p) :
    (poorMansCatLayeredCircuit p n hp).length = 3 := by
  rfl

theorem poorMansCatLayeredCircuit_arity (p n : ℕ) (hp : 2 ≤ p) :
    ∀ L ∈ poorMansCatLayeredCircuit p n hp, ∀ g ∈ L, g.arity ≤ 2 * Nat.clog 2 p := by
  intro L hL g hg
  simp only [poorMansCatLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · simp only [poorMansCatLayer1, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    dsimp only
    omega
  · simp only [poorMansCatLayer2, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    exact le_rfl
  · simp only [poorMansCatLayer3, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    exact le_rfl

private theorem pairRegEmb_disjoint {k b : ℕ} {i₁ i₂ j₁ j₂ : Fin k}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂)
    (q₁ q₂ : Fin (2 * b)) :
    pairRegEmb k b i₁ i₂ hi q₁ ≠ pairRegEmb k b j₁ j₂ hj q₂ := by
  change (if hq₁ : q₁.val < b then _ else _) ≠ (if hq₂ : q₂.val < b then _ else _)
  split_ifs
  · exact regEmb_disjoint h11 _ _
  · exact regEmb_disjoint h12 _ _
  · exact regEmb_disjoint h21 _ _
  · exact regEmb_disjoint h22 _ _

private theorem dataRegEmb_pairwise_disjoint (n b : ℕ) :
    ((List.finRange n).map fun i =>
      regEmb (2 * n - 1) b ⟨i.val, by have := i.isLt; omega⟩).Pairwise
      (fun e e' => ∀ t₁ t₂, e t₁ ≠ e' t₂) := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange n).imp fun {i₁ i₂} hne t₁ t₂ => ?_
  exact regEmb_disjoint (k := 2 * n - 1)
    (fun h => hne (Fin.ext (congrArg (Fin.val (n := 2 * n - 1)) h))) t₁ t₂

theorem poorMansCatLayeredCircuit_disjoint (p n : ℕ) (hp : 2 ≤ p) :
    ∀ L ∈ poorMansCatLayeredCircuit p n hp, IsDisjointLayer L := by
  intro L hL
  simp only [poorMansCatLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · unfold IsDisjointLayer poorMansCatLayer1
    have h := dataRegEmb_pairwise_disjoint n (Nat.clog 2 p)
    rw [List.pairwise_map] at h ⊢
    exact h
  · unfold IsDisjointLayer poorMansCatLayer2
    rw [List.pairwise_map]
    refine (List.nodup_finRange (n - 1)).imp fun {j₁ j₂} hne q₁ q₂ => ?_
    dsimp only
    have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    exact pairRegEmb_disjoint _ _
      (fun h => hne' (congrArg (Fin.val (n := 2 * n - 1)) h))
      (fun h => by have hv : j₁.val = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      (fun h => by have hv : n + j₁.val = j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      (fun h => by
        have hv : n + j₁.val = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      q₁ q₂
  · unfold IsDisjointLayer poorMansCatLayer3
    rw [List.pairwise_map]
    refine (List.nodup_finRange (n - 1)).imp fun {j₁ j₂} hne q₁ q₂ => ?_
    dsimp only
    have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    exact pairRegEmb_disjoint _ _
      (fun h => by
        have hv : j₁.val + 1 = j₂.val + 1 := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      (fun h => by
        have hv : j₁.val + 1 = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      (fun h => by
        have hv : n + j₁.val = j₂.val + 1 := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      (fun h => by
        have hv : n + j₁.val = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h; omega)
      q₁ q₂

/-- Auxiliary prefix sum over `ℕ` defining `prefixSum`. -/
private def prefixSumAux (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) : ℕ → Fin p
  | 0 => ⟨0, by omega⟩
  | k + 1 =>
    if hk : k < n - 1 then
      ⟨((prefixSumAux p n hp z k).val + (z ⟨k, hk⟩).val) % p, Nat.mod_lt _ (by omega)⟩
    else ⟨0, by omega⟩

/-- Prefix-sum shift vector `s : Fin n → Fin p` for bond measurements `z : Fin (n - 1) → Fin p`:
`s 0 = 0`, `s (j + 1) = (s j + z j) % p`. -/
def prefixSum (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) (i : Fin n) : Fin p :=
  prefixSumAux p n hp z i.val

theorem prefixSum_zero (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (z : Fin (n - 1) → Fin p) :
    prefixSum p n hp z ⟨0, hn⟩ = ⟨0, by omega⟩ := by
  rfl

theorem prefixSum_succ (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) (j : Fin (n - 1)) :
    (prefixSum p n hp z ⟨j.val + 1, by have := j.isLt; omega⟩).val =
      ((prefixSum p n hp z ⟨j.val, by have := j.isLt; omega⟩).val + (z j).val) % p := by
  simp only [prefixSum, prefixSumAux, j.isLt, ↓reduceDIte, Fin.eta]

/-- Combine `n` data register values and `n - 1` bond register values into `(2 * n - 1) * b`
bits. -/
private def encodeDataBond (p n : ℕ) (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    Fin ((2 * n - 1) * Nat.clog 2 p) → Bool :=
  encodeRegs (2 * n - 1) (Nat.clog 2 p) fun idx =>
    if h : idx.val < n then d ⟨idx.val, h⟩ else z ⟨idx.val - n, by have := idx.isLt; omega⟩

/-- Basis string produced by Round 1 for global shift `a : Fin p` and bond outcome
`z : Fin (n - 1) → Fin p`: data register `i` holds `(a + prefixSum z i) % p` and bond register `j`
holds `z j`. -/
def catBasis (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) : Fin ((2 * n - 1) * Nat.clog 2 p) → Bool :=
  encodeDataBond p n
    (fun i => (a.val + (prefixSum p n hp z i).val) % p)
    (fun j => (z j).val)

private theorem encodeDataBond_comp_dataEmb (p n : ℕ)
    (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    encodeDataBond p n d z ∘ catDataEmb p n = encodeRegs n (Nat.clog 2 p) d := by
  funext q
  simp only [Function.comp_apply, encodeDataBond, encodeRegs, catDataEmb, blockEmb_apply_val,
    add_zero]
  have hq_div : q.val / Nat.clog 2 p < n :=
    Nat.div_lt_of_lt_mul (mul_comm n (Nat.clog 2 p) ▸ q.isLt)
  simp only [hq_div, ↓reduceDIte]

private theorem encodeDataBond_comp_bondEmb (p n : ℕ)
    (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    encodeDataBond p n d z ∘ catBondEmb p n = encodeRegs (n - 1) (Nat.clog 2 p) z := by
  funext q
  have hb : 0 < Nat.clog 2 p := by
    by_contra h
    have h0 : Nat.clog 2 p = 0 := by omega
    have hq : q.val < 0 := Nat.lt_of_lt_of_eq q.isLt (by rw [h0, mul_zero])
    omega
  simp only [Function.comp_apply, encodeDataBond, encodeRegs, catBondEmb, blockEmb_apply_val]
  have hdiv : (q.val + n * Nat.clog 2 p) / Nat.clog 2 p = q.val / Nat.clog 2 p + n := by
    rw [Nat.add_mul_div_right _ _ hb]
  have hmod : (q.val + n * Nat.clog 2 p) % Nat.clog 2 p = q.val % Nat.clog 2 p := by
    rw [Nat.add_mul_mod_self_right]
  have hnot : ¬ ((q.val + n * Nat.clog 2 p) / Nat.clog 2 p < n) :=
    Nat.not_lt.mpr (by rw [hdiv]; exact Nat.le_add_left n _)
  simp only [hnot, ↓reduceDIte, hmod]
  congr 2
  exact Fin.ext (by dsimp only; rw [hdiv, Nat.add_sub_cancel])

theorem catBasis_comp_dataEmb (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) :
    catBasis p n hp a z ∘ catDataEmb p n =
      encodeRegs n (Nat.clog 2 p) (fun i => (a.val + (prefixSum p n hp z i).val) % p) := by
  exact encodeDataBond_comp_dataEmb p n _ _

theorem catBasis_comp_bondEmb (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) :
    catBasis p n hp a z ∘ catBondEmb p n =
      encodeRegs (n - 1) (Nat.clog 2 p) (fun j => (z j).val) := by
  exact encodeDataBond_comp_bondEmb p n _ _

/-- Action of a placed `twoRegPerm` gate on `ket (encodeRegs k b a)`. -/
private theorem eval_twoRegPerm_encodeRegs {k p : ℕ} (hp : 2 ≤ p)
    (f g : Fin p → Fin p → Fin p) (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c)
    (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) (a : Fin k → ℕ) (ha : ∀ i, a i < p) :
    (PlacedGate.mk (2 * Nat.clog 2 p) (Gate.ofPerm (twoRegPerm p f g hfg hgf))
        (pairRegEmb k (Nat.clog 2 p) i₁ i₂ hne)).eval (ket (encodeRegs k (Nat.clog 2 p) a)) =
      ket (encodeRegs k (Nat.clog 2 p)
        (Function.update a i₂ (f ⟨a i₁, ha i₁⟩ ⟨a i₂, ha i₂⟩).val)) := by
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  let A := pairRegEmb k (Nat.clog 2 p) i₁ i₂ hne
  let b := Nat.clog 2 p
  have ha2 : ∀ i, a i < 2 ^ b := fun i => lt_of_lt_of_le (ha i) (p_le_two_pow_clog p)
  have hdec0 : decodeRegs (encodeRegs k b a ∘ A) 0 = a i₁ := by
    unfold decodeRegs
    rw [Function.comp_assoc, pairRegEmb_comp_regEmb_zero]
    exact decodeRegs_encodeRegs a ha2 i₁
  have hdec1 : decodeRegs (encodeRegs k b a ∘ A) 1 = a i₂ := by
    unfold decodeRegs
    rw [Function.comp_assoc, pairRegEmb_comp_regEmb_one]
    exact decodeRegs_encodeRegs a ha2 i₂
  have hcond : decodeRegs (encodeRegs k b a ∘ A) 0 < p ∧
      decodeRegs (encodeRegs k b a ∘ A) 1 < p := ⟨hdec0 ▸ ha i₁, hdec1 ▸ ha i₂⟩
  have hperm : twoRegPerm p f g hfg hgf (encodeRegs k b a ∘ A) =
      encodeRegs 2 b ![a i₁, (f ⟨a i₁, ha i₁⟩ ⟨a i₂, ha i₂⟩).val] := by
    change twoRegMap p f (encodeRegs k b a ∘ A) = _
    unfold twoRegMap
    rw [dite_eq_left hcond]
    congr 1
    funext idx
    fin_cases idx
    · exact hdec0
    · change (f ⟨_, hcond.1⟩ ⟨_, hcond.2⟩).val = (f ⟨a i₁, ha i₁⟩ ⟨a i₂, ha i₂⟩).val
      have hf1 : (⟨decodeRegs (encodeRegs k b a ∘ A) 0, hcond.1⟩ : Fin p) = ⟨a i₁, ha i₁⟩ :=
        Fin.ext hdec0
      have hf2 : (⟨decodeRegs (encodeRegs k b a ∘ A) 1, hcond.2⟩ : Fin p) = ⟨a i₂, ha i₂⟩ :=
        Fin.ext hdec1
      rw [hf1, hf2]
  change (splitEquiv A).symm ((twoRegPerm p f g hfg hgf) (encodeRegs k b a ∘ A), _) = _
  rw [hperm]
  symm
  rw [Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, splitEquiv_apply_snd,
    splitEquiv_apply_snd]
  constructor
  · funext q
    have hq_lt : q.val < 2 * b := q.isLt
    by_cases hq : q.val < b
    · have hq0 : q = regEmb 2 b 0 ⟨q.val, hq⟩ := Fin.ext (by simp only [regEmb_apply_val,
        Fin.val_zero, zero_mul, zero_add])
      rw [hq0]
      change (encodeRegs k b (Function.update a i₂ _) ∘ A ∘ regEmb 2 b 0) ⟨q.val, hq⟩ =
        (encodeRegs 2 b ![a i₁, _] ∘ regEmb 2 b 0) ⟨q.val, hq⟩
      rw [pairRegEmb_comp_regEmb_zero, encodeRegs_comp_regEmb, encodeRegs_comp_regEmb,
        Function.update_of_ne hne]
      rfl
    · have hq1 : q = regEmb 2 b 1 ⟨q.val - b, by omega⟩ := Fin.ext (by
        simp only [regEmb_apply_val, Fin.val_one, one_mul]; omega)
      rw [hq1]
      change (encodeRegs k b (Function.update a i₂ _) ∘ A ∘ regEmb 2 b 1) ⟨q.val - b, by omega⟩ =
        (encodeRegs 2 b ![a i₁, _] ∘ regEmb 2 b 1) ⟨q.val - b, by omega⟩
      rw [pairRegEmb_comp_regEmb_one, encodeRegs_comp_regEmb, encodeRegs_comp_regEmb,
        Function.update_self]
      rfl
  · funext ⟨q, hq⟩
    have hb : 0 < b := one_le_clog_two hp
    let i : Fin k := ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩
    let t : Fin b := ⟨q.val % b, Nat.mod_lt _ hb⟩
    have hqi : q = regEmb k b i t := Fin.ext (by
      simp only [regEmb_apply_val, i, t]
      exact (Nat.div_add_mod q.val b).symm.trans (by ring))
    have hi2 : i ≠ i₂ := by
      intro heq
      apply hq
      refine ⟨regEmb 2 b 1 t, ?_⟩
      change (A ∘ regEmb 2 b 1) t = q
      rw [pairRegEmb_comp_regEmb_one, ← heq, ← hqi]
    change encodeRegs k b (Function.update a i₂ _) q = encodeRegs k b a q
    rw [hqi]
    change (encodeRegs k b (Function.update a i₂ _) ∘ regEmb k b i) t =
      (encodeRegs k b a ∘ regEmb k b i) t
    rw [encodeRegs_comp_regEmb, encodeRegs_comp_regEmb, Function.update_of_ne hi2]

/-- General evaluation of a sequential list of `twoRegPerm` gates on disjoint target registers. -/
private theorem eval_twoRegPerm_list {k p m : ℕ} (hp : 2 ≤ p)
    (f g : Fin p → Fin p → Fin p) (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c)
    (src tgt : Fin m → Fin k) (hne : ∀ j, src j ≠ tgt j)
    (htgt_inj : Function.Injective tgt) (hdisj : ∀ j₁ j₂, src j₁ ≠ tgt j₂)
    (L : List (Fin m)) (hnd : L.Nodup) (a : Fin k → ℕ) (ha : ∀ i, a i < p) :
    Circuit.eval
        (L.map fun j => PlacedGate.mk (2 * Nat.clog 2 p)
          (Gate.ofPerm (twoRegPerm p f g hfg hgf))
          (pairRegEmb k (Nat.clog 2 p) (src j) (tgt j) (hne j)))
        (ket (encodeRegs k (Nat.clog 2 p) a)) =
      ket (encodeRegs k (Nat.clog 2 p) fun i =>
        if h : ∃ j ∈ L, tgt j = i then
          (f ⟨a (src h.choose), ha _⟩ ⟨a i, ha _⟩).val
        else a i) := by
  induction L generalizing a with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.not_mem_nil, false_and, exists_false,
      ↓reduceDIte]
  | cons j₀ L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, Circuit.eval_cons, eval_twoRegPerm_encodeRegs hp f g hfg hgf _ _ _ a ha]
    have ha' : ∀ i,
        Function.update a (tgt j₀) (f ⟨a (src j₀), ha _⟩ ⟨a (tgt j₀), ha _⟩).val i < p :=
      fun i => by
        by_cases hi : i = tgt j₀
        · subst hi; rw [Function.update_self]; exact (f _ _).isLt
        · rw [Function.update_of_ne hi]; exact ha i
    rw [ih hnd.2 _ ha']
    congr 2
    funext i
    by_cases hmem : ∃ j ∈ L, tgt j = i
    · have hcons : ∃ j ∈ j₀ :: L, tgt j = i :=
        ⟨hmem.choose, List.mem_cons_of_mem _ hmem.choose_spec.1, hmem.choose_spec.2⟩
      rw [dite_eq_left hmem, dite_eq_left hcons]
      have hch : hcons.choose = hmem.choose :=
        htgt_inj (hcons.choose_spec.2.trans hmem.choose_spec.2.symm)
      have hne_i : i ≠ tgt j₀ := fun heq =>
        hnd.1 (htgt_inj (hmem.choose_spec.2.trans heq) ▸ hmem.choose_spec.1)
      have hne_src : src hmem.choose ≠ tgt j₀ := hdisj _ _
      simp only [hch, Function.update_of_ne hne_src, Function.update_of_ne hne_i]
    · by_cases hi0 : i = tgt j₀
      · subst hi0
        have hcons : ∃ j ∈ j₀ :: L, tgt j = tgt j₀ := ⟨j₀, List.mem_cons_self, rfl⟩
        rw [dite_eq_right hmem, dite_eq_left hcons, Function.update_self]
        have hch : hcons.choose = j₀ := htgt_inj hcons.choose_spec.2
        simp only [hch]
      · have hcons : ¬ ∃ j ∈ j₀ :: L, tgt j = i := by
          rintro ⟨j, hj, hji⟩
          rcases List.mem_cons.mp hj with rfl | hjL
          · exact hi0 hji.symm
          · exact hmem ⟨j, hjL, hji⟩
        rw [dite_eq_right hmem, dite_eq_right hcons, Function.update_of_ne hi0]

/-- Evaluation of Layer 1 (`poorMansCatLayer1`) on `|0⟩`. -/
private theorem eval_poorMansCatLayer1_zero (p n : ℕ) (hp : 2 ≤ p) :
    Circuit.eval (poorMansCatLayer1 p n hp) (ket (fun _ => false)) =
      ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) •
        ∑ d : Fin n → Fin p, ket (encodeDataBond p n (fun i => (d i).val) (fun _ => 0)) := by
  set b := Nat.clog 2 p
  let embs : List (Fin b ↪ Fin ((2 * n - 1) * b)) :=
    (List.finRange n).map fun i => regEmb (2 * n - 1) b ⟨i.val, by have := i.isLt; omega⟩
  have hcirc : poorMansCatLayer1 p n hp =
      embs.flatMap (Circuit.mapWires ·
        [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)]) := by
    simp only [poorMansCatLayer1, embs, List.flatMap_map, Circuit.mapWires_cons,
      Circuit.mapWires_nil, PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise (fun e e' => ∀ t₁ t₂, e t₁ ≠ e' t₂) :=
    dataRegEmb_pairwise_disjoint n b
  ext u
  rw [hcirc, Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires _ embs hpair,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hsingle : ∀ e : Fin b ↪ Fin ((2 * n - 1) * b),
      (Circuit.matrix [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)] :
        Matrix (Fin b → Bool) (Fin b → Bool) ℂ) (u ∘ e) ((fun _ => false) ∘ e) =
      if bitsToNat (u ∘ e) < p then ((Real.sqrt p : ℂ)⁻¹) else 0 := fun e => by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id]
    exact pQftGate_apply_zero p hp (u ∘ e)
  have hsqrt_pow_real : (Real.sqrt (p : ℝ)) ^ n = Real.sqrt ((p : ℝ) ^ n) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hsqrt_pow : ((Real.sqrt p : ℂ)⁻¹) ^ n = ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) := by
    rw [inv_pow, ← Complex.ofReal_pow, hsqrt_pow_real]
  have hcond_iff : (∀ q : Fin ((2 * n - 1) * b), (∀ e ∈ embs, ∀ t, e t ≠ q) → u q = false) ↔
      ∀ j : Fin (n - 1), decodeRegs u ⟨n + j.val, by have := j.isLt; omega⟩ = 0 := by
    have hb : 0 < b := one_le_clog_two hp
    constructor
    · intro hall j
      have hzero : u ∘ regEmb (2 * n - 1) b ⟨n + j.val, by have := j.isLt; omega⟩ =
          fun _ => false := by
        funext t
        refine hall _ fun e he t' => ?_
        simp only [embs, List.mem_map] at he
        obtain ⟨i, -, rfl⟩ := he
        exact regEmb_disjoint (fun h => by
          have hv : i.val = n + j.val := congrArg (Fin.val (n := 2 * n - 1)) h
          have := i.isLt; omega) t' t
      rw [decodeRegs, hzero, bitsToNat_zero]
    · intro hbond q hq
      let idx : Fin (2 * n - 1) :=
        ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm (2 * n - 1) b ▸ q.isLt)⟩
      let t : Fin b := ⟨q.val % b, Nat.mod_lt _ hb⟩
      have hqeq : q = regEmb (2 * n - 1) b idx t := Fin.ext (by
        simp only [regEmb_apply_val, idx, t]
        exact (Nat.div_add_mod q.val b).symm.trans (by ring))
      have hge : n ≤ idx.val := by
        by_contra hlt
        push Not at hlt
        exact hq (regEmb (2 * n - 1) b ⟨idx.val, by omega⟩)
          (List.mem_map.mpr ⟨⟨idx.val, hlt⟩, List.mem_finRange _, rfl⟩) t hqeq.symm
      have hj : decodeRegs u ⟨n + (idx.val - n), by have := idx.isLt; omega⟩ = 0 :=
        hbond ⟨idx.val - n, by have := idx.isLt; omega⟩
      have hidx : (⟨n + (idx.val - n), by have := idx.isLt; omega⟩ : Fin (2 * n - 1)) = idx :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hj
      have hbits : u ∘ regEmb (2 * n - 1) b idx = fun _ => false :=
        bitsToNat_eq_iff.mp (hj.trans (bitsToNat_zero b).symm)
      rw [hqeq]
      exact congrFun hbits t
  by_cases hgood : (∀ i : Fin n, decodeRegs u ⟨i.val, by have := i.isLt; omega⟩ < p) ∧
      (∀ j : Fin (n - 1), decodeRegs u ⟨n + j.val, by have := j.isLt; omega⟩ = 0)
  · have hcond : ∀ q, (∀ e ∈ embs, ∀ t, e t ≠ q) → u q = false := hcond_iff.mpr hgood.2
    rw [ite_eq_left hcond]
    have hprod : (embs.map fun e : Fin b ↪ Fin ((2 * n - 1) * b) => (Circuit.matrix
        [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)] :
        Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
        (u ∘ ⇑e) ((fun _ => false) ∘ ⇑e)).prod = ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) := by
      have hmap : embs.map (fun e : Fin b ↪ Fin ((2 * n - 1) * b) => (Circuit.matrix
          [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)] :
          Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
          (u ∘ ⇑e) ((fun _ => false) ∘ ⇑e)) = List.replicate n ((Real.sqrt p : ℂ)⁻¹) := by
        dsimp only [embs]
        rw [List.map_map]
        refine List.ext_getElem (by simp only [List.length_map, List.length_finRange,
          List.length_replicate]) fun m hm1 hm2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate,
          Function.comp_apply]
        rw [hsingle]
        exact ite_eq_left
          (hgood.1 ⟨m, by simp only [List.length_map, List.length_finRange] at hm1; exact hm1⟩)
      rw [hmap, List.prod_replicate, hsqrt_pow]
    rw [hprod]
    let d₀ : Fin n → Fin p := fun i => ⟨decodeRegs u ⟨i.val, by have := i.isLt; omega⟩, hgood.1 i⟩
    have hu : u = encodeDataBond p n (fun i => (d₀ i).val) (fun _ => 0) := by
      rw [← encodeRegs_decodeRegs u]
      congr 1
      funext idx
      by_cases hi : idx.val < n
      · simp only [hi, ↓reduceDIte, d₀]
      · simp only [hi, ↓reduceDIte]
        have hj := hgood.2 ⟨idx.val - n, by have := idx.isLt; omega⟩
        have hidx : (⟨n + (idx.val - n), by have := idx.isLt; omega⟩ : Fin (2 * n - 1)) = idx :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hj
        exact hj
    rw [Finset.sum_eq_single d₀]
    · simp only [hu, ket_apply, ↓reduceIte, mul_one]
    · intro d _ hne
      have heq : u ≠ encodeDataBond p n (fun i => (d i).val) (fun _ => 0) := by
        rw [hu]
        intro h
        apply hne
        funext i
        have hi := congrArg (fun z => decodeRegs z ⟨i.val, by have := i.isLt; omega⟩) h
        have hlt : ∀ d' : Fin n → Fin p, ∀ idx : Fin (2 * n - 1),
            (if h' : idx.val < n then (d' ⟨idx.val, h'⟩).val else 0) < 2 ^ b := fun d' idx => by
          split_ifs with h'
          · exact lt_of_lt_of_le (d' _).isLt (p_le_two_pow_clog p)
          · positivity
        rw [encodeDataBond, encodeDataBond, decodeRegs_encodeRegs _ (hlt d₀),
          decodeRegs_encodeRegs _ (hlt d)] at hi
        simp only [i.isLt, ↓reduceDIte, Fin.eta] at hi
        exact Fin.ext hi.symm
      simp only [ket_apply, ite_eq_right heq]
    · intro h; exact absurd (mem_univ d₀) h
  · have hrhs : ∑ d : Fin n → Fin p,
        (ket (encodeDataBond p n (fun i => (d i).val) (fun _ => 0))).ofLp u = 0 := by
      refine sum_eq_zero fun d _ => ?_
      have hne : u ≠ encodeDataBond p n (fun i => (d i).val) (fun _ => 0) := by
        intro hu
        apply hgood
        have hlt : ∀ idx : Fin (2 * n - 1),
            (if h' : idx.val < n then (d ⟨idx.val, h'⟩).val else 0) < 2 ^ b := fun idx => by
          split_ifs with h'
          · exact lt_of_lt_of_le (d _).isLt (p_le_two_pow_clog p)
          · positivity
        constructor
        · intro i
          rw [hu, encodeDataBond, decodeRegs_encodeRegs _ hlt]
          simp only [i.isLt, ↓reduceDIte]
          exact (d _).isLt
        · intro j
          rw [hu, encodeDataBond, decodeRegs_encodeRegs _ hlt]
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte]
      simp only [ket_apply, ite_eq_right hne]
    rw [hrhs, mul_zero]
    by_cases hcond : ∀ q, (∀ e ∈ embs, ∀ t, e t ≠ q) → u q = false
    · rw [ite_eq_left hcond]
      have hbond := hcond_iff.mp hcond
      have hnot_data : ¬ ∀ i : Fin n, decodeRegs u ⟨i.val, by have := i.isLt; omega⟩ < p :=
        fun h => hgood ⟨h, hbond⟩
      push Not at hnot_data
      obtain ⟨i₀, hi₀⟩ := hnot_data
      refine List.prod_eq_zero (List.mem_map.mpr
        ⟨regEmb (2 * n - 1) b ⟨i₀.val, by have := i₀.isLt; omega⟩,
        List.mem_map.mpr ⟨i₀, List.mem_finRange _, rfl⟩, ?_⟩)
      rw [hsingle]
      exact ite_eq_right (not_lt.mpr hi₀)
    · rw [ite_eq_right hcond]

/-- Helper: applying a layer of `twoRegPerm` gates from data registers `src j` to bond registers
`n + j` updates every bond register `z j` to `f (d (src j)) (z j)` while preserving all data
registers `d`. -/
private theorem eval_bond_twoRegPerm_layer (p n : ℕ) (hp : 2 ≤ p)
    (f g : Fin p → Fin p → Fin p) (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c)
    (src : Fin (n - 1) → Fin n) (d : Fin n → Fin p) (z : Fin (n - 1) → Fin p) :
    Circuit.eval
        ((List.finRange (n - 1)).map fun j =>
          PlacedGate.mk (2 * Nat.clog 2 p) (Gate.ofPerm (twoRegPerm p f g hfg hgf))
            (pairRegEmb (2 * n - 1) (Nat.clog 2 p)
              ⟨(src j).val, by have := (src j).isLt; omega⟩
              ⟨n + j.val, by have := j.isLt; omega⟩
              (fun h => by
                have := congrArg Fin.val h; dsimp only at this
                have := (src j).isLt; omega)))
        (ket (encodeDataBond p n (fun i => (d i).val) (fun j => (z j).val))) =
      ket (encodeDataBond p n (fun i => (d i).val) (fun j => (f (d (src j)) (z j)).val)) := by
  let a : Fin (2 * n - 1) → ℕ := fun idx =>
    if h : idx.val < n then (d ⟨idx.val, h⟩).val
    else (z ⟨idx.val - n, by have := idx.isLt; omega⟩).val
  have ha : ∀ idx, a idx < p := fun idx => by
    dsimp only [a]
    split_ifs with h
    · exact (d _).isLt
    · exact (z _).isLt
  have hL := eval_twoRegPerm_list (k := 2 * n - 1) (m := n - 1) hp f g hfg hgf
    (fun j => ⟨(src j).val, by have := (src j).isLt; omega⟩)
    (fun j => ⟨n + j.val, by have := j.isLt; omega⟩)
    (fun j h => by
      have := congrArg Fin.val h; dsimp only at this; have := (src j).isLt; omega)
    (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    (fun j₁ j₂ h => by
      have := congrArg Fin.val h; dsimp only at this; have := (src j₁).isLt; omega)
    (List.finRange (n - 1)) (List.nodup_finRange (n - 1)) a ha
  change Circuit.eval _ (ket (encodeRegs (2 * n - 1) (Nat.clog 2 p) a)) = _
  rw [hL]
  congr 2
  funext idx
  by_cases hi : idx.val < n
  · have hnot : ¬ ∃ j ∈ List.finRange (n - 1),
        (⟨n + j.val, by have := j.isLt; omega⟩ : Fin (2 * n - 1)) = idx := by
      rintro ⟨j, -, hj⟩
      have := congrArg Fin.val hj
      dsimp only at this
      omega
    rw [dite_eq_right hnot]
    simp only [a, hi, ↓reduceDIte]
  · have hex : ∃ j ∈ List.finRange (n - 1),
        (⟨n + j.val, by have := j.isLt; omega⟩ : Fin (2 * n - 1)) = idx :=
      ⟨⟨idx.val - n, by have := idx.isLt; omega⟩, List.mem_finRange _,
        Fin.ext (by dsimp only; omega)⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = ⟨idx.val - n, by have := idx.isLt; omega⟩ :=
      Fin.ext (by have := congrArg Fin.val hex.choose_spec.2; dsimp only at this ⊢; omega)
    simp only [hi, ↓reduceDIte]
    have ha_src : (⟨a ⟨(src hex.choose).val, by have := (src hex.choose).isLt; omega⟩, ha _⟩ :
        Fin p) = d (src ⟨idx.val - n, by have := idx.isLt; omega⟩) := by
      apply Fin.ext
      dsimp only [a]
      rw [dite_eq_left (src hex.choose).isLt, hch]
    have ha_tgt : (⟨a idx, ha _⟩ : Fin p) = z ⟨idx.val - n, by have := idx.isLt; omega⟩ := by
      apply Fin.ext
      dsimp only [a]
      rw [dite_eq_right hi]
    rw [ha_src, ha_tgt]

/-- **Exact Round-1 evaluation theorem**: running `poorMansCatCircuit` on `|0⟩` produces the uniform
superposition over all bond strings `z : Fin (n - 1) → Fin p` and global shifts `a : Fin p` of
`ket (catBasis p n hp a z)`. -/
theorem poorMansCat_eval_zero (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    Circuit.run (poorMansCatCircuit p n hp) (fun _ => false) =
      ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) •
        ∑ z : Fin (n - 1) → Fin p, ∑ a : Fin p, ket (catBasis p n hp a z) := by
  unfold Circuit.run poorMansCatCircuit poorMansCatLayeredCircuit
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [Circuit.eval_append, Circuit.eval_append, eval_poorMansCatLayer1_zero,
    map_smul, map_smul, map_sum, map_sum]
  congr 1
  -- Evaluate Layer 2 then Layer 3 on each basis state `d : Fin n → Fin p`
  have hstep : ∀ d : Fin n → Fin p,
      Circuit.eval (poorMansCatLayer3 p n hp)
        (Circuit.eval (poorMansCatLayer2 p n hp)
          (ket (encodeDataBond p n (fun i => (d i).val) (fun _ => 0)))) =
      ket (encodeDataBond p n (fun i => (d i).val)
        (fun j => ((d ⟨j.val + 1, by have := j.isLt; omega⟩).val + p -
          (d ⟨j.val, by have := j.isLt; omega⟩).val) % p)) := fun d => by
    let z₀ : Fin (n - 1) → Fin p := fun _ => ⟨0, by omega⟩
    let z₁ : Fin (n - 1) → Fin p :=
      fun j => modSubFin p hp (d ⟨j.val, by have := j.isLt; omega⟩) (z₀ j)
    have hL2 := eval_bond_twoRegPerm_layer p n hp
      (modSubFin p hp) (modAddFin p hp) (modAddFin_modSubFin p hp) (modSubFin_modAddFin p hp)
      (fun j => ⟨j.val, by have := j.isLt; omega⟩) d z₀
    have hL3 := eval_bond_twoRegPerm_layer p n hp
      (modAddFin p hp) (modSubFin p hp) (modSubFin_modAddFin p hp) (modAddFin_modSubFin p hp)
      (fun j => ⟨j.val + 1, by have := j.isLt; omega⟩) d z₁
    unfold poorMansCatLayer2 poorMansCatLayer3 pSubGate pAddGate
    change Circuit.eval _ (Circuit.eval _ (ket (encodeDataBond p n (fun i => (d i).val)
      (fun j => (z₀ j).val)))) = _
    rw [hL2, show (fun j => (modSubFin p hp (d ⟨j.val, by have := j.isLt; omega⟩) (z₀ j)).val) =
      fun j => (z₁ j).val from rfl, hL3]
    congr 2
    funext j
    simp only [modAddFin, z₁, modSubFin, z₀, zero_add, Nat.mod_add_mod]
    congr 1
    have hd_lt := (d ⟨j.val, by have := j.isLt; omega⟩).isLt
    omega
  rw [sum_congr rfl fun d _ => hstep d]
  -- Reindex `d : Fin n → Fin p` via the bijection `(z, a) ↦ (fun i => (a + prefixSum z i) % p)`
  let e : ((Fin (n - 1) → Fin p) × Fin p) ≃ (Fin n → Fin p) :=
    { toFun := fun ⟨z, a⟩ i =>
        ⟨(a.val + (prefixSum p n hp z i).val) % p, Nat.mod_lt _ (by omega)⟩
      invFun := fun d =>
        (fun j => ⟨((d ⟨j.val + 1, by have := j.isLt; omega⟩).val + p -
            (d ⟨j.val, by have := j.isLt; omega⟩).val) % p, Nat.mod_lt _ (by omega)⟩,
         d ⟨0, hn⟩)
      left_inv := fun ⟨z, a⟩ => by
        ext j
        · change (((a.val + (prefixSum p n hp z ⟨j.val + 1, _⟩).val) % p + p -
              (a.val + (prefixSum p n hp z ⟨j.val, _⟩).val) % p) % p) = (z j).val
          rw [prefixSum_succ]
          set s := (prefixSum p n hp z ⟨j.val, by have := j.isLt; omega⟩).val
          have hmod1 : (a.val + (s + (z j).val) % p) % p = ((z j).val + (a.val + s) % p) % p := by
            rw [Nat.add_mod_mod, add_comm (z j).val, Nat.mod_add_mod, add_assoc]
          rw [hmod1]
          exact congrArg Fin.val (modSubFin_modAddFin p hp
            ⟨(a.val + s) % p, Nat.mod_lt _ (by omega)⟩ (z j))
        · change (a.val + (prefixSum p n hp z ⟨0, hn⟩).val) % p = a.val
          rw [prefixSum_zero]
          simp only [add_zero, Nat.mod_eq_of_lt a.isLt]
      right_inv := fun d => by
        let z : Fin (n - 1) → Fin p := fun j =>
          ⟨((d ⟨j.val + 1, by have := j.isLt; omega⟩).val + p -
            (d ⟨j.val, by have := j.isLt; omega⟩).val) % p, Nat.mod_lt _ (by omega)⟩
        have hind : ∀ k : ℕ, (hk : k < n) →
            ((d ⟨0, hn⟩).val + (prefixSum p n hp z ⟨k, hk⟩).val) % p = (d ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero =>
            intro hk
            rw [prefixSum_zero]
            simp only [add_zero, Nat.mod_eq_of_lt (d ⟨0, hk⟩).isLt]
          | succ k ih =>
            intro hk
            have hk' : k < n - 1 := by omega
            have hsucc := prefixSum_succ p n hp z ⟨k, hk'⟩
            change ((d ⟨0, hn⟩).val + (prefixSum p n hp z ⟨k + 1, hk⟩).val) % p = _
            rw [hsucc, Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod, ih (by omega), add_comm]
            exact congrArg Fin.val (modAddFin_modSubFin p hp (d ⟨k, by omega⟩) (d ⟨k + 1, hk⟩))
        funext i
        exact Fin.ext (hind i.val i.isLt) }
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ fun ⟨z, a⟩ => ?_
  congr 1
  unfold catBasis encodeDataBond
  congr 1
  funext idx
  by_cases hi : idx.val < n
  · rw [dite_eq_left hi, dite_eq_left hi]
    rfl
  · rw [dite_eq_right hi, dite_eq_right hi]
    let j : Fin (n - 1) := ⟨idx.val - n, by have := idx.isLt; omega⟩
    have h1 : (prefixSum p n hp z ⟨j.val + 1, by have := j.isLt; omega⟩).val =
        ((prefixSum p n hp z ⟨j.val, by have := j.isLt; omega⟩).val + (z j).val) % p :=
      prefixSum_succ p n hp z j
    set s := (prefixSum p n hp z ⟨j.val, by have := j.isLt; omega⟩).val
    change (z j).val = (((a.val + (prefixSum p n hp z ⟨j.val + 1, _⟩).val) % p + p -
        (a.val + s) % p) % p)
    rw [h1]
    have hmod1 : (a.val + (s + (z j).val) % p) % p = ((z j).val + (a.val + s) % p) % p := by
      rw [Nat.add_mod_mod, add_comm (z j).val, Nat.mod_add_mod, add_assoc]
    rw [hmod1]
    exact (congrArg Fin.val (modSubFin_modAddFin p hp
      ⟨(a.val + s) % p, Nat.mod_lt _ (by omega)⟩ (z j))).symm

/-- Concatenate a data bitstring and a bond bitstring into `(2 * n - 1) * Nat.clog 2 p` bits. -/
private def concatDataBond (p n : ℕ)
    (d : Fin (n * Nat.clog 2 p) → Bool) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    Fin ((2 * n - 1) * Nat.clog 2 p) → Bool :=
  fun q =>
    if hq : q.val < n * Nat.clog 2 p then
      d ⟨q.val, hq⟩
    else
      w ⟨q.val - n * Nat.clog 2 p, by
        have h1 := q.isLt
        have h2 : n * Nat.clog 2 p + (n - 1) * Nat.clog 2 p = (2 * n - 1) * Nat.clog 2 p := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega⟩

private theorem concatDataBond_comp_dataEmb (p n : ℕ)
    (d : Fin (n * Nat.clog 2 p) → Bool) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    concatDataBond p n d w ∘ catDataEmb p n = d := by
  funext q
  simp only [Function.comp_apply, concatDataBond, catDataEmb, blockEmb_apply_val, add_zero,
    q.isLt, ↓reduceDIte, Fin.eta]

private theorem concatDataBond_comp_bondEmb (p n : ℕ)
    (d : Fin (n * Nat.clog 2 p) → Bool) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    concatDataBond p n d w ∘ catBondEmb p n = w := by
  funext q
  have hnot : ¬ (q.val + n * Nat.clog 2 p < n * Nat.clog 2 p) := by omega
  simp only [Function.comp_apply, concatDataBond, catBondEmb, blockEmb_apply_val, hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel q.val (n * Nat.clog 2 p))

private theorem concatDataBond_eta (p n : ℕ)
    (u : Fin ((2 * n - 1) * Nat.clog 2 p) → Bool) :
    concatDataBond p n (u ∘ catDataEmb p n) (u ∘ catBondEmb p n) = u := by
  funext q
  dsimp only [concatDataBond]
  split_ifs with hq
  · rfl
  · simp only [Function.comp_apply, catBondEmb]
    congr 1
    apply Fin.ext
    rw [blockEmb_apply_val]
    dsimp only
    omega

/-- Generic unnormalized post-measurement state on a data register `dataEmb` conditioned on
measuring a disjoint complementary bond register `bondEmb` in computational-basis outcome `w`. -/
@[expose] noncomputable def postMeasureDataState {m₁ outW mB : ℕ}
    (dataEmb : Fin outW ↪ Fin m₁) (bondEmb : Fin mB ↪ Fin m₁)
    (ψ : Qubits m₁) (w : Fin mB → Bool) : Qubits outW :=
  WithLp.toLp 2 fun d => ψ.ofLp (glue dataEmb d (glue bondEmb w (fun _ => false)))

theorem catDataEmb_disjoint_catBondEmb (p n : ℕ)
    (i : Fin (n * Nat.clog 2 p)) (j : Fin ((n - 1) * Nat.clog 2 p)) :
    catDataEmb p n i ≠ catBondEmb p n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [catDataEmb, catBondEmb, blockEmb_apply_val, add_zero] at hv
  have := i.isLt; omega

theorem catDataEmb_cover_catBondEmb (p n : ℕ) (q : Fin ((2 * n - 1) * Nat.clog 2 p)) :
    (∃ i, catDataEmb p n i = q) ∨ (∃ j, catBondEmb p n j = q) := by
  by_cases hq : q.val < n * Nat.clog 2 p
  · left; exact ⟨⟨q.val, hq⟩, Fin.ext (by simp only [catDataEmb, blockEmb_apply_val, add_zero])⟩
  · right
    refine ⟨⟨q.val - n * Nat.clog 2 p, by
      have h1 := q.isLt
      have h2 : n * Nat.clog 2 p + (n - 1) * Nat.clog 2 p = (2 * n - 1) * Nat.clog 2 p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega⟩, Fin.ext (by simp only [catBondEmb, blockEmb_apply_val]; omega)⟩

/-- Unnormalized post-measurement state on the `n` data registers conditioned on bond register
outcome `w`. -/
noncomputable def postDataState (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    Qubits (n * Nat.clog 2 p) :=
  WithLp.toLp 2 fun d => ψ.ofLp (concatDataBond p n d w)

/-- For disjoint `catDataEmb` and `catBondEmb`, `postMeasureDataState` coincides with
`postDataState`. -/
theorem postDataState_eq_postMeasureDataState (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    postDataState p n ψ w = postMeasureDataState (catDataEmb p n) (catBondEmb p n) ψ w := by
  ext d
  refine congrArg ψ.ofLp ?_
  funext q
  dsimp only [concatDataBond]
  split_ifs with hq
  · have hq' : q = catDataEmb p n ⟨q.val, hq⟩ := Fin.ext (by
      simp only [catDataEmb, blockEmb_apply_val, add_zero])
    conv_rhs => rw [hq']
    rw [glue_apply_emb]
  · have hnot : ∀ i : Fin (n * Nat.clog 2 p), catDataEmb p n i ≠ q := fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [catDataEmb, blockEmb_apply_val, add_zero] at hv
      have := i.isLt; omega
    rw [glue_of_not _ _ _ hnot]
    have hq' : q = catBondEmb p n ⟨q.val - n * Nat.clog 2 p, by
        have h1 := q.isLt
        have h2 : n * Nat.clog 2 p + (n - 1) * Nat.clog 2 p = (2 * n - 1) * Nat.clog 2 p := by
          rw [← Nat.add_mul]; congr 1; omega
        omega⟩ := Fin.ext (by simp only [catBondEmb, blockEmb_apply_val]; omega)
    conv_rhs => rw [hq']
    rw [glue_apply_emb]

theorem norm_postDataState_sq (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    ‖postDataState p n ψ w‖ ^ 2 =
      measureProb ψ (Finset.univ.filter fun u => u ∘ catBondEmb p n = w) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  refine sum_nbij' (fun d => concatDataBond p n d w) (fun u => u ∘ catDataEmb p n)
    (fun d _ => mem_filter.mpr ⟨mem_univ _, concatDataBond_comp_bondEmb p n d w⟩)
    (fun _ _ => mem_univ _)
    (fun d _ => concatDataBond_comp_dataEmb p n d w)
    (fun u hu => by rw [← (mem_filter.mp hu).2, concatDataBond_eta])
    (fun d _ => by rfl)

/-- Exact post-measurement data state of Round 1 given bond outcome `z : Fin (n - 1) → Fin p`:
scaling by `√(p ^ (n - 1))` yields `shiftedCatState p n (prefixSum p n hp z)`. -/
theorem poorMansCat_postDataState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin p) :
    ((Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ)) •
      postDataState p n (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
        (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) =
      shiftedCatState p n (prefixSum p n hp z) := by
  have hscale : (Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ) * ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) =
      ((Real.sqrt p : ℂ)⁻¹) := by
    have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
    have hne : (Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    field_simp [hne]
  ext d
  simp only [postDataState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    poorMansCat_eval_zero p n hp hn, WithLp.ofLp_sum, Finset.sum_apply, shiftedCatState]
  rw [← mul_assoc, hscale]
  congr 1
  rw [Finset.sum_eq_single z]
  · refine sum_congr rfl fun a _ => ?_
    have hiff : concatDataBond p n d (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) =
        catBasis p n hp a z ↔
        d = encodeRegs n (Nat.clog 2 p) fun i => (a.val + (prefixSum p n hp z i).val) % p := by
      constructor
      · intro h
        have hd := congrArg (· ∘ catDataEmb p n) h
        rw [concatDataBond_comp_dataEmb, catBasis_comp_dataEmb] at hd
        exact hd
      · intro h
        rw [← concatDataBond_eta p n (catBasis p n hp a z), catBasis_comp_dataEmb,
          catBasis_comp_bondEmb, h]
    simp only [ket_apply, if_congr hiff rfl rfl]
  · intro z' _ hne
    refine sum_eq_zero fun a _ => ?_
    have hne_u : concatDataBond p n d (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) ≠
        catBasis p n hp a z' := by
      intro h
      have hb := congrArg (· ∘ catBondEmb p n) h
      rw [concatDataBond_comp_bondEmb, catBasis_comp_bondEmb,
        encodeRegs_eq_iff (fun j => lt_of_lt_of_le (z j).isLt (p_le_two_pow_clog p))
          (fun j => lt_of_lt_of_le (z' j).isLt (p_le_two_pow_clog p))] at hb
      exact hne (funext fun j => Fin.ext (congrFun hb j).symm)
    simp only [ket_apply, ite_eq_right hne_u]
  · intro h; exact absurd (mem_univ z) h

/-- Every valid bond outcome `z : Fin (n - 1) → Fin p` occurs with exact uniform probability
`((p : ℝ) ^ (n - 1))⁻¹`. -/
theorem poorMansCat_bondProb_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin p) :
    measureProb (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
      (Finset.univ.filter fun u =>
        u ∘ catBondEmb p n = encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) =
      ((p : ℝ) ^ (n - 1))⁻¹ := by
  rw [← norm_postDataState_sq]
  have hnorm := congrArg norm (poorMansCat_postDataState p n hp hn z)
  rw [norm_smul, norm_shiftedCatState p n hp hn, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  exact eq_inv_of_mul_eq_one_right hsq

/-- Any out-of-range bond bitstring (having some register `≥ p`) occurs with probability `0`. -/
theorem poorMansCat_bondProb_outOfRange (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) (hw : ∃ j : Fin (n - 1), p ≤ decodeRegs w j) :
    measureProb (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
      (Finset.univ.filter fun u => u ∘ catBondEmb p n = w) = 0 := by
  rw [measureProb]
  refine sum_eq_zero fun u hu => ?_
  have hub : u ∘ catBondEmb p n = w := (mem_filter.mp hu).2
  rw [poorMansCat_eval_zero p n hp hn, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hzero : ∑ z : Fin (n - 1) → Fin p,
      (∑ a : Fin p, ket (catBasis p n hp a z)).ofLp u = 0 := by
    refine sum_eq_zero fun z _ => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_eq_zero fun a _ => ?_
    have hne : u ≠ catBasis p n hp a z := by
      intro heq
      obtain ⟨j, hj⟩ := hw
      have hb := congrArg (· ∘ catBondEmb p n) heq
      rw [hub, catBasis_comp_bondEmb] at hb
      have hdec := congrArg (fun x => decodeRegs x j) hb
      rw [decodeRegs_encodeRegs _ (fun j' => lt_of_lt_of_le (z j').isLt (p_le_two_pow_clog p))]
        at hdec
      have := (z j).isLt
      omega
    simp only [ket_apply, ite_eq_right hne]
  rw [hzero, mul_zero, norm_zero, zero_pow two_ne_zero]

/-! ### Section 5: Round-2 coherent depth-2 phase + QFT circuit and Master Measurement Formula -/

/-- Embedding of the `n` input wires (`0 .. n - 1`) inside `n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2InEmb (p n : ℕ) : Fin n ↪ Fin (n + n * Nat.clog 2 p) :=
  blockEmb 0 (by omega)

/-- Embedding of the `n` data registers (`n .. n + n * Nat.clog 2 p - 1`) inside
`n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2DataEmb (p n : ℕ) : Fin (n * Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) :=
  blockEmb n le_rfl

/-- Embedding of the `i`-th data register inside `n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2DataRegEmb (p n : ℕ) (i : Fin n) :
    Fin (Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) :=
  (regEmb n (Nat.clog 2 p) i).trans (round2DataEmb p n)

/-- Embedding of `(in_i, data_i)` inside `n + n * Nat.clog 2 p` qubits. -/
private def round2CtrlRegEmb (p n : ℕ) (i : Fin n) :
    Fin (1 + Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) where
  toFun q :=
    if hq : q.val = 0 then
      round2InEmb p n i
    else
      round2DataRegEmb p n i ⟨q.val - 1, by have := q.isLt; omega⟩
  inj' q₁ q₂ h := by
    by_cases h1 : q₁.val = 0 <;> by_cases h2 : q₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      simp only [round2InEmb, round2DataRegEmb, round2DataEmb, Function.Embedding.trans_apply,
        blockEmb_apply_val, regEmb_apply_val, add_zero] at hv
      have := i.isLt
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      simp only [round2InEmb, round2DataRegEmb, round2DataEmb, Function.Embedding.trans_apply,
        blockEmb_apply_val, regEmb_apply_val, add_zero] at hv
      have := i.isLt
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv : q₁.val - 1 = q₂.val - 1 := congrArg Fin.val ((round2DataRegEmb p n i).injective h)
      exact Fin.ext (by omega)

private theorem round2CtrlRegEmb_zero (p n : ℕ) (i : Fin n) :
    round2CtrlRegEmb p n i ⟨0, by omega⟩ = round2InEmb p n i := by
  rfl

private theorem round2CtrlRegEmb_succ (p n : ℕ) (i : Fin n) (t : Fin (Nat.clog 2 p)) :
    round2CtrlRegEmb p n i ⟨t.val + 1, by have := t.isLt; omega⟩ = round2DataRegEmb p n i t := by
  change (if h : t.val + 1 = 0 then round2InEmb p n i
    else round2DataRegEmb p n i ⟨t.val + 1 - 1, by have := t.isLt; omega⟩) =
    round2DataRegEmb p n i t
  have hne : t.val + 1 ≠ 0 := by omega
  rw [dite_eq_right hne]
  congr 1

private theorem round2CtrlRegEmb_disjoint (p n : ℕ) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (q₁ q₂ : Fin (1 + Nat.clog 2 p)) :
    round2CtrlRegEmb p n i₁ q₁ ≠ round2CtrlRegEmb p n i₂ q₂ := by
  change (if hq₁ : q₁.val = 0 then _ else _) ≠ (if hq₂ : q₂.val = 0 then _ else _)
  split_ifs
  · exact fun h => hne ((round2InEmb p n).injective h)
  · intro h
    have hv := congrArg Fin.val h
    simp only [round2InEmb, round2DataRegEmb, round2DataEmb, Function.Embedding.trans_apply,
      blockEmb_apply_val, regEmb_apply_val, add_zero] at hv
    have := i₁.isLt
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [round2InEmb, round2DataRegEmb, round2DataEmb, Function.Embedding.trans_apply,
      blockEmb_apply_val, regEmb_apply_val, add_zero] at hv
    have := i₂.isLt
    omega
  · intro h
    exact regEmb_disjoint hne _ _ ((round2DataEmb p n).injective h)

private theorem round2DataRegEmb_surj {p n : ℕ} (hb : 0 < Nat.clog 2 p)
    (q : Fin (n + n * Nat.clog 2 p)) (hq : ¬ q.val < n) :
    ∃ (i : Fin n) (t : Fin (Nat.clog 2 p)), round2DataRegEmb p n i t = q := by
  have hq' : q.val - n < n * Nat.clog 2 p := by have := q.isLt; omega
  let i : Fin n := ⟨(q.val - n) / Nat.clog 2 p,
    Nat.div_lt_of_lt_mul (mul_comm n (Nat.clog 2 p) ▸ hq')⟩
  let t : Fin (Nat.clog 2 p) := ⟨(q.val - n) % Nat.clog 2 p, Nat.mod_lt _ hb⟩
  refine ⟨i, t, Fin.ext ?_⟩
  simp only [round2DataRegEmb, round2DataEmb, Function.Embedding.trans_apply,
    blockEmb_apply_val, regEmb_apply_val, i, t]
  have hdiv : ((q.val - n) / Nat.clog 2 p) * Nat.clog 2 p +
      (q.val - n) % Nat.clog 2 p = q.val - n :=
    (by ring : ((q.val - n) / Nat.clog 2 p) * Nat.clog 2 p +
      (q.val - n) % Nat.clog 2 p =
      Nat.clog 2 p * ((q.val - n) / Nat.clog 2 p) + (q.val - n) % Nat.clog 2 p).trans
      (Nat.div_add_mod (q.val - n) (Nat.clog 2 p))
  omega

private noncomputable def catPhaseQftLayer1 (p n : ℕ)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    List (PlacedGate (n + n * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (1 + Nat.clog 2 p) (pCtrlPhaseGate p φ hφ) (round2CtrlRegEmb p n i)

private noncomputable def catPhaseQftLayer2 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate (n + n * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (Nat.clog 2 p) (pQftGate p hp) (round2DataRegEmb p n i)

/-- Round-2 coherent input-independent depth-2 Phase + QFT layered circuit on
`n + n * Nat.clog 2 p` qubits. -/
noncomputable def catPhaseQftLayeredCircuit (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    List (List (PlacedGate (n + n * Nat.clog 2 p))) :=
  [catPhaseQftLayer1 p n φ hφ, catPhaseQftLayer2 p n hp]

/-- Flattened `Cslib.Quantum.Circuit` for `catPhaseQftLayeredCircuit`. -/
noncomputable abbrev catPhaseQftCircuit (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    Circuit (n + n * Nat.clog 2 p) :=
  (catPhaseQftLayeredCircuit p n hp φ hφ).flatten

theorem catPhaseQftLayeredCircuit_depth (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    (catPhaseQftLayeredCircuit p n hp φ hφ).length = 2 := by
  rfl

theorem catPhaseQftLayeredCircuit_arity (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    ∀ L ∈ catPhaseQftLayeredCircuit p n hp φ hφ, ∀ g ∈ L, g.arity ≤ 1 + Nat.clog 2 p := by
  intro L hL g hg
  simp only [catPhaseQftLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · simp only [catPhaseQftLayer1, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    exact le_rfl
  · simp only [catPhaseQftLayer2, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    dsimp only
    omega

theorem catPhaseQftLayeredCircuit_disjoint (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    ∀ L ∈ catPhaseQftLayeredCircuit p n hp φ hφ, IsDisjointLayer L := by
  intro L hL
  simp only [catPhaseQftLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · unfold IsDisjointLayer catPhaseQftLayer1
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun hne q₁ q₂ => round2CtrlRegEmb_disjoint p n hne q₁ q₂
  · unfold IsDisjointLayer catPhaseQftLayer2
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp fun hne t₁ t₂ h => ?_
    exact regEmb_disjoint hne t₁ t₂ ((round2DataEmb p n).injective h)

/-- Tensor-product state `|x⟩ ⊗ |ψ⟩` on `n + m` qubits (input register `0 .. n - 1` in basis
state `|x⟩`, data register `n .. n + m - 1` in state `ψ`). -/
@[expose] noncomputable def tensorInputState {n m : ℕ} (x : BitString n) (ψ : Qubits m) :
    Qubits (n + m) :=
  WithLp.toLp 2 fun u =>
    if u ∘ blockEmb 0 (by omega) = x then
      ψ.ofLp (u ∘ blockEmb n le_rfl)
    else 0

/-- Concatenate an input string `x : BitString n` and a data string `d : Fin m → Bool`. -/
private def concatInData {n m : ℕ} (x : BitString n) (d : Fin m → Bool) : Fin (n + m) → Bool :=
  fun q => if hq : q.val < n then x ⟨q.val, hq⟩ else d ⟨q.val - n, by have := q.isLt; omega⟩

private theorem concatInData_comp_inEmb {n m : ℕ} (x : BitString n) (d : Fin m → Bool) :
    concatInData x d ∘ blockEmb 0 (by omega) = x := by
  funext i
  simp only [Function.comp_apply, concatInData, blockEmb_apply_val, add_zero, i.isLt, ↓reduceDIte,
    Fin.eta]

private theorem concatInData_comp_dataEmb {n m : ℕ} (x : BitString n) (d : Fin m → Bool) :
    concatInData x d ∘ blockEmb n le_rfl = d := by
  funext q
  have hnot : ¬ (q.val + n < n) := by omega
  simp only [Function.comp_apply, concatInData, blockEmb_apply_val, hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel q.val n)

private theorem concatInData_eta {n m : ℕ} (u : Fin (n + m) → Bool) :
    concatInData (u ∘ blockEmb 0 (by omega)) (u ∘ blockEmb n le_rfl) = u := by
  funext q
  dsimp only [concatInData]
  split_ifs with hq
  · rfl
  · simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [blockEmb_apply_val]
    dsimp only
    omega

theorem norm_tensorInputState {n m : ℕ} (x : BitString n) (ψ : Qubits m) :
    ‖tensorInputState x ψ‖ = ‖ψ‖ := by
  have hsq : ‖tensorInputState x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← sum_filter_add_sum_filter_not univ (fun u : Fin (n + m) → Bool =>
      u ∘ blockEmb 0 (by omega) = x)]
    have hzero : ∑ u ∈ univ.filter (fun u : Fin (n + m) → Bool =>
        ¬ u ∘ blockEmb 0 (by omega) = x),
        ‖(tensorInputState x ψ).ofLp u‖ ^ 2 = 0 := by
      refine sum_eq_zero fun u hu => ?_
      simp only [tensorInputState, ite_eq_right (mem_filter.mp hu).2, norm_zero,
        zero_pow two_ne_zero]
    rw [hzero, add_zero]
    refine sum_nbij' (fun u => u ∘ blockEmb n le_rfl) (concatInData x)
      (fun _ _ => mem_univ _)
      (fun d _ => mem_filter.mpr ⟨mem_univ _, concatInData_comp_inEmb x d⟩)
      (fun u hu => by rw [← (mem_filter.mp hu).2, concatInData_eta])
      (fun d _ => concatInData_comp_dataEmb x d)
      (fun u hu => by simp only [tensorInputState, ite_eq_left (mem_filter.mp hu).2])
  nlinarith [norm_nonneg (tensorInputState x ψ), norm_nonneg ψ]

theorem tensorInputState_smul {n m : ℕ} (x : BitString n) (c : ℂ) (ψ : Qubits m) :
    tensorInputState x (c • ψ) = c • tensorInputState x ψ := by
  ext u
  simp only [tensorInputState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp only [mul_zero]

theorem tensorInputState_sum {n m : ℕ} {κ : Type*} (s : Finset κ) (x : BitString n)
    (f : κ → Qubits m) :
    tensorInputState x (∑ k ∈ s, f k) = ∑ k ∈ s, tensorInputState x (f k) := by
  ext u
  simp only [tensorInputState, WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs
  · rfl
  · simp only [sum_const_zero]

private theorem tensorInputState_ket {n m : ℕ} (x : BitString n) (d : Fin m → Bool) :
    tensorInputState x (ket d) = ket (concatInData x d) := by
  ext u
  simp only [tensorInputState, ket_apply]
  by_cases hx : u ∘ blockEmb 0 (by omega) = x
  · rw [ite_eq_left hx]
    have hiff : u ∘ blockEmb n le_rfl = d ↔ u = concatInData x d := by
      constructor
      · intro hd; rw [← concatInData_eta u, hx, hd]
      · intro hu; rw [hu, concatInData_comp_dataEmb]
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hx]
    have hne : u ≠ concatInData x d := fun hu => hx (by rw [hu, concatInData_comp_inEmb])
    rw [ite_eq_right hne]

/-- Action of Round-2 Layer 1 (`catPhaseQftLayer1`) on a basis state `|x⟩ ⊗ |encodeRegs d⟩`. -/
private theorem eval_catPhaseQftLayer1_ket (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (x : BitString n) (d : Fin n → Fin p) :
    Circuit.eval (catPhaseQftLayer1 p n φ hφ)
        (ket (concatInData x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val))) =
      (∏ i : Fin n, if x i = true then φ (d i) else 1) •
        ket (concatInData x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val)) := by
  set b := Nat.clog 2 p
  set u₀ := concatInData x (encodeRegs n b fun i => (d i).val)
  let embs : List (Fin (1 + b) ↪ Fin (n + n * b)) :=
    (List.finRange n).map (round2CtrlRegEmb p n)
  have hcirc : catPhaseQftLayer1 p n φ hφ =
      embs.flatMap (Circuit.mapWires ·
        [PlacedGate.mk (1 + b) (pCtrlPhaseGate p φ hφ) (Function.Embedding.refl _)]) := by
    simp only [catPhaseQftLayer1, embs, List.flatMap_map, Circuit.mapWires_cons,
      Circuit.mapWires_nil, PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise (fun e e' => ∀ q₁ q₂, e q₁ ≠ e' q₂) := by
    dsimp only [embs]
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun hne q₁ q₂ => round2CtrlRegEmb_disjoint p n hne q₁ q₂
  have hcover : ∀ q : Fin (n + n * b), ∃ e ∈ embs, ∃ r, e r = q := fun q => by
    by_cases hq : q.val < n
    · refine ⟨round2CtrlRegEmb p n ⟨q.val, hq⟩,
        List.mem_map.mpr ⟨⟨q.val, hq⟩, List.mem_finRange _, rfl⟩, ⟨0, by omega⟩, ?_⟩
      rw [round2CtrlRegEmb_zero]
      exact Fin.ext (by simp only [round2InEmb, blockEmb_apply_val, add_zero])
    · obtain ⟨i, t, hit⟩ := round2DataRegEmb_surj (one_le_clog_two hp) q hq
      refine ⟨round2CtrlRegEmb p n i, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩,
        ⟨t.val + 1, by have := t.isLt; omega⟩, ?_⟩
      rw [round2CtrlRegEmb_succ]
      exact hit
  ext y
  rw [hcirc, Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires _ embs hpair,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have htriv : ∀ q, (∀ e ∈ embs, ∀ r, e r ≠ q) → y q = u₀ q := fun q hq => by
    obtain ⟨e, he, r, hr⟩ := hcover q
    exact absurd hr (hq e he r)
  rw [ite_eq_left htriv]
  have hsingle : ∀ i : Fin n,
      (Circuit.matrix
        [PlacedGate.mk (1 + b) (pCtrlPhaseGate p φ hφ) (Function.Embedding.refl _)] :
        Matrix (Fin (1 + b) → Bool) (Fin (1 + b) → Bool) ℂ)
        (y ∘ round2CtrlRegEmb p n i) (u₀ ∘ round2CtrlRegEmb p n i) =
      if y ∘ round2CtrlRegEmb p n i = u₀ ∘ round2CtrlRegEmb p n i then
        if x i = true then φ (d i) else 1
      else 0 := fun i => by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      pCtrlPhaseGate_apply]
    have hx0 : (u₀ ∘ round2CtrlRegEmb p n i) ⟨0, by omega⟩ = x i := by
      rw [Function.comp_apply, round2CtrlRegEmb_zero]
      exact congrFun (concatInData_comp_inEmb x _) i
    have hreg : (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) =
        natToBits b (d i).val := by
      funext t
      rw [Function.comp_apply, round2CtrlRegEmb_succ]
      change ((u₀ ∘ blockEmb n le_rfl) ∘ regEmb n b i) t = _
      rw [show u₀ ∘ blockEmb n le_rfl = encodeRegs n b (fun j => (d j).val) from
        concatInData_comp_dataEmb x _, encodeRegs_comp_regEmb]
    have hbits : bitsToNat (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) =
        (d i).val := by
      rw [hreg, bitsToNat_natToBits (lt_of_lt_of_le (d i).isLt (p_le_two_pow_clog p))]
    split_ifs with heq hcond hxi hxi
    · congr 1
      exact Fin.ext hbits
    · exact absurd hcond.1 (by rw [hx0]; exact hxi)
    · exact absurd (⟨hx0.symm ▸ hxi, hbits.symm ▸ (d i).isLt⟩) hcond
    · rfl
    · rfl
  by_cases hyu : y = u₀
  · subst hyu
    rw [ite_eq_left rfl, mul_one]
    dsimp only [embs]
    rw [List.map_map]
    have hfin : (List.map (fun i : Fin n =>
        (Circuit.matrix
          [PlacedGate.mk (1 + b) (pCtrlPhaseGate p φ hφ) (Function.Embedding.refl _)] :
          Matrix (Fin (1 + b) → Bool) (Fin (1 + b) → Bool) ℂ)
          (u₀ ∘ round2CtrlRegEmb p n i) (u₀ ∘ round2CtrlRegEmb p n i))
        (List.finRange n)).prod =
        ∏ i : Fin n, if x i = true then φ (d i) else 1 := by
      rw [← Fin.prod_ofFn]
      congr 1
      rw [List.ofFn_eq_map]
      refine List.map_congr_left fun i _ => ?_
      rw [hsingle i, ite_eq_left rfl]
    exact hfin
  · rw [ite_eq_right hyu, mul_zero]
    have hne_q : ∃ q, y q ≠ u₀ q := by
      by_contra hall
      push Not at hall
      exact hyu (funext hall)
    obtain ⟨q, hq⟩ := hne_q
    obtain ⟨e, he, r, hr⟩ := hcover q
    simp only [embs, List.mem_map] at he
    obtain ⟨i, -, rfl⟩ := he
    refine List.prod_eq_zero (List.mem_map.mpr ⟨round2CtrlRegEmb p n i,
      List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩)
    rw [hsingle i, ite_eq_right]
    intro heq
    exact hq (by rw [← hr]; exact congrFun heq r)

/-- Action of Round-2 Layer 2 (`catPhaseQftLayer2`) on a basis state `|x⟩ ⊗ |encodeRegs d⟩`. -/
private theorem eval_catPhaseQftLayer2_ket_apply (p n : ℕ) (hp : 2 ≤ p)
    (x : BitString n) (d : Fin n → Fin p) (u : Fin (n + n * Nat.clog 2 p) → Bool) :
    (Circuit.eval (catPhaseQftLayer2 p n hp)
        (ket (concatInData x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val)))).ofLp u =
      if u ∘ round2InEmb p n = x ∧
          ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((Real.sqrt p : ℂ)⁻¹) ^ n *
          pRoot p (∑ i : Fin n, ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val)
      else 0 := by
  let b := Nat.clog 2 p
  let u₀ := concatInData x (encodeRegs n b fun i => (d i).val)
  let embs : List (Fin b ↪ Fin (n + n * b)) := (List.finRange n).map (round2DataRegEmb p n)
  have hcirc : catPhaseQftLayer2 p n hp =
      embs.flatMap (Circuit.mapWires ·
        [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)]) := by
    simp only [catPhaseQftLayer2, embs, List.flatMap_map, Circuit.mapWires_cons,
      Circuit.mapWires_nil, PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise (fun e e' => ∀ t₁ t₂, e t₁ ≠ e' t₂) := by
    dsimp only [embs]
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp fun hne t₁ t₂ h => ?_
    exact regEmb_disjoint hne t₁ t₂ ((round2DataEmb p n).injective h)
  rw [hcirc, Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires _ embs hpair]
  have hcond_iff : (∀ q, (∀ e ∈ embs, ∀ t, e t ≠ q) → u q = u₀ q) ↔
      u ∘ round2InEmb p n = x := by
    have hb : 0 < b := one_le_clog_two hp
    constructor
    · intro hall
      funext i
      have hi : ∀ e ∈ embs, ∀ t, e t ≠ round2InEmb p n i := by
        intro e he t h
        simp only [embs, List.mem_map] at he
        obtain ⟨j, -, rfl⟩ := he
        have hv := congrArg Fin.val h
        simp only [round2DataRegEmb, round2DataEmb, round2InEmb, Function.Embedding.trans_apply,
          blockEmb_apply_val, regEmb_apply_val, add_zero] at hv
        have := i.isLt
        omega
      rw [Function.comp_apply, hall _ hi]
      exact congrFun (concatInData_comp_inEmb x _) i
    · intro hx q hq
      by_cases hlt : q.val < n
      · have hqi : q = round2InEmb p n ⟨q.val, hlt⟩ := Fin.ext (by
          simp only [round2InEmb, blockEmb_apply_val, add_zero])
        rw [hqi]
        exact (congrFun hx ⟨q.val, hlt⟩).trans (congrFun (concatInData_comp_inEmb x _) _).symm
      · exfalso
        obtain ⟨i, t, hit⟩ := round2DataRegEmb_surj hb q hlt
        exact hq (round2DataRegEmb p n i) (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩) t hit
  have hsingle : ∀ i : Fin n,
      (Circuit.matrix [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)] :
        Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
        (u ∘ round2DataRegEmb p n i) (u₀ ∘ round2DataRegEmb p n i) =
      if decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((Real.sqrt p : ℂ)⁻¹) *
          pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val)
      else 0 := fun i => by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id, pQftGate_apply]
    have hu0_reg : u₀ ∘ round2DataRegEmb p n i = natToBits b (d i).val := by
      change (u₀ ∘ blockEmb n le_rfl) ∘ regEmb n b i = _
      rw [concatInData_comp_dataEmb, encodeRegs_comp_regEmb]
    have hu0_val : bitsToNat (u₀ ∘ round2DataRegEmb p n i) = (d i).val := by
      rw [hu0_reg, bitsToNat_natToBits (lt_of_lt_of_le (d i).isLt (p_le_two_pow_clog p))]
    have huy_val : bitsToNat (u ∘ round2DataRegEmb p n i) = decodeRegs (u ∘ round2DataEmb p n) i :=
      rfl
    rw [huy_val, hu0_val]
    by_cases hy : decodeRegs (u ∘ round2DataEmb p n) i < p
    · simp only [hy, (d i).isLt, and_self, ↓reduceIte, Nat.cast_mul]
    · have hne : u ∘ round2DataRegEmb p n i ≠ u₀ ∘ round2DataRegEmb p n i := by
        intro h
        have := congrArg bitsToNat h
        rw [huy_val, hu0_val] at this
        exact hy (this ▸ (d i).isLt)
      simp only [hy, false_and, ↓reduceIte, hne]
  rw [if_congr hcond_iff rfl rfl]
  by_cases hx : u ∘ round2InEmb p n = x
  · rw [ite_eq_left hx]
    by_cases hy : ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p
    · rw [ite_eq_left ⟨hx, hy⟩]
      have hprod : (embs.map fun e : Fin b ↪ Fin (n + n * b) => (Circuit.matrix
          [PlacedGate.mk b (pQftGate p hp) (Function.Embedding.refl _)] :
          Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
          (u ∘ ⇑e) (u₀ ∘ ⇑e)).prod =
          ∏ i : Fin n, (((Real.sqrt p : ℂ)⁻¹) *
            pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val)) := by
        dsimp only [embs]
        rw [List.map_map, ← Fin.prod_ofFn]
        congr 1
        rw [List.ofFn_eq_map]
        refine List.map_congr_left fun i _ => ?_
        rw [Function.comp_apply, hsingle i, ite_eq_left (hy i)]
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hsum_root : ∀ (S : Finset (Fin n)) (g : Fin n → ℤ),
          ∏ i ∈ S, pRoot p (g i) = pRoot p (∑ i ∈ S, g i) := fun S g => by
        classical
        induction S using Finset.induction_on with
        | empty => simp only [prod_empty, sum_empty, pRoot_zero]
        | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, ih, pRoot_add]
      exact hsum_root Finset.univ _
    · rw [ite_eq_right (fun h => hy h.2)]
      push Not at hy
      obtain ⟨i₀, hi₀⟩ := hy
      refine List.prod_eq_zero (List.mem_map.mpr ⟨round2DataRegEmb p n i₀,
        List.mem_map.mpr ⟨i₀, List.mem_finRange _, rfl⟩, ?_⟩)
      rw [hsingle i₀, ite_eq_right (not_lt.mpr hi₀)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1)]

/-- Exact amplitude formula for Round 2 on `tensorInputState x (shiftedCatState p n s)` when
`x` is supported on `{i | s i = c}`. -/
private theorem catPhaseQft_eval_shiftedCat_apply (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c)
    (u : Fin (n + n * Nat.clog 2 p) → Bool) :
    ‖(Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s))).ofLp u‖ ^ 2 =
      if u ∘ round2InEmb p n = x ∧
          ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((p : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)‖ ^ 2
      else 0 := by
  let s' : Fin n → Fin p := fun i => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩
  have hs'0 : ∀ i, x i = true → (s' i).val = 0 := fun i hxi => by
    dsimp only [s']
    rw [hx i hxi]
    have hc := c.isLt
    rw [show c.val + p - c.val = p by omega, Nat.mod_self]
  rw [← shiftedCatState_sub_shift p n hp s c]
  unfold catPhaseQftCircuit catPhaseQftLayeredCircuit shiftedCatState
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [tensorInputState_smul, tensorInputState_sum, Circuit.eval_append, map_smul, map_smul,
    map_sum, map_sum]
  have hterm : ∀ a : Fin p,
      Circuit.eval (catPhaseQftLayer2 p n hp)
        (Circuit.eval (catPhaseQftLayer1 p n φ hφ)
          (tensorInputState x
            (ket (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s' i).val) % p)))) =
      ((φ a) ^ (BitString.weight x)) •
        Circuit.eval (catPhaseQftLayer2 p n hp)
          (ket (concatInData x (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s' i).val) % p))) :=
    fun a => by
      let d : Fin n → Fin p := fun i => ⟨(a.val + (s' i).val) % p, Nat.mod_lt _ (by omega)⟩
      rw [tensorInputState_ket,
        show (fun i => (a.val + (s' i).val) % p) = fun i => (d i).val from rfl,
        eval_catPhaseQftLayer1_ket p n hp φ hφ x d, map_smul]
      congr 1
      have hprod : (∏ i : Fin n, if x i = true then φ (d i) else 1) =
          ∏ i : Fin n, if x i = true then φ a else 1 := by
        refine prod_congr rfl fun i _ => ?_
        split_ifs with hxi
        · congr 1
          apply Fin.ext
          dsimp only [d]
          rw [hs'0 i hxi, add_zero, Nat.mod_eq_of_lt a.isLt]
        · rfl
      rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        BitString.weight]
  rw [sum_congr rfl fun a _ => hterm a, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hgood : u ∘ round2InEmb p n = x ∧
      ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p
  · rw [ite_eq_left hgood]
    have hp0 : 0 < p := by omega
    have hfactor : ∀ a : Fin p,
        (((φ a) ^ (BitString.weight x)) •
          Circuit.eval (catPhaseQftLayer2 p n hp)
            (ket (concatInData x (encodeRegs n (Nat.clog 2 p)
              fun i => (a.val + (s' i).val) % p)))).ofLp u =
        ((Real.sqrt p : ℂ)⁻¹) ^ n *
          pRoot p (∑ i : Fin n, ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (s' i).val) *
          ((φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)) :=
      fun a => by
        let d : Fin n → Fin p := fun i => ⟨(a.val + (s' i).val) % p, Nat.mod_lt _ (by omega)⟩
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          show (fun i => (a.val + (s' i).val) % p) = fun i => (d i).val from rfl,
          eval_catPhaseQftLayer2_ket_apply p n hp x d u, ite_eq_left hgood]
        have hroot_eq : pRoot p (∑ i : Fin n,
            ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val) =
            pRoot p (∑ i : Fin n,
              ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (s' i).val) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ) := by
          have hmod_term : ∀ i : Fin n,
              pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val) =
              pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (s' i).val) *
              pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (a.val : ℤ)) :=
            fun i => by
              set yi := decodeRegs (u ∘ round2DataEmb p n) i
              have h1 : pRoot p ((yi : ℤ) * ((a.val + (s' i).val) % p : ℕ)) =
                  pRoot p ((yi * ((a.val + (s' i).val) % p) : ℕ) : ℤ) := by
                rw [Nat.cast_mul]
              have h2 : pRoot p ((yi * ((a.val + (s' i).val) % p) : ℕ) : ℤ) =
                  pRoot p ((yi * (a.val + (s' i).val) : ℕ) : ℤ) := by
                rw [← pRoot_mod p hp0, Nat.mul_mod_mod, pRoot_mod p hp0]
              rw [show (d i).val = (a.val + (s' i).val) % p from rfl, h1, h2, ← pRoot_add]
              congr 1
              push_cast
              ring
          have hprod_sum : ∀ (f : Fin n → ℤ),
              pRoot p (∑ i : Fin n, f i) = ∏ i : Fin n, pRoot p (f i) := fun f => by
            have hgen : ∀ S : Finset (Fin n),
                pRoot p (∑ i ∈ S, f i) = ∏ i ∈ S, pRoot p (f i) := fun S => by
              classical
              induction S using Finset.induction_on with
              | empty => simp only [sum_empty, prod_empty, pRoot_zero]
              | insert k t hk ih => rw [sum_insert hk, prod_insert hk, pRoot_add, ih]
            exact hgen Finset.univ
          rw [hprod_sum, prod_congr rfl fun i _ => hmod_term i, Finset.prod_mul_distrib,
            ← hprod_sum, ← hprod_sum]
          congr 1
          have hsum_cast : (∑ i : Fin n,
              ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (a.val : ℤ)) =
              ((a.val * (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) : ℕ) : ℤ) := by
            rw [← sum_mul]
            push_cast
            ring
          rw [hsum_cast, ← pRoot_mod p hp0, ← Nat.mul_mod_mod, pRoot_mod p hp0]
        rw [hroot_eq]
        ring
    simp only [hfactor, ← mul_sum]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pRoot, mul_one, mul_pow, mul_pow,
      ← pow_mul, ← mul_assoc]
    have hnorm : ‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2 = (p : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity)]
    have hpow_norm : (‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2) * (‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2) ^ n =
        ((p : ℝ) ^ (n + 1))⁻¹ := by
      rw [hnorm, inv_pow, ← mul_inv, pow_succ']
    calc (‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2 * (‖((Real.sqrt p : ℂ)⁻¹)‖ ^ (n * 2))) *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)‖ ^ 2
        = ((‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2) * (‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2) ^ n) *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)‖ ^ 2 := by
            rw [pow_mul']
      _ = ((p : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)‖ ^ 2 := by
            rw [hpow_norm]
  · rw [ite_eq_right hgood]
    have hzero : ∑ a : Fin p, (((φ a) ^ (BitString.weight x)) •
        Circuit.eval (catPhaseQftLayer2 p n hp)
          (ket (concatInData x (encodeRegs n (Nat.clog 2 p)
            fun i => (a.val + (s' i).val) % p)))).ofLp u = 0 := by
      refine sum_eq_zero fun a _ => ?_
      let d : Fin n → Fin p := fun i => ⟨(a.val + (s' i).val) % p, Nat.mod_lt _ (by omega)⟩
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        show (fun i => (a.val + (s' i).val) % p) = fun i => (d i).val from rfl,
        eval_catPhaseQftLayer2_ket_apply p n hp x d u, ite_eq_right hgood, mul_zero]
    rw [hzero, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- Cardinality of tuples `y : Fin n → Fin p` whose sum modulo `p` equals `r`. -/
private theorem card_sum_mod_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (r : Fin p) :
    (Finset.univ.filter fun y : Fin n → Fin p =>
      (∑ i : Fin n, (y i).val) % p = r.val).card = p ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp0 : 0 < p := by omega
  let e : (Fin m → Fin p) ≃
      {y : Fin (m + 1) → Fin p // (∑ i : Fin (m + 1), (y i).val) % p = r.val} :=
    { toFun := fun tail =>
        let tailSum : Fin p := ⟨(∑ j : Fin m, (tail j).val) % p, Nat.mod_lt _ hp0⟩
        ⟨Fin.cons (modSubFin p hp tailSum r) tail, by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← Nat.add_mod_mod]
          exact congrArg Fin.val (modAddFin_modSubFin p hp tailSum r)⟩
      invFun := fun y => y.val ∘ Fin.succ
      left_inv := fun tail => by
        funext j
        simp only [Function.comp_apply, Fin.cons_succ]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          let tailSum : Fin p := ⟨(∑ j : Fin m, (y j.succ).val) % p, Nat.mod_lt _ hp0⟩
          have hr_eq : r = modAddFin p hp tailSum (y 0) := by
            apply Fin.ext
            rw [← hy, Fin.sum_univ_succ, modAddFin]
            simp only [tailSum, Nat.add_mod_mod]
          change modSubFin p hp tailSum r = y 0
          rw [← modSubFin_modAddFin p hp tailSum (y 0)]
          exact congrArg (modSubFin p hp tailSum) hr_eq
        · intro j
          simp only [Fin.cons_succ, Function.comp_apply] }
  have hcard : (Finset.univ.filter fun y : Fin (m + 1) → Fin p =>
      (∑ i : Fin (m + 1), (y i).val) % p = r.val).card =
      Fintype.card {y : Fin (m + 1) → Fin p // (∑ i : Fin (m + 1), (y i).val) % p = r.val} := by
    rw [Fintype.card_subtype]
  rw [hcard, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Measuring the Round-2 output on `tensorInputState x (shiftedCatState p n s)` yields
`u ∘ round2InEmb = x` and all `n` data registers strictly `< p` with exact probability `1`. -/
theorem catPhaseQft_measure_inRange_eq_one (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        u ∘ round2InEmb p n = x ∧ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) = 1 := by
  set ψ := Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
    (tensorInputState x (shiftedCatState p n s))
  have hnorm : ‖ψ‖ = 1 := by
    rw [Circuit.norm_eval, norm_tensorInputState, norm_shiftedCatState p n hp hn]
  have hcompl : measureProb ψ
      (Finset.univ.filter fun u =>
        u ∘ round2InEmb p n = x ∧ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p)ᶜ = 0 := by
    rw [measureProb]
    refine sum_eq_zero fun u hu => ?_
    have hnot : ¬ (u ∘ round2InEmb p n = x ∧
        ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) := by
      have h := Finset.mem_compl.mp hu
      intro hgood
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgood⟩)
    rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u, ite_eq_right hnot]
  have h := measureProb_compl ψ
    (Finset.univ.filter fun u =>
      u ∘ round2InEmb p n = x ∧ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p)
  rw [hcompl, hnorm, one_pow] at h
  linarith

/-- **Master Measurement Formula for Round 2**: running `catPhaseQftCircuit` on
`|x⟩ ⊗ |shiftedCatState p n s⟩` for any `x` supported on `{i | s i = c}` yields in-range data
registers summing to `r` modulo `p` with exact probability
`((p : ℝ) ^ 2)⁻¹ * ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) * exp(2πi a r / p)‖ ^ 2`. -/
theorem catPhaseQft_measure_sum_mod_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (r : Fin p) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        (∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) ∧
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val) =
      ((p : ℝ) ^ 2)⁻¹ *
        ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val * r.val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  set ψ := Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
    (tensorInputState x (shiftedCatState p n s))
  rw [measureProb]
  let S := Finset.univ.filter fun u : Fin (n + n * Nat.clog 2 p) → Bool =>
    (∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) ∧
    (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val
  let Sx := Finset.univ.filter fun u : Fin (n + n * Nat.clog 2 p) → Bool =>
    u ∘ round2InEmb p n = x ∧
    (∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) ∧
    (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val
  have hsub : Sx ⊆ S := fun u hu => by
    have h := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, h.2.1, h.2.2⟩
  rw [← sum_subset hsub]
  · let T := Finset.univ.filter fun y : Fin n → Fin p => (∑ i : Fin n, (y i).val) % p = r.val
    have hsum_eq : ∑ u ∈ Sx, ‖ψ.ofLp u‖ ^ 2 =
        ∑ _y ∈ T, (((p : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val * r.val : ℕ) : ℤ)‖ ^ 2) := by
      refine sum_nbij'
        (fun u i => if hi : decodeRegs (u ∘ round2DataEmb p n) i < p then
            ⟨decodeRegs (u ∘ round2DataEmb p n) i, hi⟩ else ⟨0, by omega⟩)
        (fun y => concatInData x (encodeRegs n (Nat.clog 2 p) fun i => (y i).val))
        (fun u hu => by
          have h := (mem_filter.mp hu).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hvals : ∀ i : Fin n,
              (if hi : decodeRegs (u ∘ round2DataEmb p n) i < p then
                (⟨decodeRegs (u ∘ round2DataEmb p n) i, hi⟩ : Fin p) else ⟨0, by omega⟩).val =
              decodeRegs (u ∘ round2DataEmb p n) i := fun i => by
            simp only [h.2.1 i, ↓reduceDIte]
          simp only [hvals, h.2.2])
        (fun y hy => by
          have hy' := (mem_filter.mp hy).2
          have hlt : ∀ i : Fin n, (y i).val < 2 ^ Nat.clog 2 p :=
            fun i => lt_of_lt_of_le (y i).isLt (p_le_two_pow_clog p)
          refine mem_filter.mpr ⟨mem_univ _, concatInData_comp_inEmb x _, ?_, ?_⟩
          · intro i
            rw [round2DataEmb, concatInData_comp_dataEmb, decodeRegs_encodeRegs _ hlt]
            exact (y i).isLt
          · have hdec : ∀ i : Fin n,
                decodeRegs (concatInData x (encodeRegs n (Nat.clog 2 p) fun j => (y j).val) ∘
                  round2DataEmb p n) i = (y i).val := fun i => by
              rw [round2DataEmb, concatInData_comp_dataEmb, decodeRegs_encodeRegs _ hlt]
            simp only [hdec, hy'])
        (fun u hu => by
          have h := (mem_filter.mp hu).2
          have hvals : (fun i : Fin n =>
              (if hi : decodeRegs (u ∘ round2DataEmb p n) i < p then
                (⟨decodeRegs (u ∘ round2DataEmb p n) i, hi⟩ : Fin p) else ⟨0, by omega⟩).val) =
              decodeRegs (u ∘ round2DataEmb p n) := funext fun i => by
            simp only [h.2.1 i, ↓reduceDIte]
          calc concatInData x (encodeRegs n (Nat.clog 2 p) fun i =>
                (if hi : decodeRegs (u ∘ round2DataEmb p n) i < p then
                  (⟨decodeRegs (u ∘ round2DataEmb p n) i, hi⟩ : Fin p) else ⟨0, by omega⟩).val)
              = concatInData (u ∘ blockEmb 0 (by omega))
                  (encodeRegs n (Nat.clog 2 p) (decodeRegs (u ∘ round2DataEmb p n))) := by
                  rw [hvals, show u ∘ blockEmb 0 (by omega) = x from h.1]
            _ = u := by rw [encodeRegs_decodeRegs, round2DataEmb, concatInData_eta])
        (fun y _ => by
          have hlt : ∀ i : Fin n, (y i).val < 2 ^ Nat.clog 2 p :=
            fun i => lt_of_lt_of_le (y i).isLt (p_le_two_pow_clog p)
          funext i
          have hdec : decodeRegs (concatInData x (encodeRegs n (Nat.clog 2 p) fun j => (y j).val) ∘
              round2DataEmb p n) i = (y i).val := by
            rw [round2DataEmb, concatInData_comp_dataEmb, decodeRegs_encodeRegs _ hlt]
          simp only [hdec, (y i).isLt, ↓reduceDIte, Fin.eta])
        (fun u hu => by
          have h := (mem_filter.mp hu).2
          rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
            ite_eq_left ⟨h.1, h.2.1⟩, h.2.2])
    rw [hsum_eq, sum_const, card_sum_mod_eq p n hp hn r, nsmul_eq_mul, ← mul_assoc]
    have hcoeff : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (n + 1))⁻¹ = ((p : ℝ) ^ 2)⁻¹ := by
      push_cast
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (p : ℝ) ^ (n + 1) = (p : ℝ) ^ (n - 1) * (p : ℝ) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, mul_inv]
      field_simp [hpne]
    rw [hcoeff]
    congr 2
  · intro u hu hnot
    have h := (mem_filter.mp hu).2
    have hne : u ∘ round2InEmb p n ≠ x := fun hx_eq =>
      hnot (mem_filter.mpr ⟨mem_univ _, hx_eq, h.1, h.2⟩)
    rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
      ite_eq_right (fun hgood => hne hgood.1)]

/-- Variant of `catPhaseQft_measure_sum_mod_eq` without the explicit in-range conjunct (since
out-of-range registers have probability `0`). -/
theorem catPhaseQft_measure_sum_mod_eq' (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (r : Fin p) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val) =
      ((p : ℝ) ^ 2)⁻¹ *
        ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val * r.val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  rw [← catPhaseQft_measure_sum_mod_eq p n hp hn φ hφ s c x hx r]
  unfold measureProb
  symm
  refine sum_subset (fun u hu => by
    have h := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, h.2⟩) fun u hu hnot => ?_
  have hmod := (mem_filter.mp hu).2
  have hbad : ¬ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p := fun hlt =>
    hnot (mem_filter.mpr ⟨mem_univ _, hlt, hmod⟩)
  rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
    ite_eq_right (fun hgood => hbad hgood.2)]

/-- Clean `p = 2` specialization of the Master Measurement Formula connecting directly to
`Cslib.parity`. -/
theorem catPhaseQft_two_measure_parity (n : ℕ) (hn : 1 ≤ n)
    (φ : Fin 2 → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin 2) (c : Fin 2)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (b : Bool) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit 2 n (by omega) φ hφ)
        (tensorInputState x (shiftedCatState 2 n s)))
      (Finset.univ.filter fun u =>
        Cslib.parity n (fun i =>
          (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) =
          b) =
      (4 : ℝ)⁻¹ *
        ‖(φ 0) ^ (BitString.weight x) +
          (if b then -1 else 1) * (φ 1) ^ (BitString.weight x)‖ ^ 2 := by
  let r : Fin 2 := if b then 1 else 0
  have hfilter : (Finset.univ.filter fun u : Fin (n + n * Nat.clog 2 2) → Bool =>
      Cslib.parity n (fun i =>
        (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) = b) =
      Finset.univ.filter fun u =>
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb 2 n) i) % 2 = r.val := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    have hdec : ∀ i : Fin n,
        decodeRegs (u ∘ round2DataEmb 2 n) i =
          if (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩) =
              true then 1 else 0 := fun i => by
      unfold decodeRegs bitsToNat
      rw [Finset.sum_eq_single (⟨0, by rw [clog_two_two]; omega⟩ : Fin (Nat.clog 2 2))]
      · simp only [Function.comp_apply, pow_zero]
      · intro t _ ht
        exfalso
        apply ht
        apply Fin.ext
        have ht1 : t.val < 1 := Nat.lt_of_lt_of_eq t.isLt clog_two_two
        dsimp only
        omega
      · intro h; exact absurd (mem_univ _) h
    have hsum : ∑ i : Fin n, decodeRegs (u ∘ round2DataEmb 2 n) i =
        #{i : Fin n | (u ∘ round2DataEmb 2 n)
          (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩) = true} := by
      simp only [hdec, Finset.sum_boole, Nat.cast_id]
    rw [hsum, Cslib.parity, Cslib.parityOn]
    cases b
    · simp only [r, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, decide_eq_false_iff_not]
      omega
    · simp only [r, ↓reduceIte, Fin.val_one, decide_eq_true_eq]
  rw [hfilter, catPhaseQft_measure_sum_mod_eq' 2 n (by omega) hn φ hφ s c x hx r]
  have h2sq : (((2 : ℕ) : ℝ) ^ 2)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
  rw [h2sq]
  congr 2
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    Fin.val_one, one_mul]
  cases b
  · simp only [r, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one, one_mul]
  · simp only [r, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
      have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [h, Complex.exp_pi_mul_I]
    rw [hexp]
    congr 1
    ring

end Cslib.Quantum
