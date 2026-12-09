/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Single
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arbitrary-gate DAG circuits, multiplication, convolution, and one-hot shift

This module defines the target Boolean functions and the general depth-`d` arbitrary-gate DAG
circuit model used throughout `CslibFrontier/Computability/Circuit/Boolean/IntegerMultWireLB/`.

## Main definitions

* `Cslib.Circuits.Boolean.IntegerMultWireLB.multBits`: `n`-bit unsigned integer multiplication
  `MULT_n : BitString n × BitString n → BitString (2 * n)` via canonical `Cslib.BitString.equivFin`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.convBits`: `n`-bit `𝔽₂[x]` polynomial convolution
  `CONV_n : BitString n × BitString n → BitString (2 * n - 1)`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.cascadeFactor`: cascade amplification factor
  `B(d, Δ) = ∑_{r < d - 1} Δ ^ r`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.hammingBallCard`: Hamming-ball cardinality
  `K(r, d₁) = ∑_{j ≤ min r d₁} Nat.choose r j`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.ArbCircuit`: topologically ordered simple-DAG Boolean
  circuit with bipartite inputs `(A, B)`, arbitrary unbounded-fan-in gates, exact path depths,
  live/layer gate partitions, internal fan-out predicate, and disjoint wire-class counts.

## Main results

* `Cslib.Circuits.Boolean.IntegerMultWireLB.multBits_oneHot`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.convBits_oneHot`: both `MULT_n` and `CONV_n` agree
  identically on the zero-carry one-hot slice `SHIFT_n^{one-hot}` using `Pi.single s true`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.ArbCircuit.computesMult_imp_oneHotShift`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.ArbCircuit.computesConv_imp_oneHotShift`: any circuit
  computing `MULT_n` or `CONV_n` automatically computes `SHIFT_n^{one-hot}`.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Target Functions and Combinatorial Factors -/

/-- `n`-bit unsigned integer multiplication `MULT_n : {0,1}^n × {0,1}^n → {0,1}^(2n)`,
defined using canonical little-endian binary valuation `Cslib.BitString.equivFin`. -/
@[expose] def multBits (n : ℕ) (a b : BitString n) (j : Fin (2 * n)) : Bool :=
  ((BitString.equivFin n a : ℕ) * (BitString.equivFin n b : ℕ)).testBit j.val

/-- `n`-bit `𝔽₂[x]` polynomial convolution `CONV_n : {0,1}^n × {0,1}^n → {0,1}^(2n-1)`. -/
@[expose] def convBits (n : ℕ) (a b : BitString n) (j : Fin (2 * n - 1)) : Bool :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.fst.val + p.snd.val = j.val ∧ a p.fst = true ∧ b p.snd = true)).card % 2 == 1

/-- Cascade amplification factor `B(d, Δ) = ∑_{r=0}^{d-2} Δ^r` (equal to `1` when `d = 2`). -/
@[expose] def cascadeFactor (d Δ : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (d - 1), Δ ^ r

/-- Hamming-ball cardinality `K(r, d₁) = ∑_{j=0}^{min(r, d₁)} C(r, j)`. -/
@[expose] def hammingBallCard (r d₁ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min r d₁ + 1), Nat.choose r j

/-! ## Arbitrary-Gate DAG Circuit Model -/

/-- Finite simple-DAG Boolean circuit with `2n` inputs (`A` and `B`), `numInternal` topologically
ordered internal gates `M`, and `m` sink output gates `Y`, where each gate computes an arbitrary
Boolean function of its incoming wires. -/
structure ArbCircuit (n m : ℕ) where
  /-- Number of internal gates. -/
  numInternal : ℕ
  /-- Incoming `A`-input wires for each internal gate. -/
  inAM : Fin numInternal → Finset (Fin n)
  /-- Incoming `B`-input wires for each internal gate. -/
  inBM : Fin numInternal → Finset (Fin n)
  /-- Incoming internal wires for each internal gate. -/
  inMM : Fin numInternal → Finset (Fin numInternal)
  /-- Topological ordering certifying acyclicity of internal wires. -/
  acyclic : ∀ v u, u ∈ inMM v → u.val < v.val
  /-- Arbitrary Boolean gate function at each internal gate. -/
  gateM : ∀ v : Fin numInternal,
    (inAM v → Bool) → (inBM v → Bool) → (inMM v → Bool) → Bool
  /-- Direct `A`-input wires entering each output gate. -/
  inAY : Fin m → Finset (Fin n)
  /-- Direct `B`-input wires entering each output gate. -/
  inBY : Fin m → Finset (Fin n)
  /-- Internal wires entering each output gate. -/
  inMY : Fin m → Finset (Fin numInternal)
  /-- Arbitrary Boolean gate function at each output gate. -/
  gateY : ∀ j : Fin m,
    (inAY j → Bool) → (inBY j → Bool) → (inMY j → Bool) → Bool

namespace ArbCircuit

/-- Boolean value computed by internal gate `v` on input `(a, b)`. -/
@[expose] def evalM {n m : ℕ} (C : ArbCircuit n m) (a b : BitString n)
    (v : Fin C.numInternal) : Bool :=
  C.gateM v (fun i => a i.val) (fun k => b k.val) (fun u => C.evalM a b u.val)
termination_by v.val
decreasing_by exact C.acyclic v u.val u.property

/-- Boolean value computed by output gate `j` on input `(a, b)`. -/
@[expose] def evalY {n m : ℕ} (C : ArbCircuit n m) (a b : BitString n) (j : Fin m) : Bool :=
  C.gateY j (fun i => a i.val) (fun k => b k.val) (fun u => C.evalM a b u.val)

/-- Exact maximum number of edges on a directed path from `A ∪ B` to internal gate `v`
(`0` if `v` has no directed path from `A ∪ B`). -/
@[expose] def inputDepth {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) : ℕ :=
  let fromM := (C.inMM v).sup (fun u =>
    if h : u ∈ C.inMM v then
      let d := C.inputDepth u
      if d = 0 then 0 else d + 1
    else 0)
  if (C.inAM v).Nonempty ∨ (C.inBM v).Nonempty then max 1 fromM else fromM
termination_by v.val
decreasing_by exact C.acyclic v u h

/-- Exact maximum number of edges on a directed path from `A ∪ B` to output gate `j`
(`0` if `j` has no directed path from `A ∪ B`). -/
@[expose] def outDepth {n m : ℕ} (C : ArbCircuit n m) (j : Fin m) : ℕ :=
  let fromM := (C.inMY j).sup (fun u =>
    let d := C.inputDepth u
    if d = 0 then 0 else d + 1)
  if (C.inAY j).Nonempty ∨ (C.inBY j).Nonempty then max 1 fromM else fromM

/-- Circuit depth: maximum number of edges on any directed path from `A ∪ B` to `Y`. -/
@[expose] def depth {n m : ℕ} (C : ArbCircuit n m) : ℕ :=
  Finset.univ.sup (fun j : Fin m => C.outDepth j)

/-- Exact maximum number of edges on a directed path from internal gate `v` to `Y`
(`0` if `v` has no directed path to `Y`). -/
@[expose] def maxDistToY {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) : ℕ :=
  let viaM := (Finset.univ.filter (fun w : Fin C.numInternal => v ∈ C.inMM w)).sup (fun w =>
    if h : v ∈ C.inMM w then
      let d := C.maxDistToY w
      if d = 0 then 0 else d + 1
    else 0)
  if ∃ j : Fin m, v ∈ C.inMY j then max 1 viaM else viaM
termination_by C.numInternal - 1 - v.val
decreasing_by
  have hlt := C.acyclic w v h
  omega

/-- Live internal gates: internal gates having a directed path from `A ∪ B` and to `Y`. -/
@[expose] def liveGates {n m : ℕ} (C : ArbCircuit n m) : Finset (Fin C.numInternal) :=
  Finset.univ.filter (fun v => 1 ≤ C.inputDepth v ∧ 1 ≤ C.maxDistToY v)

/-- Layer-1 live internal gates `M₁ = {u ∈ M_live : ℓ(u) = 1}`. -/
@[expose] def layer1Gates {n m : ℕ} (C : ArbCircuit n m) : Finset (Fin C.numInternal) :=
  C.liveGates.filter (fun v => C.inputDepth v = 1)

/-- Higher-layer live internal gates `M_{≥2} = {v ∈ M_live : ℓ(v) ≥ 2}`. -/
@[expose] def layerGe2Gates {n m : ℕ} (C : ArbCircuit n m) : Finset (Fin C.numInternal) :=
  C.liveGates.filter (fun v => 2 ≤ C.inputDepth v)

/-- Internal out-neighbors of gate `v` inside `M`. -/
@[expose] def outM {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) :
    Finset (Fin C.numInternal) :=
  Finset.univ.filter (fun w => v ∈ C.inMM w)

/-- Internal fan-out bound: every gate `v ∈ U` sends at most `Δ` wires into `U`. -/
@[expose] def InternalFanOutLe {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) (Δ : ℕ) : Prop :=
  ∀ v ∈ U, (C.outM v ∩ U).card ≤ Δ

/-- Number of wires from `B` into `M`. -/
@[expose] def wiresBM {n m : ℕ} (C : ArbCircuit n m) : ℕ :=
  ∑ v : Fin C.numInternal, (C.inBM v).card

/-- Number of wires from `M₁` into `M_{≥2}`. -/
@[expose] def wiresM1ToGe2 {n m : ℕ} (C : ArbCircuit n m) : ℕ :=
  ∑ v ∈ C.layerGe2Gates, (C.inMM v ∩ C.layer1Gates).card

/-- Number of wires from `A ∪ M` into `Y`. -/
@[expose] def wiresAMToY {n m : ℕ} (C : ArbCircuit n m) : ℕ :=
  (∑ j : Fin m, (C.inAY j).card) + (∑ j : Fin m, (C.inMY j).card)

/-- Total wire count `W(C) = |E(C)|` across all six edge classes. -/
@[expose] def wireCount {n m : ℕ} (C : ArbCircuit n m) : ℕ :=
  (∑ v : Fin C.numInternal, ((C.inAM v).card + (C.inBM v).card + (C.inMM v).card)) +
  (∑ j : Fin m, ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card))

/-- `C` computes `MULT_n` on all `(a, b) ∈ {0,1}^n × {0,1}^n`. -/
@[expose] def ComputesMult {n : ℕ} (C : ArbCircuit n (2 * n)) : Prop :=
  ∀ a b j, C.evalY a b j = multBits n a b j

/-- `C` computes `CONV_n` on all `(a, b) ∈ {0,1}^n × {0,1}^n`. -/
@[expose] def ComputesConv {n : ℕ} (C : ArbCircuit n (2 * n - 1)) : Prop :=
  ∀ a b j, C.evalY a b j = convBits n a b j

/-- `C` computes `SHIFT_n^{one-hot}` on its first `2n - 1` outputs for all `a ∈ {0,1}^n`
and all `b ∈ {0} ∪ {e_s : 0 ≤ s < n}`. -/
@[expose] def ComputesOneHotShift {n m : ℕ} (C : ArbCircuit n m) : Prop :=
  ∃ hm : 2 * n - 1 ≤ m,
    (∀ a (j : Fin (2 * n - 1)),
      C.evalY a (fun _ => false) ⟨j.val, by omega⟩ = false) ∧
    (∀ a (s : Fin n) (j : Fin (2 * n - 1)),
      C.evalY a (Pi.single s true) ⟨j.val, by omega⟩ =
        if h : s.val ≤ j.val ∧ j.val < s.val + n then a ⟨j.val - s.val, by omega⟩ else false)

/-- Unfolding equation for `ArbCircuit.evalM`. -/
theorem evalM_def {n m : ℕ} (C : ArbCircuit n m) (a b : BitString n)
    (v : Fin C.numInternal) :
    C.evalM a b v =
      C.gateM v (fun i => a i.val) (fun k => b k.val) (fun u => C.evalM a b u.val) := by
  rw [ArbCircuit.evalM]

/-- Unfolding equation for `ArbCircuit.inputDepth`. -/
theorem inputDepth_def {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) :
    C.inputDepth v =
      let fromM := (C.inMM v).sup (fun u =>
        if _h : u ∈ C.inMM v then
          let d := C.inputDepth u
          if d = 0 then 0 else d + 1
        else 0)
      if (C.inAM v).Nonempty ∨ (C.inBM v).Nonempty then max 1 fromM else fromM := by
  rw [ArbCircuit.inputDepth]

/-- Unfolding equation for `ArbCircuit.maxDistToY`. -/
theorem maxDistToY_def {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) :
    C.maxDistToY v =
      let viaM := (Finset.univ.filter (fun w : Fin C.numInternal => v ∈ C.inMM w)).sup (fun w =>
        if _h : v ∈ C.inMM w then
          let d := C.maxDistToY w
          if d = 0 then 0 else d + 1
        else 0)
      if ∃ j : Fin m, v ∈ C.inMY j then max 1 viaM else viaM := by
  rw [ArbCircuit.maxDistToY]

end ArbCircuit

/-! ## Shared Double-Counting and Target-Function Lemmas -/

/-- Double counting over a family of finite subsets: summing degrees across elements equals
summing subset cardinalities across the index set `S`. -/
theorem sum_card_filter_mem_eq_sum_card {α β : Type*} [Fintype α] [DecidableEq α]
    (S : Finset β) (f : β → Finset α) :
    ∑ i : α, (S.filter (fun v => i ∈ f v)).card = ∑ v ∈ S, (f v).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp

/-- The unsigned value of a one-hot unit vector `Pi.single s true` is `2 ^ s.val`. -/
theorem val_equivFin_single {n : ℕ} (s : Fin n) :
    (BitString.equivFin n (Pi.single s true) : ℕ) = 2 ^ s.val := by
  rw [BitString.val_equivFin_eq_sum, Finset.sum_eq_single s]
  · simp [Pi.single_eq_same]
  · intro b _ hbs
    rw [Pi.single_eq_of_ne hbs]
    change false.toNat * 2 ^ b.val = 0
    simp
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The unsigned value of the all-ones `n`-bit string is `2 ^ n - 1`. -/
theorem val_equivFin_allOnes (n : ℕ) :
    (BitString.equivFin n (fun _ => true) : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero =>
    have hlt := (BitString.equivFin 0 (fun _ => true)).isLt
    simp only [pow_zero] at hlt ⊢
    omega
  | succ k ih =>
    rw [BitString.val_equivFin_succ]
    have hinit : Fin.init (fun _ : Fin (k + 1) => true) = (fun _ : Fin k => true) := rfl
    rw [hinit, ih]
    simp only [Bool.toNat_true, one_mul]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- For `n ≥ 2`, the top output bit `2n - 1` of `MULT_n(1^n, 1^n)` is `true`. -/
theorem multBits_allOnes_top {n : ℕ} (hn : 2 ≤ n) :
    multBits n (fun _ => true) (fun _ => true) ⟨2 * n - 1, by omega⟩ = true := by
  unfold multBits
  rw [val_equivFin_allOnes]
  set p := 2 ^ n
  have hp4 : 4 ≤ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsq_ge : 2 ^ (2 * n - 1) ≤ (p - 1) * (p - 1) := by
    have h1 : 2 ^ (2 * n - 1) * 2 = p * p := by
      rw [← pow_succ, show 2 * n - 1 + 1 = n + n by omega, pow_add]
    have h2 : 2 * p ≤ 2 ^ (2 * n - 1) := by
      have : n + 1 ≤ 2 * n - 1 := by omega
      calc 2 * p = 2 ^ (n + 1) := by rw [pow_succ']
        _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) this
    have h3 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
      zify [show 1 ≤ p by omega]
      ring
    omega
  have hsq_lt : (p - 1) * (p - 1) < 2 * 2 ^ (2 * n - 1) := by
    have h1 : 2 * 2 ^ (2 * n - 1) = p * p := by
      rw [← pow_succ', show 2 * n - 1 + 1 = n + n by omega, pow_add]
    rw [h1]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : ((p - 1) * (p - 1)) / 2 ^ (2 * n - 1) = 1 := by
    have hpos : 0 < 2 ^ (2 * n - 1) := by positivity
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hsq_lt)
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hsq_ge)
  rw [hdiv]
  decide

/-- Multiplying `a` by the one-hot vector `Pi.single s true` is a carry-free bit shift by `s`. -/
theorem multBits_oneHot {n : ℕ} (a : BitString n) (s : Fin n) (j : Fin (2 * n)) :
    multBits n a (Pi.single s true) j =
      if h : s.val ≤ j.val ∧ j.val < s.val + n then a ⟨j.val - s.val, by omega⟩ else false := by
  unfold multBits
  rw [val_equivFin_single, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp only [h.left, decide_true, Bool.true_and]
    exact BitString.testBit_equivFin a ⟨j.val - s.val, by omega⟩
  · by_cases hs : s.val ≤ j.val
    · have hge : n ≤ j.val - s.val := by omega
      simp only [hs, decide_true, Bool.true_and]
      apply Nat.testBit_lt_two_pow
      calc (BitString.equivFin n a : ℕ) < 2 ^ n := (BitString.equivFin n a).isLt
        _ ≤ 2 ^ (j.val - s.val) := Nat.pow_le_pow_right (by norm_num) hge
    · simp [hs]

/-- Unsigned integer multiplication is commutative. -/
theorem multBits_comm {n : ℕ} (a b : BitString n) (j : Fin (2 * n)) :
    multBits n a b j = multBits n b a j := by
  simp [multBits, Nat.mul_comm]

/-- Polynomial convolution with the all-zero vector vanishes identically. -/
theorem convBits_false {n : ℕ} (a : BitString n) (j : Fin (2 * n - 1)) :
    convBits n a (fun _ => false) j = false := by
  simp [convBits]

/-- Polynomial convolution with `Pi.single s true` is a bit shift by `s`. -/
theorem convBits_oneHot {n : ℕ} (a : BitString n) (s : Fin n) (j : Fin (2 * n - 1)) :
    convBits n a (Pi.single s true) j =
      if h : s.val ≤ j.val ∧ j.val < s.val + n then a ⟨j.val - s.val, by omega⟩ else false := by
  unfold convBits
  split_ifs with h
  · let i₀ : Fin n := ⟨j.val - s.val, by omega⟩
    cases ha : a i₀
    · have hemp : Finset.univ.filter (fun p : Fin n × Fin n =>
          p.fst.val + p.snd.val = j.val ∧ a p.fst = true ∧
            (Pi.single s true : BitString n) p.snd = true) = ∅ := by
        ext ⟨p1, p2⟩
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hsum ha1 hp2
        have hps : p2 = s := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne] at hp2
          exact Bool.false_ne_true hp2
        subst hps
        have hp1 : p1 = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hp1
        rw [ha] at ha1
        exact Bool.false_ne_true ha1
      rw [hemp]
      simp
    · have hsing : Finset.univ.filter (fun p : Fin n × Fin n =>
          p.fst.val + p.snd.val = j.val ∧ a p.fst = true ∧
            (Pi.single s true : BitString n) p.snd = true) = {(i₀, s)} := by
        ext ⟨p1, p2⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hsum, _, hp2⟩
          have hps : p2 = s := by
            by_contra hne
            rw [Pi.single_eq_of_ne hne] at hp2
            exact Bool.false_ne_true hp2
          subst hps
          exact ⟨Fin.ext (by dsimp [i₀]; omega), rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by dsimp [i₀]; omega, ha, by simp [Pi.single_eq_same]⟩
      rw [hsing]
      simp
  · have hemp : Finset.univ.filter (fun p : Fin n × Fin n =>
        p.fst.val + p.snd.val = j.val ∧ a p.fst = true ∧
          (Pi.single s true : BitString n) p.snd = true) = ∅ := by
      ext ⟨p1, p2⟩
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hsum _ hp2
      have hps : p2 = s := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hp2
        exact Bool.false_ne_true hp2
      subst hps
      have := p1.isLt
      omega
    rw [hemp]
    simp

/-- Polynomial convolution over `𝔽₂[x]` is commutative. -/
theorem convBits_comm {n : ℕ} (a b : BitString n) (j : Fin (2 * n - 1)) :
    convBits n a b j = convBits n b a j := by
  unfold convBits
  congr 1
  congr 1
  apply Finset.card_bij (fun p _ => (p.snd, p.fst))
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨by omega, hp.right.right, hp.right.left⟩
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.right h.left
  · intro p hp
    refine ⟨(p.snd, p.fst), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨by omega, hp.right.right, hp.right.left⟩

/-- Every arbitrary-gate circuit computing `MULT_n` computes `SHIFT_n^{one-hot}`. -/
theorem ArbCircuit.computesMult_imp_oneHotShift {n : ℕ} {C : ArbCircuit n (2 * n)}
    (h : C.ComputesMult) : C.ComputesOneHotShift := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a j
    rw [h a (fun _ => false) ⟨j.val, by omega⟩]
    simp [multBits, BitString.val_equivFin_false]
  · intro a s j
    rw [h a (Pi.single s true) ⟨j.val, by omega⟩, multBits_oneHot]

/-- Every arbitrary-gate circuit computing `CONV_n` computes `SHIFT_n^{one-hot}`. -/
theorem ArbCircuit.computesConv_imp_oneHotShift {n : ℕ} {C : ArbCircuit n (2 * n - 1)}
    (h : C.ComputesConv) : C.ComputesOneHotShift := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro a j
    rw [h a (fun _ => false) j, convBits_false]
  · intro a s j
    rw [h a (Pi.single s true) j, convBits_oneHot]

end Cslib.Circuits.Boolean.IntegerMultWireLB
