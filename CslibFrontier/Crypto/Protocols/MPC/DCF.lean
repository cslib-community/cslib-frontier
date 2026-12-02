/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Distributed Comparison Functions (DCF)

A two-party distributed comparison function (DCF) secretly shares the step-comparison function
`cmpFn α β x = if x < α then β else 0` between two parties for an `n`-bit domain `Fin n → Bool`
ordered lexicographically from most-significant bit (`index 0`) to least-significant bit
(`bitsToNat_lt_iff`). Subtracting two DCF evaluations yields a one-dimensional interval function
`intervalFn a b β x = cmpFn b β x - cmpFn a β x`, equal to `β` on `a ≤ x < b` whenever `a ≤ b`
(`cmpFn_sub_cmpFn`).

This module formalizes:
1. **Comparison and interval predicates (`bitVecLt`, `bitVecLe`, `bitsToNat`, `cmpFn`,
   `intervalFn`):** MSB-first lexicographic bit-vector comparison proved equivalent to binary
   natural-number ordering (`bitsToNat_lt_iff`, `bitsToNat_le_iff`).
2. **Information-theoretic full-domain DCF (`TwoPartyDCF`, `tableDCF`):** additive function shares
   of the comparison truth table with zero correctness error (`tableDCF_correct`) and exact
   zero distinguishing advantage (`tableDCF_distAdvantage_eq_zero`).
3. **BGI19/21 GGM-tree DCF (`treeDCF`, `DCFTreeKey`, `DCFCW`):** Boyle–Gilboa–Ishai
   (2019, 2021) GGM-tree construction using a length-doubling PRG outputting
   `(seed, val, ctrl)` triples for both children, per-level correction words
   `(seedCW, valCW, ctrlL, ctrlR)`, a single leaf correction word `cwOut`, full-domain additive
   correctness over any `[AddCommGroup G]` and arbitrary root seeds
   (`treeDCF_correct_of_seeds`, `treeDCF_correct`), two-DCF interval evaluation
   (`intervalEval_add_eq`), and an `n`-step PRG hybrid security reduction (`treeDCF_privacy_eq`,
   `treeDCF_privacy_le`) holding for any `[NeZero n]` without assumptions on the leaf converter
   `convert : BitString κ → G`.
4. **Asymptotic uniform strict-PPT BGI19/21 DCF privacy:**
   Given a uniform `PseudorandomGenerator generator (fun κ => 4 * κ + 2)` and deterministic
   polynomial-time depth and comparison-function families `(depth, α, β)`, `treeDCFKeyWord`
   produces flat `(κ + depth κ * (2 * κ + 2) + κ)`-bit encodings (`encodeDCFTreeKey`) of party
   `b`'s `G = BitString κ` (`convert = id`) key.
   - `treeDCFWordReduction` samples a padded dyadic hop index via `ProbComp.sampleDyadicIndex` and
     runs the word-level hybrid step (`isPPT_treeDCFWordReduction`), decomposing pointwise into
     `treeDCFReduction` (`eval_treeDCFWordReduction_eq_treeDCFReduction`, private).
   - `treeDCF_word_indistinguishable` proves full `ComputationallyIndistinguishable` single-key
     privacy against uniform bit strings (for arbitrary `depth`, including `depth κ = 0`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DCF.dcfPrgOutEquiv`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcfWordPRG`,
  `Cslib.Crypto.Protocols.MPC.DCF.encodeDCFCW`,
  `Cslib.Crypto.Protocols.MPC.DCF.encodeDCFTreeKey`,
  `Cslib.Crypto.Protocols.MPC.DCF.treeDCFKeyWord`,
  `Cslib.Crypto.Protocols.MPC.DCF.treeDCFWordReduction`: word-level encodings, key sampler, and
  certified PRG hybrid reduction for `G = BitString κ`.

## Main results

* `Cslib.Crypto.Protocols.MPC.DCF.bitsToNat_lt_iff`: MSB-first lexicographic comparison equals `<`
  on big-endian decoded naturals.
* `Cslib.Crypto.Protocols.MPC.DCF.cmpFn_sub_cmpFn`: difference of two comparison functions equals
  the half-open interval indicator on `a ≤ x < b`.
* `Cslib.Crypto.Protocols.MPC.DCF.tableDCF_correct`,
  `Cslib.Crypto.Protocols.MPC.DCF.tableDCF_distAdvantage_eq_zero`: full-domain correctness and
  perfect privacy of `tableDCF`.
* `Cslib.Crypto.Protocols.MPC.DCF.treeDCF_invariant`,
  `Cslib.Crypto.Protocols.MPC.DCF.treeDCF_correct`: level-by-level control-bit and running-sum
  invariant and full-domain correctness of `treeDCF`.
* `Cslib.Crypto.Protocols.MPC.DCF.treeDCF_privacy_eq`,
  `Cslib.Crypto.Protocols.MPC.DCF.treeDCF_privacy_le`: concrete `n`-hop PRG security reduction for
  single-key `treeDCF` privacy.
* `Cslib.Crypto.Protocols.MPC.DCF.eval_treeDCFSimKey_map_encode`,
  `Cslib.Crypto.Protocols.MPC.DCF.eval_treeDCFKeyWord`,
  `Cslib.Crypto.Protocols.MPC.DCF.isPPT_treeDCFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.DCF.treeDCF_word_indistinguishable`: word-level simulator/real-key
  equivalences, uniform strict-PPT reduction certificate, and asymptotic single-key privacy.

## Scope

`treeDCF_privacy_eq` and `treeDCF_privacy_le` establish concrete finite-type `n`-hop PRG
reduction identities and bounds for `treeDCFReduction` against `treeDCFPRG prg` over arbitrary
finite additive groups `G` and unrestricted `Experiment` distinguishers `D`. The asymptotic uniform
strict-PPT theorem `treeDCF_word_indistinguishable` specializes to fixed, deterministically
polytime-computable query families `(depth, α, β)` (non-adaptive in the key) with
`G = BitString κ` (`convert = id`) and PRG stretch `4 * κ + 2`; adaptive target selection and
general polytime-encoded additive groups `G` are left for future work.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DCF

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

section Comparison

/-- MSB-first strict lexicographic comparison on `n`-bit vectors (`index 0` is most significant).
Returns `true` iff `x < α` in big-endian binary order. -/
@[expose] def bitVecLt : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, x, α =>
    if x 0 = α 0 then bitVecLt (Fin.tail x) (Fin.tail α) else α 0

/-- MSB-first non-strict lexicographic comparison `x ≤ α` on `n`-bit vectors. -/
@[expose] def bitVecLe {n : ℕ} (x α : Fin n → Bool) : Bool :=
  bitVecLt x α || decide (x = α)

/-- Big-endian natural-number decoding of an `n`-bit vector (`index 0` has weight `2 ^ (n - 1)`). -/
@[expose] def bitsToNat : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + bitsToNat (Fin.tail x)

@[simp] theorem bitVecLt_zero (x α : Fin 0 → Bool) : bitVecLt x α = false := rfl

@[simp] theorem bitsToNat_zero (x : Fin 0 → Bool) : bitsToNat x = 0 := rfl

/-- Any `n`-bit vector decodes to a natural strictly less than `2 ^ n`. -/
theorem bitsToNat_lt_pow : ∀ {n : ℕ} (x : Fin n → Bool), bitsToNat x < 2 ^ n
  | 0, _ => by simp
  | n + 1, x => by
    have ih := bitsToNat_lt_pow (Fin.tail x)
    rw [bitsToNat, pow_succ']
    cases x 0 <;> simp <;> omega

/-- Big-endian natural-number decoding is injective on `Fin n → Bool`. -/
theorem bitsToNat_inj : ∀ {n : ℕ} {x y : Fin n → Bool}, bitsToNat x = bitsToNat y → x = y
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, x, y, h => by
    have hx := bitsToNat_lt_pow (Fin.tail x)
    have hy := bitsToNat_lt_pow (Fin.tail y)
    have h0 : x 0 = y 0 := by
      rw [bitsToNat, bitsToNat] at h
      cases hx0 : x 0 <;> cases hy0 : y 0
      · rfl
      · simp [hx0, hy0] at h
        linarith
      · simp [hx0, hy0] at h
        linarith
      · rfl
    have htail : Fin.tail x = Fin.tail y := by
      apply bitsToNat_inj
      rw [bitsToNat, bitsToNat, h0] at h
      exact Nat.add_left_cancel h
    funext i
    refine Fin.cases h0 ?_ i
    intro j
    exact congrFun htail j

/-- MSB-first `bitVecLt x α` agrees with `<` on decoded naturals. -/
theorem bitsToNat_lt_iff :
    ∀ {n : ℕ} (x α : Fin n → Bool), bitVecLt x α = true ↔ bitsToNat x < bitsToNat α
  | 0, x, α => by simp
  | n + 1, x, α => by
    have hx := bitsToNat_lt_pow (Fin.tail x)
    have ha := bitsToNat_lt_pow (Fin.tail α)
    rw [bitVecLt, bitsToNat, bitsToNat]
    cases hx0 : x 0 <;> cases ha0 : α 0
    · simp [bitsToNat_lt_iff]
    · simp; omega
    · simp; omega
    · simp [bitsToNat_lt_iff]

/-- MSB-first `bitVecLe x α` agrees with `≤` on decoded naturals. -/
theorem bitsToNat_le_iff {n : ℕ} (x α : Fin n → Bool) :
    bitVecLe x α = true ↔ bitsToNat x ≤ bitsToNat α := by
  rw [bitVecLe, Bool.or_eq_true, decide_eq_true_iff, bitsToNat_lt_iff]
  constructor
  · rintro (hlt | rfl)
    · exact Nat.le_of_lt hlt
    · exact le_rfl
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (bitsToNat_inj heq)

@[simp] theorem bitVecLt_self {n : ℕ} (α : Fin n → Bool) : bitVecLt α α = false := by
  rw [← Bool.not_eq_true, bitsToNat_lt_iff]
  exact Nat.lt_irrefl _

@[simp] theorem bitVecLe_self {n : ℕ} (α : Fin n → Bool) : bitVecLe α α = true := by
  simp [bitVecLe]

/-- The step comparison function `cmpFn α β x = if bitVecLt x α then β else 0`. -/
@[expose] def cmpFn {n : ℕ} {G : Type} [AddCommGroup G]
    (α : Fin n → Bool) (β : G) (x : Fin n → Bool) : G :=
  if bitVecLt x α then β else 0

@[simp] theorem cmpFn_self {n : ℕ} {G : Type} [AddCommGroup G]
    (α : Fin n → Bool) (β : G) : cmpFn α β α = 0 := by
  simp [cmpFn]

@[simp] theorem cmpFn_zero {n : ℕ} {G : Type} [AddCommGroup G]
    (α x : Fin n → Bool) : cmpFn α (0 : G) x = 0 := by
  simp [cmpFn]

/-- One-dimensional interval function obtained by subtracting two DCF comparisons:
`intervalFn a b β x = cmpFn b β x - cmpFn a β x`. -/
@[expose] def intervalFn {n : ℕ} {G : Type} [AddCommGroup G]
    (a b : Fin n → Bool) (β : G) (x : Fin n → Bool) : G :=
  cmpFn b β x - cmpFn a β x

/-- Whenever `a ≤ b`, subtracting `cmpFn a β x` from `cmpFn b β x` evaluates to the half-open
interval indicator `if bitVecLe a x && bitVecLt x b then β else 0`. -/
theorem cmpFn_sub_cmpFn {n : ℕ} {G : Type} [AddCommGroup G] {a b : Fin n → Bool}
    (hab : bitVecLe a b = true) (β : G) (x : Fin n → Bool) :
    intervalFn a b β x = if bitVecLe a x && bitVecLt x b then β else 0 := by
  have hab' : bitsToNat a ≤ bitsToNat b := (bitsToNat_le_iff a b).mp hab
  by_cases hax : bitVecLe a x = true <;> by_cases hxb : bitVecLt x b = true
  · have hxa : bitVecLt x a = false := by
      rw [← Bool.not_eq_true, bitsToNat_lt_iff]
      have hle := (bitsToNat_le_iff a x).mp hax
      omega
    simp [intervalFn, cmpFn, hax, hxb, hxa]
  · have hxa : bitVecLt x a = false := by
      rw [← Bool.not_eq_true, bitsToNat_lt_iff]
      have hxb' : ¬bitsToNat x < bitsToNat b := mt (bitsToNat_lt_iff x b).mpr hxb
      omega
    simp [intervalFn, cmpFn, hax, hxb, hxa]
  · have hxa : bitVecLt x a = true := by
      rw [bitsToNat_lt_iff]
      have hax' : ¬bitsToNat a ≤ bitsToNat x := mt (bitsToNat_le_iff a x).mpr hax
      omega
    simp [intervalFn, cmpFn, hax, hxb, hxa]
  · have hxa : bitVecLt x a = false := by
      rw [← Bool.not_eq_true, bitsToNat_lt_iff]
      have hax' : ¬bitsToNat a ≤ bitsToNat x := mt (bitsToNat_le_iff a x).mpr hax
      have hxb' : ¬bitsToNat x < bitsToNat b := mt (bitsToNat_lt_iff x b).mpr hxb
      omega
    simp [intervalFn, cmpFn, hax, hxb, hxa]

/-- Big-endian natural-number form of `cmpFn_sub_cmpFn` on `a ≤ x < b`. -/
theorem cmpFn_sub_cmpFn_nat {n : ℕ} {G : Type} [AddCommGroup G] {a b : Fin n → Bool}
    (hab : bitsToNat a ≤ bitsToNat b) (β : G) (x : Fin n → Bool) :
    intervalFn a b β x =
      if bitsToNat a ≤ bitsToNat x ∧ bitsToNat x < bitsToNat b then β else 0 := by
  rw [cmpFn_sub_cmpFn ((bitsToNat_le_iff a b).mpr hab) β x]
  by_cases hax : bitVecLe a x = true <;> by_cases hxb : bitVecLt x b = true
  · have hax' := (bitsToNat_le_iff a x).mp hax
    have hxb' := (bitsToNat_lt_iff x b).mp hxb
    simp [hax, hxb, hax', hxb']
  · have hxb' : ¬bitsToNat x < bitsToNat b := mt (bitsToNat_lt_iff x b).mpr hxb
    simp [hax, hxb, hxb']
  · have hax' : ¬bitsToNat a ≤ bitsToNat x := mt (bitsToNat_le_iff a x).mpr hax
    simp [hax, hxb, hax']
  · have hax' : ¬bitsToNat a ≤ bitsToNat x := mt (bitsToNat_le_iff a x).mpr hax
    simp [hax, hxb, hax']

end Comparison

section AbstractDCF

/-- Abstract two-party distributed comparison function scheme on `n`-bit inputs over an
additive commutative group `G`. -/
structure TwoPartyDCF (K : Type) (n : ℕ) (G : Type) [AddCommGroup G] where
  /-- Probabilistic key generation producing `(k₀, k₁)` for threshold `α` and payload `β`. -/
  gen : (Fin n → Bool) → G → ProbComp (K × K)
  /-- Deterministic key evaluation for party `b` (`false` = party 0, `true` = party 1). -/
  eval : Bool → K → (Fin n → Bool) → G

namespace TwoPartyDCF

variable {K : Type} {n : ℕ} {G : Type} [AddCommGroup G]

/-- Full-domain correctness: every supported key pair `(k₀, k₁)` from `gen α β` reconstructs
`cmpFn α β x` additively on every input `x : Fin n → Bool`. -/
@[expose] def Correct (d : TwoPartyDCF K n G) : Prop :=
  ∀ α β k₀ k₁, (k₀, k₁) ∈ (ProbComp.eval (d.gen α β)).support →
    ∀ x, d.eval false k₀ x + d.eval true k₁ x = cmpFn α β x

/-- Party `p`'s additive share of `intervalFn a b β` computed from keys `ka` (for `a`) and `kb`
(for `b`). -/
@[expose] def intervalEval (d : TwoPartyDCF K n G) (p : Bool) (ka kb : K)
    (x : Fin n → Bool) : G :=
  d.eval p kb x - d.eval p ka x

/-- Subtracting party shares of two DCF key pairs `(ka₀, ka₁)` for `a` and `(kb₀, kb₁)` for `b`
reconstructs `intervalFn a b β x`. -/
theorem intervalEval_add_eq (d : TwoPartyDCF K n G) (hc : d.Correct) {a b : Fin n → Bool} {β : G}
    {ka₀ ka₁ kb₀ kb₁ : K}
    (ha : (ka₀, ka₁) ∈ (ProbComp.eval (d.gen a β)).support)
    (hb : (kb₀, kb₁) ∈ (ProbComp.eval (d.gen b β)).support)
    (x : Fin n → Bool) :
    d.intervalEval false ka₀ kb₀ x + d.intervalEval true ka₁ kb₁ x = intervalFn a b β x := by
  have ha' := hc a β ka₀ ka₁ ha x
  have hb' := hc b β kb₀ kb₁ hb x
  rw [intervalEval, intervalEval, intervalFn, ← hb', ← ha']
  abel

end TwoPartyDCF

end AbstractDCF

section TableDCF

/-- Information-theoretic full-domain table DCF: `gen` samples `k₀` uniformly over the full
truth-table space `(Fin n → Bool) → G` and sets `k₁ := cmpFn α β - k₀`. -/
@[expose] noncomputable def tableDCF {n : ℕ} {G : Type} [AddCommGroup G]
    [Fintype G] [Nonempty G] :
    TwoPartyDCF ((Fin n → Bool) → G) n G where
  gen α β := do
    let k₀ ← ProbComp.uniform ((Fin n → Bool) → G)
    pure (k₀, fun x => cmpFn α β x - k₀ x)
  eval _ k x := k x

/-- `tableDCF` is perfectly correct on all inputs `x : Fin n → Bool`. -/
theorem tableDCF_correct {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G] :
    (tableDCF (n := n) (G := G)).Correct := by
  intro α β k₀ k₁ hsupp x
  simp only [tableDCF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
  obtain ⟨k, _, hk⟩ := hsupp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
  exact add_sub_cancel _ _

/-- Party `false`'s key generated by `tableDCF` is uniformly distributed. -/
theorem tableDCF_fst_eval {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G]
    (α : Fin n → Bool) (β : G) :
    (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α β)).map Prod.fst =
      PMF.uniformOfFintype ((Fin n → Bool) → G) := by
  simp only [tableDCF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [_root_.PMF.map_bind]
  simp only [PMF.pure_map, _root_.PMF.bind_pure]

/-- Party `true`'s key generated by `tableDCF` is uniformly distributed. -/
theorem tableDCF_snd_eval {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G]
    (α : Fin n → Bool) (β : G) :
    (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α β)).map Prod.snd =
      PMF.uniformOfFintype ((Fin n → Bool) → G) := by
  simp only [tableDCF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [_root_.PMF.map_bind]
  simp only [PMF.pure_map]
  let e : ((Fin n → Bool) → G) ≃ ((Fin n → Bool) → G) :=
    Equiv.piCongrRight fun x => Equiv.subLeft (cmpFn α β x)
  change PMF.map e (PMF.uniformOfFintype ((Fin n → Bool) → G)) = _
  exact uniformOfFintype_map_equiv e

/-- Single-key view distribution of `tableDCF` for party `b` (`false` = 0, `true` = 1) has exact
zero distinguishing advantage across any pair of inputs `(α₁, β₁)` and `(α₂, β₂)`. -/
theorem tableDCF_distAdvantage_eq_zero {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    [Nonempty G] (b : Bool) (α₁ α₂ : Fin n → Bool) (β₁ β₂ : G)
    (D : ((Fin n → Bool) → G) → Experiment) :
    distAdvantage
      (do let p ← (tableDCF (n := n) (G := G)).gen α₁ β₁; pure (if b then p.snd else p.fst))
      (do let p ← (tableDCF (n := n) (G := G)).gen α₂ β₂; pure (if b then p.snd else p.fst))
      D = 0 := by
  apply distAdvantage_eq_zero_of_eval_eq
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  cases b
  · change PMF.map Prod.fst (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α₁ β₁)) =
      PMF.map Prod.fst (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α₂ β₂))
    rw [tableDCF_fst_eval, tableDCF_fst_eval]
  · change PMF.map Prod.snd (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α₁ β₁)) =
      PMF.map Prod.snd (ProbComp.eval ((tableDCF (n := n) (G := G)).gen α₂ β₂))
    rw [tableDCF_snd_eval, tableDCF_snd_eval]

end TableDCF

section TreeDCF

/-- One level's correction word in the BGI19/21 GGM-tree DCF construction:
a shared seed mask `seedCW`, an additive output mask `valCW`, and left/right child control-bit
corrections `ctrlL` and `ctrlR`. -/
@[ext] structure DCFCW (κ : ℕ) (G : Type) where
  /-- Correction mask for the off-path child seed. -/
  seedCW : BitString κ
  /-- Correction mask for the accumulated output share. -/
  valCW : G
  /-- Left child control-bit correction. -/
  ctrlL : Bool
  /-- Right child control-bit correction. -/
  ctrlR : Bool
  deriving DecidableEq

instance (κ : ℕ) (G : Type) [Fintype G] : Fintype (DCFCW κ G) :=
  Fintype.ofEquiv (BitString κ × G × Bool × Bool)
    { toFun
        | (seedCW, valCW, ctrlL, ctrlR) => ⟨seedCW, valCW, ctrlL, ctrlR⟩
      invFun cw := (cw.seedCW, cw.valCW, cw.ctrlL, cw.ctrlR)
      left_inv t := by rcases t with ⟨_, _, _, _⟩; rfl
      right_inv cw := by cases cw; rfl }

instance (κ : ℕ) (G : Type) [Zero G] : Nonempty (DCFCW κ G) :=
  ⟨⟨0, 0, false, false⟩⟩

/-- Intermediate GGM tree node state held by one party during DCF evaluation. -/
@[ext] structure DCFNode (κ : ℕ) where
  /-- Current PRG seed at this tree node. -/
  seed : BitString κ
  /-- Current control bit determining whether this party applies correction words. -/
  ctrl : Bool
  deriving DecidableEq

/-- Key given to one party in the BGI19/21 GGM-tree DCF for `n`-bit inputs. -/
@[ext] structure DCFTreeKey (κ n : ℕ) (G : Type) where
  /-- Initial `κ`-bit seed at the root of the GGM tree. -/
  initSeed : BitString κ
  /-- Correction words for each of the `n` tree levels (level `0` corresponds to MSB `x 0`). -/
  cws : Fin n → DCFCW κ G
  /-- Leaf additive output correction word. -/
  cwOut : G
  deriving DecidableEq

/-- Equivalence between `DCFTreeKey κ n G` and its product representation. -/
private def dcfTreeKeyEquivProd (κ n : ℕ) (G : Type) :
    DCFTreeKey κ n G ≃ BitString κ × (Fin n → DCFCW κ G) × G where
  toFun k := (k.initSeed, k.cws, k.cwOut)
  invFun
    | (initSeed, cws, cwOut) => ⟨initSeed, cws, cwOut⟩
  left_inv k := by cases k; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

instance (κ n : ℕ) (G : Type) [Fintype G] : Fintype (DCFTreeKey κ n G) :=
  Fintype.ofEquiv (BitString κ × (Fin n → DCFCW κ G) × G)
    { toFun
        | (initSeed, cws, cwOut) => ⟨initSeed, cws, cwOut⟩
      invFun k := (k.initSeed, k.cws, k.cwOut)
      left_inv t := by rcases t with ⟨_, _, _⟩; rfl
      right_inv k := by cases k; rfl }

instance (κ n : ℕ) (G : Type) [Zero G] : Nonempty (DCFTreeKey κ n G) :=
  ⟨⟨0, fun _ => ⟨0, 0, false, false⟩, 0⟩⟩

/-- Party sign factor: `+g` for party `false` (party 0), `-g` for party `true` (party 1). -/
@[expose] def signVal {G : Type} [AddCommGroup G] (b : Bool) (g : G) : G :=
  if b then -g else g

@[simp] theorem signVal_false {G : Type} [AddCommGroup G] (g : G) :
    signVal false g = g := rfl

@[simp] theorem signVal_true {G : Type} [AddCommGroup G] (g : G) :
    signVal true g = -g := rfl

@[simp] theorem signVal_self {G : Type} [AddCommGroup G] (b : Bool) (g : G) :
    signVal b (signVal b g) = g := by
  cases b <;> simp [signVal]

/-- Advance one tree node and output share increment given a precomputed PRG child pair `out`,
current control bit `ctrl`, party indicator `b`, correction word `cw`, and branch bit `dir`. -/
@[expose] def dcfStepOut {κ : ℕ} {G : Type} [AddCommGroup G] (b : Bool)
    (out : (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (ctrl : Bool) (cw : DCFCW κ G) (dir : Bool) : DCFNode κ × G :=
  let (l, r) := out
  let (sRaw, vRaw, tRaw) := if dir then r else l
  let cwCtrl := if dir then cw.ctrlR else cw.ctrlL
  let nextNode : DCFNode κ :=
    { seed := if ctrl then sRaw + cw.seedCW else sRaw
      ctrl := xor tRaw (ctrl && cwCtrl) }
  let delta := signVal b (vRaw + if ctrl then cw.valCW else 0)
  (nextNode, delta)

/-- Single-level DCF tree transition using PRG `prg`. -/
@[expose] def dcfStep {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (b : Bool) (st : DCFNode κ) (cw : DCFCW κ G) (dir : Bool) : DCFNode κ × G :=
  dcfStepOut b (prg st.seed) st.ctrl cw dir

/-- Leaf share computed after traversing all `n` tree levels from node `st` and running accumulator
`acc`, using leaf converter `convert : BitString κ → G` and leaf correction word `cwOut`. -/
@[expose] def dcfLeafShare {κ : ℕ} {G : Type} [AddCommGroup G]
    (convert : BitString κ → G) (b : Bool) (st : DCFNode κ) (acc cwOut : G) : G :=
  acc + signVal b (convert st.seed + if st.ctrl then cwOut else 0)

/-- Full tail evaluator starting from `(st, acc)` across `m` remaining levels `(cws, cwOut)`
on remaining input suffix `x : Fin m → Bool`. -/
@[expose] def dcfEvalTail {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    {m : ℕ} → DCFNode κ → G → (Fin m → DCFCW κ G) → G → (Fin m → Bool) → G
  | 0, st, acc, _, cwOut, _ => dcfLeafShare convert b st acc cwOut
  | _ + 1, st, acc, cws, cwOut, x =>
    let (st', delta) := dcfStep prg b st (cws 0) (x 0)
    dcfEvalTail prg convert b st' (acc + delta) (Fin.tail cws) cwOut (Fin.tail x)

/-- Evaluate a `DCFTreeKey` for party `b` (`false` = party 0, `true` = party 1) at `x`. -/
@[expose] def dcfEval {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (k : DCFTreeKey κ n G) (x : Fin n → Bool) : G :=
  dcfEvalTail prg convert b ⟨k.initSeed, b⟩ 0 k.cws k.cwOut x

/-- Compute a level correction word from both parties' PRG child pairs `out₀`, `out₁`, party 1's
current control bit `t₁`, current running sum `accSum`, kept target bit `keep`, and payload `β`. -/
@[expose] def dcfCWFromPairs {κ : ℕ} {G : Type} [AddCommGroup G]
    (out₀ out₁ : (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (t₁ : Bool) (accSum : G) (keep : Bool) (β : G) : DCFCW κ G :=
  let (l₀, r₀) := out₀
  let (l₁, r₁) := out₁
  let (s₀L, v₀L, t₀L) := l₀
  let (s₀R, v₀R, t₀R) := r₀
  let (s₁L, v₁L, t₁L) := l₁
  let (s₁R, v₁R, t₁R) := r₁
  let s₀Lose := if keep then s₀L else s₀R
  let s₁Lose := if keep then s₁L else s₁R
  let v₀Lose := if keep then v₀L else v₀R
  let v₁Lose := if keep then v₁L else v₁R
  let target := if keep then β else 0
  { seedCW := s₀Lose + s₁Lose
    valCW := signVal t₁ (target - accSum - (v₀Lose - v₁Lose))
    ctrlL := xor t₀L (xor t₁L (!keep))
    ctrlR := xor t₀R (xor t₁R keep) }

/-- Compute the level correction word from both parties' node states `st₀, st₁`. -/
@[expose] def dcfGenCW {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (st₀ st₁ : DCFNode κ) (accSum : G) (keep : Bool) (β : G) : DCFCW κ G :=
  dcfCWFromPairs (prg st₀.seed) (prg st₁.seed) st₁.ctrl accSum keep β

/-- Compute the leaf output correction word from `(st₀, st₁)` and running sum `accSum`. -/
@[expose] def dcfCWOut {κ : ℕ} {G : Type} [AddCommGroup G]
    (convert : BitString κ → G) (st₀ st₁ : DCFNode κ) (accSum : G) : G :=
  signVal st₁.ctrl (-(accSum + (convert st₀.seed - convert st₁.seed)))

/-- Deterministically generate `(cws, cwOut)` across `m` levels from states `(st₀, st₁)` and
accumulated sum `accSum` along threshold suffix `α : Fin m → Bool`. -/
@[expose] def dcfGenTail {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) :
    {m : ℕ} → DCFNode κ → DCFNode κ → G → (Fin m → Bool) → G → (Fin m → DCFCW κ G) × G
  | 0, st₀, st₁, accSum, _, _ => (Fin.elim0, dcfCWOut convert st₀ st₁ accSum)
  | _ + 1, st₀, st₁, accSum, α, β =>
    let cw := dcfGenCW prg st₀ st₁ accSum (α 0) β
    let (st₀', delta₀) := dcfStep prg false st₀ cw (α 0)
    let (st₁', delta₁) := dcfStep prg true st₁ cw (α 0)
    let (cws, cwOut) :=
      dcfGenTail prg convert st₀' st₁' (accSum + (delta₀ + delta₁)) (Fin.tail α) β
    (Fin.cons cw cws, cwOut)

/-- Deterministic key-pair generator for `treeDCF` given explicit initial root seeds `(s₀, s₁)`. -/
@[expose] def treeDCFGenOfSeeds {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : G) :
    DCFTreeKey κ n G × DCFTreeKey κ n G :=
  let (cws, cwOut) := dcfGenTail prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ 0 α β
  (⟨s₀, cws, cwOut⟩, ⟨s₁, cws, cwOut⟩)

/-- BGI19/21 GGM-tree two-party DCF parameterized by PRG `prg` and leaf converter `convert`. -/
@[expose] noncomputable def treeDCF {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) :
    TwoPartyDCF (DCFTreeKey κ n G) n G where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString κ)
    let s₁ ← ProbComp.uniform (BitString κ)
    pure (treeDCFGenOfSeeds prg convert s₀ s₁ α β)
  eval := dcfEval prg convert

section Correctness

private theorem xor_cancel_mid (a b : Bool) : xor a (xor b a) = b := by
  cases a <;> cases b <;> rfl

private theorem xor_cancel_left' (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem bit_cancel_mid {κ : ℕ} (x y : BitString κ) : x + (y + x) = y := by
  rw [add_comm y x, BitString.add_cancel_left]

private theorem bit_cancel_mid_left {κ : ℕ} (x y : BitString κ) : x + y + x = y := by
  rw [add_comm x y, BitString.add_cancel_right]

/-- Whenever both parties reach equal node states `st₀ = st₁`, all subsequent steps and leaf terms
cancel so the tail outputs sum to `acc₀ + acc₁`. -/
theorem dcfEvalTail_eq_of_eq {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) :
    ∀ {m : ℕ} {st : DCFNode κ} (acc₀ acc₁ : G) (cws : Fin m → DCFCW κ G) (cwOut : G)
      (x : Fin m → Bool),
      dcfEvalTail prg convert false st acc₀ cws cwOut x +
        dcfEvalTail prg convert true st acc₁ cws cwOut x = acc₀ + acc₁
  | 0, st, acc₀, acc₁, _, cwOut, _ => by
    simp only [dcfEvalTail, dcfLeafShare, signVal_false, signVal_true]
    abel
  | _ + 1, st, acc₀, acc₁, cws, cwOut, x => by
    have hstep :
        (dcfStep prg false st (cws 0) (x 0)).fst = (dcfStep prg true st (cws 0) (x 0)).fst ∧
        (dcfStep prg false st (cws 0) (x 0)).snd +
          (dcfStep prg true st (cws 0) (x 0)).snd = 0 := by
      simp [dcfStep, dcfStepOut, signVal]
    rcases hstep with ⟨hst, hdelta⟩
    rw [dcfEvalTail, dcfEvalTail]
    dsimp only
    rw [← hst, dcfEvalTail_eq_of_eq prg convert]
    rw [show acc₀ + (dcfStep prg false st (cws 0) (x 0)).snd +
        (acc₁ + (dcfStep prg true st (cws 0) (x 0)).snd) =
      (acc₀ + acc₁) + ((dcfStep prg false st (cws 0) (x 0)).snd +
        (dcfStep prg true st (cws 0) (x 0)).snd) by abel, hdelta, add_zero]

/-- Single-level on-path and off-path invariant for `dcfGenCW`:
when `st₁.ctrl = !st₀.ctrl`, stepping along `dir = keep` preserves `st₁'.ctrl = !st₀'.ctrl`,
whereas stepping along `dir ≠ keep` equalizes `st₀' = st₁'` and sets
`acc₀' + acc₁' = if keep then β else 0`. -/
theorem treeDCF_step_invariant {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    {st₀ st₁ : DCFNode κ} (hctrl : st₁.ctrl = !st₀.ctrl) (acc₀ acc₁ : G)
    (keep dir : Bool) (β : G) :
    let cw := dcfGenCW prg st₀ st₁ (acc₀ + acc₁) keep β
    let (st₀', d₀) := dcfStep prg false st₀ cw dir
    let (st₁', d₁) := dcfStep prg true st₁ cw dir
    (dir = keep → st₁'.ctrl = !st₀'.ctrl) ∧
      (dir ≠ keep → st₀' = st₁' ∧ (acc₀ + d₀) + (acc₁ + d₁) = if keep then β else 0) := by
  rcases st₀ with ⟨s₀, t₀⟩
  rcases st₁ with ⟨s₁, t₁⟩
  dsimp only at hctrl
  subst hctrl
  cases t₀ <;> cases keep <;> cases dir <;>
    simp only [dcfGenCW, dcfCWFromPairs, dcfStep, dcfStepOut, signVal,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.xor_false]
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    cases (prg s₀).fst.snd.snd <;> cases (prg s₁).fst.snd.snd <;> rfl
  · refine ⟨fun h => (by cases h), fun _ => ⟨?_, by abel⟩⟩
    exact DCFNode.ext (bit_cancel_mid _ _).symm (xor_cancel_mid _ _).symm
  · refine ⟨fun h => (by cases h), fun _ => ⟨?_, by abel⟩⟩
    exact DCFNode.ext (bit_cancel_mid _ _).symm (xor_cancel_mid _ _).symm
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    cases (prg s₀).snd.snd.snd <;> cases (prg s₁).snd.snd.snd <;> rfl
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    cases (prg s₀).fst.snd.snd <;> cases (prg s₁).fst.snd.snd <;> rfl
  · refine ⟨fun h => (by cases h), fun _ => ⟨?_, by abel⟩⟩
    exact DCFNode.ext (BitString.add_cancel_left _ _) (xor_cancel_left' _ _)
  · refine ⟨fun h => (by cases h), fun _ => ⟨?_, by abel⟩⟩
    exact DCFNode.ext (BitString.add_cancel_left _ _) (xor_cancel_left' _ _)
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    cases (prg s₀).snd.snd.snd <;> cases (prg s₁).snd.snd.snd <;> rfl

/-- Level-by-level tail invariant for `treeDCF`: starting from any node pair `(st₀, st₁)` with
opposite control bits `st₁.ctrl = !st₀.ctrl` and any partial accumulators `(acc₀, acc₁)`,
evaluating the keys returned by `dcfGenTail` on `x` sums to `cmpFn α β x`. -/
theorem treeDCF_invariant {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) :
    ∀ {m : ℕ} {st₀ st₁ : DCFNode κ}, st₁.ctrl = !st₀.ctrl → ∀ (acc₀ acc₁ : G)
      (α x : Fin m → Bool) (β : G),
      let (cws, cwOut) := dcfGenTail prg convert st₀ st₁ (acc₀ + acc₁) α β
      dcfEvalTail prg convert false st₀ acc₀ cws cwOut x +
        dcfEvalTail prg convert true st₁ acc₁ cws cwOut x = cmpFn α β x
  | 0, st₀, st₁, hctrl, acc₀, acc₁, α, x, β => by
    simp only [dcfGenTail, dcfEvalTail, dcfLeafShare, dcfCWOut, signVal_false, signVal_true,
      cmpFn, bitVecLt_zero, Bool.false_eq_true, ↓reduceIte]
    rcases st₀ with ⟨s₀, t₀⟩
    rcases st₁ with ⟨s₁, t₁⟩
    dsimp only at hctrl
    subst hctrl
    cases t₀ <;> simp [signVal] <;> abel
  | m + 1, st₀, st₁, hctrl, acc₀, acc₁, α, x, β => by
    dsimp only [dcfGenTail, dcfEvalTail]
    set cw := dcfGenCW prg st₀ st₁ (acc₀ + acc₁) (α 0) β
    rcases h0 : dcfStep prg false st₀ cw (α 0) with ⟨st₀', d₀⟩
    rcases h1 : dcfStep prg true st₁ cw (α 0) with ⟨st₁', d₁⟩
    rcases htail : dcfGenTail prg convert st₀' st₁'
        (acc₀ + acc₁ + (d₀ + d₁)) (Fin.tail α) β with ⟨cws, cwOut⟩
    dsimp only
    rw [Fin.cons_zero, Fin.tail_cons]
    by_cases hx : x 0 = α 0
    · have heval0 : dcfStep prg false st₀ cw (x 0) = (st₀', d₀) := by rw [hx, h0]
      have heval1 : dcfStep prg true st₁ cw (x 0) = (st₁', d₁) := by rw [hx, h1]
      rw [heval0, heval1]
      dsimp only
      have hctrl' : st₁'.ctrl = !st₀'.ctrl := by
        have hstep : (dcfStep prg true st₁ cw (α 0)).fst.ctrl =
            !(dcfStep prg false st₀ cw (α 0)).fst.ctrl :=
          (treeDCF_step_invariant prg hctrl acc₀ acc₁ (α 0) (α 0) β).left rfl
        rw [h0, h1] at hstep
        exact hstep
      have ih := treeDCF_invariant prg convert (m := m) hctrl'
        (acc₀ + d₀) (acc₁ + d₁) (Fin.tail α) (Fin.tail x) β
      have hacc : (acc₀ + d₀) + (acc₁ + d₁) = acc₀ + acc₁ + (d₀ + d₁) := by abel
      rw [hacc, htail] at ih
      dsimp only at ih
      rw [ih]
      simp [cmpFn, bitVecLt, hx]
    · have hinv : (dcfStep prg false st₀ cw (x 0)).fst = (dcfStep prg true st₁ cw (x 0)).fst ∧
          (acc₀ + (dcfStep prg false st₀ cw (x 0)).snd) +
            (acc₁ + (dcfStep prg true st₁ cw (x 0)).snd) = if α 0 then β else 0 :=
        (treeDCF_step_invariant prg hctrl acc₀ acc₁ (α 0) (x 0) β).right hx
      rcases h0x : dcfStep prg false st₀ cw (x 0) with ⟨stx₀, dx₀⟩
      rcases h1x : dcfStep prg true st₁ cw (x 0) with ⟨stx₁, dx₁⟩
      rw [h0x, h1x] at hinv
      dsimp only at hinv ⊢
      rcases hinv with ⟨hst, hsum⟩
      rw [← hst, dcfEvalTail_eq_of_eq prg convert, hsum]
      simp [cmpFn, bitVecLt, hx]

/-- `treeDCFGenOfSeeds` is exact on every input `x : Fin n → Bool` for arbitrary root seeds
`(s₀, s₁)`. -/
theorem treeDCF_correct_of_seeds {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : G) :
    let (k₀, k₁) := treeDCFGenOfSeeds prg convert s₀ s₁ α β
    (treeDCF prg convert).eval false k₀ x + (treeDCF prg convert).eval true k₁ x = cmpFn α β x := by
  dsimp only [treeDCFGenOfSeeds, treeDCF, dcfEval]
  have hinv := treeDCF_invariant prg convert (m := n)
    (st₀ := ⟨s₀, false⟩) (st₁ := ⟨s₁, true⟩) rfl 0 0 α x β
  simpa using hinv

/-- Full-domain correctness of `treeDCF`: every supported key pair reconstructs `cmpFn α β x`
on every input `x : Fin n → Bool`. -/
theorem treeDCF_correct {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) :
    (treeDCF (n := n) prg convert).Correct := by
  intro α β k₀ k₁ hsupp x
  simp only [treeDCF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
  obtain ⟨s₀, _, s₁, _, hk⟩ := hsupp
  have hgen := treeDCF_correct_of_seeds prg convert s₀ s₁ α x β
  rcases hpair : treeDCFGenOfSeeds prg convert s₀ s₁ α β with ⟨a, b⟩
  rw [hpair] at hk hgen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk.symm
  exact hgen

/-- Two independent `treeDCF` instances (`a` and `b`) subtract additively to `intervalFn a b β`
for any root seed pairs `(sa₀, sa₁)` and `(sb₀, sb₁)`. -/
theorem treeDCF_intervalEval_eq_of_seeds {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (sa₀ sa₁ sb₀ sb₁ : BitString κ)
    (a b x : Fin n → Bool) (β : G) :
    let (ka₀, ka₁) := treeDCFGenOfSeeds prg convert sa₀ sa₁ a β
    let (kb₀, kb₁) := treeDCFGenOfSeeds prg convert sb₀ sb₁ b β
    (treeDCF prg convert).intervalEval false ka₀ kb₀ x +
      (treeDCF prg convert).intervalEval true ka₁ kb₁ x = intervalFn a b β x := by
  have ha := treeDCF_correct_of_seeds prg convert sa₀ sa₁ a x β
  have hb := treeDCF_correct_of_seeds prg convert sb₀ sb₁ b x β
  rcases ha' : treeDCFGenOfSeeds prg convert sa₀ sa₁ a β with ⟨ka₀, ka₁⟩
  rcases hb' : treeDCFGenOfSeeds prg convert sb₀ sb₁ b β with ⟨kb₀, kb₁⟩
  rw [ha'] at ha
  rw [hb'] at hb
  dsimp only at ha hb ⊢
  rw [TwoPartyDCF.intervalEval, TwoPartyDCF.intervalEval, intervalFn, ← hb, ← ha]
  abel

end Correctness

section Privacy

/-- PRG generator wrapper matching `PRG.Generator`. -/
@[expose] def treeDCFPRG {κ : ℕ} {G : Type}
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool)) :
    PRG.Generator (BitString κ) ((BitString κ × G × Bool) × (BitString κ × G × Bool)) :=
  ⟨prg⟩

/-- Party-`b` key view distribution generated by `(treeDCF prg convert).gen α β`. -/
noncomputable def treeDCFKeyProg {κ n : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G) :
    ProbComp (DCFTreeKey κ n G) := do
  let p ← (treeDCF prg convert).gen α β
  pure (if b then p.snd else p.fst)

/-- Simulator program for a single party's key in `treeDCF`: samples a uniform `DCFTreeKey`. -/
noncomputable def treeDCFSimKey {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] :
    ProbComp (DCFTreeKey κ n G) :=
  ProbComp.uniform (DCFTreeKey κ n G)

@[simp] theorem eval_treeDCFSimKey {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] :
    ProbComp.eval (treeDCFSimKey (κ := κ) (n := n) (G := G)) =
      PMF.uniformOfFintype (DCFTreeKey κ n G) :=
  ProbComp.eval_uniform _

/-- Single-level step computed from party `b`'s state `stB` and the other party's PRG child
pair `outOther`. Returns `(cw, sOther', accSum')`. -/
private def dcfStepFromOut {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (b : Bool) (stB : DCFNode κ)
    (outOther : (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (accSum : G) (keep : Bool) (β : G) : DCFCW κ G × BitString κ × G :=
  let outB := prg stB.seed
  let out₀ := if b then outOther else outB
  let out₁ := if b then outB else outOther
  let t₁ := if b then stB.ctrl else !stB.ctrl
  let cw := dcfCWFromPairs out₀ out₁ t₁ accSum keep β
  let (_, dB) := dcfStepOut b outB stB.ctrl cw keep
  let (stOther', dOther) := dcfStepOut (!b) outOther (!stB.ctrl) cw keep
  (cw, stOther'.seed, accSum + (if b then dOther + dB else dB + dOther))

/-- Inverse map of `dcfStepFromOut` witnessing bijectivity on uniform `outOther`. -/
private def dcfStepFromOutInv {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (b : Bool) (stB : DCFNode κ) (accSum : G) (keep : Bool) (β : G)
    (res : DCFCW κ G × BitString κ × G) :
    (BitString κ × G × Bool) × (BitString κ × G × Bool) :=
  let (cw, sOther', accSum') := res
  let ((sBL, vBL, tBL), (sBR, vBR, tBR)) := prg stB.seed
  let tOther := !stB.ctrl
  let t₁ := if b then stB.ctrl else !stB.ctrl
  let sBLose := if keep then sBL else sBR
  let vBLose := if keep then vBL else vBR
  let vBKeep := if keep then vBR else vBL
  let target := if keep then β else 0
  let zL := xor cw.ctrlL (xor tBL (!keep))
  let zR := xor cw.ctrlR (xor tBR keep)
  let uLose := cw.seedCW + sBLose
  let uKeep := if tOther then sOther' + cw.seedCW else sOther'
  let wLose :=
    if b then target - accSum + vBLose - signVal t₁ cw.valCW
    else signVal t₁ cw.valCW - target + accSum + vBLose
  let wKeep :=
    if b then accSum' - accSum - (if tOther then cw.valCW else 0) +
      (vBKeep + if stB.ctrl then cw.valCW else 0)
    else accSum + (vBKeep + if stB.ctrl then cw.valCW else 0) -
      (if tOther then cw.valCW else 0) - accSum'
  if keep then ((uLose, wLose, zL), (uKeep, wKeep, zR))
  else ((uKeep, wKeep, zL), (uLose, wLose, zR))

private def dcfHopEquiv {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (b : Bool) (stB : DCFNode κ) (accSum : G) (keep : Bool) (β : G) :
    ((BitString κ × G × Bool) × (BitString κ × G × Bool)) ≃ DCFCW κ G × BitString κ × G where
  toFun outOther := dcfStepFromOut prg b stB outOther accSum keep β
  invFun res := dcfStepFromOutInv prg b stB accSum keep β res
  left_inv outOther := by
    rcases outOther with ⟨⟨uL, wL, zL⟩, ⟨uR, wR, zR⟩⟩
    rcases hprg : prg stB.seed with ⟨⟨sBL, vBL, tBL⟩, ⟨sBR, vBR, tBR⟩⟩
    cases b <;> cases hctrl : stB.ctrl <;> cases keep <;>
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [dcfStepFromOut, dcfStepFromOutInv, dcfCWFromPairs, dcfStepOut, signVal,
        hprg, hctrl, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        bit_cancel_mid_left, BitString.add_cancel_right] <;>
      first | abel | (cases tBL <;> cases tBR <;> cases zL <;> cases zR <;> rfl)
  right_inv res := by
    rcases res with ⟨⟨seedCW, valCW, ctrlL, ctrlR⟩, sOther', accSum'⟩
    rcases hprg : prg stB.seed with ⟨⟨sBL, vBL, tBL⟩, ⟨sBR, vBR, tBR⟩⟩
    cases b <;> cases hctrl : stB.ctrl <;> cases keep <;>
      refine Prod.ext (DCFCW.ext ?_ ?_ ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [dcfStepFromOut, dcfStepFromOutInv, dcfCWFromPairs, dcfStepOut, signVal,
        hprg, hctrl, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        bit_cancel_mid, BitString.add_cancel_right] <;>
      first | abel | (cases tBL <;> cases tBR <;> cases ctrlL <;> cases ctrlR <;> rfl)

/-- Party-`b` deterministic tail generation starting from `(stB, sOther, accSum)`. -/
private def dcfGenTailParty {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    {m : ℕ} → DCFNode κ → BitString κ → G → (Fin m → Bool) → G → (Fin m → DCFCW κ G) × G
  | 0, stB, sOther, accSum, _, _ =>
    let st₀ := if b then ⟨sOther, !stB.ctrl⟩ else stB
    let st₁ := if b then stB else ⟨sOther, !stB.ctrl⟩
    (Fin.elim0, dcfCWOut convert st₀ st₁ accSum)
  | _ + 1, stB, sOther, accSum, α, β =>
    let (cw, sOther', accSum') := dcfStepFromOut prg b stB (prg sOther) accSum (α 0) β
    let stB' := (dcfStep prg b stB cw (α 0)).fst
    let (cws, cwOut) := dcfGenTailParty prg convert b stB' sOther' accSum' (Fin.tail α) β
    (Fin.cons cw cws, cwOut)

private theorem dcfGenTailParty_eq_dcfGenTail {κ : ℕ} {G : Type} [AddCommGroup G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ∀ {m : ℕ} (stB : DCFNode κ) (sOther : BitString κ) (accSum : G)
      (α : Fin m → Bool) (β : G),
      dcfGenTailParty prg convert b stB sOther accSum α β =
        dcfGenTail prg convert
          (if b then ⟨sOther, !stB.ctrl⟩ else stB)
          (if b then stB else ⟨sOther, !stB.ctrl⟩)
          accSum α β
  | 0, _, _, _, _, _ => rfl
  | m + 1, stB, sOther, accSum, α, β => by
    cases b
    · dsimp only [dcfGenTailParty, dcfGenTail, Bool.false_eq_true, ↓reduceIte]
      set cw := dcfGenCW prg stB ⟨sOther, !stB.ctrl⟩ accSum (α 0) β
      have hcw : (dcfStepFromOut prg false stB (prg sOther) accSum (α 0) β).fst = cw := rfl
      have hinv := (treeDCF_step_invariant prg (st₀ := stB) (st₁ := ⟨sOther, !stB.ctrl⟩)
        rfl accSum 0 (α 0) (α 0) β).left rfl
      rw [add_zero] at hinv
      have hother_node :
          (⟨(dcfStepFromOut prg false stB (prg sOther) accSum (α 0) β).snd.fst,
              !(dcfStep prg false stB cw (α 0)).fst.ctrl⟩ : DCFNode κ) =
            (dcfStep prg true ⟨sOther, !stB.ctrl⟩ cw (α 0)).fst := by
        refine DCFNode.ext rfl hinv.symm
      have hacc :
          (dcfStepFromOut prg false stB (prg sOther) accSum (α 0) β).snd.snd =
            accSum + ((dcfStep prg false stB cw (α 0)).snd +
              (dcfStep prg true ⟨sOther, !stB.ctrl⟩ cw (α 0)).snd) := by
        dsimp [dcfStepFromOut, dcfStep, cw]; abel
      change (Fin.cons (α := fun _ => DCFCW κ G)
          (dcfStepFromOut prg false stB (prg sOther) accSum (α 0) β).fst _, _) = _
      rw [hcw, dcfGenTailParty_eq_dcfGenTail prg convert false (m := m)]
      simp only [Bool.false_eq_true, ↓reduceIte, hother_node, hacc]
      rfl
    · dsimp only [dcfGenTailParty, dcfGenTail, ↓reduceIte]
      set cw := dcfGenCW prg ⟨sOther, !stB.ctrl⟩ stB accSum (α 0) β
      have hcw : (dcfStepFromOut prg true stB (prg sOther) accSum (α 0) β).fst = cw := rfl
      have hctrl : stB.ctrl = !(!stB.ctrl) := (Bool.not_not stB.ctrl).symm
      have hinv : (dcfStep prg true stB cw (α 0)).fst.ctrl =
          !(dcfStep prg false ⟨sOther, !stB.ctrl⟩ cw (α 0)).fst.ctrl :=
        (treeDCF_step_invariant prg (st₀ := ⟨sOther, !stB.ctrl⟩) (st₁ := stB)
          hctrl accSum 0 (α 0) (α 0) β).left rfl
      have hother_ctrl : (!(dcfStep prg true stB cw (α 0)).fst.ctrl) =
          (dcfStep prg false ⟨sOther, !stB.ctrl⟩ cw (α 0)).fst.ctrl := by
        rw [hinv, Bool.not_not]
      have hother_node :
          (⟨(dcfStepFromOut prg true stB (prg sOther) accSum (α 0) β).snd.fst,
              !(dcfStep prg true stB cw (α 0)).fst.ctrl⟩ : DCFNode κ) =
            (dcfStep prg false ⟨sOther, !stB.ctrl⟩ cw (α 0)).fst := by
        refine DCFNode.ext rfl hother_ctrl
      have hacc :
          (dcfStepFromOut prg true stB (prg sOther) accSum (α 0) β).snd.snd =
            accSum + ((dcfStep prg false ⟨sOther, !stB.ctrl⟩ cw (α 0)).snd +
              (dcfStep prg true stB cw (α 0)).snd) := by
        dsimp [dcfStepFromOut, dcfStep, cw]; abel
      change (Fin.cons (α := fun _ => DCFCW κ G)
          (dcfStepFromOut prg true stB (prg sOther) accSum (α 0) β).fst _, _) = _
      rw [hcw, dcfGenTailParty_eq_dcfGenTail prg convert true (m := m)]
      simp only [↓reduceIte, hother_node, hacc]
      rfl

/-- Hybrid tail generator replacing the first `skip` levels with uniform `(cw, accSum')`, then
switching to real PRG generation for the remaining levels. -/
private noncomputable def dcfHybridLoop {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ℕ → {m : ℕ} → DCFNode κ → G → (Fin m → Bool) → G → ProbComp ((Fin m → DCFCW κ G) × G)
  | _, 0, stB, accSum, _, _ => do
    let sOther ← ProbComp.uniform (BitString κ)
    let st₀ := if b then ⟨sOther, !stB.ctrl⟩ else stB
    let st₁ := if b then stB else ⟨sOther, !stB.ctrl⟩
    pure (Fin.elim0, dcfCWOut convert st₀ st₁ accSum)
  | 0, _ + 1, stB, accSum, α, β => do
    let sOther ← ProbComp.uniform (BitString κ)
    pure (dcfGenTailParty prg convert b stB sOther accSum α β)
  | skip + 1, _ + 1, stB, _accSum, α, β => do
    let cw ← ProbComp.uniform (DCFCW κ G)
    let accSum' ← ProbComp.uniform G
    let (cws, cwOut) ←
      dcfHybridLoop prg convert b skip (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β
    pure (Fin.cons cw cws, cwOut)

/-- One-step reduction experiment plugging `out` into the `skip`-th level of the hybrid. -/
private noncomputable def dcfHybridStep {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ℕ → {m : ℕ} → DCFNode κ → G → (Fin m → Bool) → G →
      ((BitString κ × G × Bool) × (BitString κ × G × Bool)) → ProbComp ((Fin m → DCFCW κ G) × G)
  | _, 0, _, _, _, _, _ => pure (Fin.elim0, 0)
  | 0, _ + 1, stB, accSum, α, β, out =>
    let (cw, sOther', accSum') := dcfStepFromOut prg b stB out accSum (α 0) β
    let stB' := (dcfStep prg b stB cw (α 0)).fst
    let (cws, cwOut) := dcfGenTailParty prg convert b stB' sOther' accSum' (Fin.tail α) β
    pure (Fin.cons cw cws, cwOut)
  | skip + 1, _ + 1, stB, _accSum, α, β, out => do
    let cw ← ProbComp.uniform (DCFCW κ G)
    let accSum' ← ProbComp.uniform G
    let (cws, cwOut) ←
      dcfHybridStep prg convert b skip (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β out
    pure (Fin.cons cw cws, cwOut)

private theorem eval_dcfHybridLoop_zero_wrap {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ∀ {m : ℕ} (stB : DCFNode κ) (accSum : G) (α : Fin m → Bool) (β : G),
      ProbComp.eval (dcfHybridLoop prg convert b 0 stB accSum α β) =
        (PMF.uniformOfFintype (BitString κ)).bind fun sOther =>
          PMF.pure (dcfGenTailParty prg convert b stB sOther accSum α β)
  | 0, stB, accSum, α, β => by
    simp only [dcfHybridLoop, dcfGenTailParty, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
  | _ + 1, stB, accSum, α, β => by
    simp only [dcfHybridLoop, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

private theorem eval_dcfHybridStep_real {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ∀ (skip : ℕ) {m : ℕ}, skip < m → ∀ (stB : DCFNode κ) (accSum : G) (α : Fin m → Bool) (β : G),
      (PMF.uniformOfFintype (BitString κ)).bind (fun s =>
        ProbComp.eval (dcfHybridStep prg convert b skip stB accSum α β (prg s))) =
      ProbComp.eval (dcfHybridLoop prg convert b skip stB accSum α β)
  | 0, 0, h, _, _, _, _ => by omega
  | 0, _ + 1, _, stB, accSum, α, β => by
    simp only [dcfHybridStep, dcfHybridLoop, dcfGenTailParty, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
  | skip + 1, 0, h, _, _, _, _ => by omega
  | skip + 1, m + 1, h, stB, accSum, α, β => by
    have hlt : skip < m := by omega
    simp only [dcfHybridStep, dcfHybridLoop, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ))]
    refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ))]
    refine congrArg ((PMF.uniformOfFintype G).bind) (funext fun accSum' => ?_)
    calc (PMF.uniformOfFintype (BitString κ)).bind (fun s =>
          (ProbComp.eval (dcfHybridStep prg convert b skip
            (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β (prg s))).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)))
        = ((PMF.uniformOfFintype (BitString κ)).bind (fun s =>
            ProbComp.eval (dcfHybridStep prg convert b skip
              (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β (prg s)))).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) :=
          (PMF.bind_bind _ _ _).symm
      _ = (ProbComp.eval (dcfHybridLoop prg convert b skip
            (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β)).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) := by
          rw [eval_dcfHybridStep_real prg convert b skip hlt]

private theorem eval_dcfHybridStep_ideal {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ∀ (skip : ℕ) {m : ℕ}, skip < m → ∀ (stB : DCFNode κ) (accSum : G) (α : Fin m → Bool) (β : G),
      (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
        (fun out => ProbComp.eval (dcfHybridStep prg convert b skip stB accSum α β out)) =
      ProbComp.eval (dcfHybridLoop prg convert b (skip + 1) stB accSum α β)
  | 0, 0, h, _, _, _, _ => by omega
  | 0, _ + 1, _, stB, accSum, α, β => by
    simp only [dcfHybridStep, dcfHybridLoop, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    let e := dcfHopEquiv prg b stB accSum (α 0) β
    have hres (t : DCFCW κ G × BitString κ × G) :
        dcfStepFromOut prg b stB (e.symm t) accSum (α 0) β = t := e.apply_symm_apply t
    rw [← uniformOfFintype_map_equiv e.symm, PMF.bind_map]
    simp only [Function.comp_def, hres]
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
    rw [PMF.bind_map]
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ)) (PMF.uniformOfFintype G)]
    refine congrArg ((PMF.uniformOfFintype G).bind) (funext fun accSum' => ?_)
    rw [eval_dcfHybridLoop_zero_wrap, PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype (BitString κ)).bind) (funext fun sOther' => ?_)
    simp only [Function.comp_def, PMF.pure_bind]
  | skip + 1, 0, h, _, _, _, _ => by omega
  | skip + 1, m + 1, h, stB, accSum, α, β => by
    have hlt : skip < m := by omega
    simp only [dcfHybridStep, dcfHybridLoop, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [_root_.PMF.bind_comm
      (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool)))]
    refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
    rw [_root_.PMF.bind_comm
      (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool)))]
    refine congrArg ((PMF.uniformOfFintype G).bind) (funext fun accSum' => ?_)
    calc (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
          (fun out => (ProbComp.eval (dcfHybridStep prg convert b skip
            (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β out)).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)))
        = ((PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
            (fun out => ProbComp.eval (dcfHybridStep prg convert b skip
              (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β out))).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) :=
          (PMF.bind_bind _ _ _).symm
      _ = (ProbComp.eval (dcfHybridLoop prg convert b (skip + 1)
            (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β)).bind
            (fun r => PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) := by
          rw [eval_dcfHybridStep_ideal prg convert b skip hlt]

private theorem eval_dcfHybridLoop_full {κ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) :
    ∀ (m : ℕ) [NeZero m] (stB : DCFNode κ) (accSum : G) (α : Fin m → Bool) (β : G),
      ProbComp.eval (dcfHybridLoop prg convert b m stB accSum α β) =
        PMF.uniformOfFintype ((Fin m → DCFCW κ G) × G)
  | 0, h, _, _, _, _ => absurd rfl h.out
  | 1, _, stB, accSum, α, β => by
    simp only [dcfHybridLoop, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    have hinner (cw : DCFCW κ G) :
        (PMF.uniformOfFintype G).bind (fun accSum' =>
          (PMF.uniformOfFintype (BitString κ)).bind fun sOther =>
            PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G),
              dcfCWOut convert (if b then ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩
                else (dcfStep prg b stB cw (α 0)).fst)
                (if b then (dcfStep prg b stB cw (α 0)).fst
                  else ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩) accSum')) =
          PMF.map (fun g =>
            (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G), g))
            (PMF.uniformOfFintype G) := by
      rw [_root_.PMF.bind_comm]
      have hs (sOther : BitString κ) :
          (PMF.uniformOfFintype G).bind (fun accSum' =>
            PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G),
              dcfCWOut convert (if b then ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩
                else (dcfStep prg b stB cw (α 0)).fst)
                (if b then (dcfStep prg b stB cw (α 0)).fst
                  else ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩) accSum')) =
            PMF.map (fun g =>
              (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G), g))
              (PMF.uniformOfFintype G) := by
        set st₀' := if b then ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩
          else (dcfStep prg b stB cw (α 0)).fst
        set st₁' := if b then (dcfStep prg b stB cw (α 0)).fst
          else ⟨sOther, !(dcfStep prg b stB cw (α 0)).fst.ctrl⟩
        let eg : G ≃ G :=
          { toFun := fun a => dcfCWOut convert st₀' st₁' a
            invFun := fun g => -(signVal st₁'.ctrl g) - (convert st₀'.seed - convert st₁'.seed)
            left_inv := fun a => by
              simp only [dcfCWOut, signVal_self, neg_neg, add_sub_cancel_right]
            right_inv := fun g => by
              simp only [dcfCWOut]
              rw [show -(signVal st₁'.ctrl g) - (convert st₀'.seed - convert st₁'.seed) +
                  (convert st₀'.seed - convert st₁'.seed) = -(signVal st₁'.ctrl g) by abel,
                neg_neg, signVal_self] }
        change PMF.map (fun a =>
          (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G), eg a))
            (PMF.uniformOfFintype G) = _
        rw [show (fun a => (Fin.cons (α := fun _ => DCFCW κ G) cw
              (Fin.elim0 : Fin 0 → DCFCW κ G), eg a)) =
            (fun g => (Fin.cons (α := fun _ => DCFCW κ G) cw
              (Fin.elim0 : Fin 0 → DCFCW κ G), g)) ∘ eg from rfl,
          ← PMF.map_comp, uniformOfFintype_map_equiv]
      simp only [hs, _root_.PMF.bind_const]
    simp_rw [hinner]
    let efull : (DCFCW κ G × G) ≃ ((Fin 1 → DCFCW κ G) × G) :=
      { toFun := fun p => (Fin.cons (α := fun _ => DCFCW κ G) p.fst Fin.elim0, p.snd)
        invFun := fun q => (q.fst 0, q.snd)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun i => by fin_cases i; rfl) rfl }
    have hprod :
        (PMF.uniformOfFintype (DCFCW κ G)).bind (fun cw =>
          PMF.map (fun g =>
            (Fin.cons (α := fun _ => DCFCW κ G) cw (Fin.elim0 : Fin 0 → DCFCW κ G), g))
            (PMF.uniformOfFintype G)) =
          PMF.map efull (PMF.uniformOfFintype (DCFCW κ G × G)) := by
      rw [← PMF.uniformOfFintype_prod, _root_.PMF.map_bind]
      refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
      rw [PMF.map_comp]
      rfl
    rw [hprod]
    exact uniformOfFintype_map_equiv efull
  | m + 2, _, stB, accSum, α, β => by
    rw [dcfHybridLoop.eq_3]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hih (cw : DCFCW κ G) (accSum' : G) :
        ProbComp.eval (dcfHybridLoop prg convert b (m + 1)
          (dcfStep prg b stB cw (α 0)).fst accSum' (Fin.tail α) β) =
          PMF.uniformOfFintype ((Fin (m + 1) → DCFCW κ G) × G) :=
      eval_dcfHybridLoop_full prg convert b (m + 1) _ accSum' (Fin.tail α) β
    simp_rw [hih]
    have hdrop : (PMF.uniformOfFintype (DCFCW κ G)).bind (fun cw =>
        (PMF.uniformOfFintype G).bind fun _ =>
          (PMF.uniformOfFintype ((Fin (m + 1) → DCFCW κ G) × G)).bind fun r =>
            PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) =
        (PMF.uniformOfFintype (DCFCW κ G)).bind (fun cw =>
          (PMF.uniformOfFintype ((Fin (m + 1) → DCFCW κ G) × G)).bind fun r =>
            PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd)) := by
      refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
      exact _root_.PMF.bind_const _ _
    rw [hdrop]
    let efull : (DCFCW κ G × ((Fin (m + 1) → DCFCW κ G) × G)) ≃
        ((Fin (m + 2) → DCFCW κ G) × G) :=
      { toFun := fun p => (Fin.cons (α := fun _ => DCFCW κ G) p.fst p.snd.fst, p.snd.snd)
        invFun := fun q => (q.fst 0, (Fin.tail q.fst, q.snd))
        left_inv := fun p => by
          rcases p with ⟨cw, cws, g⟩
          simp only [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun q => by
          rcases q with ⟨f, g⟩
          simp only [Fin.cons_self_tail] }
    rw [show (PMF.uniformOfFintype (DCFCW κ G)).bind (fun cw =>
        (PMF.uniformOfFintype ((Fin (m + 1) → DCFCW κ G) × G)).bind (fun r =>
          PMF.pure (Fin.cons (α := fun _ => DCFCW κ G) cw r.fst, r.snd))) =
        PMF.map efull
          (PMF.uniformOfFintype (DCFCW κ G × ((Fin (m + 1) → DCFCW κ G) × G))) by
      conv_rhs => rw [← PMF.uniformOfFintype_prod, _root_.PMF.map_bind]
      refine congrArg ((PMF.uniformOfFintype (DCFCW κ G)).bind) (funext fun cw => ?_)
      rw [PMF.map_comp]
      rfl]
    exact uniformOfFintype_map_equiv efull

private theorem eval_treeDCFKeyProg_eq_hybrid_zero {κ n : ℕ} {G : Type} [AddCommGroup G]
    [Fintype G] (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G) :
    ProbComp.eval (treeDCFKeyProg prg convert b α β) =
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        (ProbComp.eval (dcfHybridLoop prg convert b 0 ⟨sB, b⟩ 0 α β)).bind fun r =>
          PMF.pure ⟨sB, r.fst, r.snd⟩ := by
  simp only [treeDCFKeyProg, treeDCF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hswap : ∀ s₀ s₁ : BitString κ,
      (if b then (treeDCFGenOfSeeds prg convert s₀ s₁ α β).snd
        else (treeDCFGenOfSeeds prg convert s₀ s₁ α β).fst) =
      let sB := if b then s₁ else s₀
      let sOther := if b then s₀ else s₁
      let r := dcfGenTailParty prg convert b ⟨sB, b⟩ sOther 0 α β
      (⟨sB, r.fst, r.snd⟩ : DCFTreeKey κ n G) := by
    intro s₀ s₁
    cases b
    · dsimp only [Bool.false_eq_true, ↓reduceIte, treeDCFGenOfSeeds]
      rw [dcfGenTailParty_eq_dcfGenTail]
      rfl
    · dsimp only [↓reduceIte, treeDCFGenOfSeeds]
      rw [dcfGenTailParty_eq_dcfGenTail]
      rfl
  have hbranch (f : BitString κ → BitString κ → DCFTreeKey κ n G)
      (hf : ∀ sB sOther, f sB sOther =
        let r := dcfGenTailParty prg convert b ⟨sB, b⟩ sOther 0 α β
        (⟨sB, r.fst, r.snd⟩ : DCFTreeKey κ n G)) :
      (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
        (PMF.uniformOfFintype (BitString κ)).bind (fun sOther => PMF.pure (f sB sOther))) =
      (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
        (ProbComp.eval (dcfHybridLoop prg convert b 0 ⟨sB, b⟩ 0 α β)).bind fun r =>
          PMF.pure ⟨sB, r.fst, r.snd⟩) := by
    refine congrArg ((PMF.uniformOfFintype (BitString κ)).bind) (funext fun sB => ?_)
    rw [eval_dcfHybridLoop_zero_wrap]
    simp only [PMF.bind_bind, PMF.pure_bind]
    exact congrArg ((PMF.uniformOfFintype (BitString κ)).bind)
      (funext fun sOther => congrArg PMF.pure (hf sB sOther))
  simp only [PMF.bind_bind, PMF.pure_bind]
  cases b
  · exact hbranch _ hswap
  · rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ))]
    exact hbranch _ (fun s₁ s₀ => hswap s₀ s₁)

private theorem eval_treeDCFSimKey_eq_hybrid_full {κ n : ℕ} {G : Type} [AddCommGroup G]
    [Fintype G] [NeZero n]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G) :
    ProbComp.eval (treeDCFSimKey (κ := κ) (n := n) (G := G)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        (ProbComp.eval (dcfHybridLoop prg convert b n ⟨sB, b⟩ 0 α β)).bind fun r =>
          PMF.pure ⟨sB, r.fst, r.snd⟩ := by
  simp_rw [eval_dcfHybridLoop_full prg convert b n]
  rw [eval_treeDCFSimKey, ← uniformOfFintype_map_equiv (dcfTreeKeyEquivProd κ n G).symm]
  rw [← PMF.uniformOfFintype_prod, _root_.PMF.map_bind]
  refine congrArg ((PMF.uniformOfFintype (BitString κ)).bind) (funext fun sB => ?_)
  rw [PMF.map_comp]
  rfl

/-- Explicit single-hop PRG adversary reduced from a `treeDCF` distinguisher `D`:
samples a uniform level `i : Fin n` and uniform party seed `sB : BitString κ`, simulates levels
`< i` with uniform correction words and accumulated shares, inserts `out` at level `i`, completes
levels `> i` with real `prg`, and returns `D`'s guess on the resulting key. -/
noncomputable def treeDCFReduction {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    [NeZero n]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G)
    (D : DCFTreeKey κ n G → Experiment) :
    PRG.Adversary ((BitString κ × G × Bool) × (BitString κ × G × Bool)) :=
  fun out => ProbComp.eval do
    let i ← ProbComp.uniform (Fin n)
    let sB ← ProbComp.uniform (BitString κ)
    let (cws, cwOut) ← dcfHybridStep prg convert b i.val ⟨sB, b⟩ 0 α β out
    D ⟨sB, cws, cwOut⟩

private noncomputable def hybridGame {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G)
    (D : DCFTreeKey κ n G → Experiment) (skip : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
    (ProbComp.eval (dcfHybridLoop prg convert b skip ⟨sB, b⟩ 0 α β)).bind fun r =>
      ProbComp.eval (D ⟨sB, r.fst, r.snd⟩))

private theorem treeDCFReduction_real_and_ideal {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    [NeZero n]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G)
    (D : DCFTreeKey κ n G → Experiment) :
    (treeDCFPRG prg).realExperiment (treeDCFReduction prg convert b α β D) =
      (PMF.uniformOfFintype (Fin n)).bind
        (fun i => hybridGame prg convert b α β D i.val) ∧
    PRG.Generator.idealExperiment (treeDCFReduction prg convert b α β D) =
      (PMF.uniformOfFintype (Fin n)).bind
        (fun i => hybridGame prg convert b α β D (i.val + 1)) := by
  constructor
  · rw [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map]
    dsimp only [Function.comp_def, treeDCFPRG, treeDCFReduction]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ))]
    refine congrArg ((PMF.uniformOfFintype (Fin n)).bind) (funext fun i => ?_)
    dsimp only [hybridGame]
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (BitString κ))]
    refine congrArg ((PMF.uniformOfFintype (BitString κ)).bind) (funext fun sB => ?_)
    calc (PMF.uniformOfFintype (BitString κ)).bind (fun s =>
          (ProbComp.eval (dcfHybridStep prg convert b i.val ⟨sB, b⟩ 0 α β (prg s))).bind
            fun r => ProbComp.eval (D ⟨sB, r.fst, r.snd⟩))
        = ((PMF.uniformOfFintype (BitString κ)).bind fun s =>
            ProbComp.eval (dcfHybridStep prg convert b i.val ⟨sB, b⟩ 0 α β (prg s))).bind
            fun r => ProbComp.eval (D ⟨sB, r.fst, r.snd⟩) := (PMF.bind_bind _ _ _).symm
      _ = _ := by rw [eval_dcfHybridStep_real prg convert b i.val i.isLt]
  · rw [PRG.Generator.idealExperiment]
    change (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
        (fun out => treeDCFReduction prg convert b α β D out) = _
    simp only [treeDCFReduction, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [_root_.PMF.bind_comm
      (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool)))]
    refine congrArg ((PMF.uniformOfFintype (Fin n)).bind) (funext fun i => ?_)
    dsimp only [hybridGame]
    rw [_root_.PMF.bind_comm
      (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool)))]
    refine congrArg ((PMF.uniformOfFintype (BitString κ)).bind) (funext fun sB => ?_)
    calc (PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
          (fun out => (ProbComp.eval (dcfHybridStep prg convert b i.val ⟨sB, b⟩ 0 α β out)).bind
            fun r => ProbComp.eval (D ⟨sB, r.fst, r.snd⟩))
        = ((PMF.uniformOfFintype ((BitString κ × G × Bool) × (BitString κ × G × Bool))).bind
            fun out => ProbComp.eval (dcfHybridStep prg convert b i.val ⟨sB, b⟩ 0 α β out)).bind
            fun r => ProbComp.eval (D ⟨sB, r.fst, r.snd⟩) := (PMF.bind_bind _ _ _).symm
      _ = _ := by rw [eval_dcfHybridStep_ideal prg convert b i.val i.isLt]

/-- Exact `n`-hop PRG security identity for single-key `treeDCF` privacy over any `[AddCommGroup G]`
and `[NeZero n]`: distinguishing party `b`'s key from a uniform `DCFTreeKey` has advantage
precisely `n * (treeDCFPRG prg).advantage (treeDCFReduction ...)`. -/
theorem treeDCF_privacy_eq {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [NeZero n]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G)
    (D : DCFTreeKey κ n G → Experiment) :
    (distAdvantage (treeDCFKeyProg prg convert b α β)
      (treeDCFSimKey (κ := κ) (n := n) (G := G)) D : ℝ) =
      (n : ℝ) * (treeDCFPRG prg).advantage (treeDCFReduction prg convert b α β D) := by
  have hreal : ProbComp.eval (treeDCFKeyProg prg convert b α β >>= D) =
      hybridGame prg convert b α β D 0 := by
    rw [ProbComp.eval_bind, eval_treeDCFKeyProg_eq_hybrid_zero prg convert b α β]
    simp [hybridGame, PMF.bind_bind, PMF.pure_bind]
  have hideal : ProbComp.eval (treeDCFSimKey (κ := κ) (n := n) (G := G) >>= D) =
      hybridGame prg convert b α β D n := by
    rw [ProbComp.eval_bind, eval_treeDCFSimKey_eq_hybrid_full prg convert b α β]
    simp [hybridGame, PMF.bind_bind, PMF.pure_bind]
  have havg := Game.advantage_hybrid_average (hybridGame prg convert b α β D) n n le_rfl
  have hstep := treeDCFReduction_real_and_ideal prg convert b α β D
  simp only [distAdvantage, Experiment.advantage, hreal, hideal]
  rw [havg]
  have hif0 : (fun i : Fin n => if i.val < n then hybridGame prg convert b α β D i.val
      else PMF.pure false) = fun i => hybridGame prg convert b α β D i.val :=
    funext fun i => by simp [i.isLt]
  have hif1 : (fun i : Fin n => if i.val < n then hybridGame prg convert b α β D (i.val + 1)
      else PMF.pure false) = fun i => hybridGame prg convert b α β D (i.val + 1) :=
    funext fun i => by simp [i.isLt]
  rw [hif0, hif1, ← hstep.left, ← hstep.right, PRG.Generator.advantage_eq_game]
  push_cast
  rfl

/-- Concrete PRG hybrid security bound: distinguishing party `b`'s key from a uniform `DCFTreeKey`
has advantage at most `n * (treeDCFPRG prg).advantage (treeDCFReduction prg convert b α β D)`. -/
theorem treeDCF_privacy_le {κ n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [NeZero n]
    (prg : BitString κ → (BitString κ × G × Bool) × (BitString κ × G × Bool))
    (convert : BitString κ → G) (b : Bool) (α : Fin n → Bool) (β : G)
    (D : DCFTreeKey κ n G → Experiment) :
    (distAdvantage (treeDCFKeyProg prg convert b α β)
      (treeDCFSimKey (κ := κ) (n := n) (G := G)) D : ℝ) ≤
      (n : ℝ) * (treeDCFPRG prg).advantage (treeDCFReduction prg convert b α β D) :=
  (treeDCF_privacy_eq prg convert b α β D).le

end Privacy

end TreeDCF

section Asymptotic

open Turing.MultiTapeTM

/-! ### Word-level encodings for BGI19/21 GGM-tree DCF (`G = BitString κ`) -/

private theorem getD_eq_drop_getD {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.getD k d = (l.drop k).getD 0 d := by
  simp [List.getD_eq_getElem?_getD]

private theorem ofFn_zero_bitString (κ : ℕ) :
    List.ofFn (0 : BitString κ) = List.replicate κ false := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_ofFn, List.getElem_replicate]
    rfl

private theorem ofFn_ofList_take {m : ℕ} (u : BitString m) (k : ℕ) (hk : k ≤ m) :
    (List.ofFn u).take k = List.ofFn (BitString.ofList k ((List.ofFn u).take k)) :=
  (BitString.ofFn_ofList (by simp; omega)).symm

private theorem ofFn_ofList_drop_take {m : ℕ} (u : BitString m) (d k : ℕ) (hdk : d + k ≤ m) :
    ((List.ofFn u).drop d).take k =
      List.ofFn (BitString.ofList k (((List.ofFn u).drop d).take k)) :=
  (BitString.ofFn_ofList (by simp; omega)).symm

private theorem bitString_signVal {κ : ℕ} (b : Bool) (x : BitString κ) :
    signVal b x = x := by
  cases b <;> simp [signVal, BitString.neg_eq_self]

/-- Equivalence between a flat `(4 * κ + 2)`-bit word and a structured DCF PRG output pair
`((sL, vL, tL), (sR, vR, tR))` at `G = BitString κ`. -/
@[expose] def dcfPrgOutEquiv (κ : ℕ) :
    BitString (4 * κ + 2) ≃
      (BitString κ × BitString κ × Bool) × (BitString κ × BitString κ × Bool) where
  toFun u :=
    ((BitString.ofList κ ((List.ofFn u).take κ),
      BitString.ofList κ (((List.ofFn u).drop κ).take κ),
      (List.ofFn u).getD (2 * κ) false),
     (BitString.ofList κ (((List.ofFn u).drop (2 * κ + 1)).take κ),
      BitString.ofList κ (((List.ofFn u).drop (3 * κ + 1)).take κ),
      (List.ofFn u).getD (4 * κ + 1) false))
  invFun
    | ((sL, vL, tL), (sR, vR, tR)) =>
      BitString.ofList (4 * κ + 2)
        (List.ofFn sL ++ (List.ofFn vL ++ ([tL] ++ (List.ofFn sR ++ (List.ofFn vR ++ [tR])))))
  left_inv u := by
    ext i
    simp only [BitString.ofList, List.getD_eq_getElem?_getD]
    by_cases h1 : i.val < κ
    · rw [List.getElem?_append_left (by simp [h1])]
      have hlt : i.val < 4 * κ + 2 := i.isLt
      simp only [List.getElem?_ofFn, h1, ↓reduceDIte, ↓reduceIte, Option.getD_some,
        BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, hlt]
    · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
      by_cases h2 : i.val < 2 * κ
      · rw [List.getElem?_append_left (by simp; omega)]
        have hsub : i.val - κ < κ := by omega
        have hadd : κ + (i.val - κ) = i.val := by omega
        have hlt : i.val < 4 * κ + 2 := i.isLt
        simp only [List.getElem?_ofFn, hsub, ↓reduceDIte, ↓reduceIte, Option.getD_some,
          BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
          hadd, hlt]
      · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
        by_cases h3 : i.val = 2 * κ
        · rw [List.getElem?_append_left (by simp; omega)]
          have hsub : i.val - κ - κ = 0 := by omega
          have hlt : 2 * κ < 4 * κ + 2 := by omega
          simp only [hsub, List.getElem?_cons_zero, Option.getD_some, List.getElem?_ofFn, hlt,
            ↓reduceDIte]
          exact congrArg u (Fin.ext h3.symm)
        · rw [List.getElem?_append_right (by simp; omega), List.length_singleton]
          by_cases h4 : i.val < 3 * κ + 1
          · rw [List.getElem?_append_left (by simp; omega)]
            have hsub : i.val - κ - κ - 1 < κ := by omega
            have hadd : 2 * κ + 1 + (i.val - κ - κ - 1) = i.val := by omega
            have hlt : i.val < 4 * κ + 2 := i.isLt
            simp only [List.getElem?_ofFn, hsub, ↓reduceDIte, ↓reduceIte, Option.getD_some,
              BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
              hadd, hlt]
          · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
            by_cases h5 : i.val < 4 * κ + 1
            · rw [List.getElem?_append_left (by simp; omega)]
              have hsub : i.val - κ - κ - 1 - κ < κ := by omega
              have hadd : 3 * κ + 1 + (i.val - κ - κ - 1 - κ) = i.val := by omega
              have hlt : i.val < 4 * κ + 2 := i.isLt
              simp only [List.getElem?_ofFn, hsub, ↓reduceDIte, ↓reduceIte, Option.getD_some,
                BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
                List.getElem?_drop, hadd, hlt]
            · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
              have h6 : i.val = 4 * κ + 1 := by omega
              have hsub : i.val - κ - κ - 1 - κ - κ = 0 := by omega
              have hlt : 4 * κ + 1 < 4 * κ + 2 := by omega
              simp only [hsub, List.getElem?_cons_zero, Option.getD_some, List.getElem?_ofFn, hlt,
                ↓reduceDIte]
              exact congrArg u (Fin.ext h6.symm)
  right_inv p := by
    rcases p with ⟨⟨sL, vL, tL⟩, ⟨sR, vR, tR⟩⟩
    set L := List.ofFn sL ++ (List.ofFn vL ++ ([tL] ++ (List.ofFn sR ++ (List.ofFn vR ++ [tR]))))
    have hL_len : L.length = 4 * κ + 2 := by
      simp only [L, List.length_append, List.length_ofFn, List.length_singleton]
      omega
    have hof : List.ofFn (BitString.ofList (4 * κ + 2) L) = L := BitString.ofFn_ofList hL_len
    have hd1 : L.drop κ = List.ofFn vL ++ ([tL] ++ (List.ofFn sR ++ (List.ofFn vR ++ [tR]))) :=
      List.drop_left' List.length_ofFn
    have hd2 : L.drop (2 * κ) = [tL] ++ (List.ofFn sR ++ (List.ofFn vR ++ [tR])) := by
      rw [show 2 * κ = κ + κ by omega, ← List.drop_drop, hd1, List.drop_left' List.length_ofFn]
    have hd3 : L.drop (2 * κ + 1) = List.ofFn sR ++ (List.ofFn vR ++ [tR]) := by
      rw [← List.drop_drop, hd2, List.drop_left' List.length_singleton]
    have hd4 : L.drop (3 * κ + 1) = List.ofFn vR ++ [tR] := by
      rw [show 3 * κ + 1 = (2 * κ + 1) + κ by omega, ← List.drop_drop, hd3,
        List.drop_left' List.length_ofFn]
    have hd5 : L.drop (4 * κ + 1) = [tR] := by
      rw [show 4 * κ + 1 = (3 * κ + 1) + κ by omega, ← List.drop_drop, hd4,
        List.drop_left' List.length_ofFn]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only <;> rw [hof]
    · rw [List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · rw [hd1, List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · rw [getD_eq_drop_getD, hd2]; rfl
    · rw [hd3, List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · rw [hd4, List.take_left' List.length_ofFn, BitString.ofList_ofFn]
    · rw [getD_eq_drop_getD, hd5]; rfl

/-- Structured finite DCF PRG at seed length `κ` and `G = BitString κ` induced by a word generator
`List Bool → List Bool` of output length `4 * κ + 2`. -/
@[expose] def dcfWordPRG (generator : List Bool → List Bool) (κ : ℕ) :
    BitString κ → (BitString κ × BitString κ × Bool) × (BitString κ × BitString κ × Bool) :=
  fun s => dcfPrgOutEquiv κ (BitString.ofList (4 * κ + 2) (generator (List.ofFn s)))

/-- Flat `(2 * κ + 2)`-bit encoding of a single-level DCF correction word
`DCFCW κ (BitString κ)`. -/
@[expose] def encodeDCFCW {κ : ℕ} (cw : DCFCW κ (BitString κ)) : List Bool :=
  List.ofFn cw.seedCW ++ (List.ofFn cw.valCW ++ [cw.ctrlL, cw.ctrlR])

private theorem length_encodeDCFCW {κ : ℕ} (cw : DCFCW κ (BitString κ)) :
    (encodeDCFCW cw).length = 2 * κ + 2 := by
  simp only [encodeDCFCW, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  omega

private theorem length_flatten_encodeDCFCW {κ n : ℕ} (cws : Fin n → DCFCW κ (BitString κ)) :
    (List.ofFn fun i => encodeDCFCW (cws i)).flatten.length = n * (2 * κ + 2) := by
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def, length_encodeDCFCW]

/-- Flat `(κ + n * (2 * κ + 2) + κ)`-bit encoding of a `BitString κ`-valued GGM-tree DCF key. -/
@[expose] def encodeDCFTreeKey {κ n : ℕ} (k : DCFTreeKey κ n (BitString κ)) : List Bool :=
  List.ofFn k.initSeed ++ (List.ofFn fun i => encodeDCFCW (k.cws i)).flatten ++ List.ofFn k.cwOut

private def dcfFinConsEquiv (α : Type*) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.fst p.snd
  invFun f := (f 0, Fin.tail f)
  left_inv p := by rcases p with ⟨a, f⟩; simp
  right_inv f := by simp

private theorem map_encodeDCFCW_uniform (κ : ℕ) :
    (PMF.uniformOfFintype (DCFCW κ (BitString κ))).map encodeDCFCW =
      BitString.uniformList (2 * κ + 2) := by
  let e : DCFCW κ (BitString κ) ≃ BitString (2 * κ + 2) :=
    { toFun := fun cw => BitString.ofList (2 * κ + 2) (encodeDCFCW cw)
      invFun := fun u =>
        { seedCW := BitString.ofList κ ((List.ofFn u).take κ)
          valCW := BitString.ofList κ (((List.ofFn u).drop κ).take κ)
          ctrlL := (List.ofFn u).getD (2 * κ) false
          ctrlR := (List.ofFn u).getD (2 * κ + 1) false }
      left_inv := fun ⟨s, v, l, r⟩ => by
        have hof : List.ofFn (BitString.ofList (2 * κ + 2) (encodeDCFCW ⟨s, v, l, r⟩)) =
            List.ofFn s ++ (List.ofFn v ++ [l, r]) :=
          BitString.ofFn_ofList (length_encodeDCFCW ⟨s, v, l, r⟩)
        have hd1 : (List.ofFn s ++ (List.ofFn v ++ [l, r])).drop κ = List.ofFn v ++ [l, r] :=
          List.drop_left' List.length_ofFn
        have hd2 : (List.ofFn s ++ (List.ofFn v ++ [l, r])).drop (2 * κ) = [l, r] := by
          rw [show 2 * κ = κ + κ by omega, ← List.drop_drop, hd1, List.drop_left' List.length_ofFn]
        have hd3 : (List.ofFn s ++ (List.ofFn v ++ [l, r])).drop (2 * κ + 1) = [r] := by
          rw [← List.drop_drop, hd2]; rfl
        refine DCFCW.ext ?_ ?_ ?_ ?_ <;> dsimp only <;> rw [hof]
        · rw [List.take_left' List.length_ofFn, BitString.ofList_ofFn]
        · rw [hd1, List.take_left' List.length_ofFn, BitString.ofList_ofFn]
        · rw [getD_eq_drop_getD, hd2]; rfl
        · rw [getD_eq_drop_getD, hd3]; rfl
      right_inv := fun u => by
        ext i
        simp only [encodeDCFCW, BitString.ofList, List.getD_eq_getElem?_getD]
        by_cases h1 : i.val < κ
        · rw [List.getElem?_append_left (by simp [h1])]
          have hlt : i.val < 2 * κ + 2 := i.isLt
          simp only [List.getElem?_ofFn, h1, ↓reduceDIte, ↓reduceIte, Option.getD_some,
            BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, hlt]
        · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
          by_cases h2 : i.val < 2 * κ
          · rw [List.getElem?_append_left (by simp; omega)]
            have hsub : i.val - κ < κ := by omega
            have hadd : κ + (i.val - κ) = i.val := by omega
            have hlt : i.val < 2 * κ + 2 := i.isLt
            simp only [List.getElem?_ofFn, hsub, ↓reduceDIte, ↓reduceIte, Option.getD_some,
              BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
              hadd, hlt]
          · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
            by_cases h3 : i.val = 2 * κ
            · have hsub : i.val - κ - κ = 0 := by omega
              have hlt : 2 * κ < 2 * κ + 2 := by omega
              simp only [hsub, List.getElem?_cons_zero, Option.getD_some, List.getElem?_ofFn, hlt,
                ↓reduceDIte]
              exact congrArg u (Fin.ext h3.symm)
            · have h4 : i.val = 2 * κ + 1 := by omega
              have hsub : i.val - κ - κ = 1 := by omega
              have hlt : 2 * κ + 1 < 2 * κ + 2 := by omega
              simp only [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_ofFn, hlt, ↓reduceDIte]
              exact congrArg u (Fin.ext h4.symm) }
  have heq : (encodeDCFCW : DCFCW κ (BitString κ) → List Bool) = List.ofFn ∘ e := by
    funext cw
    exact (BitString.ofFn_ofList (length_encodeDCFCW cw)).symm
  rw [heq, ← PMF.map_comp, uniformOfFintype_map_equiv e]
  rfl

private theorem map_flatten_encodeDCFCW_uniform (κ : ℕ) :
    ∀ n : ℕ,
      (PMF.uniformOfFintype (Fin n → DCFCW κ (BitString κ))).map
          (fun cws => (List.ofFn fun i => encodeDCFCW (cws i)).flatten) =
        BitString.uniformList (n * (2 * κ + 2))
  | 0 => by
    simp only [Nat.zero_mul, BitString.uniformList_zero, List.ofFn_zero, List.flatten_nil]
    exact _root_.PMF.bind_const _ _
  | n + 1 => by
    rw [show (n + 1) * (2 * κ + 2) = (2 * κ + 2) + n * (2 * κ + 2) by ring,
      BitString.uniformList_add, ← map_encodeDCFCW_uniform κ,
      ← map_flatten_encodeDCFCW_uniform κ n,
      ← uniformOfFintype_map_equiv (dcfFinConsEquiv (DCFCW κ (BitString κ)) n),
      ← PMF.uniformOfFintype_prod, PMF.map_comp, _root_.PMF.map_bind, PMF.bind_map]
    congr 1; funext cw₀
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext rest
    simp [dcfFinConsEquiv, List.ofFn_succ]

/-- Encoding a uniform `DCFTreeKey κ n (BitString κ)` produces a uniform bit list of length
`κ + n * (2 * κ + 2) + κ`. -/
theorem eval_treeDCFSimKey_map_encode (κ n : ℕ) :
    (ProbComp.eval (treeDCFSimKey (κ := κ) (n := n) (G := BitString κ))).map encodeDCFTreeKey =
      BitString.uniformList (κ + n * (2 * κ + 2) + κ) := by
  rw [eval_treeDCFSimKey,
    ← uniformOfFintype_map_equiv (dcfTreeKeyEquivProd κ n (BitString κ)).symm,
    PMF.map_comp, BitString.uniformList_add, BitString.uniformList_add,
    ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, _root_.PMF.map_bind, PMF.bind_bind]
  rw [show BitString.uniformList κ = (PMF.uniformOfFintype (BitString κ)).map List.ofFn from rfl,
    PMF.bind_map]
  congr 1; funext initSeed
  dsimp only [Function.comp_def]
  rw [_root_.PMF.map_bind, ← map_flatten_encodeDCFCW_uniform κ n, PMF.bind_map, PMF.bind_map,
    _root_.PMF.map_bind]
  congr 1; funext cws
  dsimp only [Function.comp_def]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### Pure word-level BGI19/21 GGM-tree routines and polynomial-time witnesses -/

private def dcfStepWordOut (κ : ℕ) (out : List Bool) (ctrl : Bool) (cw : List Bool)
    (dir : Bool) : (List Bool × Bool) × List Bool :=
  if dir then
    ((if ctrl then List.zipWith xor ((out.drop (2 * κ + 1)).take κ) (cw.take κ)
        else (out.drop (2 * κ + 1)).take κ,
      xor (out.getD (4 * κ + 1) false) (ctrl && cw.getD (2 * κ + 1) false)),
     if ctrl then List.zipWith xor ((out.drop (3 * κ + 1)).take κ) ((cw.drop κ).take κ)
       else (out.drop (3 * κ + 1)).take κ)
  else
    ((if ctrl then List.zipWith xor (out.take κ) (cw.take κ) else out.take κ,
      xor (out.getD (2 * κ) false) (ctrl && cw.getD (2 * κ) false)),
     if ctrl then List.zipWith xor ((out.drop κ).take κ) ((cw.drop κ).take κ)
       else (out.drop κ).take κ)

private def dcfCWWordFromOut (κ : ℕ) (outB outOther accSum β : List Bool) (keep : Bool) :
    List Bool :=
  (if keep then List.zipWith xor (outB.take κ) (outOther.take κ)
    else List.zipWith xor ((outB.drop (2 * κ + 1)).take κ) ((outOther.drop (2 * κ + 1)).take κ)) ++
  (List.zipWith xor
    (List.zipWith xor
      (List.zipWith xor (if keep then β else List.replicate κ false) accSum)
      (if keep then (outB.drop κ).take κ else (outB.drop (3 * κ + 1)).take κ))
    (if keep then (outOther.drop κ).take κ else (outOther.drop (3 * κ + 1)).take κ) ++
   [xor (outB.getD (2 * κ) false) (xor (outOther.getD (2 * κ) false) (!keep)),
    xor (outB.getD (4 * κ + 1) false) (xor (outOther.getD (4 * κ + 1) false) keep)])

private def dcfGenTailStepApply (κ : ℕ) (tB : Bool) (accSum accCWs outB outO cw : List Bool)
    (keep : Bool) : (List Bool × Bool) × (List Bool × List Bool) × List Bool :=
  ((dcfStepWordOut κ outB tB cw keep).fst,
   ((dcfStepWordOut κ outO (!tB) cw keep).fst.fst,
    List.zipWith xor accSum
      (List.zipWith xor (dcfStepWordOut κ outB tB cw keep).snd
        (dcfStepWordOut κ outO (!tB) cw keep).snd)),
   accCWs ++ cw)

private def dcfGenTailStep (generator : List Bool → List Bool) (par : ℕ × List Bool × List Bool)
    (st : (List Bool × Bool) × (List Bool × List Bool) × List Bool) (i : ℕ) :
    (List Bool × Bool) × (List Bool × List Bool) × List Bool :=
  dcfGenTailStepApply par.fst st.fst.snd st.snd.fst.snd st.snd.snd
    (generator st.fst.fst) (generator st.snd.fst.fst)
    (dcfCWWordFromOut par.fst (generator st.fst.fst) (generator st.snd.fst.fst)
      st.snd.fst.snd par.snd.snd (par.snd.fst.getD i false))
    (par.snd.fst.getD i false)

private def dcfGenTailFinish (fin : (List Bool × Bool) × (List Bool × List Bool) × List Bool) :
    List Bool :=
  fin.snd.snd ++ List.zipWith xor (List.zipWith xor fin.snd.fst.snd fin.fst.fst) fin.snd.fst.fst

private def dcfGenTailWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (sOther accSum α β : List Bool) : List Bool :=
  dcfGenTailFinish
    ((List.range α.length).foldl (dcfGenTailStep generator (κ, α, β))
      ((sB, tB), (sOther, accSum), []))

private def dcfPrefixStep (generator : List Bool → List Bool) (par : ℕ × List Bool × List Bool)
    (st : List Bool × Bool) (i : ℕ) : List Bool × Bool :=
  (dcfStepWordOut par.fst (generator st.fst) st.snd
    ((par.snd.snd.drop (i * (2 * par.fst + 2))).take (2 * par.fst + 2))
    (par.snd.fst.getD i false)).fst

private def dcfAdvancePrefixWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (α cwsPrefix : List Bool) (ω : ℕ) : List Bool × Bool :=
  (List.range ω).foldl (dcfPrefixStep generator (κ, α, cwsPrefix)) (sB, tB)

private def treeDCFAssembleFromCW (generator : List Bool → List Bool) (κ : ℕ)
    (tB : Bool) (αDrop β sB cwsPrefix accInit outB prgOut cw : List Bool) (keep : Bool) :
    List Bool :=
  sB ++ cwsPrefix ++ cw ++
    dcfGenTailWord generator κ
      (dcfStepWordOut κ outB tB cw keep).fst.fst
      (dcfStepWordOut κ outB tB cw keep).fst.snd
      (dcfStepWordOut κ prgOut (!tB) cw keep).fst.fst
      (List.zipWith xor accInit
        (List.zipWith xor (dcfStepWordOut κ outB tB cw keep).snd
          (dcfStepWordOut κ prgOut (!tB) cw keep).snd))
      αDrop β

private def treeDCFAssembleFromCur (generator : List Bool → List Bool) (κ : ℕ)
    (α β : List Bool) (ω : ℕ) (sB cwsPrefix accInit prgOut : List Bool)
    (cur : List Bool × Bool) : List Bool :=
  treeDCFAssembleFromCW generator κ cur.snd (α.drop (ω + 1)) β sB cwsPrefix accInit
    (generator cur.fst) prgOut
    (dcfCWWordFromOut κ (generator cur.fst) prgOut accInit β (α.getD ω false))
    (α.getD ω false)

private def treeDCFAssembleWord (generator : List Bool → List Bool) (κ : ℕ) (b : Bool)
    (α β : List Bool) (ω : ℕ) (sB cwsPrefix accInit prgOut : List Bool) : List Bool :=
  treeDCFAssembleFromCur generator κ α β ω sB cwsPrefix accInit prgOut
    (dcfAdvancePrefixWord generator κ sB b α cwsPrefix ω)

/-- Word-level single-key sampler for BGI19/21's GGM-tree DCF with `G = BitString κ`
(`convert = id`). -/
noncomputable def treeDCFKeyWord (generator : List Bool → List Bool) (b : Bool)
    (α β : ℕ → List Bool) (κ : ℕ) : ProbComp (List Bool) := do
  let s₀ ← BitString.sampleList κ
  let s₁ ← BitString.sampleList κ
  pure ((if b then s₁ else s₀) ++
    dcfGenTailWord generator κ (if b then s₁ else s₀) b (if b then s₀ else s₁)
      (List.replicate κ false) (α κ) (β κ))

/-- Uniform strict-PPT word-level PRG distinguisher implementing the BGI19/21 GGM-tree DCF hybrid
reduction with a padded dyadic hop index `ω ← ProbComp.sampleDyadicIndex (depth κ)`. -/
noncomputable def treeDCFWordReduction (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher) : Distinguisher :=
  fun κ prgOut => do
    let ω ← ProbComp.sampleDyadicIndex (depth κ)
    if ω < depth κ then
      let sB ← BitString.sampleList κ
      let cwsPrefix ← BitString.sampleList (ω * (2 * κ + 2))
      let accRand ← BitString.sampleList κ
      D κ (treeDCFAssembleWord generator κ b (α κ) (β κ) ω sB cwsPrefix
        (if ω = 0 then List.replicate κ false else accRand) prgOut)
    else
      pure false

private theorem length_dcfStepWordOut_seed_le (κ : ℕ) (out : List Bool) (ctrl : Bool)
    (cw : List Bool) (dir : Bool) :
    (dcfStepWordOut κ out ctrl cw dir).fst.fst.length ≤ κ := by
  dsimp only [dcfStepWordOut]
  cases dir <;> cases ctrl <;> simp

private theorem length_dcfStepWordOut_delta_le (κ : ℕ) (out : List Bool) (ctrl : Bool)
    (cw : List Bool) (dir : Bool) :
    (dcfStepWordOut κ out ctrl cw dir).snd.length ≤ κ := by
  dsimp only [dcfStepWordOut]
  cases dir <;> cases ctrl <;> simp

private theorem length_dcfCWWordFromOut_le (κ : ℕ) (outB outOther accSum β : List Bool)
    (keep : Bool) :
    (dcfCWWordFromOut κ outB outOther accSum β keep).length ≤ 2 * κ + 2 := by
  dsimp only [dcfCWWordFromOut]
  cases keep <;> simp <;> omega

private theorem dcfStepWordOut_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × (List Bool × Bool) =>
        dcfStepWordOut p.fst.fst p.fst.snd.fst p.fst.snd.snd p.snd.fst p.snd.snd)
      (encPair (encPair encUnary (encPair encBits encBool)) (encPair encBits encBool))
      (encPair (encPair encBits encBool) encBits) := by
  unfold dcfStepWordOut
  polytime

private theorem dcfCWWordFromOut_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × Bool) =>
        dcfCWWordFromOut p.fst.fst.fst p.fst.fst.snd p.fst.snd.fst p.fst.snd.snd
          p.snd.fst p.snd.snd)
      (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
        (encPair encBits encBool))
      encBits := by
  unfold dcfCWWordFromOut
  polytime

private abbrev encDCFTailState :
    ((List Bool × Bool) × (List Bool × List Bool) × List Bool) ↪ List Bool :=
  encPair (encPair encBits encBool) (encPair (encPair encBits encBits) encBits)

private theorem dcfGenTailStep_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) ×
          ((List Bool × Bool) × (List Bool × List Bool) × List Bool)) × ℕ =>
        dcfGenTailStep generator p.fst.fst p.fst.snd p.snd)
      (encPair (encPair (encPair encUnary (encPair encBits encBits)) encDCFTailState) encUnary)
      encDCFTailState := by
  let encIn :=
    encPair (encPair (encPair encUnary (encPair encBits encBits)) encDCFTailState) encUnary
  have hκ : ComputableInPolyTime (fun p => p.fst.fst.fst) encIn encUnary := by polytime
  have hβ : ComputableInPolyTime (fun p => p.fst.fst.snd.snd) encIn encBits := by polytime
  have hsB : ComputableInPolyTime (fun p => p.fst.snd.fst.fst) encIn encBits := by polytime
  have htB : ComputableInPolyTime (fun p => p.fst.snd.fst.snd) encIn encBool := by polytime
  have htO : ComputableInPolyTime (fun p => !p.fst.snd.fst.snd) encIn encBool := by polytime
  have hsO : ComputableInPolyTime (fun p => p.fst.snd.snd.fst.fst) encIn encBits := by polytime
  have hacc : ComputableInPolyTime (fun p => p.fst.snd.snd.fst.snd) encIn encBits := by polytime
  have hcws : ComputableInPolyTime (fun p => p.fst.snd.snd.snd) encIn encBits := by polytime
  have houtB := hgen.comp hsB
  have houtO := hgen.comp hsO
  have hkeep : ComputableInPolyTime (fun p => p.fst.fst.snd.fst.getD p.snd false)
      encIn encBool := by
    polytime
  have hcw := dcfCWWordFromOut_polyTime.comp
    (((hκ.prod houtB).prod (houtO.prod hacc)).prod (hβ.prod hkeep))
  have hstepB := dcfStepWordOut_polyTime.comp ((hκ.prod (houtB.prod htB)).prod (hcw.prod hkeep))
  have hstepO := dcfStepWordOut_polyTime.comp ((hκ.prod (houtO.prod htO)).prod (hcw.prod hkeep))
  have hnodeB := (ComputableInPolyTime.fst _ _).comp hstepB
  have hdeltaB := (ComputableInPolyTime.snd _ _).comp hstepB
  have hsO' := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hstepO)
  have hdeltaO := (ComputableInPolyTime.snd _ _).comp hstepO
  have hdeltaXor : ComputableInPolyTime
      (fun p => List.zipWith xor
        (dcfStepWordOut p.fst.fst.fst (generator p.fst.snd.fst.fst) p.fst.snd.fst.snd
          (dcfCWWordFromOut p.fst.fst.fst (generator p.fst.snd.fst.fst)
            (generator p.fst.snd.snd.fst.fst) p.fst.snd.snd.fst.snd p.fst.fst.snd.snd
            (p.fst.fst.snd.fst.getD p.snd false))
          (p.fst.fst.snd.fst.getD p.snd false)).snd
        (dcfStepWordOut p.fst.fst.fst (generator p.fst.snd.snd.fst.fst) (!p.fst.snd.fst.snd)
          (dcfCWWordFromOut p.fst.fst.fst (generator p.fst.snd.fst.fst)
            (generator p.fst.snd.snd.fst.fst) p.fst.snd.snd.fst.snd p.fst.fst.snd.snd
            (p.fst.fst.snd.fst.getD p.snd false))
          (p.fst.fst.snd.fst.getD p.snd false)).snd) encIn encBits := by
    polytime
  have hacc' : ComputableInPolyTime
      (fun p => List.zipWith xor p.fst.snd.snd.fst.snd
        (List.zipWith xor
          (dcfStepWordOut p.fst.fst.fst (generator p.fst.snd.fst.fst) p.fst.snd.fst.snd
            (dcfCWWordFromOut p.fst.fst.fst (generator p.fst.snd.fst.fst)
              (generator p.fst.snd.snd.fst.fst) p.fst.snd.snd.fst.snd p.fst.fst.snd.snd
              (p.fst.fst.snd.fst.getD p.snd false))
            (p.fst.fst.snd.fst.getD p.snd false)).snd
          (dcfStepWordOut p.fst.fst.fst (generator p.fst.snd.snd.fst.fst) (!p.fst.snd.fst.snd)
            (dcfCWWordFromOut p.fst.fst.fst (generator p.fst.snd.fst.fst)
              (generator p.fst.snd.snd.fst.fst) p.fst.snd.snd.fst.snd p.fst.fst.snd.snd
              (p.fst.fst.snd.fst.getD p.snd false))
            (p.fst.fst.snd.fst.getD p.snd false)).snd)) encIn encBits := by
    polytime
  have hcws' := ComputableInPolyTime.bitsAppend hcws hcw
  exact hnodeB.prod ((hsO'.prod hacc').prod hcws')

private theorem dcfGenTailWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × (List Bool × List Bool)) =>
        dcfGenTailWord generator x.fst.fst x.snd.fst.fst x.snd.fst.snd
          x.snd.snd.fst x.snd.snd.snd x.fst.snd.fst x.fst.snd.snd)
      (encPair (encPair encUnary (encPair encBits encBits))
        (encPair (encPair encBits encBool) (encPair encBits encBits)))
      encBits := by
  let encIn := encPair (encPair encUnary (encPair encBits encBits))
    (encPair (encPair encBits encBool) (encPair encBits encBits))
  have hpar : ComputableInPolyTime (fun x => x.fst)
      encIn (encPair encUnary (encPair encBits encBits)) := by polytime
  have hlist : ComputableInPolyTime (fun x => List.range x.fst.snd.fst.length)
      encIn (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun x => (x.snd.fst, x.snd.snd, ([] : List Bool)))
      encIn encDCFTailState := by polytime
  have hgrowth_pt : ComputableInPolyTime (fun x => 12 * x.fst.fst + 16) encIn encUnary := by
    polytime
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encPair encUnary (encPair encBits encBits)) (encL := encList encUnary)
    (encB := encDCFTailState) (encA := encUnary) (encIn := encIn)
    hpar hlist hinit (dcfGenTailStep_polyTime hgen)
    (growth := fun x => 12 * x.fst.fst + 16)
    (by simpa only [encUnary_apply, List.length_replicate] using hgrowth_pt.polyBounded_length)
    (fun x st i _ => by
      have h1 := length_dcfStepWordOut_seed_le x.fst.fst (generator st.fst.fst) st.fst.snd
        (dcfCWWordFromOut x.fst.fst (generator st.fst.fst) (generator st.snd.fst.fst)
          st.snd.fst.snd x.fst.snd.snd (x.fst.snd.fst.getD i false))
        (x.fst.snd.fst.getD i false)
      have h2 := length_dcfStepWordOut_seed_le x.fst.fst (generator st.snd.fst.fst) (!st.fst.snd)
        (dcfCWWordFromOut x.fst.fst (generator st.fst.fst) (generator st.snd.fst.fst)
          st.snd.fst.snd x.fst.snd.snd (x.fst.snd.fst.getD i false))
        (x.fst.snd.fst.getD i false)
      have h3 := length_dcfStepWordOut_delta_le x.fst.fst (generator st.fst.fst) st.fst.snd
        (dcfCWWordFromOut x.fst.fst (generator st.fst.fst) (generator st.snd.fst.fst)
          st.snd.fst.snd x.fst.snd.snd (x.fst.snd.fst.getD i false))
        (x.fst.snd.fst.getD i false)
      have h4 := length_dcfCWWordFromOut_le x.fst.fst (generator st.fst.fst)
        (generator st.snd.fst.fst) st.snd.fst.snd x.fst.snd.snd (x.fst.snd.fst.getD i false)
      simp only [encDCFTailState, dcfGenTailStep, dcfGenTailStepApply, length_encPair,
        encBits_apply, List.length_append, List.length_zipWith]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)
  have hfin : ComputableInPolyTime dcfGenTailFinish encDCFTailState encBits := by
    unfold dcfGenTailFinish
    polytime
  exact hfin.comp hfold

private theorem dcfPrefixStep_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × (List Bool × Bool)) × ℕ =>
        dcfPrefixStep generator p.fst.fst p.fst.snd p.snd)
      (encPair (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBool))
        encUnary)
      (encPair encBits encBool) := by
  let encIn := encPair
    (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBool)) encUnary
  have hκ : ComputableInPolyTime (fun p => p.fst.fst.fst) encIn encUnary := by polytime
  have hs : ComputableInPolyTime (fun p => p.fst.snd.fst) encIn encBits := by polytime
  have ht : ComputableInPolyTime (fun p => p.fst.snd.snd) encIn encBool := by polytime
  have hout := hgen.comp hs
  have hstride : ComputableInPolyTime (fun p => 2 * p.fst.fst.fst + 2) encIn encUnary := by
    polytime
  have hstart : ComputableInPolyTime (fun p => p.snd * (2 * p.fst.fst.fst + 2)) encIn encUnary := by
    polytime
  have hcws : ComputableInPolyTime (fun p => p.fst.fst.snd.snd) encIn encBits := by polytime
  have hdrop : ComputableInPolyTime
      (fun p => p.fst.fst.snd.snd.drop (p.snd * (2 * p.fst.fst.fst + 2))) encIn encBits := by
    polytime
  have hcw : ComputableInPolyTime
      (fun p => (p.fst.fst.snd.snd.drop (p.snd * (2 * p.fst.fst.fst + 2))).take
        (2 * p.fst.fst.fst + 2))
      encIn encBits := by
    polytime
  have hdir : ComputableInPolyTime (fun p => p.fst.fst.snd.fst.getD p.snd false)
      encIn encBool := by
    polytime
  have hstep := dcfStepWordOut_polyTime.comp ((hκ.prod (hout.prod ht)).prod (hcw.prod hdir))
  exact (ComputableInPolyTime.fst _ _).comp hstep

private theorem dcfAdvancePrefixWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × ℕ) =>
        dcfAdvancePrefixWord generator x.fst.fst x.snd.fst.fst x.snd.fst.snd
          x.fst.snd.fst x.fst.snd.snd x.snd.snd)
      (encPair (encPair encUnary (encPair encBits encBits))
        (encPair (encPair encBits encBool) encUnary))
      (encPair encBits encBool) := by
  let encIn := encPair (encPair encUnary (encPair encBits encBits))
    (encPair (encPair encBits encBool) encUnary)
  have hpar : ComputableInPolyTime (fun x => x.fst)
      encIn (encPair encUnary (encPair encBits encBits)) := by polytime
  have hlist : ComputableInPolyTime (fun x => List.range x.snd.snd)
      encIn (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun x => x.snd.fst)
      encIn (encPair encBits encBool) := by polytime
  have hgrowth_pt : ComputableInPolyTime (fun x => 2 * x.fst.fst + 2) encIn encUnary := by
    polytime
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encPair encUnary (encPair encBits encBits)) (encL := encList encUnary)
    (encB := encPair encBits encBool) (encA := encUnary) (encIn := encIn)
    hpar hlist hinit (dcfPrefixStep_polyTime hgen)
    (growth := fun x => 2 * x.fst.fst + 2)
    (by simpa only [encUnary_apply, List.length_replicate] using hgrowth_pt.polyBounded_length)
    (fun x st i _ => by
      have h1 := length_dcfStepWordOut_seed_le x.fst.fst (generator st.fst) st.snd
        ((x.fst.snd.snd.drop (i * (2 * x.fst.fst + 2))).take (2 * x.fst.fst + 2))
        (x.fst.snd.fst.getD i false)
      simp only [dcfPrefixStep, length_encPair, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

private theorem treeDCFAssembleWord_full_polyTime {generator : List Bool → List Bool} (b : Bool)
    {α β : ℕ → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits) :
    ComputableInPolyTime
      (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool =>
        treeDCFAssembleWord generator x.fst.fst.fst.fst.fst b (α x.fst.fst.fst.fst.fst)
          (β x.fst.fst.fst.fst.fst) x.fst.fst.fst.snd x.fst.fst.snd x.fst.snd
          (if x.fst.fst.fst.snd = 0 then List.replicate x.fst.fst.fst.fst.fst false else x.snd)
          x.fst.fst.fst.fst.snd)
      (encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits)
        encBits)
      encBits := by
  let encIn :=
    encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits)
      encBits
  have hκ : ComputableInPolyTime (fun x => x.fst.fst.fst.fst.fst) encIn encUnary := by polytime
  have hprgOut : ComputableInPolyTime (fun x => x.fst.fst.fst.fst.snd) encIn encBits := by polytime
  have hω : ComputableInPolyTime (fun x => x.fst.fst.fst.snd) encIn encUnary := by polytime
  have hsB : ComputableInPolyTime (fun x => x.fst.fst.snd) encIn encBits := by polytime
  have hcwsP : ComputableInPolyTime (fun x => x.fst.snd) encIn encBits := by polytime
  have haccInit : ComputableInPolyTime
      (fun x => if x.fst.fst.fst.snd = 0 then List.replicate x.fst.fst.fst.fst.fst false else x.snd)
      encIn encBits := by
    polytime
  have hα' := hα.comp hκ
  have hβ' := hβ.comp hκ
  have hb : ComputableInPolyTime
      (fun _ : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => b)
      encIn encBool := ComputableInPolyTime.const b
  have hcur := (dcfAdvancePrefixWord_polyTime hgen).comp
    ((hκ.prod (hα'.prod hcwsP)).prod ((hsB.prod hb).prod hω))
  have hcurS := (ComputableInPolyTime.fst _ _).comp hcur
  have hcurT := (ComputableInPolyTime.snd _ _).comp hcur
  have hnotT : ComputableInPolyTime
      (fun x => !(dcfAdvancePrefixWord generator x.fst.fst.fst.fst.fst x.fst.fst.snd b
        (α x.fst.fst.fst.fst.fst) x.fst.snd x.fst.fst.fst.snd).snd) encIn encBool := by
    polytime
  have houtB := hgen.comp hcurS
  have hkeep : ComputableInPolyTime
      (fun x => (α x.fst.fst.fst.fst.fst).getD x.fst.fst.fst.snd false) encIn encBool := by
    polytime
  have hcw := dcfCWWordFromOut_polyTime.comp
    (((hκ.prod houtB).prod (hprgOut.prod haccInit)).prod (hβ'.prod hkeep))
  have hstepB := dcfStepWordOut_polyTime.comp ((hκ.prod (houtB.prod hcurT)).prod (hcw.prod hkeep))
  have hstepO := dcfStepWordOut_polyTime.comp ((hκ.prod (hprgOut.prod hnotT)).prod (hcw.prod hkeep))
  have hnodeB := (ComputableInPolyTime.fst _ _).comp hstepB
  have hdeltaB := (ComputableInPolyTime.snd _ _).comp hstepB
  have hsO' := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hstepO)
  have hdeltaO := (ComputableInPolyTime.snd _ _).comp hstepO
  have hxor : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.zipWith xor p.fst p.snd)
      (encPair encBits encBits) encBits := by
    polytime
  have haccNext := hxor.comp (haccInit.prod (hxor.comp (hdeltaB.prod hdeltaO)))
  have hαDrop : ComputableInPolyTime
      (fun x => (α x.fst.fst.fst.fst.fst).drop (x.fst.fst.fst.snd + 1)) encIn encBits := by
    polytime
  have htail := (dcfGenTailWord_polyTime hgen).comp
    ((hκ.prod (hαDrop.prod hβ')).prod (hnodeB.prod (hsO'.prod haccNext)))
  have hp1 := ComputableInPolyTime.bitsAppend hsB hcwsP
  have hp2 := ComputableInPolyTime.bitsAppend hp1 hcw
  exact ComputableInPolyTime.bitsAppend hp2 htail

/-- **Uniform strict-PPT certificate for `treeDCFWordReduction`**: whenever `generator`, `depth`,
`α`, `β` are computable in deterministic polynomial time and `D` is a uniform strict-PPT
distinguisher, `treeDCFWordReduction generator b depth α β D` is a uniform strict-PPT
distinguisher. -/
@[program_certificate]
theorem isPPT_treeDCFWordReduction {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool} {D : Distinguisher}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hD : IsPPT encBool D) :
    IsPPT encBool (treeDCFWordReduction generator b depth α β D) := by
  have hass := treeDCFAssembleWord_full_polyTime b hgen hα hβ
  have hcall : IsPPTOn
      (encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits)
        encBits) encBool
      (fun x => D x.fst.fst.fst.fst.fst
        (treeDCFAssembleWord generator x.fst.fst.fst.fst.fst b (α x.fst.fst.fst.fst.fst)
          (β x.fst.fst.fst.fst.fst) x.fst.fst.fst.snd x.fst.fst.snd x.fst.snd
          (if x.fst.fst.fst.snd = 0 then List.replicate x.fst.fst.fst.fst.fst false else x.snd)
          x.fst.fst.fst.fst.snd)) :=
    hD.preprocess (by polytime) hass
  unfold treeDCFWordReduction
  ppt

/-! ### Exact equivalence between word-level and typed BGI19/21 GGM-tree reductions -/

private theorem dcfStepWordOut_eq {κ : ℕ} (b : Bool) (out : BitString (4 * κ + 2)) (ctrl : Bool)
    (cw : DCFCW κ (BitString κ)) (dir : Bool) :
    dcfStepWordOut κ (List.ofFn out) ctrl (encodeDCFCW cw) dir =
      ((List.ofFn (dcfStepOut b (dcfPrgOutEquiv κ out) ctrl cw dir).fst.seed,
        (dcfStepOut b (dcfPrgOutEquiv κ out) ctrl cw dir).fst.ctrl),
       List.ofFn (dcfStepOut b (dcfPrgOutEquiv κ out) ctrl cw dir).snd) := by
  have hcw_s : (encodeDCFCW cw).take κ = List.ofFn cw.seedCW :=
    List.take_left' List.length_ofFn
  have hcw_d1 : (encodeDCFCW cw).drop κ = List.ofFn cw.valCW ++ [cw.ctrlL, cw.ctrlR] :=
    List.drop_left' List.length_ofFn
  have hcw_v : ((encodeDCFCW cw).drop κ).take κ = List.ofFn cw.valCW := by
    rw [hcw_d1, List.take_left' List.length_ofFn]
  have hcw_d2 : (encodeDCFCW cw).drop (2 * κ) = [cw.ctrlL, cw.ctrlR] := by
    rw [show 2 * κ = κ + κ by omega, ← List.drop_drop, hcw_d1, List.drop_left' List.length_ofFn]
  have hcw_l : (encodeDCFCW cw).getD (2 * κ) false = cw.ctrlL := by
    rw [getD_eq_drop_getD, hcw_d2]; rfl
  have hcw_r : (encodeDCFCW cw).getD (2 * κ + 1) false = cw.ctrlR := by
    rw [getD_eq_drop_getD, ← List.drop_drop, hcw_d2]; rfl
  have hsL := ofFn_ofList_take out κ (by omega)
  have hvL := ofFn_ofList_drop_take out κ κ (by omega)
  have hsR := ofFn_ofList_drop_take out (2 * κ + 1) κ (by omega)
  have hvR := ofFn_ofList_drop_take out (3 * κ + 1) κ (by omega)
  dsimp only [dcfStepWordOut, dcfStepOut, dcfPrgOutEquiv, Equiv.coe_fn_mk]
  rw [hcw_s, hcw_v, hcw_l, hcw_r]
  cases dir <;> cases ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, bitString_signVal, add_zero, Prod.mk.injEq, and_true]
  · exact ⟨hsL, hvL⟩
  · exact ⟨by rw [BitString.ofFn_add, ← hsL], by rw [BitString.ofFn_add, ← hvL]⟩
  · exact ⟨hsR, hvR⟩
  · exact ⟨by rw [BitString.ofFn_add, ← hsR], by rw [BitString.ofFn_add, ← hvR]⟩

private theorem dcfCWWordFromOut_eq {κ : ℕ} (b : Bool) (outB outOther : BitString (4 * κ + 2))
    (t₁ : Bool) (accSum β : BitString κ) (keep : Bool) :
    dcfCWWordFromOut κ (List.ofFn outB) (List.ofFn outOther) (List.ofFn accSum) (List.ofFn β)
        keep =
      encodeDCFCW
        (dcfCWFromPairs
          (if b then dcfPrgOutEquiv κ outOther else dcfPrgOutEquiv κ outB)
          (if b then dcfPrgOutEquiv κ outB else dcfPrgOutEquiv κ outOther)
          t₁ accSum keep β) := by
  have hsBL := ofFn_ofList_take outB κ (by omega)
  have hvBL := ofFn_ofList_drop_take outB κ κ (by omega)
  have hsBR := ofFn_ofList_drop_take outB (2 * κ + 1) κ (by omega)
  have hvBR := ofFn_ofList_drop_take outB (3 * κ + 1) κ (by omega)
  have hsOL := ofFn_ofList_take outOther κ (by omega)
  have hvOL := ofFn_ofList_drop_take outOther κ κ (by omega)
  have hsOR := ofFn_ofList_drop_take outOther (2 * κ + 1) κ (by omega)
  have hvOR := ofFn_ofList_drop_take outOther (3 * κ + 1) κ (by omega)
  have hneg : ∀ x : BitString κ, -x = x := BitString.neg_eq_self
  have hxor_symm : ∀ x y z : Bool, xor x (xor y z) = xor y (xor x z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  dsimp only [dcfCWWordFromOut, encodeDCFCW]
  cases b <;> cases keep <;>
    simp only [↓reduceIte, Bool.false_eq_true, dcfCWFromPairs, dcfPrgOutEquiv, Equiv.coe_fn_mk,
      bitString_signVal, sub_eq_add_neg, hneg, ← ofFn_zero_bitString] <;>
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · rw [BitString.ofFn_add, ← hsBR, ← hsOR]
  · rw [show (0 : BitString κ) + accSum +
          (BitString.ofList κ (((List.ofFn outB).drop (3 * κ + 1)).take κ) +
            BitString.ofList κ (((List.ofFn outOther).drop (3 * κ + 1)).take κ)) =
        (0 + accSum + BitString.ofList κ (((List.ofFn outB).drop (3 * κ + 1)).take κ)) +
          BitString.ofList κ (((List.ofFn outOther).drop (3 * κ + 1)).take κ) by abel]
    rw [BitString.ofFn_add, BitString.ofFn_add, BitString.ofFn_add, ← hvBR, ← hvOR]
  · rfl
  · rw [BitString.ofFn_add, ← hsBL, ← hsOL]
  · rw [show β + accSum + (BitString.ofList κ (((List.ofFn outB).drop κ).take κ) +
          BitString.ofList κ (((List.ofFn outOther).drop κ).take κ)) =
        (β + accSum + BitString.ofList κ (((List.ofFn outB).drop κ).take κ)) +
          BitString.ofList κ (((List.ofFn outOther).drop κ).take κ) by abel]
    rw [BitString.ofFn_add, BitString.ofFn_add, BitString.ofFn_add, ← hvBL, ← hvOL]
  · rfl
  · rw [add_comm (BitString.ofList κ (((List.ofFn outOther).drop (2 * κ + 1)).take κ)),
      BitString.ofFn_add, ← hsBR, ← hsOR]
  · rw [show (0 : BitString κ) + accSum +
          (BitString.ofList κ (((List.ofFn outOther).drop (3 * κ + 1)).take κ) +
            BitString.ofList κ (((List.ofFn outB).drop (3 * κ + 1)).take κ)) =
        (0 + accSum + BitString.ofList κ (((List.ofFn outB).drop (3 * κ + 1)).take κ)) +
          BitString.ofList κ (((List.ofFn outOther).drop (3 * κ + 1)).take κ) by abel]
    rw [BitString.ofFn_add, BitString.ofFn_add, BitString.ofFn_add, ← hvBR, ← hvOR]
  · simp only [hxor_symm]
  · rw [add_comm (BitString.ofList κ ((List.ofFn outOther).take κ)),
      BitString.ofFn_add, ← hsBL, ← hsOL]
  · rw [show β + accSum +
          (BitString.ofList κ (((List.ofFn outOther).drop κ).take κ) +
            BitString.ofList κ (((List.ofFn outB).drop κ).take κ)) =
        (β + accSum + BitString.ofList κ (((List.ofFn outB).drop κ).take κ)) +
          BitString.ofList κ (((List.ofFn outOther).drop κ).take κ) by abel]
    rw [BitString.ofFn_add, BitString.ofFn_add, BitString.ofFn_add, ← hvBL, ← hvOL]
  · simp only [hxor_symm]

private theorem dcfCWOut_bitString_eq {κ : ℕ} (b : Bool) (stB : DCFNode κ)
    (sOther accSum : BitString κ) :
    dcfCWOut id (if b then ⟨sOther, !stB.ctrl⟩ else stB)
        (if b then stB else ⟨sOther, !stB.ctrl⟩) accSum =
      accSum + stB.seed + sOther := by
  have hneg : ∀ x : BitString κ, -x = x := BitString.neg_eq_self
  cases b <;>
    simp only [dcfCWOut, ↓reduceIte, Bool.false_eq_true, bitString_signVal, id_eq, sub_eq_add_neg,
      hneg] <;>
    abel

private theorem dcfGenTailStep_eq_stepFromOut {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2) (b : Bool)
    (stB : DCFNode κ) (sOther accSum : BitString κ) (outOther : BitString (4 * κ + 2))
    (β : BitString κ) (keep : Bool) (accCWs : List Bool)
    (houtO : generator (List.ofFn sOther) = List.ofFn outOther) :
    let outB_s := generator (List.ofFn stB.seed)
    let cw := dcfCWWordFromOut κ outB_s (generator (List.ofFn sOther))
      (List.ofFn accSum) (List.ofFn β) keep
    let step := dcfStepFromOut (dcfWordPRG generator κ) b stB
      (dcfPrgOutEquiv κ outOther) accSum keep β
    let stB' := (dcfStep (dcfWordPRG generator κ) b stB step.fst keep).fst
    dcfGenTailStepApply κ stB.ctrl (List.ofFn accSum) accCWs outB_s
        (generator (List.ofFn sOther)) cw keep =
      ((List.ofFn stB'.seed, stB'.ctrl),
       (List.ofFn step.snd.fst, List.ofFn step.snd.snd),
       accCWs ++ encodeDCFCW step.fst) := by
  set outB : BitString (4 * κ + 2) :=
    BitString.ofList (4 * κ + 2) (generator (List.ofFn stB.seed))
  have houtB : generator (List.ofFn stB.seed) = List.ofFn outB :=
    (BitString.ofFn_ofList (by simp [hlen])).symm
  have hwordB : dcfWordPRG generator κ stB.seed = dcfPrgOutEquiv κ outB := rfl
  dsimp only [dcfGenTailStepApply, dcfStepFromOut, dcfStep]
  rw [houtB, houtO, hwordB]
  set cwT := dcfCWFromPairs
    (if b then dcfPrgOutEquiv κ outOther else dcfPrgOutEquiv κ outB)
    (if b then dcfPrgOutEquiv κ outB else dcfPrgOutEquiv κ outOther)
    (if b then stB.ctrl else !stB.ctrl) accSum keep β
  have hcw : dcfCWWordFromOut κ (List.ofFn outB) (List.ofFn outOther)
      (List.ofFn accSum) (List.ofFn β) keep = encodeDCFCW cwT :=
    dcfCWWordFromOut_eq b outB outOther (if b then stB.ctrl else !stB.ctrl) accSum β keep
  rw [hcw, dcfStepWordOut_eq b outB stB.ctrl cwT keep,
    dcfStepWordOut_eq (!b) outOther (!stB.ctrl) cwT keep]
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
  dsimp only
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [← BitString.ofFn_add, ← BitString.ofFn_add]
  · rw [add_comm (dcfStepOut (!true) (dcfPrgOutEquiv κ outOther) (!stB.ctrl) cwT keep).snd,
      ← BitString.ofFn_add, ← BitString.ofFn_add]

private theorem dcfGenTailStep_foldl_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2) (b : Bool) :
    ∀ {n : ℕ} (stB : DCFNode κ) (sOther accSum : BitString κ) (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (accCWs : List Bool),
      let fin := (List.range n).foldl (dcfGenTailStep generator (κ, α, List.ofFn β))
        ((List.ofFn stB.seed, stB.ctrl), (List.ofFn sOther, List.ofFn accSum), accCWs)
      let res := dcfGenTailParty (dcfWordPRG generator κ) id b stB sOther accSum
        (BitString.ofList n α) β
      dcfGenTailFinish fin =
        accCWs ++ (List.ofFn fun i => encodeDCFCW (res.fst i)).flatten ++ List.ofFn res.snd
  | 0, stB, sOther, accSum, α, _, β, accCWs => by
    dsimp only [List.range_zero, List.foldl_nil, dcfGenTailFinish, dcfGenTailParty]
    rw [List.ofFn_zero, List.flatten_nil, List.append_nil,
      dcfCWOut_bitString_eq b stB sOther accSum, BitString.ofFn_add, BitString.ofFn_add]
  | m + 1, stB, sOther, accSum, α, hα, β, accCWs => by
    cases α with
    | nil => simp at hα
    | cons a₀ αtl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
      have hα0 : BitString.ofList (m + 1) (a₀ :: αtl) 0 = a₀ := rfl
      have hαtl : Fin.tail (BitString.ofList (m + 1) (a₀ :: αtl)) = BitString.ofList m αtl := by
        ext i; rfl
      set outO : BitString (4 * κ + 2) :=
        BitString.ofList (4 * κ + 2) (generator (List.ofFn sOther))
      have houtO : generator (List.ofFn sOther) = List.ofFn outO :=
        (BitString.ofFn_ofList (by simp [hlen])).symm
      have hwordO : dcfWordPRG generator κ sOther = dcfPrgOutEquiv κ outO := rfl
      set step := dcfStepFromOut (dcfWordPRG generator κ) b stB
        (dcfPrgOutEquiv κ outO) accSum a₀ β
      set stB' := (dcfStep (dcfWordPRG generator κ) b stB step.fst a₀).fst
      have hrange :
          (List.range (m + 1)).foldl (dcfGenTailStep generator (κ, a₀ :: αtl, List.ofFn β))
            ((List.ofFn stB.seed, stB.ctrl), (List.ofFn sOther, List.ofFn accSum), accCWs) =
          (List.range m).foldl (dcfGenTailStep generator (κ, αtl, List.ofFn β))
            ((List.ofFn stB'.seed, stB'.ctrl), (List.ofFn step.snd.fst, List.ofFn step.snd.snd),
              accCWs ++ encodeDCFCW step.fst) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hhead :
            dcfGenTailStep generator (κ, a₀ :: αtl, List.ofFn β)
              ((List.ofFn stB.seed, stB.ctrl), (List.ofFn sOther, List.ofFn accSum), accCWs) 0 =
            ((List.ofFn stB'.seed, stB'.ctrl), (List.ofFn step.snd.fst, List.ofFn step.snd.snd),
              accCWs ++ encodeDCFCW step.fst) := by
          simp only [dcfGenTailStep, List.getD_cons_zero]
          exact dcfGenTailStep_eq_stepFromOut generator hlen b stB sOther accSum outO β a₀
            accCWs houtO
        rw [hhead]
        rfl
      have hih := dcfGenTailStep_foldl_eq generator hlen b stB' step.snd.fst step.snd.snd
        αtl hα β (accCWs ++ encodeDCFCW step.fst)
      dsimp only
      rw [hrange, hih]
      simp only [dcfGenTailParty, hα0, hαtl, hwordO, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.flatten_cons, List.append_assoc]
      rfl

private theorem dcfGenTailWord_eq {κ n : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2) (b : Bool)
    (stB : DCFNode κ) (sOther accSum : BitString κ) (α : List Bool) (hα : α.length = n)
    (β : BitString κ) :
    dcfGenTailWord generator κ (List.ofFn stB.seed) stB.ctrl (List.ofFn sOther)
        (List.ofFn accSum) α (List.ofFn β) =
      let res := dcfGenTailParty (dcfWordPRG generator κ) id b stB sOther accSum
        (BitString.ofList n α) β
      (List.ofFn fun i => encodeDCFCW (res.fst i)).flatten ++ List.ofFn res.snd := by
  have h := dcfGenTailStep_foldl_eq generator hlen b stB sOther accSum α hα β []
  simpa only [dcfGenTailWord, hα, List.nil_append] using h

/-- `treeDCFKeyWord` denotes the encoded single-key distribution of `treeDCF` for
`G = BitString κ` (`convert = id`). -/
theorem eval_treeDCFKeyWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (b : Bool) (α β : ℕ → List Bool) (κ n : ℕ)
    (hα : (α κ).length = n) (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDCFKeyWord generator b α β κ) =
      (ProbComp.eval (treeDCFKeyProg (dcfWordPRG generator κ) id b
        (BitString.ofList n (α κ)) (BitString.ofList κ (β κ)))).map encodeDCFTreeKey := by
  simp only [treeDCFKeyWord, treeDCFKeyProg, treeDCF, treeDCFGenOfSeeds,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, _root_.PMF.map_bind]
  congr 1; funext s₀
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, _root_.PMF.map_bind]
  congr 1; funext s₁
  simp only [PMF.map, PMF.pure_bind, Function.comp_def]
  apply congrArg PMF.pure
  have hβ_eq : β κ = List.ofFn (BitString.ofList κ (β κ)) := (BitString.ofFn_ofList hβ).symm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [← ofFn_zero_bitString, hβ_eq]
    rw [dcfGenTailWord_eq generator hlen false ⟨s₀, false⟩ s₁ 0 (α κ) hα]
    have hp := dcfGenTailParty_eq_dcfGenTail (dcfWordPRG generator κ) id false
      ⟨s₀, false⟩ s₁ 0 (BitString.ofList n (α κ)) (BitString.ofList κ (β κ))
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hp
    simp only [encodeDCFTreeKey, hp, List.append_assoc]
  · simp only [↓reduceIte]
    conv_lhs => rw [← ofFn_zero_bitString, hβ_eq]
    rw [dcfGenTailWord_eq generator hlen true ⟨s₁, true⟩ s₀ 0 (α κ) hα]
    have hp := dcfGenTailParty_eq_dcfGenTail (dcfWordPRG generator κ) id true
      ⟨s₁, true⟩ s₀ 0 (BitString.ofList n (α κ)) (BitString.ofList κ (β κ))
    simp only [↓reduceIte, Bool.not_true] at hp
    simp only [encodeDCFTreeKey, hp, List.append_assoc]

private theorem eval_treeDCFKeyWord_zero (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (b : Bool) (α β : ℕ → List Bool) (κ : ℕ)
    (hα : (α κ).length = 0) (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDCFKeyWord generator b α β κ) =
      BitString.uniformList (κ + 0 * (2 * κ + 2) + κ) := by
  rw [eval_treeDCFKeyWord generator hlen b α β κ 0 hα hβ,
    eval_treeDCFKeyProg_eq_hybrid_zero]
  simp_rw [eval_dcfHybridLoop_zero_wrap]
  simp only [Nat.zero_mul, add_zero, BitString.uniformList_add, dcfGenTailParty,
    PMF.bind_bind, PMF.pure_bind, _root_.PMF.map_bind]
  rw [show BitString.uniformList κ = (PMF.uniformOfFintype (BitString κ)).map List.ofFn from rfl,
    PMF.bind_map]
  congr 1; funext sB
  dsimp only [Function.comp_def]
  rw [show (fun sOther : BitString κ =>
        PMF.map encodeDCFTreeKey (PMF.pure
          { initSeed := sB
            cws := (Fin.elim0 : Fin 0 → DCFCW κ (BitString κ))
            cwOut := dcfCWOut id (if b then ⟨sOther, !b⟩ else ⟨sB, b⟩)
              (if b then ⟨sB, b⟩ else ⟨sOther, !b⟩) 0 })) =
      PMF.pure ∘ (fun x => List.ofFn sB ++ x) ∘ List.ofFn ∘ (Equiv.addLeft sB) by
    funext sOther
    simp only [PMF.pure_map, Function.comp_def, encodeDCFTreeKey, List.ofFn_zero,
      List.flatten_nil, List.append_nil, Equiv.coe_addLeft]
    rw [dcfCWOut_bitString_eq b ⟨sB, b⟩ sOther 0, zero_add]]
  change ((PMF.uniformOfFintype (BitString κ)).map
      ((fun x => List.ofFn sB ++ x) ∘ List.ofFn ∘ (Equiv.addLeft sB))) = _
  rw [← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv (Equiv.addLeft sB)]

private theorem dcfAdvancePrefixWord_step {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (st : DCFNode κ) (b a₀ : Bool) (αtl : List Bool) (cw₀ : DCFCW κ (BitString κ))
    (cwsRest : List Bool) (ω' : ℕ) :
    dcfAdvancePrefixWord generator κ (List.ofFn st.seed) st.ctrl (a₀ :: αtl)
        (encodeDCFCW cw₀ ++ cwsRest) (ω' + 1) =
      dcfAdvancePrefixWord generator κ
        (List.ofFn (dcfStep (dcfWordPRG generator κ) b st cw₀ a₀).fst.seed)
        (dcfStep (dcfWordPRG generator κ) b st cw₀ a₀).fst.ctrl αtl cwsRest ω' := by
  dsimp only [dcfAdvancePrefixWord]
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  set outB : BitString (4 * κ + 2) :=
    BitString.ofList (4 * κ + 2) (generator (List.ofFn st.seed))
  have houtB : generator (List.ofFn st.seed) = List.ofFn outB :=
    (BitString.ofFn_ofList (by simp [hlen])).symm
  have hwordB : dcfWordPRG generator κ st.seed = dcfPrgOutEquiv κ outB := rfl
  have hhead : dcfPrefixStep generator (κ, a₀ :: αtl, encodeDCFCW cw₀ ++ cwsRest)
      (List.ofFn st.seed, st.ctrl) 0 =
      (List.ofFn (dcfStep (dcfWordPRG generator κ) b st cw₀ a₀).fst.seed,
       (dcfStep (dcfWordPRG generator κ) b st cw₀ a₀).fst.ctrl) := by
    simp only [dcfPrefixStep, Nat.zero_mul, List.drop_zero, List.getD_cons_zero]
    rw [List.take_left' (length_encodeDCFCW cw₀), houtB, dcfStep, hwordB]
    exact congrArg Prod.fst (dcfStepWordOut_eq b outB st.ctrl cw₀ a₀)
  rw [hhead]
  congr 1
  funext s i
  simp only [dcfPrefixStep, List.getD_cons_succ]
  rw [show (i + 1) * (2 * κ + 2) = (2 * κ + 2) + i * (2 * κ + 2) by ring, ← List.drop_drop,
    List.drop_left' (length_encodeDCFCW cw₀)]

private theorem eval_assemble_bind_eq_hybridStep {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2) (b : Bool)
    (prgOut : BitString (4 * κ + 2)) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DCFNode κ) (accSum : BitString κ)
      (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (f : List Bool → PMF Bool) (pref : List Bool),
      (BitString.uniformList (ω.val * (2 * κ + 2))).bind (fun cwsPrefix =>
        (BitString.uniformList κ).bind (fun accRand =>
          f (treeDCFAssembleWord generator κ stB.ctrl α (List.ofFn β) ω.val
            (List.ofFn stB.seed) cwsPrefix
            (if ω.val = 0 then List.ofFn accSum else accRand) (List.ofFn prgOut)
            |>.drop κ |> (pref ++ ·)))) =
      (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b ω.val stB accSum
        (BitString.ofList n α) β (dcfPrgOutEquiv κ prgOut))).bind
        (fun tail => f (pref ++ (List.ofFn fun i => encodeDCFCW (tail.fst i)).flatten ++
          List.ofFn tail.snd)) := by
  intro n
  induction n with
  | zero => intro ω; exact Fin.elim0 ω
  | succ m ih =>
    intro ω stB accSum α hα β f pref
    cases α with
    | nil => simp at hα
    | cons a₀ αtl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
      have hα0 : BitString.ofList (m + 1) (a₀ :: αtl) 0 = a₀ := rfl
      have hαtl : Fin.tail (BitString.ofList (m + 1) (a₀ :: αtl)) = BitString.ofList m αtl := by
        ext i; rfl
      rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
      · simp only [Fin.val_zero, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
          ↓reduceIte, _root_.PMF.bind_const, dcfHybridStep, ProbComp.eval_pure, hα0, hαtl]
        dsimp only [treeDCFAssembleWord, treeDCFAssembleFromCur, treeDCFAssembleFromCW,
          dcfAdvancePrefixWord]
        simp only [List.range_zero, List.foldl_nil, List.getD_cons_zero, Nat.zero_add,
          List.drop_succ_cons, List.drop_zero, List.append_nil, List.append_assoc,
          List.drop_left' List.length_ofFn]
        set outB : BitString (4 * κ + 2) :=
          BitString.ofList (4 * κ + 2) (generator (List.ofFn stB.seed))
        have houtB : generator (List.ofFn stB.seed) = List.ofFn outB :=
          (BitString.ofFn_ofList (by simp [hlen])).symm
        have hwordB : dcfWordPRG generator κ stB.seed = dcfPrgOutEquiv κ outB := rfl
        set step := dcfStepFromOut (dcfWordPRG generator κ) b stB
          (dcfPrgOutEquiv κ prgOut) accSum a₀ β
        set stB' := (dcfStep (dcfWordPRG generator κ) b stB step.fst a₀).fst
        have hcw_eq : dcfCWWordFromOut κ (generator (List.ofFn stB.seed)) (List.ofFn prgOut)
            (List.ofFn accSum) (List.ofFn β) a₀ = encodeDCFCW step.fst := by
          rw [houtB]
          exact dcfCWWordFromOut_eq b outB prgOut (if b then stB.ctrl else !stB.ctrl) accSum β a₀
        have hstepB : dcfStepWordOut κ (generator (List.ofFn stB.seed)) stB.ctrl
            (encodeDCFCW step.fst) a₀ =
            ((List.ofFn stB'.seed, stB'.ctrl),
             List.ofFn (dcfStep (dcfWordPRG generator κ) b stB step.fst a₀).snd) := by
          rw [houtB, dcfStep, hwordB]
          exact dcfStepWordOut_eq b outB stB.ctrl step.fst a₀
        have hstepO := dcfStepWordOut_eq (!b) prgOut (!stB.ctrl) step.fst a₀
        have hacc_eq :
            List.zipWith xor (List.ofFn accSum)
              (List.zipWith xor
                (List.ofFn (dcfStep (dcfWordPRG generator κ) b stB step.fst a₀).snd)
                (List.ofFn (dcfStepOut (!b) (dcfPrgOutEquiv κ prgOut) (!stB.ctrl)
                  step.fst a₀).snd)) =
            List.ofFn step.snd.snd := by
          dsimp only [step, dcfStepFromOut, dcfStep]
          have haddL : ∀ u v w : BitString κ,
              List.zipWith xor (List.ofFn u) (List.zipWith xor (List.ofFn v) (List.ofFn w)) =
                List.ofFn (u + (v + w)) := fun u v w => by
            rw [← BitString.ofFn_add, ← BitString.ofFn_add]
          have haddR : ∀ u v w : BitString κ,
              List.zipWith xor (List.ofFn u) (List.zipWith xor (List.ofFn v) (List.ofFn w)) =
                List.ofFn (u + (w + v)) := fun u v w => by
            rw [add_comm w v, ← BitString.ofFn_add, ← BitString.ofFn_add]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact haddL _ _ _
          · exact haddR _ _ _
        rw [hcw_eq, hstepB, hstepO, hacc_eq,
          dcfGenTailWord_eq generator hlen b _ _ _ αtl hα β]
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
          List.append_assoc]
        rfl
      · simp only [Fin.val_succ, dcfHybridStep, ProbComp.eval_bind, ProbComp.eval_uniform,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hα0, hαtl, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte]
        rw [show (ω'.val + 1) * (2 * κ + 2) = (2 * κ + 2) + ω'.val * (2 * κ + 2) by ring,
          BitString.uniformList_add, ← map_encodeDCFCW_uniform κ, PMF.bind_bind, PMF.bind_map]
        congr 1; funext cw₀
        dsimp only [Function.comp_def]
        rw [PMF.bind_map]
        dsimp only [Function.comp_def]
        have hstep_body : ∀ (cwsRest accVal : List Bool),
            pref ++ (treeDCFAssembleWord generator κ stB.ctrl (a₀ :: αtl) (List.ofFn β) (ω'.val + 1)
              (List.ofFn stB.seed) (encodeDCFCW cw₀ ++ cwsRest) accVal (List.ofFn prgOut)).drop κ =
            (pref ++ encodeDCFCW cw₀) ++
              (treeDCFAssembleWord generator κ
                (dcfStep (dcfWordPRG generator κ) b stB cw₀ a₀).fst.ctrl αtl (List.ofFn β) ω'.val
                (List.ofFn (dcfStep (dcfWordPRG generator κ) b stB cw₀ a₀).fst.seed)
                cwsRest accVal (List.ofFn prgOut)).drop κ := by
          intro cwsRest accVal
          dsimp only [treeDCFAssembleWord, treeDCFAssembleFromCur, treeDCFAssembleFromCW]
          rw [dcfAdvancePrefixWord_step generator hlen stB b a₀ αtl cw₀ cwsRest ω'.val]
          simp only [List.getD_cons_succ, List.drop_succ_cons, List.append_assoc,
            List.drop_left' List.length_ofFn]
        by_cases hω' : ω'.val = 0
        · rw [_root_.PMF.bind_comm (BitString.uniformList (ω'.val * (2 * κ + 2)))]
          rw [show BitString.uniformList κ =
              (PMF.uniformOfFintype (BitString κ)).map List.ofFn from rfl, PMF.bind_map]
          congr 1; funext accSum'
          dsimp only [Function.comp_def]
          have hih := ih ω' (dcfStep (dcfWordPRG generator κ) b stB cw₀ a₀).fst accSum'
            αtl hα β f (pref ++ encodeDCFCW cw₀)
          have hite : ∀ x : List Bool, (if ω'.val = 0 then List.ofFn accSum' else x) =
              List.ofFn accSum' := fun _ => by simp [hω']
          simp only [hite, _root_.PMF.bind_const] at hih
          convert hih using 1
          · congr 1; funext cwsRest
            exact congrArg f (hstep_body cwsRest (List.ofFn accSum'))
          · congr 1; funext tail
            simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
              List.append_assoc]
        · rw [← _root_.PMF.bind_const (PMF.uniformOfFintype (BitString κ))
              ((BitString.uniformList (ω'.val * (2 * κ + 2))).bind _)]
          congr 1; funext accSum'
          have hih := ih ω' (dcfStep (dcfWordPRG generator κ) b stB cw₀ a₀).fst accSum'
            αtl hα β f (pref ++ encodeDCFCW cw₀)
          have hite : ∀ x : List Bool, (if ω'.val = 0 then List.ofFn accSum' else x) = x :=
            fun _ => by simp [hω']
          simp only [hite] at hih
          convert hih using 1
          · congr 1; funext cwsRest
            congr 1; funext accRand
            exact congrArg f (hstep_body cwsRest accRand)
          · congr 1; funext tail
            simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
              List.append_assoc]

/-- Exact pointwise decomposition linking `treeDCFWordReduction` directly to the typed hybrid
reduction `treeDCFReduction` (at `G = BitString κ`, `convert = id`): indices below `depth κ`
run `treeDCFReduction` with weight `depth κ / dyadicSize (depth κ)`, and padding indices output
`false`. -/
private theorem eval_treeDCFWordReduction_eq_treeDCFReduction
    (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) [NeZero (depth κ)]
    (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ)
    (prgOut : BitString (4 * κ + 2)) (r : Bool) :
    ProbComp.eval (treeDCFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      ((depth κ : ENNReal) / (dyadicSize (depth κ) : ENNReal)) *
        treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList (depth κ) (α κ))
          (BitString.ofList κ (β κ)) (fun key => D κ (encodeDCFTreeKey key))
          (dcfPrgOutEquiv κ prgOut) r +
      ((dyadicSize (depth κ) - depth κ : ℕ) : ENNReal) / (dyadicSize (depth κ) : ENNReal) *
        PMF.pure false r := by
  set m := depth κ
  set M := dyadicSize m
  have hm_pos : 0 < m := NeZero.pos m
  have hle : m ≤ M := (lt_dyadicSize m).le
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hm_pos hle)
  have hβ_eq : β κ = List.ofFn (BitString.ofList κ (β κ)) := (BitString.ofFn_ofList hβ).symm
  have hstep_eq : ∀ ω : Fin m,
      ProbComp.eval (do
        let sB ← BitString.sampleList κ
        let cwsPrefix ← BitString.sampleList (ω.val * (2 * κ + 2))
        let accRand ← BitString.sampleList κ
        D κ (treeDCFAssembleWord generator κ b (α κ) (β κ) ω.val sB cwsPrefix
          (if ω.val = 0 then List.replicate κ false else accRand) (List.ofFn prgOut))) =
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b ω.val ⟨sB, b⟩ 0
          (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
          (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
          ProbComp.eval (D κ (encodeDCFTreeKey
            { initSeed := sB, cws := tail.fst, cwOut := tail.snd })) := by
    intro ω
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
    rw [PMF.bind_map]
    congr 1; funext sB
    dsimp only [Function.comp_def]
    have hpref_restore : ∀ (cwsPrefix accVal : List Bool),
        treeDCFAssembleWord generator κ b (α κ) (β κ) ω.val (List.ofFn sB) cwsPrefix accVal
          (List.ofFn prgOut) =
        List.ofFn sB ++ (treeDCFAssembleWord generator κ b (α κ)
          (List.ofFn (BitString.ofList κ (β κ))) ω.val (List.ofFn sB) cwsPrefix accVal
          (List.ofFn prgOut)).drop κ := by
      intro cwsPrefix accVal
      conv_lhs => rw [hβ_eq]
      dsimp only [treeDCFAssembleWord, treeDCFAssembleFromCur, treeDCFAssembleFromCW]
      simp only [List.append_assoc, List.drop_left' List.length_ofFn]
    have hlin := eval_assemble_bind_eq_hybridStep generator hlen b prgOut ω ⟨sB, b⟩ 0
      (α κ) hα (BitString.ofList κ (β κ)) (fun w => ProbComp.eval (D κ w)) (List.ofFn sB)
    simpa only [encodeDCFTreeKey, ← ofFn_zero_bitString, hpref_restore] using hlin
  have hlhs : ProbComp.eval (treeDCFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      (M : ENNReal)⁻¹ * ∑ j : Fin M,
        (if h : j.val < m then
          ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
            (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b j.val ⟨sB, b⟩ 0
              (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
              (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
              ProbComp.eval (D κ (encodeDCFTreeKey
                { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r
        else PMF.pure false r) := by
    rw [treeDCFWordReduction, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
      PMF.bind_apply]
    simp only [PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin, Finset.mul_sum]
    congr 1; funext j; congr 1
    dsimp only [Function.comp_def]
    by_cases h : j.val < depth κ
    · have hm : j.val < m := h
      simp only [h, hm, ↓reduceDIte, ↓reduceIte]
      exact congrArg (fun p : PMF Bool => p r) (hstep_eq ⟨j.val, hm⟩)
    · have hm : ¬ j.val < m := h
      simp only [h, hm, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure]
  have hred :
      treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList m (α κ))
        (BitString.ofList κ (β κ)) (fun key => D κ (encodeDCFTreeKey key))
        (dcfPrgOutEquiv κ prgOut) r =
      (m : ENNReal)⁻¹ * ∑ i : Fin m,
        ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
          (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b i.val ⟨sB, b⟩ 0
            (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
            (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
            ProbComp.eval (D κ (encodeDCFTreeKey
              { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r := by
    simp only [treeDCFReduction, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin, Finset.mul_sum]
  rw [hlhs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.val < m),
    mul_add]
  congr 1
  · have hlow :
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < m),
          (if h : j.val < m then
            ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
              (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b j.val ⟨sB, b⟩ 0
                (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
                (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
                ProbComp.eval (D κ (encodeDCFTreeKey
                  { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r
          else PMF.pure false r) =
        ∑ i : Fin m,
          ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
            (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b i.val ⟨sB, b⟩ 0
              (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
              (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
              ProbComp.eval (D κ (encodeDCFTreeKey
                { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r := by
      symm
      refine Finset.sum_nbij (fun i : Fin m => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := M)) heq)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro i _; simp [i.isLt]
    rw [hlow, hred, div_eq_mul_inv, mul_right_comm (m : ENNReal), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
        (ENNReal.natCast_ne_top m), one_mul, mul_comm]
  · have hhi :
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.val < m),
          (if h : j.val < m then
            ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
              (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b j.val ⟨sB, b⟩ 0
                (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
                (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
                ProbComp.eval (D κ (encodeDCFTreeKey
                  { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r
          else PMF.pure false r) =
        ((M - m : ℕ) : ENNReal) * PMF.pure false r := by
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.val < m),
          (if h : j.val < m then
            ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
              (ProbComp.eval (dcfHybridStep (dcfWordPRG generator κ) id b j.val ⟨sB, b⟩ 0
                (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
                (dcfPrgOutEquiv κ prgOut))).bind fun tail =>
                ProbComp.eval (D κ (encodeDCFTreeKey
                  { initSeed := sB, cws := tail.fst, cwOut := tail.snd }))) r
          else PMF.pure false r) = PMF.pure false r := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin M => ¬ j.val < m)).card = M - m := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin M))) (p := fun j : Fin M => j.val < m)
        have hlt_card : (Finset.univ.filter (fun j : Fin M => j.val < m)).card = m := by
          have hcard_m : (Finset.univ : Finset (Fin m)).card = m := by simp
          refine Eq.trans ?_ hcard_m
          symm
          refine Finset.card_nbij (fun i : Fin m => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) ?_ ?_ ?_
          · intro i _; simp [i.isLt]
          · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := M)) heq)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hadd
        omega
      rw [hcard]
    rw [hhi, div_eq_mul_inv, mul_right_comm, mul_comm (M : ENNReal)⁻¹]

/-! ### Asymptotic uniform strict-PPT privacy for BGI19/21 DCF -/

private theorem treeDCF_word_advantage_le (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (treeDCFKeyWord generator b α β κ)) (D κ))
        (distinguishingGame (BitString.uniformList (κ + depth κ * (2 * κ + 2) + κ)) (D κ)) ≤
      dyadicSize (depth κ) *
        Game.advantage
          (distinguishingGame (generatorEnsemble generator κ)
            (treeDCFWordReduction generator b depth α β D κ))
          (distinguishingGame (BitString.uniformList (4 * κ + 2))
            (treeDCFWordReduction generator b depth α β D κ)) := by
  by_cases hm0 : depth κ = 0
  · have hα0 : (α κ).length = 0 := hα.trans hm0
    rw [eval_treeDCFKeyWord_zero generator hlen b α β κ hα0 hβ, hm0, Game.advantage_self]
    exact zero_le
  · have : NeZero (depth κ) := ⟨hm0⟩
    set m := depth κ
    set M := dyadicSize m
    have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le m) (lt_dyadicSize m)
    have hreal_true :
        distinguishingGame (generatorEnsemble generator κ)
            (treeDCFWordReduction generator b depth α β D κ) true =
          ((m : ENNReal) / (M : ENNReal)) *
            (treeDCFPRG (dcfWordPRG generator κ)).realExperiment
              (treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList m (α κ))
                (BitString.ofList κ (β κ))
                (fun key => D κ (encodeDCFTreeKey key))) true := by
      simp only [distinguishingGame_eq_bind, generatorEnsemble, BitString.uniformList,
        PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.monad_bind_eq_bind,
        PMF.bind_map, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro seed
      rw [mul_left_comm]
      congr 1
      have hlen_s : (generator (List.ofFn seed)).length = 4 * κ + 2 := by simp [hlen]
      have hof : generator (List.ofFn seed) =
          List.ofFn (BitString.ofList (4 * κ + 2) (generator (List.ofFn seed))) :=
        (BitString.ofFn_ofList hlen_s).symm
      dsimp only [Function.comp_def]
      rw [hof]
      have hpt := eval_treeDCFWordReduction_eq_treeDCFReduction generator hlen b depth α β D κ
        hα hβ (BitString.ofList (4 * κ + 2) (generator (List.ofFn seed))) true
      have hws : treeDCFPRG (dcfWordPRG generator κ) seed =
          dcfPrgOutEquiv κ (BitString.ofList (4 * κ + 2) (generator (List.ofFn seed))) := rfl
      rw [hws]
      simpa only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] using hpt
    have hideal_true :
        distinguishingGame (BitString.uniformList (4 * κ + 2))
            (treeDCFWordReduction generator b depth α β D κ) true =
          ((m : ENNReal) / (M : ENNReal)) *
            PRG.Generator.idealExperiment
              (treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList m (α κ))
                (BitString.ofList κ (β κ))
                (fun key => D κ (encodeDCFTreeKey key))) true := by
      rw [PRG.Generator.idealExperiment, ← uniformOfFintype_map_equiv (dcfPrgOutEquiv κ)]
      simp only [distinguishingGame_eq_bind, BitString.uniformList, PMF.monad_bind_eq_bind,
        PMF.bind_map, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro prgOut
      rw [mul_left_comm]
      congr 1
      dsimp only [Function.comp_def]
      have hpt := eval_treeDCFWordReduction_eq_treeDCFReduction generator hlen b depth α β D κ
        hα hβ prgOut true
      simpa only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] using hpt
    have hq_toReal : ((m : ENNReal) / (M : ENNReal)).toReal = (m : ℝ) / (M : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hadv_word :
        (Game.advantage
          (distinguishingGame (generatorEnsemble generator κ)
            (treeDCFWordReduction generator b depth α β D κ))
          (distinguishingGame (BitString.uniformList (4 * κ + 2))
            (treeDCFWordReduction generator b depth α β D κ)) : ℝ) =
        ((m : ℝ) / (M : ℝ)) *
          (treeDCFPRG (dcfWordPRG generator κ)).advantage
            (treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList m (α κ))
              (BitString.ofList κ (β κ))
              (fun key => D κ (encodeDCFTreeKey key))) := by
      rw [PRG.Generator.advantage_eq_game, Game.coe_advantage, Game.coe_advantage,
        Game.succProbability, Game.succProbability, Game.succProbability, Game.succProbability,
        hreal_true, hideal_true]
      simp only [show ∀ x : ENNReal, (x.toNNReal : ℝ) = x.toReal from fun _ => rfl,
        ENNReal.toReal_mul, hq_toReal, ← mul_sub, abs_mul]
      rw [abs_of_nonneg (by positivity)]
    have htyped := treeDCF_privacy_eq (dcfWordPRG generator κ) id b
      (BitString.ofList m (α κ)) (BitString.ofList κ (β κ))
      (fun key => D κ (encodeDCFTreeKey key))
    have htarget :
        (Game.advantage
          (distinguishingGame (ProbComp.eval (treeDCFKeyWord generator b α β κ)) (D κ))
          (distinguishingGame (BitString.uniformList (κ + m * (2 * κ + 2) + κ)) (D κ)) : ℝ) =
        (m : ℝ) *
          (treeDCFPRG (dcfWordPRG generator κ)).advantage
            (treeDCFReduction (dcfWordPRG generator κ) id b (BitString.ofList m (α κ))
              (BitString.ofList κ (β κ))
              (fun key => D κ (encodeDCFTreeKey key))) := by
      rw [eval_treeDCFKeyWord generator hlen b α β κ m hα hβ,
        ← eval_treeDCFSimKey_map_encode κ m,
        distinguishingGame_eq_bind, distinguishingGame_eq_bind]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
      simpa only [distAdvantage, Experiment.advantage, ProbComp.eval_bind] using htyped
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
    exact_mod_cast (by
      rw [htarget, hadv_word]
      have : (M : ℝ) * ((m : ℝ) / (M : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hM_ne
      rw [← mul_assoc, this] : (Game.advantage _ _ : ℝ) ≤ (M : ℝ) * Game.advantage _ _)

/-- **Asymptotic uniform strict-PPT privacy for BGI19/21's GGM-tree DCF**: given any uniform
`PseudorandomGenerator generator (fun κ => 4 * κ + 2)` and deterministic polynomial-time depth and
comparison-function families `(depth, α, β)`, party `b`'s encoded `BitString κ`-valued DCF key
(`treeDCFKeyWord`) is computationally indistinguishable from a uniform bit string of length
`κ + depth κ * (2 * κ + 2) + κ`. -/
theorem treeDCF_word_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 4 * κ + 2))
    (b : Bool) {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (β κ).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDCFKeyWord generator b α β κ))
      (fun κ => BitString.uniformList (κ + depth κ * (2 * κ + 2) + κ)) := by
  intro D hD
  have hred_ppt : IsPPT encBool (treeDCFWordReduction generator b depth α β D) :=
    isPPT_treeDCFWordReduction b hprg.polyTime hdepth hα hβ hD
  have hneg : Negligible fun κ =>
      Game.advantage
        (distinguishingGame (generatorEnsemble generator κ)
          (treeDCFWordReduction generator b depth α β D κ))
        (distinguishingGame (BitString.uniformList (4 * κ + 2))
          (treeDCFWordReduction generator b depth α β D κ)) :=
    hprg.indistinguishable (treeDCFWordReduction generator b depth α β D) hred_ppt
  have hpoly : PolynomiallyBounded (fun κ => dyadicSize (depth κ)) :=
    (ComputableInPolyTime.unary_dyadicSize.comp hdepth).polynomiallyBounded
  exact negligible_of_eventually_le (hneg.polynomiallyBounded_mul hpoly)
    (Filter.Eventually.of_forall fun κ =>
      treeDCF_word_advantage_le generator hprg.length_eq b depth α β D κ (hα_len κ) (hβ_len κ))

end Asymptotic

end Cslib.Crypto.Protocols.MPC.DCF
