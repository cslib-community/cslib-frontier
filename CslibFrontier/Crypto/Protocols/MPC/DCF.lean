/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Uniform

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

## Scope

`treeDCF_privacy_eq` and `treeDCF_privacy_le` establish concrete finite-type `n`-hop PRG
reduction identities and bounds for `treeDCFReduction` against `treeDCFPRG prg` without an
asymptotic `isPPT` efficiency witness.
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

end Cslib.Crypto.Protocols.MPC.DCF
