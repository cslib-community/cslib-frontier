/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoRL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationMatrix
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Nisan
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.InputBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cheng–Hoza hitting-set-to-derandomization bridge (`RL = L`, `coRL = L`, `BPL = L`)

Formalizes Cheng and Hoza's theorem [ChengHoza2020, Theorem 1.3], [ChengHoza2022, Theorem 1.3]
directly on canonical multi-tape probabilistic and deterministic Turing machines
(`Turing.MultiTapePTM`, `Turing.MultiTapeTM`, `Cslib.Complexity.{L, RL, coRL, BPL}`):

* `Cslib.Complexity.HittingSetGenerator`: space-bounded hitting-set generators for standard-order
  read-once branching programs (`Cslib.BranchingPrograms.ReadOnceProgram n (Fin n) Bool`), with
  explicit seed length `seedLen`, accuracy threshold `eps < 1`, and deterministic space-bounded
  computability of both `seedLen` and individual output bits (`HSGBitQuery`).
* `Cslib.Complexity.identityHSG`: concrete unconditional non-vacuity witness (`seedLen = id`,
  `eps = 0`) certifying that `HittingSetGenerator` is satisfiable on native machines.
* `Cslib.Complexity.RL_eq_L_of_hsg` and `Cslib.Complexity.coRL_eq_L_of_hsg`: any hitting-set
  generator with logarithmic seed length (`O(log n)`) implies `RL enc = L enc` and
  `coRL enc = L enc` (reusing canonical `Cslib.Complexity.coRL` from `Randomized.CoRL`) for every
  injective binary encoding `enc`, via one-sided amplification
  (`Cslib.Complexity.mem_RL_iff_error_le`), coin replay
  (`Turing.MultiTapePTM.replayCoins_inSpace_context`), and seed enumeration
  (`Turing.MultiTapeTM.ComputableInSpace.anyWith`).
* `Cslib.Complexity.BPL_eq_L_of_hsg`: full Cheng–Hoza white-box local-consistency derandomization
  on canonical `MultiTapePTM`s. For any `A ∈ BPL enc`, the compact configuration box defines a
  total read-once branching program `compactCoinProgram` whose transitions are `coinSuccID` and
  whose uniform acceptance probability equals the machine's acceptance probability. Enumerating
  the `2 ^ O(log n) = poly(n)` seeds `z` of a logarithmic-seed hitting-set generator `G`, testing
  exact integer local consistency `6 * N * dist(2 * m * δ_{u,v} + c₀ + c₁, 2 * c) ≤ m` across all
  `N²` layered vertex pairs, and comparing `2 * acceptCountEst(z) > m` decides `A` in deterministic
  logarithmic space. Completeness and soundness follow from
  `Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_estimate_of_hittingSet`.

## Main definitions

* `Cslib.Complexity.HSGBitQuery`, `Cslib.Complexity.encHSGBitQuery`: query record and encoding for
  a single hitting-set generator output bit.
* `Cslib.Complexity.HittingSetGenerator`, `Cslib.Complexity.HittingSetGenerator.HasLogSeedLength`:
  space-bounded ROBP hitting-set generators and logarithmic seed length.
* `Cslib.Complexity.identityHSG`: trivial full-seed (`seedLen n = n`, `eps = 0`) witness.

## Main results

* `Cslib.Complexity.HittingSetGenerator.hits_of_le`: hitting extends to arbitrary finite-state
  programs of length and width at most `n`.
* `Cslib.Complexity.RL_eq_L_of_hsg`: logarithmic-seed HSGs for ROBPs imply `RL enc = L enc`.
* `Cslib.Complexity.coRL_eq_L_of_hsg`: logarithmic-seed HSGs for ROBPs imply `coRL enc = L enc`.
* `Cslib.Complexity.BPL_eq_L_of_hsg`: Cheng–Hoza (CCC 2020, Theorem 1.3; ToC 2022, Theorem 1.3) —
  logarithmic-seed HSGs for ROBPs imply `BPL enc = L enc`.

## References

* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2020]
* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2022]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open _root_.Turing.MultiTapeNTM.ConfigurationGraph _root_.Turing.MultiTapePTM.ConfigurationGraph
open Cslib.BranchingPrograms Finset
open scoped BigOperators

/-! ### 1. Space-bounded ROBP hitting-set generators and `identityHSG` -/

/-- Query arguments for evaluating one output bit of a hitting-set generator: scale parameter
`param`, binary-packed seed `seed`, and output bit position `index`. -/
structure HSGBitQuery where
  /-- Length and width scale parameter `n`. -/
  param : ℕ
  /-- Binary-packed seed `z < 2 ^ seedLen param`. -/
  seed : ℕ
  /-- Output bit index `j < param`. -/
  index : ℕ

/-- Framed binary natural encoding of `HSGBitQuery` in declaration order (`param`, `seed`,
`index`). -/
enc_structure encHSGBitQuery : HSGBitQuery logspace where
  param : encNat, seed : encNat, index : encNat

/-- A **space-bounded hitting-set generator for standard-order read-once branching programs**
[ChengHoza2020, Section 2], [ChengHoza2022]:
for each scale `n`, it maps binary seeds `z < 2 ^ seedLen n` to `n`-bit words
`fun j => bit ⟨n, z, j.val⟩` that hit every `ReadOnceProgram n (Fin n) Bool` with acceptance
probability strictly exceeding `eps < 1`. Both `seedLen` (in `O(log n)` space) and individual
output bits (in space linear in the binary query plus `seedLen param`) are deterministically
computable on canonical multi-tape Turing machines. -/
structure HittingSetGenerator where
  /-- Seed length `s(n)` at scale `n`. -/
  seedLen : ℕ → ℕ
  /-- Output bit `bit ⟨n, z, j⟩` at scale `n`, packed seed `z`, and bit index `j`. -/
  bit : HSGBitQuery → Bool
  /-- Hitting accuracy threshold `ε < 1`: every ROBP with acceptance probability `> ε` is hit. -/
  eps : ℝ
  /-- The accuracy threshold is strictly less than `1`. -/
  eps_lt_one : eps < 1
  /-- Deterministic logarithmic-space computability of `seedLen` in its binary input. -/
  seedLen_inSpace :
    ComputableInSpace seedLen encNat encNat fun n => (encNat n).length
  /-- Deterministic space-bounded computability of each output bit. -/
  bit_inSpace :
    ComputableInSpace bit encHSGBitQuery encBool
      fun q => (encHSGBitQuery q).length + seedLen q.param
  /-- Hitting guarantee on length-`n`, width-`n` standard-order read-once branching programs. -/
  hits : ∀ (n : ℕ) (P : ReadOnceProgram n (Fin n) Bool),
    eps < P.acceptProb → ∃ z < 2 ^ seedLen n, P.eval (fun j => bit ⟨n, z, j.val⟩) = true

/-- A hitting-set generator has **logarithmic seed length** `O(log n)` when
`seedLen n ≤ c * (Nat.log2 n + 1)` for a fixed constant `c`. -/
@[expose] def HittingSetGenerator.HasLogSeedLength (G : HittingSetGenerator) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, G.seedLen n ≤ c * (Nat.log2 n + 1)

/-- Hitting extends to any finite-state read-once branching program whose length `L` and width
`|S|` are both at most `n`. -/
theorem HittingSetGenerator.hits_of_le (G : HittingSetGenerator) {L n : ℕ} {S : Type*}
    [Fintype S] (P : ReadOnceProgram L S Bool) (hL : L ≤ n) (hw : Fintype.card S ≤ n)
    (hprob : G.eps < P.acceptProb) :
    ∃ z < 2 ^ G.seedLen n, P.eval (fun j : Fin L => G.bit ⟨n, z, j.val⟩) = true := by
  have hpad : G.eps < (P.pad hL hw).acceptProb := by
    rw [P.acceptProb_pad hL hw]
    exact hprob
  obtain ⟨z, hz, heval⟩ := G.hits n (P.pad hL hw) hpad
  rw [P.eval_pad hL hw] at heval
  exact ⟨z, hz, heval⟩

private theorem packBits_spec : ∀ (n : ℕ) (x : Fin n → Bool),
    let z := ∑ j : Fin n, if x j then 2 ^ j.val else 0
    z < 2 ^ n ∧ ∀ j : Fin n, z.testBit j.val = x j
  | 0, _ => ⟨by simp, fun j => j.elim0⟩
  | n + 1, x => by
    have ih := packBits_spec n (fun j : Fin n => x j.castSucc)
    set z₀ := ∑ j : Fin n, if x j.castSucc then 2 ^ j.val else 0
    have hsum : (∑ j : Fin (n + 1), if x j then 2 ^ j.val else 0) =
        z₀ + if x (Fin.last n) then 2 ^ n else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, z₀]
    rw [hsum]
    have hlt : z₀ + (if x (Fin.last n) then 2 ^ n else 0) < 2 ^ (n + 1) := by
      rw [pow_succ']
      cases x (Fin.last n) <;> simp <;> omega
    refine ⟨hlt, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.val_last]
      cases hx : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow ih.1
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ih.1]
        rfl
    · simp only [Fin.val_castSucc]
      cases hx : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih.2 i
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt i.isLt]
        exact ih.2 i

/-- **Concrete unconditional witness for `HittingSetGenerator`**: the identity generator
(`seedLen n = n`, `bit ⟨_, z, j⟩ = z.testBit j`, `eps = 0`) enumerating all `2 ^ n` binary strings
of length `n`. Certifies non-vacuity of `HittingSetGenerator` on native Turing machines. -/
def identityHSG : HittingSetGenerator where
  seedLen := id
  bit q := q.seed.testBit q.index
  eps := 0
  eps_lt_one := by norm_num
  seedLen_inSpace := budget_id (.refl _)
  bit_inSpace := by
    have hid : ComputableInSpace (fun q : HSGBitQuery => q) encHSGBitQuery encHSGBitQuery
        fun q => (encHSGBitQuery q).length := budget_id (.refl _)
    have hpair := budget_prod (encHSGBitQuery_seed_budget hid) (encHSGBitQuery_index_budget hid)
    have hbit : ComputableInSpace (fun q : HSGBitQuery => q.seed.testBit q.index)
        encHSGBitQuery encBool fun q => (encHSGBitQuery q).length :=
      budget_comp (g := fun p : ℕ × ℕ => p.1.testBit p.2) natTestBit hpair ⟨32, fun q => by
        have hlen : (encProd encNat encNat (q.seed, q.index)).length ≤
            (encHSGBitQuery q).length := by
          simp only [encHSGBitQuery_apply, encHSGBitQueryFields, length_encProd]; omega
        dsimp only; omega⟩
    exact hbit.mono_le fun q => Nat.le_add_right _ _
  hits n P hprob := by
    obtain ⟨x, hx⟩ := P.acceptProb_pos_iff.mp hprob
    obtain ⟨hlt, hbit⟩ := packBits_spec n x
    refine ⟨∑ j : Fin n, if x j then 2 ^ j.val else 0, hlt, ?_⟩
    have hfun : (fun j : Fin n => (∑ i : Fin n, if x i then 2 ^ i.val else 0).testBit j.val) = x :=
      funext hbit
    rwa [hfun]

@[simp] theorem identityHSG_seedLen (n : ℕ) : identityHSG.seedLen n = n := by rfl

@[simp] theorem identityHSG_bit (q : HSGBitQuery) :
    identityHSG.bit q = q.seed.testBit q.index := by rfl

@[simp] theorem identityHSG_eps : identityHSG.eps = 0 := by rfl

/-! ### 3. Shared logarithmic-space arithmetic helpers -/

private theorem nat_log2_le_of_le_two_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log2 x ≤ k := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two k)

private theorem nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem nat_log2_poly_le (C E n : ℕ) :
    Nat.log2 (C * (n + 2) ^ E + C) ≤ (Nat.size C + 2 * E + 2) * (Nat.log2 n + 1) := by
  have hn : n + 2 ≤ 2 ^ (2 * (Nat.log2 n + 1)) := by
    have h1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
      have := Nat.lt_log2_self (n := n)
      omega
    have h2 : 2 ≤ 2 ^ (Nat.log2 n + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
      omega
    rw [Nat.two_mul, pow_add]
    nlinarith
  have hC : C ≤ 2 ^ Nat.size C := (Nat.lt_size_self C).le
  have hpow : (n + 2) ^ E ≤ 2 ^ (2 * E * (Nat.log2 n + 1)) := by
    calc (n + 2) ^ E ≤ (2 ^ (2 * (Nat.log2 n + 1))) ^ E := Nat.pow_le_pow_left hn E
      _ = 2 ^ (2 * E * (Nat.log2 n + 1)) := by rw [← pow_mul]; congr 1; ring
  have hbound : C * (n + 2) ^ E + C ≤ 2 ^ ((Nat.size C + 2 * E + 2) * (Nat.log2 n + 1)) := by
    have h1 : C * (n + 2) ^ E + C ≤ 2 * (2 ^ Nat.size C * 2 ^ (2 * E * (Nat.log2 n + 1))) := by
      have hge1 : 1 ≤ 2 ^ (2 * E * (Nat.log2 n + 1)) := Nat.one_le_two_pow
      nlinarith [Nat.mul_le_mul hC hpow]
    refine h1.trans ?_
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  exact nat_log2_le_of_le_two_pow hbound

private theorem polyClock_le_mul_pow (d n : ℕ) :
    polyClock d n ≤ 2 ^ (d + 1) * (n + 2) ^ d := by
  unfold polyClock
  have h1 : 2 * (n + 1) ≤ 2 * (n + 2) := by omega
  calc 2 * (2 * (n + 1)) ^ d ≤ 2 * (2 * (n + 2)) ^ d :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 d)
    _ = 2 ^ (d + 1) * (n + 2) ^ d := by rw [mul_pow, pow_succ']; ring

private theorem polyClock_pos (d n : ℕ) : 0 < polyClock d n := by
  unfold polyClock
  have : 0 < (2 * (n + 1)) ^ d := pow_pos (by omega) d
  omega

private theorem len_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpace (fun a : α => (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 :=
  (ComputableInSpace.inputLength enc).mono_le fun _ => Nat.le_succ _

private theorem polyClock_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} (d : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n enc encNat S) :
    ComputableInSpace (fun a => polyClock d (n a)) enc encNat S :=
  budget_natMul (budget_const 2)
    (budget_natPow (budget_natMul (budget_const 2) (budget_natSucc hn)) d)

private theorem ite_lt_false_true_eq_decide_le (a b : ℕ) :
    (if b < a then false else true) = decide (a ≤ b) := by
  by_cases h : b < a
  · simp [h, not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

private theorem budget_natLe {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {f g : α → ℕ} (hf : ComputableInSpace f enc encNat S)
    (hg : ComputableInSpace g enc encNat S) :
    ComputableInSpace (fun a => decide (f a ≤ g a)) enc encBool S :=
  (budget_ite (budget_natLt hg hf) (budget_const (encB := encBool) false)
    (budget_const (encB := encBool) true)).of_enc_eq fun a =>
      congrArg encBool (by
        simp only [decide_eq_true_eq]
        exact (ite_lt_false_true_eq_decide_le (f a) (g a)).symm)

private theorem budget_natDiag {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {f g : α → ℕ} (hf : ComputableInSpace f enc encNat S)
    (hg : ComputableInSpace g enc encNat S) :
    ComputableInSpace (fun a => if f a = g a then 1 else 0) enc encNat S :=
  (budget_ite (budget_natEq hf hg) (budget_const (encB := encNat) 1)
    (budget_const (encB := encNat) 0)).of_enc_eq fun a => by
      congr 1; simp only [decide_eq_true_eq]

private theorem natDist_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {f g : α → ℕ} (hf : ComputableInSpace f enc encNat S)
    (hg : ComputableInSpace g enc encNat S) :
    ComputableInSpace (fun a => Nat.dist (f a) (g a)) enc encNat S :=
  (budget_natAdd (budget_natSub hf hg) (budget_natSub hg hf)).of_enc_eq fun a => by
    congr 1

private theorem hsg_seedLen_poly_le (G : HittingSetGenerator) {cG : ℕ}
    (hG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {C E : ℕ} {f : ℕ → ℕ} (hf : ∀ n, f n ≤ C * (n + 2) ^ E + C) (n : ℕ) :
    G.seedLen (f n) ≤ cG * (Nat.size C + 2 * E + 3) * (Nat.log2 n + 1) := by
  have hlog : Nat.log2 (f n) ≤ (Nat.size C + 2 * E + 2) * (Nat.log2 n + 1) :=
    (nat_log2_mono (hf n)).trans (nat_log2_poly_le C E n)
  calc G.seedLen (f n) ≤ cG * (Nat.log2 (f n) + 1) := hG (f n)
    _ ≤ cG * ((Nat.size C + 2 * E + 2) * (Nat.log2 n + 1) + 1) :=
        Nat.mul_le_mul_left cG (Nat.succ_le_succ hlog)
    _ ≤ cG * ((Nat.size C + 2 * E + 3) * (Nat.log2 n + 1)) := by
        refine Nat.mul_le_mul_left cG ?_
        nlinarith
    _ = cG * (Nat.size C + 2 * E + 3) * (Nat.log2 n + 1) := by ring

private theorem hsg_seedLen_budget (G : HittingSetGenerator) {α : Type} {enc : α ↪ List Bool}
    {S : α → ℕ} {f : α → ℕ} (hf : ComputableInSpace f enc encNat S) :
    ComputableInSpace (fun a => G.seedLen (f a)) enc encNat S :=
  budget_comp_linear G.seedLen_inSpace hf

private theorem hsg_bit_budget (G : HittingSetGenerator) {cG : ℕ}
    (hG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {param seed index : α → ℕ}
    (hparam : ComputableInSpace param enc encNat S)
    (hseed : ComputableInSpace seed enc encNat S)
    (hindex : ComputableInSpace index enc encNat S) :
    ComputableInSpace (fun a => G.bit ⟨param a, seed a, index a⟩) enc encBool S := by
  have hq := encHSGBitQuery_mk_budget hparam hseed hindex
  obtain ⟨cq, hcq⟩ := hq.length_le
  obtain ⟨cp, hcp⟩ := hparam.length_le
  refine budget_comp G.bit_inSpace hq ⟨cq + cG * (cp + 1) + cG, fun a => ?_⟩
  have hlogp : Nat.log2 (param a) ≤ (encNat (param a)).length := by
    rw [length_encNat_eq_size]
    exact nat_log2_le_of_le_two_pow (Nat.lt_size_self (param a)).le
  have hs1 := hcq a
  have hs2 := hcp a
  have hsg := hG (param a)
  dsimp only at hs1 hs2 ⊢
  nlinarith

private theorem length_filter_finRange_eq_card {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).length =
      (Finset.univ.filter fun r : Fin m => p r = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_filter, Finset.mem_univ]

/-! ### 4. Direct HSG → `RL = L` and `coRL = L` on canonical `MultiTapePTM` -/

private theorem exists_amp_exponent {ε : ℝ} (hε : ε < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ε < 1 - (1 / 2 : ℝ) ^ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ε))
  refine ⟨n + 1, by omega, ?_⟩
  have hpos : 0 < 1 - ε := by linarith
  have h1 : 1 / (1 - ε) < (2 : ℝ) ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    cast_linarith
  have h2 : (1 / 2 : ℝ) ^ (n + 1) < 1 - ε := by
    rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hpos]
    simpa only [one_div] using h1
  linarith

/-- **Logarithmic-seed ROBP hitting-set generators imply `RL = L`** [ChengHoza2020]:
if `G` is a space-bounded hitting-set generator for standard-order read-once branching programs
with seed length `O(log n)` and accuracy threshold `ε < 1`, then `RL enc = L enc` for every
injective binary encoding `enc`. -/
theorem RL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : RL enc = L enc := by
  refine Set.Subset.antisymm ?_ L_subset_RL
  intro A hA
  obtain ⟨cG, hcG⟩ := hlog
  obtain ⟨r, hr1, hrε⟩ := exists_amp_exponent G.eps_lt_one
  obtain ⟨k, State, hfin, M, c, hM⟩ := (mem_RL_iff_error_le hr1).mp hA
  let _ : Finite State := hfin
  set d := MultiTapeNTM.logSpaceClockExponent k State c
  let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
  let T (a : α) : ℕ := polyClock d (enc a).length
  have hT_budget : ComputableInSpace T enc encNat S_log :=
    polyClock_budget d (len_inSpace enc)
  have hseedLen_le (a : α) :
      G.seedLen (T a) ≤ cG * (Nat.size (2 ^ (d + 1)) + 2 * d + 3) * S_log a :=
    hsg_seedLen_poly_le G hcG
      (fun n => (polyClock_le_mul_pow d n).trans (Nat.le_add_right _ _)) (enc a).length
  have hnumSeeds : ComputableInSpace (fun a => 2 ^ G.seedLen (T a)) enc encNat S_log :=
    budget_twoPow (hsg_seedLen_budget G hT_budget)
      ⟨cG * (Nat.size (2 ^ (d + 1)) + 2 * d + 3), fun a =>
        (hseedLen_le a).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hT_ctx : ComputableInSpace (fun q : ℕ × α => T q.2) (encProd encNat enc) encNat
      fun q => (encNat q.1).length + S_log q.2 :=
    hT_budget.comp_logSpace_context (ComputableInLogSpace.snd encNat enc)
      (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _
  have hcoin : ComputableInSpace
      (fun q : ℕ × (ℕ × α) => G.bit ⟨T q.2.2, q.2.1, q.1⟩)
      (encProd encNat (encProd encNat enc)) encBool
      fun q => (encNat q.1).length + ((encNat q.2.1).length + S_log q.2.2) := by
    let Bq (q : ℕ × (ℕ × α)) : ℕ :=
      let (j, (z, a)) := q
      (encNat j).length + ((encNat z).length + S_log a)
    have hlogP (p : ℕ × α) : Nat.log2 (encProd encNat enc p).length ≤
        2 * (encNat p.1).length + S_log p.2 + 2 :=
      (log2_length_encProd_le encNat enc p).trans (by dsimp only [S_log]; omega)
    have hparam_q : ComputableInSpace (fun q : ℕ × (ℕ × α) => let (_, (_, a)) := q; T a)
        (encProd encNat (encProd encNat enc)) encNat
        fun q => let (j, (z, a)) := q;
          (encNat j).length + (2 * (encNat z).length + S_log a + 2) :=
      hT_budget.comp_logSpace_context
        ((ComputableInLogSpace.snd encNat enc).comp'
          (ComputableInLogSpace.snd encNat (encProd encNat enc)))
        (.of_le fun _ => by omega) hlogP
    have hseed_q : ComputableInSpace (fun q : ℕ × (ℕ × α) => let (_, (z, _)) := q; z)
        (encProd encNat (encProd encNat enc)) encNat
        fun q => let (j, (z, a)) := q;
          (encNat j).length + (2 * (encNat z).length + S_log a + 2) :=
      (budget_id (enc := encNat) (.refl _)).comp_logSpace_context
        ((ComputableInLogSpace.fst encNat enc).comp'
          (ComputableInLogSpace.snd encNat (encProd encNat enc)))
        (.of_le fun _ => by omega) hlogP
    have hidx_q : ComputableInSpace (fun q : ℕ × (ℕ × α) => q.1)
        (encProd encNat (encProd encNat enc)) encNat
        fun q => let (j, (z, a)) := q;
          (encNat j).length + (2 * (encNat z).length + S_log a + 2) :=
      ((ComputableInLogSpace.fst encNat (encProd encNat enc)).inSpace_context
        (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun q => by
          rcases q with ⟨j, z, a⟩
          have := hlogP (z, a)
          dsimp only at this ⊢; omega
    exact (hsg_bit_budget G hcG hparam_q hseed_q hidx_q).weaken
      (.of_le_linear 2 2 fun ⟨j, z, a⟩ => by dsimp only [Bq]; omega)
  have hrep := M.replayCoins_inSpace_context c (fun a => (hM a).1) hT_ctx hcoin
    fun _ => Nat.le_succ _
  have hany := hnumSeeds.anyWith hrep
  have hmem_DSPACE : A ∈ DSPACE enc Nat.log2 := by
    refine DSPACE_mono_of_le_mul_add (C := 2)
      (s₁ := fun n => (Nat.log2 n + 1) + Nat.log2 n) (fun n => by omega) ?_
    convert setOf_mem_DSPACE_of_computableInSpace hany
      (s := fun n => (Nat.log2 n + 1) + Nat.log2 n) fun _ => le_rfl using 1
    ext a
    simp only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    obtain ⟨hs, t, ht, hacc, hrej⟩ := hM a
    have hpoly := MultiTapeNTM.viewCountBound_log_le_polyClock k State c (enc a).length
    have htime : M.toNTM.RunsInTime (enc a) (T a) :=
      (MultiTapeNTM.runsInTime_of_runsInSpace hs ht).mono hpoly
    constructor
    · intro ha
      obtain ⟨V, hreach, hV, hcard⟩ := M.exists_finset_reachable hs
      have hinit : M.toNTM.initView (enc a) ∈ V := (hreach _).mpr .refl
      have hVle : Fintype.card V ≤ T a := by
        rw [Fintype.card_coe]
        exact hcard.trans hpoly
      have hprob_eq : (M.coinProgram hV hinit (T a)).acceptProb =
          (M.acceptCoins (enc a) (T a) : ℝ) / 2 ^ (T a) := by
        unfold ReadOnceProgram.acceptProb ReadOnceProgram.acceptCount
        congr 2
        classical
        unfold MultiTapePTM.acceptCoins
        exact congrArg Finset.card
          (Finset.filter_congr fun w _ => M.eval_coinProgram_iff hV hinit w)
      have haccT : (2 ^ r - 1) * 2 ^ (T a) ≤ 2 ^ r * M.acceptCoins (enc a) (T a) :=
        (M.two_pow_mul_le_iff ht htime (2 ^ r - 1) (2 ^ r)).mp (hacc ha)
      have hprob_ge : 1 - (1 / 2 : ℝ) ^ r ≤ (M.coinProgram hV hinit (T a)).acceptProb := by
        rw [hprob_eq]
        have hpos2T : (0 : ℝ) < 2 ^ (T a) := by positivity
        have hpos2r : (0 : ℝ) < 2 ^ r := by positivity
        have hcast : ((2 ^ r - 1 : ℕ) : ℝ) * 2 ^ (T a) ≤
            2 ^ r * (M.acceptCoins (enc a) (T a) : ℝ) := by exact_mod_cast haccT
        rw [Nat.cast_sub (Nat.one_le_two_pow)] at hcast
        push_cast at hcast
        have hdiv : ((2 : ℝ) ^ r - 1) / 2 ^ r ≤ (M.acceptCoins (enc a) (T a) : ℝ) / 2 ^ (T a) := by
          rw [div_le_div_iff₀ hpos2r hpos2T]
          linarith
        have heq : ((2 : ℝ) ^ r - 1) / 2 ^ r = 1 - (1 / 2 : ℝ) ^ r := by
          rw [sub_div, div_self hpos2r.ne', one_div, one_div, inv_pow]
        linarith
      obtain ⟨z, hz, heval⟩ := G.hits_of_le (M.coinProgram hV hinit (T a)) le_rfl hVle
        (lt_of_lt_of_le hrε hprob_ge)
      exact ⟨z, hz, (M.eval_coinProgram_iff hV hinit _).mp heval⟩
    · rintro ⟨z, _, hhalt, hout⟩
      by_contra ha
      have hzeroT : M.acceptCoins (enc a) (T a) = 0 :=
        Nat.le_zero.mp (by
          simpa using (M.mul_le_two_pow_iff ht htime 0 1).mp (by simp [hrej ha]))
      have hpos : 0 < M.acceptCoins (enc a) (T a) := by
        classical
        unfold MultiTapePTM.acceptCoins
        exact Finset.card_pos.mpr
          ⟨fun j : Fin (T a) => G.bit ⟨T a, z, j.val⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhalt, hout⟩⟩
      omega
  exact mem_L_iff_mem_DSPACE.mpr hmem_DSPACE

/-- **Logarithmic-seed ROBP hitting-set generators imply `coRL = L`** [ChengHoza2020]. -/
theorem coRL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : coRL enc = L enc := by
  ext A
  rw [mem_coRL_iff_compl_mem_RL, RL_eq_L_of_hsg G hlog enc]
  exact ⟨fun h => compl_compl A ▸ compl_mem_L h, compl_mem_L⟩

/-! ### 5. Compact-box read-once branching program of a fair-coin logspace machine -/

section CompactCoinProgram

variable {k : ℕ} {State : Type} [Fintype State]

/-- Total read-once branching program on the compact configuration box: every ID steps
deterministically via `coinSuccID` and accepts when `bad` holds. -/
private noncomputable def compactCoinProgram (M : MultiTapePTM k Bool State) (B : ℕ) (hB : 0 < B)
    (w : List Bool) (start : Fin (vertexBound (k := k) B)) (n : ℕ) :
    ReadOnceProgram n (Fin (vertexBound (k := k) B)) Bool where
  start := start
  step _ q bit :=
    ⟨coinSuccID M B w.length q.val w[queryIndex (k := k) B q.val]? bit,
      coinSuccID_lt M hB w.length q.val _ bit⟩
  accept q := bad (k := k) (State := State) B w.length q.val

private theorem radix_pos_of_radixExponent (c n : ℕ) :
    0 < radix (radixExponent State c) n :=
  pow_pos (by omega) _

private theorem vertexBound_pos_of_pos {B : ℕ} (hB : 0 < B) :
    0 < vertexBound (k := k) B :=
  pow_pos hB _

private theorem queryIndex_lt {B : ℕ} (hB : 0 < B) (u : ℕ) :
    queryIndex (k := k) B u < B := by
  unfold queryIndex readRegisters Cslib.Radix.component
  rw [Cslib.Radix.digit_eq_div_pow_mod]
  exact (Nat.sub_le _ 1).trans_lt (Nat.mod_lt _ hB)

private theorem eval_compactCoinProgram_iff (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (n : ℕ)
    (y : Fin n → Bool) :
    let B := radix (radixExponent State c) w.length
    have hB : 0 < B := radix_pos_of_radixExponent (State := State) c w.length
    let start : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    (compactCoinProgram M B hB w start n).eval y = true ↔
      (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).Halted ∧
        (M.stepCoins (List.ofFn y) (M.toNTM.initCfg w)).output = [true] := by
  intro B hB start
  let viewAt (t : ℕ) : FiniteCfg k Bool State :=
    ((List.ofFn y).take t).foldl M.viewCoinStep (M.toNTM.initView w)
  have hreach (t : ℕ) :
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (viewAt t) :=
    M.reflTransGen_viewStep_toNTM_iff.mpr ⟨_, rfl⟩
  have hfit (t : ℕ) : Fits B (registers (viewAt t)) :=
    fits_of_runsInSpace c hs (hreach t)
  have hin (t : ℕ) : (viewAt t).input = w := input_of_reachable (hreach t)
  have hpref : ∀ t ≤ n,
      (compactCoinProgram M B hB w start n).prefixState t y =
        ⟨vertexID B (viewAt t), vertexID_lt (hfit t)⟩ := by
    intro t ht
    induction t with
    | zero =>
      apply Fin.ext
      simp only [ReadOnceProgram.prefixState_zero, compactCoinProgram, start, viewAt,
        List.take_zero, List.foldl_nil, vertexID_init]
    | succ t ih =>
      have htn : t < n := Nat.lt_of_succ_le ht
      rw [ReadOnceProgram.prefixState_succ, dite_eq_left htn, ih htn.le]
      apply Fin.ext
      dsimp only [compactCoinProgram]
      have hview : viewAt (t + 1) = M.viewCoinStep (viewAt t) (y ⟨t, htn⟩) := by
        simp only [viewAt, List.take_add_one, List.getElem?_ofFn, dite_eq_left htn,
          Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsucc := coinSuccID_vertexID M (y ⟨t, htn⟩) (hfit t) (hview ▸ hfit (t + 1))
      rw [hin t] at hsucc
      exact hsucc.trans (congrArg (vertexID B) hview.symm)
  have hfin := hpref n le_rfl
  rw [ReadOnceProgram.prefixState_length] at hfin
  rw [ReadOnceProgram.eval, hfin]
  dsimp only [compactCoinProgram]
  have hbad := bad_vertexID (k := k) (hfit n)
  rw [hin n] at hbad
  have hview_n : viewAt n = (List.ofFn y).foldl M.viewCoinStep (M.toNTM.initView w) := by
    have hlen : (List.ofFn y).length ≤ n := by simp only [List.length_ofFn]; exact le_rfl
    simp only [viewAt, List.take_of_length_le hlen]
  rw [hbad, hview_n, M.stepCoins_accepts_iff_foldl_viewCoinStep w (List.ofFn y)]

private theorem acceptProb_compactCoinProgram (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (n : ℕ) :
    let B := radix (radixExponent State c) w.length
    have hB : 0 < B := radix_pos_of_radixExponent (State := State) c w.length
    let start : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    (compactCoinProgram M B hB w start n).acceptProb =
      (M.acceptCoins w n : ℝ) / 2 ^ n := by
  intro B hB start
  unfold ReadOnceProgram.acceptProb ReadOnceProgram.acceptCount
  congr 2
  classical
  unfold MultiTapePTM.acceptCoins
  exact congrArg Finset.card
    (Finset.filter_congr fun y _ => eval_compactCoinProgram_iff M c hs n y)

end CompactCoinProgram

/-! ### 6. Full Cheng–Hoza (CCC 2020 / ToC 2022, Theorem 1.3): HSG → `BPL = L` -/

/-- Packed query `(seed, u, v)` for counting empirical walks from layered vertex `u` to `v`. -/
private structure CHSeedPair where
  /-- Packed seed `z < 2 ^ G.seedLen scale`. -/
  seed : ℕ
  /-- Row-major layered source vertex `u = i * w + q`. -/
  u : ℕ
  /-- Row-major layered target vertex `v = j * w + t`. -/
  v : ℕ

/-- Framed binary natural encoding of `CHSeedPair`. -/
private enc_structure encCHSeedPair : CHSeedPair logspace where
  seed : encNat, u : encNat, v : encNat

/-- Registers for replaying `j - i` steps of `coinSuccID` on a single empirical walk sample. -/
private structure CHWalkRegs where
  /-- Number of steps `j - i` to replay. -/
  bound : ℕ
  /-- Input word length `|enc a|`. -/
  len : ℕ
  /-- Compact configuration radix `B`. -/
  radix : ℕ
  /-- Generator scale parameter `P_scale`. -/
  scale : ℕ
  /-- Packed seed `z`. -/
  seed : ℕ
  /-- Starting bit index in the generator output for layer `i`. -/
  baseBit : ℕ
  /-- Current step counter `0 ≤ stepIdx ≤ bound`. -/
  stepIdx : ℕ
  /-- Current compact vertex ID `< vertexBound B`. -/
  curID : ℕ
  /-- Input position queried by `curID`. -/
  query : ℕ

/-- Framed binary natural encoding of `CHWalkRegs`. -/
private enc_structure encCHWalkRegs : CHWalkRegs logspace where
  bound : encNat, len : encNat, radix : encNat, scale : encNat, seed : encNat,
  baseBit : encNat, stepIdx : encNat, curID : encNat, query : encNat

section ChengHozaBPL

variable {k : ℕ} {State : Type} [Fintype State]

/-- Row-major bijection `LayeredVertex T (Fin w) ≃ Fin ((T + 1) * w)`. -/
private def rowMajorEquiv (T w : ℕ) (hw : 0 < w) :
    LayeredVertex T (Fin w) ≃ Fin ((T + 1) * w) where
  toFun p := ⟨p.1.val * w + p.2.val, by
    have h1 : p.1.val + 1 ≤ T + 1 := p.1.isLt
    have h2 : p.2.val < w := p.2.isLt
    nlinarith⟩
  invFun idx :=
    (⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm (T + 1) w ▸ idx.isLt)⟩,
     ⟨idx.val % w, Nat.mod_lt _ hw⟩)
  left_inv p := by
    rcases p with ⟨i, q⟩
    have hdiv : (i.val * w + q.val) / w = i.val := by
      rw [Nat.mul_comm i.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (i.val * w + q.val) % w = q.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val w

/-- Row-major bijection matching `Fintype.card (Fin w)` in the codomain type. -/
private def rowMajorCardEquiv (T w : ℕ) (hw : 0 < w) :
    LayeredVertex T (Fin w) ≃ Fin ((T + 1) * Fintype.card (Fin w)) :=
  (rowMajorEquiv T w hw).trans
    (Fin.castOrderIso (by rw [Fintype.card_fin])).toEquiv

private theorem rowMajorCardEquiv_val (T w : ℕ) (hw : 0 < w)
    (p : LayeredVertex T (Fin w)) :
    (rowMajorCardEquiv T w hw p).val = p.1.val * w + p.2.val := rfl

private theorem rowMajorCardEquiv_symm_fst (T w : ℕ) (hw : 0 < w)
    (u : Fin ((T + 1) * Fintype.card (Fin w))) :
    ((rowMajorCardEquiv T w hw).symm u).1.val = u.val / w := rfl

private theorem rowMajorCardEquiv_symm_snd (T w : ℕ) (hw : 0 < w)
    (u : Fin ((T + 1) * Fintype.card (Fin w))) :
    ((rowMajorCardEquiv T w hw).symm u).2.val = u.val % w := rfl

private abbrev chT (d len : ℕ) : ℕ := polyClock d len
private abbrev chB (D len : ℕ) : ℕ := radix D len
private abbrev chW (k D len : ℕ) : ℕ := vertexBound (k := k) (chB D len)
private abbrev chN (k d D len : ℕ) : ℕ := (chT d len + 1) * chW k D len
private abbrev chM (k d D K len : ℕ) : ℕ := 144 * K * chN k d D len ^ 4 + 1
private abbrev chScale (k d D K len : ℕ) : ℕ :=
  chN k d D len * chN k d D len * chM k d D K len * chT d len +
    ((chM k d D K len + 1) * chW k D len + 1)

private theorem chScale_poly_bound (k d D K : ℕ) :
    ∃ C E : ℕ, ∀ len : ℕ, chScale k d D K len ≤ C * (len + 2) ^ E + C := by
  let R := Fintype.card (Register k)
  let cT := 2 ^ (d + 1) + 1
  have hT (len : ℕ) : chT d len + 1 ≤ cT * (len + 2) ^ d := by
    have h1 := polyClock_le_mul_pow d len
    have h2 : 1 ≤ (len + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    dsimp only [chT, cT]
    nlinarith
  have hW (len : ℕ) : chW k D len = (len + 2) ^ (D * R) := vertexBound_eq_pow (k := k) D len
  have hN (len : ℕ) : chN k d D len ≤ cT * (len + 2) ^ (d + D * R) := by
    dsimp only [chN]
    rw [hW, pow_add]
    calc (chT d len + 1) * (len + 2) ^ (D * R)
        ≤ (cT * (len + 2) ^ d) * (len + 2) ^ (D * R) := Nat.mul_le_mul_right _ (hT len)
      _ = cT * ((len + 2) ^ d * (len + 2) ^ (D * R)) := by ring
  let cM := 144 * K * cT ^ 4 + 1
  have hM (len : ℕ) : chM k d D K len ≤ cM * (len + 2) ^ (4 * (d + D * R)) := by
    dsimp only [chM, cM]
    have hN4 : chN k d D len ^ 4 ≤ cT ^ 4 * (len + 2) ^ (4 * (d + D * R)) := by
      calc chN k d D len ^ 4 ≤ (cT * (len + 2) ^ (d + D * R)) ^ 4 :=
            Nat.pow_le_pow_left (hN len) 4
        _ = cT ^ 4 * (len + 2) ^ (4 * (d + D * R)) := by
            rw [mul_pow, ← pow_mul, mul_comm (d + D * R) 4]
    have hge1 : 1 ≤ (len + 2) ^ (4 * (d + D * R)) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let E := 7 * (d + D * R)
  let C := cT ^ 3 * cM + (cM + 1) + 1
  refine ⟨C, E, fun len => ?_⟩
  have hbase : 1 ≤ len + 2 := by omega
  have hN1 := hN len
  have hM1 := hM len
  have hT1 : chT d len ≤ cT * (len + 2) ^ d := (Nat.le_succ _).trans (hT len)
  have hW1 : chW k D len ≤ (len + 2) ^ (D * R) := (hW len).le
  have hterm1 : chN k d D len * chN k d D len * chM k d D K len * chT d len ≤
      cT ^ 3 * cM * (len + 2) ^ E := by
    have hmul : chN k d D len * chN k d D len * chM k d D K len * chT d len ≤
        (cT * (len + 2) ^ (d + D * R)) * (cT * (len + 2) ^ (d + D * R)) *
          (cM * (len + 2) ^ (4 * (d + D * R))) * (cT * (len + 2) ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) hM1) hT1
    have hpow_le : (len + 2) ^ (d + D * R) * (len + 2) ^ (d + D * R) *
        (len + 2) ^ (4 * (d + D * R)) * (len + 2) ^ d ≤ (len + 2) ^ E := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right hbase (by dsimp only [E]; omega)
    calc chN k d D len * chN k d D len * chM k d D K len * chT d len
        ≤ cT ^ 3 * cM * ((len + 2) ^ (d + D * R) * (len + 2) ^ (d + D * R) *
            (len + 2) ^ (4 * (d + D * R)) * (len + 2) ^ d) := by linarith
      _ ≤ cT ^ 3 * cM * (len + 2) ^ E := Nat.mul_le_mul_left _ hpow_le
  have hterm2 : (chM k d D K len + 1) * chW k D len + 1 ≤
      ((cM + 1) + 1) * (len + 2) ^ E := by
    have hge1 : 1 ≤ (len + 2) ^ (4 * (d + D * R)) := Nat.one_le_pow _ _ hbase
    have hM2 : chM k d D K len + 1 ≤ (cM + 1) * (len + 2) ^ (4 * (d + D * R)) := by nlinarith
    have hmul := Nat.mul_le_mul hM2 hW1
    have hpow_le : (len + 2) ^ (4 * (d + D * R)) * (len + 2) ^ (D * R) ≤ (len + 2) ^ E := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hbase (by dsimp only [E]; omega)
    have hgeE : 1 ≤ (len + 2) ^ E := Nat.one_le_pow _ _ hbase
    calc (chM k d D K len + 1) * chW k D len + 1
        ≤ (cM + 1) * ((len + 2) ^ (4 * (d + D * R)) * (len + 2) ^ (D * R)) + 1 := by linarith
      _ ≤ (cM + 1) * (len + 2) ^ E + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow_le) 1
      _ ≤ ((cM + 1) + 1) * (len + 2) ^ E := by nlinarith
  have hCsplit : C * (len + 2) ^ E =
      cT ^ 3 * cM * (len + 2) ^ E + ((cM + 1) + 1) * (len + 2) ^ E := by
    dsimp only [C]; ring
  dsimp only [chScale]
  omega

/-- One step of the single-walk replay loop. -/
private noncomputable def chWalkStep (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {β : Type} (w : β → List Bool) (q : CHWalkRegs × β) : Option CHWalkRegs :=
  let r := q.1
  if r.stepIdx < r.bound then
    let bit := G.bit ⟨r.scale, r.seed, r.baseBit + r.stepIdx⟩
    let nextID := coinSuccID M r.radix r.len r.curID (w q.2)[r.query]? bit
    some ⟨r.bound, r.len, r.radix, r.scale, r.seed, r.baseBit, r.stepIdx + 1, nextID,
      queryIndex (k := k) r.radix nextID⟩
  else none

private theorem chWalkStep_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1))
    {β : Type} {encB : β ↪ List Bool} {w : β → List Bool} {S : β → ℕ}
    (hbit : ComputableInSpace (fun q : ℕ × β => (w q.2)[q.1]?) (encProd encNat encB)
      (encOption encBool) fun q => (encNat q.1).length + S q.2)
    (hlog : ∀ b, Nat.log2 (encB b).length ≤ S b) :
    ComputableInSpace (chWalkStep M G w) (encProd encCHWalkRegs encB) (encOption encCHWalkRegs)
      fun q => (encCHWalkRegs q.1).length + S q.2 := by
  let Bq (q : CHWalkRegs × β) : ℕ := (encCHWalkRegs q.1).length + S q.2
  have hreg : ComputableInSpace (fun q : CHWalkRegs × β => q.1) (encProd encCHWalkRegs encB)
      encCHWalkRegs Bq :=
    ((ComputableInLogSpace.fst encCHWalkRegs encB).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun q => by
        dsimp only [Bq]; linarith [hlog q.2]
  have hsym : ComputableInSpace (fun q : CHWalkRegs × β => (w q.2)[q.1.query]?)
      (encProd encCHWalkRegs encB) (encOption encBool) Bq :=
    hbit.comp_logSpace_context (f := fun q : CHWalkRegs × β => (q.1.query, q.2)) (by fun_prop)
      (.of_le fun q => by
        simp only [encCHWalkRegs_apply, encCHWalkRegsFields, length_encProd]; omega)
      hlog
  have hbound := encCHWalkRegs_bound_budget hreg
  have hlen := encCHWalkRegs_len_budget hreg
  have hradix := encCHWalkRegs_radix_budget hreg
  have hscale := encCHWalkRegs_scale_budget hreg
  have hseed := encCHWalkRegs_seed_budget hreg
  have hbase := encCHWalkRegs_baseBit_budget hreg
  have hidx := encCHWalkRegs_stepIdx_budget hreg
  have hcur := encCHWalkRegs_curID_budget hreg
  have hcoin : ComputableInSpace
      (fun q : CHWalkRegs × β => G.bit ⟨q.1.scale, q.1.seed, q.1.baseBit + q.1.stepIdx⟩)
      (encProd encCHWalkRegs encB) encBool Bq :=
    hsg_bit_budget G hcG hscale hseed (budget_natAdd hbase hidx)
  have hnext := coinSuccID_budget M hradix hlen hcur hsym hcoin
  have hqnext := queryIndex_budget (k := k) hradix hnext
  exact (budget_ite (budget_natLt hidx hbound)
    (budget_optionSome (encCHWalkRegs_mk_budget hbound hlen hradix hscale hseed hbase
      (budget_natSucc hidx) hnext hqnext))
    (budget_const none)).of_enc_eq fun q => by
      dsimp only [chWalkStep]
      by_cases h : q.1.stepIdx < q.1.bound <;> simp [h]

/-- Pure specification of replaying `steps` coin transitions from vertex ID `startID`. -/
private noncomputable def chWalkID (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) (B scale seed baseBit startID : ℕ) : ℕ → ℕ
  | 0 => startID
  | t + 1 =>
    let cur := chWalkID M G w B scale seed baseBit startID t
    coinSuccID M B w.length cur w[queryIndex (k := k) B cur]? (G.bit ⟨scale, seed, baseBit + t⟩)

private theorem chWalkID_lt (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) {B : ℕ} (hB : 0 < B) (scale seed baseBit startID : ℕ)
    (hstart : startID < vertexBound (k := k) B) (t : ℕ) :
    chWalkID M G w B scale seed baseBit startID t < vertexBound (k := k) B := by
  cases t with
  | zero => exact hstart
  | succ t => exact coinSuccID_lt M hB w.length _ _ _

private theorem chWalkID_eq_runBetween (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (w : List Bool) {B : ℕ} (hB : 0 < B) (start : Fin (vertexBound (k := k) B))
    (T scale seed baseBit : ℕ) (i j : Fin (T + 1)) (q : Fin (vertexBound (k := k) B))
    (hij : i.val ≤ j.val) (y : Fin T → Bool)
    (hy : ∀ (t : ℕ) (ht : i.val + t < j.val),
      G.bit ⟨scale, seed, baseBit + t⟩ = y ⟨i.val + t, by have := j.isLt; omega⟩) :
    chWalkID M G w B scale seed baseBit q.val (j.val - i.val) =
      ((compactCoinProgram M B hB w start T).runBetween i j q y).val := by
  have hgen : ∀ d (hd : i.val + d ≤ j.val),
      chWalkID M G w B scale seed baseBit q.val d =
        ((compactCoinProgram M B hB w start T).runBetween i
          ⟨i.val + d, by have := j.isLt; omega⟩ q y).val := by
    intro d hd
    induction d with
    | zero =>
      simp only [chWalkID, Nat.add_zero, Fin.eta, ReadOnceProgram.runBetween_self]
    | succ d ih =>
      have hlt : i.val + d < j.val := by omega
      have hltT : i.val + d < T := by have := j.isLt; omega
      rw [chWalkID, ih (by omega), hy d hlt]
      unfold ReadOnceProgram.runBetween
      have hsub1 : (i.val + (d + 1)) - i.val = d + 1 := by omega
      have hsub2 : (i.val + d) - i.val = d := by omega
      rw [hsub1, hsub2, Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc, dite_eq_left hltT, compactCoinProgram]
  have h := hgen (j.val - i.val) (Nat.add_sub_cancel' hij).le
  have hadd : i.val + (j.val - i.val) = j.val := Nat.add_sub_cancel' hij
  simp only [hadd, Fin.eta] at h
  exact h

private theorem abs_nat_sub_eq_dist (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = (Nat.dist a b : ℝ) := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have hR : (a : ℝ) ≤ b := Nat.cast_le.mpr h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have hlt : b ≤ a := Nat.le_of_not_ge h
    have hR : (b : ℝ) ≤ a := Nat.cast_le.mpr hlt
    rw [Nat.sub_eq_zero_of_le hlt, Nat.add_zero, Nat.cast_sub hlt, abs_of_nonneg (by linarith)]

/-- Pure single-walk predicate for sample `r` of seed-pair `sp` on instance `a`. -/
private noncomputable def chWalkTarget (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × (CHSeedPair × α)) : Bool :=
  let (r, (sp, a)) := p
  let len := (enc a).length
  let i := sp.u / chW k D len
  let q0 := sp.u % chW k D len
  let j := sp.v / chW k D len
  let t := sp.v % chW k D len
  let baseBit := (((sp.u * chN k d D len + sp.v) * chM k d D K len + r) * chT d len + i)
  if i ≤ j then
    decide (chWalkID M G (enc a) (chB D len) (chScale k d D K len) sp.seed baseBit q0 (j - i) = t)
  else false

/-- Empirical walk count for seed-pair `sp` across `r < chM`. -/
private noncomputable def chEmpCount (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : CHSeedPair × α) : ℕ :=
  (List.range (chM k d D K (enc p.2).length)).countP fun r =>
    chWalkTarget M G d D K enc (r, p)

/-- Local-consistency check on flattened pair index `idx < N * N`. -/
private noncomputable def chLocalEntryOK (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (q : ℕ × (ℕ × α)) : Bool :=
  let (idx, (z, a)) := q
  let len := (enc a).length
  let N := chN k d D len
  let w := chW k D len
  let B := chB D len
  let m := chM k d D K len
  let u := idx / N
  let v := idx % N
  let i := u / w
  let st := u % w
  let cCur := chEmpCount M G d D K enc (⟨z, u, v⟩, a)
  let diag := if u = v then 1 else 0
  if i < chT d len then
    let sym := (enc a)[queryIndex (k := k) B st]?
    let q0 := coinSuccID M B len st sym false
    let q1 := coinSuccID M B len st sym true
    let c0 := chEmpCount M G d D K enc (⟨z, (i + 1) * w + q0, v⟩, a)
    let c1 := chEmpCount M G d D K enc (⟨z, (i + 1) * w + q1, v⟩, a)
    let lhs := 2 * m * diag + c0 + c1
    let rhs := 2 * cCur
    decide (6 * N * Nat.dist lhs rhs ≤ m)
  else
    decide (12 * N * Nat.dist (m * diag) cCur ≤ m)

/-- All-pairs local consistency check for seed `z` on instance `a`. -/
private noncomputable def chIsLC (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × α) : Bool :=
  !((List.range (chN k d D (enc p.2).length * chN k d D (enc p.2).length)).any fun idx =>
    !(chLocalEntryOK M G d D K enc (idx, p)))

/-- Acceptance-count term for final state `t < chW`. -/
private noncomputable def chAccTerm (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (q : ℕ × (ℕ × α)) : ℕ :=
  let (t, (z, a)) := q
  let len := (enc a).length
  if bad (k := k) (State := State) (chB D len) len t then
    chEmpCount M G d D K enc
      (⟨z, startID M.toNTM (chB D len), chT d len * chW k D len + t⟩, a)
  else 0

/-- Empirical acceptance count estimate summed over accepting final states. -/
private noncomputable def chAcceptCountEst (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (d D K : ℕ) {α : Type} (enc : α ↪ List Bool) (p : ℕ × α) : ℕ :=
  ∑ t ∈ Finset.range (chW k D (enc p.2).length), chAccTerm M G d D K enc (t, p)

private theorem chSchedule_budgets {α : Type} (enc : α ↪ List Bool) (k d D K : ℕ) :
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpace (fun a => chT d (enc a).length) enc encNat S_log ∧
    ComputableInSpace (fun a => chB D (enc a).length) enc encNat S_log ∧
    ComputableInSpace (fun a => chW k D (enc a).length) enc encNat S_log ∧
    ComputableInSpace (fun a => chN k d D (enc a).length) enc encNat S_log ∧
    ComputableInSpace (fun a => chM k d D K (enc a).length) enc encNat S_log ∧
    ComputableInSpace (fun a => chScale k d D K (enc a).length) enc encNat S_log := by
  have hlen := len_inSpace enc
  have hT : ComputableInSpace (fun a => chT d (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := polyClock_budget d hlen
  have hB : ComputableInSpace (fun a => chB D (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := radix_budget D hlen
  have hW : ComputableInSpace (fun a => chW k D (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := vertexBound_budget (k := k) hB
  have hN : ComputableInSpace (fun a => chN k d D (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 := budget_natMul (budget_natSucc hT) hW
  have hm : ComputableInSpace (fun a => chM k d D K (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 :=
    budget_natSucc (budget_natMul (budget_const (144 * K)) (budget_natPow hN 4))
  have hSc : ComputableInSpace (fun a => chScale k d D K (enc a).length) enc encNat
      fun a => Nat.log2 (enc a).length + 1 :=
    budget_natAdd
      (budget_natMul (budget_natMul (budget_natMul hN hN) hm) hT)
      (budget_natSucc (budget_natMul (budget_natSucc hm) hW))
  exact ⟨hT, hB, hW, hN, hm, hSc⟩

private theorem chWalkTarget_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpace (chWalkTarget M G d D K enc)
      (encProd encNat (encProd encCHSeedPair enc)) encBool
      fun p => let (r, (sp, a)) := p;
        (encNat r).length + ((encCHSeedPair sp).length + S_log a) := by
  intro D S_log
  obtain ⟨hT_S, hB_S, hW_S, hN_S, hm_S, hScale_S⟩ := chSchedule_budgets enc k d D K
  have hlen_S := len_inSpace enc
  have hB_pos (a : α) : 0 < chB D (enc a).length :=
    radix_pos_of_radixExponent (State := State) c (enc a).length
  have hW_pos (a : α) : 0 < chW k D (enc a).length :=
    vertexBound_pos_of_pos (k := k) (hB_pos a)
  let β := ℕ × (CHSeedPair × α)
  let encB : β ↪ List Bool := encProd encNat (encProd encCHSeedPair enc)
  let SB (p : β) : ℕ :=
    let (r, (sp, a)) := p
    2 * (encNat r).length + 2 * (encCHSeedPair sp).length + S_log a + 4
  have hlogB (p : β) : Nat.log2 (encB p).length ≤ SB p := by
    rcases p with ⟨r, sp, a⟩
    have h1 := log2_length_encProd_le encNat (encProd encCHSeedPair enc) (r, (sp, a))
    have h2 := log2_length_encProd_le encCHSeedPair enc (sp, a)
    dsimp only [encB, SB, S_log] at h1 h2 ⊢
    omega
  have hlift {f : α → ℕ} (hf : ComputableInSpace f enc encNat S_log) :
      ComputableInSpace (fun p : β => let (_, (_, a)) := p; f a) encB encNat SB :=
    (hf.comp_logSpace
      ((ComputableInLogSpace.snd encCHSeedPair enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encCHSeedPair enc)))).weaken
      ⟨2, fun ⟨r, sp, a⟩ => by
        have := hlogB (r, (sp, a))
        dsimp only [SB, encB] at this ⊢; omega⟩
  have hr_B : ComputableInSpace (fun p : β => p.1) encB encNat SB :=
    ((ComputableInLogSpace.fst encNat (encProd encCHSeedPair enc)).inSpace_context
      (.of_le fun ⟨_, _, _⟩ => Nat.le_add_right _ _)).mono_le fun ⟨r, sp, a⟩ => by
        have := log2_length_encProd_le encCHSeedPair enc (sp, a)
        dsimp only [SB, S_log] at this ⊢; omega
  have hsp_B : ComputableInSpace (fun p : β => let (_, (sp, _)) := p; sp)
      encB encCHSeedPair SB :=
    ((budget_id (enc := encCHSeedPair) (.refl _)).comp_logSpace
      ((ComputableInLogSpace.fst encCHSeedPair enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encCHSeedPair enc)))).weaken
      ⟨2, fun ⟨r, sp, a⟩ => by
        have := hlogB (r, (sp, a))
        dsimp only [SB, encB] at this ⊢; omega⟩
  have hlen_B := hlift hlen_S
  have hT_B := hlift hT_S
  have hB_B := hlift hB_S
  have hW_B := hlift hW_S
  have hN_B := hlift hN_S
  have hm_B := hlift hm_S
  have hScale_B := hlift hScale_S
  have hseed_B := encCHSeedPair_seed_budget hsp_B
  have hu_B := encCHSeedPair_u_budget hsp_B
  have hv_B := encCHSeedPair_v_budget hsp_B
  have hi_B := budget_natDiv hu_B hW_B
  have hq0_B := budget_natMod hu_B hW_B
  have hj_B := budget_natDiv hv_B hW_B
  have ht_B := budget_natMod hv_B hW_B
  have hsteps_B := budget_natSub hj_B hi_B
  have hbase_B := budget_natAdd
    (budget_natMul
      (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hu_B hN_B) hv_B) hm_B)
        hr_B)
      hT_B)
    hi_B
  have hqInit_B := queryIndex_budget (k := k) hB_B hq0_B
  have hinit_B : ComputableInSpace (fun p : β =>
      let (r, (sp, a)) := p
      let len := (enc a).length
      (⟨sp.v / chW k D len - sp.u / chW k D len, len, chB D len, chScale k d D K len, sp.seed,
        (((sp.u * chN k d D len + sp.v) * chM k d D K len + r) * chT d len +
          sp.u / chW k D len),
        0, sp.u % chW k D len, queryIndex (k := k) (chB D len) (sp.u % chW k D len)⟩ :
        CHWalkRegs))
      encB encCHWalkRegs SB :=
    encCHWalkRegs_mk_budget hsteps_B hlen_B hB_B hScale_B hseed_B hbase_B (budget_const 0)
      hq0_B hqInit_B
  have hbit_B : ComputableInSpace (fun q : ℕ × β => let (pos, (_, (_, a))) := q; (enc a)[pos]?)
      (encProd encNat encB) (encOption encBool)
      fun q => (encNat q.1).length + SB q.2 :=
    (ComputableInSpace.inputBit enc).comp_logSpace_context
      (f := fun q : ℕ × β => let (pos, (_, (_, a))) := q; (pos, a))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (((ComputableInLogSpace.snd encCHSeedPair enc).comp'
          (ComputableInLogSpace.snd encNat (encProd encCHSeedPair enc))).comp'
          (ComputableInLogSpace.snd encNat encB)))
      (.of_le fun ⟨_, _, _, _⟩ => by dsimp only [SB, S_log]; omega)
      hlogB
  have hstep_B := chWalkStep_inSpace M G hcG
    (w := fun p : β => let (_, (_, a)) := p; enc a) hbit_B hlogB
  let regsAt (p : β) (s : ℕ) : CHWalkRegs :=
    let (r, (sp, a)) := p
    let len := (enc a).length
    let cur := chWalkID M G (enc a) (chB D len) (chScale k d D K len) sp.seed
      ((((sp.u * chN k d D len + sp.v) * chM k d D K len + r) * chT d len +
        sp.u / chW k D len)) (sp.u % chW k D len) s
    ⟨sp.v / chW k D len - sp.u / chW k D len, len, chB D len, chScale k d D K len, sp.seed,
      (((sp.u * chN k d D len + sp.v) * chM k d D K len + r) * chT d len +
        sp.u / chW k D len),
      s, cur, queryIndex (k := k) (chB D len) cur⟩
  obtain ⟨cInit, hcInit⟩ := hinit_B.length_le
  obtain ⟨cB, hcB⟩ := hB_B.length_le
  obtain ⟨cW, hcW⟩ := hW_B.length_le
  let Kreg := cInit + cB + cW + 2
  have hT_regs (p : β) (s : ℕ)
      (hs : s ≤ let (_, (sp, a)) := p;
        sp.v / chW k D (enc a).length - sp.u / chW k D (enc a).length) :
      (encCHWalkRegs (regsAt p s)).length + SB p ≤ (18 * Kreg + 2) * (SB p + 1) + 20 := by
    rcases p with ⟨r, sp, a⟩
    have h0 := hcInit (r, (sp, a))
    have h1 := hcB (r, (sp, a))
    have h2 := hcW (r, (sp, a))
    have hcur_lt : (regsAt (r, (sp, a)) s).curID < chW k D (enc a).length :=
      chWalkID_lt M G (enc a) (hB_pos a) _ _ _ _ (Nat.mod_lt _ (hW_pos a)) s
    have hq_lt : (regsAt (r, (sp, a)) s).query < chB D (enc a).length :=
      queryIndex_lt (hB_pos a) _
    have hs_len : (encNat s).length ≤ (encNat (regsAt (r, (sp, a)) s).bound).length :=
      length_encNat_mono hs
    have hcur_len : (encNat (regsAt (r, (sp, a)) s).curID).length ≤
        (encNat (chW k D (enc a).length)).length := length_encNat_mono hcur_lt.le
    have hq_len : (encNat (regsAt (r, (sp, a)) s).query).length ≤
        (encNat (chB D (enc a).length)).length := length_encNat_mono hq_lt.le
    simp only [regsAt, encCHWalkRegs_apply, encCHWalkRegsFields,
      length_encProd] at h0 hcur_len hq_len hs_len ⊢
    dsimp only [Kreg] at *
    nlinarith
  have hloop := ComputableInSpace.loopWith
    (step := chWalkStep M G fun p : β => let (_, (_, a)) := p; enc a)
    (T := fun q => (encCHWalkRegs q.1).length + SB q.2)
    (B := fun p => (18 * Kreg + 2) * (SB p + 1) + 20)
    regsAt (fun p => let (_, (sp, a)) := p;
      sp.v / chW k D (enc a).length - sp.u / chW k D (enc a).length)
    hinit_B hstep_B
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨r, sp, a⟩ s hs => by simp only [chWalkStep, regsAt, ite_eq_left hs, chWalkID])
    (fun ⟨_, _, _⟩ => by simp only [chWalkStep, regsAt, Nat.lt_irrefl, ↓reduceIte])
    hT_regs
  have hloop_SB : ComputableInSpace
      (fun p : β => regsAt p (let (_, (sp, a)) := p;
        sp.v / chW k D (enc a).length - sp.u / chW k D (enc a).length))
      encB encCHWalkRegs SB :=
    hloop.weaken ⟨18 * Kreg + 25, fun p => by
      have := hlogB p
      dsimp only
      nlinarith⟩
  have hcurFin := encCHWalkRegs_curID_budget hloop_SB
  have hle_ij : ComputableInSpace
      (fun p : β => let (_, (sp, a)) := p;
        decide (sp.u / chW k D (enc a).length ≤ sp.v / chW k D (enc a).length))
      encB encBool SB :=
    (budget_ite (budget_natLt hj_B hi_B) (budget_const false) (budget_const true)).of_enc_eq
      fun ⟨_, sp, a⟩ => by
        congr 1
        by_cases h : sp.v / chW k D (enc a).length < sp.u / chW k D (enc a).length
        · simp [h, not_le.mpr h]
        · simp [h, Nat.le_of_not_lt h]
  have hres := budget_ite hle_ij (budget_natEq hcurFin ht_B) (budget_const false)
  exact (hres.of_enc_eq fun ⟨r, sp, a⟩ => by
    dsimp only [chWalkTarget, regsAt]
    by_cases h : sp.u / chW k D (enc a).length ≤ sp.v / chW k D (enc a).length <;> simp [h]).weaken
    ⟨4, fun ⟨r, sp, a⟩ => by dsimp only [SB]; omega⟩

private theorem chEmpCount_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpace (chEmpCount M G d D K enc) (encProd encCHSeedPair enc) encNat
      fun p => (encCHSeedPair p.1).length + S_log p.2 := by
  intro D S_log
  obtain ⟨_, _, _, _, hm_S, _⟩ := chSchedule_budgets enc k d D K
  have hm_sp : ComputableInSpace (fun p : CHSeedPair × α => chM k d D K (enc p.2).length)
      (encProd encCHSeedPair enc) encNat fun p => (encCHSeedPair p.1).length + S_log p.2 :=
    hm_S.comp_logSpace_context (ComputableInLogSpace.snd encCHSeedPair enc)
      (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _
  exact (hm_sp.countWith (chWalkTarget_inSpace M G hcG c d K enc)).weaken ⟨3, fun p => by
    have := log2_length_encProd_le encCHSeedPair enc p
    dsimp only [S_log] at this ⊢
    omega⟩

private theorem chEmpCount_eval_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α γ : Type} {enc : α ↪ List Bool} {encG : γ ↪ List Bool} {SG : γ → ℕ} {getA : γ → α}
    (hgetA : ComputableInLogSpace getA encG enc)
    (hlogG : ∀ q, Nat.log2 (encG q).length ≤ SG q)
    (hS_le : ∀ q, Nat.log2 (enc (getA q)).length + 1 ≤ SG q)
    {sp : γ → CHSeedPair} (hsp : ComputableInSpace sp encG encCHSeedPair SG) :
    ComputableInSpace (fun q => chEmpCount M G d (radixExponent State c) K enc (sp q, getA q))
      encG encNat SG := by
  have hg := (chEmpCount_inSpace M G hcG c d K enc).comp_logSpace_context
    (f := fun p : CHSeedPair × γ => (p.1, getA p.2))
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
      (hgetA.comp' (ComputableInLogSpace.snd _ _)))
    (.of_le fun p => by dsimp only; linarith [hS_le p.2]) hlogG
  exact (bindWith hsp hg).weaken ⟨3, fun q => by have := hlogG q; dsimp only; omega⟩

private theorem chEmpCount_eq (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ)
    (u v : Fin ((chT d (enc a).length + 1) *
      Fintype.card (Fin (chW k (radixExponent State c) (enc a).length)))) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) =
      P.empiricalWalkCount eV (chM k d D K len) gVec (eV.symm u) (eV.symm v) := by
  intro D len hB hW start P eV Nc gVec
  have hNc : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  unfold chEmpCount ReadOnceProgram.empiricalWalkCount
  rw [List.countP_eq_length_filter]
  have hbij : (List.range (chM k d D K len)).filter
        (fun r => chWalkTarget M G d D K enc (r, (⟨z, u.val, v.val⟩, a))) =
      ((List.finRange (chM k d D K len)).filter fun r : Fin (chM k d D K len) =>
        P.reaches (eV.symm u) (eV.symm v)
          (fun j : Fin (chT d len) =>
            gVec (blockIndex Nc (chM k d D K len) (chT d len) u v r j))).map
        Fin.val := by
    have hfinRange : (List.finRange (chM k d D K len)).map Fin.val =
        List.range (chM k d D K len) :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hfinRange, List.filter_map]
    congr 1
    refine List.filter_congr fun r _ => ?_
    dsimp only [Function.comp_apply, chWalkTarget, ReadOnceProgram.reaches]
    have hui : (eV.symm u).1.val = u.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW u
    have huq : (eV.symm u).2.val = u.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW u
    have hvj : (eV.symm v).1.val = v.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW v
    have hvt : (eV.symm v).2.val = v.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW v
    by_cases hij : u.val / chW k D len ≤ v.val / chW k D len
    · have hij' : (eV.symm u).1 ≤ (eV.symm v).1 := Fin.le_def.mpr (by rw [hui, hvj]; exact hij)
      rw [ite_eq_left hij, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      have hwalk := chWalkID_eq_runBetween M G (enc a) hB start (chT d len)
        (chScale k d D K len) z
        ((((u.val * chN k d D len + v.val) * chM k d D K len + r.val) * chT d len +
          u.val / chW k D len))
        (eV.symm u).1 (eV.symm v).1 (eV.symm u).2 (by rw [hui, hvj]; exact hij)
        (fun j : Fin (chT d len) =>
          gVec (blockIndex Nc (chM k d D K len) (chT d len) u v r j))
        (fun t ht => by
          dsimp only [gVec, blockIndex]
          congr 1
          have : (((u.val * chN k d D len + v.val) * chM k d D K len + r.val) * chT d len +
              u.val / chW k D len) + t =
              (((u.val * Nc + v.val) * chM k d D K len + r.val) * chT d len +
                ((eV.symm u).1.val + t)) := by
            rw [hui, hNc]; omega
          rw [this])
      rw [hui, huq, hvj] at hwalk
      rw [hwalk, Fin.ext_iff]
      simp only [hij', true_and, hvt]
      rfl
    · have hij' : ¬ (eV.symm u).1 ≤ (eV.symm v).1 := fun h =>
        hij (by rw [← hui, ← hvj]; exact Fin.le_def.mp h)
      dsimp only [len] at hij
      simp only [ite_eq_right hij, hij', false_and, decide_false]
  rw [hbij, List.length_map, length_filter_finRange_eq_card]
  have heq : ∀ r : Fin (chM k d D K len),
      (P.reaches (eV.symm u) (eV.symm v)
        (fun j : Fin (chT d len) =>
          gVec (blockIndex Nc (chM k d D K len) (chT d len) u v r j)) = true) ↔
      (P.reaches (eV.symm u) (eV.symm v)
        (fun j : Fin (chT d len) =>
          gVec (blockIndex Nc (chM k d D K len) (chT d len)
            (eV (eV.symm u)) (eV (eV.symm v)) r j)) = true) := by
    intro r
    simp only [Equiv.apply_symm_apply]
  exact congrArg Finset.card (Finset.filter_congr fun r _ => heq r)

private theorem chTripleCtx_budgets {α : Type} (enc : α ↪ List Bool) :
    let γ := ℕ × (ℕ × α)
    let encG : γ ↪ List Bool := encProd encNat (encProd encNat enc)
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    let SG (q : γ) : ℕ :=
      let (idx, (z, a)) := q
      2 * (encNat idx).length + 2 * (encNat z).length + S_log a + 4
    let getA : γ → α := fun (_, (_, a)) => a
    ComputableInLogSpace getA encG enc ∧
    (∀ q : γ, Nat.log2 (encG q).length ≤ SG q) ∧
    (∀ q : γ, S_log (getA q) ≤ SG q) ∧
    (∀ {f : α → ℕ}, ComputableInSpace f enc encNat S_log →
      ComputableInSpace (fun q : γ => f (getA q)) encG encNat SG) ∧
    ComputableInSpace (fun q : γ => q.1) encG encNat SG ∧
    ComputableInSpace (fun q : γ => let (_, (z, _)) := q; z) encG encNat SG := by
  intro γ encG S_log SG getA
  have hgetA : ComputableInLogSpace getA encG enc :=
    (ComputableInLogSpace.snd encNat enc).comp'
      (ComputableInLogSpace.snd encNat (encProd encNat enc))
  have hlogG (q : γ) : Nat.log2 (encG q).length ≤ SG q := by
    rcases q with ⟨idx, z, a⟩
    have h1 := log2_length_encProd_le encNat (encProd encNat enc) (idx, (z, a))
    have h2 := log2_length_encProd_le encNat enc (z, a)
    dsimp only [encG, SG, S_log] at h1 h2 ⊢; omega
  have hS_le (q : γ) : S_log (getA q) ≤ SG q := by
    rcases q with ⟨_, _, _⟩; dsimp only [getA, SG]; omega
  refine ⟨hgetA, hlogG, hS_le, ?_, ?_, ?_⟩
  · intro f hf
    exact (hf.comp_logSpace hgetA).weaken ⟨2, fun ⟨idx, z, a⟩ => by
      have := hlogG (idx, (z, a)); dsimp only [encG, SG, getA] at this ⊢; omega⟩
  · exact ((ComputableInLogSpace.fst encNat (encProd encNat enc)).inSpace_context
      (.of_le fun ⟨_, _, _⟩ => Nat.le_add_right _ _)).mono_le fun ⟨idx, z, a⟩ => by
        have := log2_length_encProd_le encNat enc (z, a)
        dsimp only [SG, S_log] at this ⊢; omega
  · exact ((budget_id (enc := encNat) (.refl _)).comp_logSpace
      ((ComputableInLogSpace.fst encNat enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encNat enc)))).weaken
      ⟨2, fun ⟨idx, z, a⟩ => by
        have := hlogG (idx, (z, a)); dsimp only [encG, SG] at this ⊢; omega⟩

private theorem chIsLC_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpace (chIsLC M G d D K enc) (encProd encNat enc) encBool
      fun p => (encNat p.1).length + S_log p.2 := by
  intro D S_log
  obtain ⟨hT_S, hB_S, hW_S, hN_S, hm_S, _⟩ := chSchedule_budgets enc k d D K
  have hlen_S := len_inSpace enc
  have hlocalEntry : ComputableInSpace (chLocalEntryOK M G d D K enc)
      (encProd encNat (encProd encNat enc)) encBool
      fun q => let (idx, (z, a)) := q; (encNat idx).length + ((encNat z).length + S_log a) := by
    let γ := ℕ × (ℕ × α)
    let encG : γ ↪ List Bool := encProd encNat (encProd encNat enc)
    let SG (q : γ) : ℕ :=
      let (idx, (z, a)) := q
      2 * (encNat idx).length + 2 * (encNat z).length + S_log a + 4
    let getA : γ → α := fun (_, (_, a)) => a
    obtain ⟨hgetA, hlogG, hS_le, hliftG, hidx_G, hz_G⟩ := chTripleCtx_budgets enc
    have hlen_G := hliftG hlen_S
    have hT_G := hliftG hT_S
    have hB_G := hliftG hB_S
    have hW_G := hliftG hW_S
    have hN_G := hliftG hN_S
    have hm_G := hliftG hm_S
    have hu_G := budget_natDiv hidx_G hN_G
    have hv_G := budget_natMod hidx_G hN_G
    have hi_G := budget_natDiv hu_G hW_G
    have hst_G := budget_natMod hu_G hW_G
    have hq_G := queryIndex_budget (k := k) hB_G hst_G
    have hsym_G : ComputableInSpace
        (fun q : γ => (enc (getA q))[queryIndex (k := k) (chB D (enc (getA q)).length)
          (q.1 / chN k d D (enc (getA q)).length % chW k D (enc (getA q)).length)]?)
        encG (encOption encBool) SG := by
      have hg : ComputableInSpace
          (fun p : ℕ × γ => (enc (getA p.2))[p.1]?)
          (encProd encNat encG) (encOption encBool)
          (fun p => (encNat p.1).length + SG p.2) :=
        (ComputableInSpace.inputBit enc).comp_logSpace_context
          (f := fun p : ℕ × γ => (p.1, getA p.2))
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            (hgetA.comp' (ComputableInLogSpace.snd _ _)))
          (.of_le fun ⟨_, idx, z, a⟩ => by
            have := hS_le (idx, (z, a))
            dsimp only [SG, S_log, getA] at this ⊢; omega) hlogG
      exact (bindWith hq_G hg).weaken
        ⟨3, fun ⟨idx, z, a⟩ => by
          have := hlogG (idx, (z, a)); dsimp only [SG, S_log] at this ⊢; omega⟩
    have hq0_G := coinSuccID_budget M hB_G hlen_G hst_G hsym_G (budget_const false)
    have hq1_G := coinSuccID_budget M hB_G hlen_G hst_G hsym_G (budget_const true)
    have hcCur_G := chEmpCount_eval_inSpace M G hcG c d K hgetA hlogG hS_le
      (encCHSeedPair_mk_budget hz_G hu_G hv_G)
    have hu0_G := budget_natAdd (budget_natMul (budget_natSucc hi_G) hW_G) hq0_G
    have hu1_G := budget_natAdd (budget_natMul (budget_natSucc hi_G) hW_G) hq1_G
    have hc0_G := chEmpCount_eval_inSpace M G hcG c d K hgetA hlogG hS_le
      (encCHSeedPair_mk_budget hz_G hu0_G hv_G)
    have hc1_G := chEmpCount_eval_inSpace M G hcG c d K hgetA hlogG hS_le
      (encCHSeedPair_mk_budget hz_G hu1_G hv_G)
    have hdiag_G := budget_natDiag hu_G hv_G
    have hlhs_G := budget_natAdd
      (budget_natAdd (budget_natMul (budget_natMul (budget_const 2) hm_G) hdiag_G) hc0_G) hc1_G
    have hrhs_G := budget_natMul (budget_const 2) hcCur_G
    have hchk1 := budget_natLe
      (budget_natMul (budget_natMul (budget_const 6) hN_G) (natDist_budget hlhs_G hrhs_G)) hm_G
    have hchk2 := budget_natLe
      (budget_natMul (budget_natMul (budget_const 12) hN_G)
        (natDist_budget (budget_natMul hm_G hdiag_G) hcCur_G)) hm_G
    have hres := budget_ite (budget_natLt hi_G hT_G) hchk1 hchk2
    exact (hres.of_enc_eq fun ⟨idx, z, a⟩ => by
      congr 1
      dsimp only [chLocalEntryOK, getA]
      by_cases hi : idx / chN k d D (enc a).length / chW k D (enc a).length < chT d (enc a).length
      · rw [decide_eq_true hi, ite_eq_left rfl, ite_eq_left hi]
      · rw [decide_eq_false hi, ite_eq_right Bool.false_ne_true, ite_eq_right hi]).weaken
      ⟨4, fun ⟨idx, z, a⟩ => by dsimp only [SG, S_log]; omega⟩
  have hNN_p : ComputableInSpace
      (fun p : ℕ × α => chN k d D (enc p.2).length * chN k d D (enc p.2).length)
      (encProd encNat enc) encNat fun p => (encNat p.1).length + S_log p.2 :=
    (budget_natMul hN_S hN_S).comp_logSpace_context (ComputableInLogSpace.snd encNat enc)
      (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _
  have hnotEntry : ComputableInSpace
      (fun q : ℕ × (ℕ × α) => !(chLocalEntryOK M G d D K enc q))
      (encProd encNat (encProd encNat enc)) encBool
      fun q => let (idx, (z, a)) := q; (encNat idx).length + ((encNat z).length + S_log a) :=
    (budget_ite hlocalEntry (budget_const false) (budget_const true)).of_enc_eq fun q => by
      cases chLocalEntryOK M G d D K enc q <;> rfl
  have hany_bad := hNN_p.anyWith hnotEntry
  exact ((budget_ite hany_bad (budget_const false) (budget_const true)).of_enc_eq fun p => by
    dsimp only [chIsLC]
    cases ((List.range (chN k d D (enc p.2).length * chN k d D (enc p.2).length)).any fun idx =>
      !(chLocalEntryOK M G d D K enc (idx, p))) <;> rfl).weaken
    ⟨3, fun p => by
      have := log2_length_encProd_le encNat enc p
      dsimp only [S_log] at this ⊢; omega⟩

private theorem chIsLC_iff (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    letI : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
    chIsLC M G d D K enc (z, a) = true ↔
      matrixMaxNorm (1 - P.layeredLaplacian * P.empiricalWalkMatrix eV (chM k d D K len) gVec) ≤
        1 / (12 * (chN k d D len : ℝ)) := by
  intro D len hB hW start P eV Nc gVec
  let _ : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
  have hNc : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  have hN_pos : 0 < chN k d D len := Nat.mul_pos (Nat.succ_pos _) hW
  have hm_pos : 0 < chM k d D K len := Nat.succ_pos _
  have hNa_pos : (0 : ℝ) < chN k d D len := Nat.cast_pos.mpr hN_pos
  have hma_pos : (0 : ℝ) < chM k d D K len := Nat.cast_pos.mpr hm_pos
  rw [matrixMaxNorm_le_iff]
  have hisLC_all : chIsLC M G d D K enc (z, a) = true ↔
      ∀ idx < chN k d D len * chN k d D len,
        chLocalEntryOK M G d D K enc (idx, (z, a)) = true := by
    dsimp only [chIsLC]
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
    refine forall₂_congr fun idx _ => ?_
    cases chLocalEntryOK M G d D K enc (idx, (z, a)) <;> simp
  rw [hisLC_all]
  have hentry (u v : Fin Nc) :
      chLocalEntryOK M G d D K enc (u.val * chN k d D len + v.val, (z, a)) = true ↔
        |(1 - P.layeredLaplacian * P.empiricalWalkMatrix eV (chM k d D K len) gVec)
          (eV.symm u) (eV.symm v)| ≤ 1 / (12 * (chN k d D len : ℝ)) := by
    have hv_lt : v.val < chN k d D len := hNc ▸ v.isLt
    have hdivN : (u.val * chN k d D len + v.val) / chN k d D len = u.val := by
      rw [Nat.mul_comm u.val (chN k d D len), Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hv_lt,
        Nat.add_zero]
    have hmodN : (u.val * chN k d D len + v.val) % chN k d D len = v.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
    have hdiag_iff : (eV.symm u = eV.symm v) ↔ u.val = v.val := by
      rw [Equiv.apply_eq_iff_eq, Fin.ext_iff]
    rw [P.one_sub_layeredLaplacian_mul_apply]
    have hcCur : P.empiricalWalkMatrix eV (chM k d D K len) gVec (eV.symm u) (eV.symm v) =
        (chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) : ℝ) / chM k d D K len := by
      unfold ReadOnceProgram.empiricalWalkMatrix
      rw [chEmpCount_eq M G c d K enc a hs z u v]
    dsimp only [chLocalEntryOK]
    rw [hdivN, hmodN, hcCur]
    have hui : (eV.symm u).1.val = u.val / chW k D len := rowMajorCardEquiv_symm_fst _ _ hW u
    have hust : (eV.symm u).2.val = u.val % chW k D len := rowMajorCardEquiv_symm_snd _ _ hW u
    by_cases hi : u.val / chW k D len < chT d len
    · rw [ite_eq_left hi, dite_eq_left (hui ▸ hi), decide_eq_true_eq]
      let q0 := coinSuccID M (chB D len) len (u.val % chW k D len)
        (enc a)[queryIndex (k := k) (chB D len) (u.val % chW k D len)]? false
      let q1 := coinSuccID M (chB D len) len (u.val % chW k D len)
        (enc a)[queryIndex (k := k) (chB D len) (u.val % chW k D len)]? true
      have hq0_lt : q0 < chW k D len := coinSuccID_lt M hB _ _ _ false
      have hq1_lt : q1 < chW k D len := coinSuccID_lt M hB _ _ _ true
      have hu0_lt : (u.val / chW k D len + 1) * chW k D len + q0 < Nc := by
        calc (u.val / chW k D len + 1) * chW k D len + q0
            < chN k d D len := by
              have h1 : u.val / chW k D len + 1 + 1 ≤ chT d len + 1 := by omega
              nlinarith
          _ = Nc := hNc.symm
      have hu1_lt : (u.val / chW k D len + 1) * chW k D len + q1 < Nc := by
        calc (u.val / chW k D len + 1) * chW k D len + q1
            < chN k d D len := by
              have h1 : u.val / chW k D len + 1 + 1 ≤ chT d len + 1 := by omega
              nlinarith
          _ = Nc := hNc.symm
      have hstep0 : (⟨(eV.symm u).1.val + 1, by omega⟩,
          P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 false) =
          eV.symm ⟨(u.val / chW k D len + 1) * chW k D len + q0, hu0_lt⟩ := by
        apply eV.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rw [rowMajorCardEquiv_val]
        simp only [hui, hust, P, compactCoinProgram, q0, len]
      have hstep1 : (⟨(eV.symm u).1.val + 1, by omega⟩,
          P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 true) =
          eV.symm ⟨(u.val / chW k D len + 1) * chW k D len + q1, hu1_lt⟩ := by
        apply eV.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rw [rowMajorCardEquiv_val]
        simp only [hui, hust, P, compactCoinProgram, q1, len]
      have hc0 : P.empiricalWalkMatrix eV (chM k d D K len) gVec
          (⟨(eV.symm u).1.val + 1, by omega⟩,
            P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 false) (eV.symm v) =
          (chEmpCount M G d D K enc
            (⟨z, (u.val / chW k D len + 1) * chW k D len + q0, v.val⟩, a) : ℝ) /
            chM k d D K len := by
        rw [hstep0]
        unfold ReadOnceProgram.empiricalWalkMatrix
        rw [chEmpCount_eq M G c d K enc a hs z
          ⟨(u.val / chW k D len + 1) * chW k D len + q0, hu0_lt⟩ v]
      have hc1 : P.empiricalWalkMatrix eV (chM k d D K len) gVec
          (⟨(eV.symm u).1.val + 1, by omega⟩,
            P.step ⟨(eV.symm u).1.val, hui ▸ hi⟩ (eV.symm u).2 true) (eV.symm v) =
          (chEmpCount M G d D K enc
            (⟨z, (u.val / chW k D len + 1) * chW k D len + q1, v.val⟩, a) : ℝ) /
            chM k d D K len := by
        rw [hstep1]
        unfold ReadOnceProgram.empiricalWalkMatrix
        rw [chEmpCount_eq M G c d K enc a hs z
          ⟨(u.val / chW k D len + 1) * chW k D len + q1, hu1_lt⟩ v]
      rw [hc0, hc1]
      set lhs : ℕ := 2 * chM k d D K len * (if u.val = v.val then 1 else 0) +
        chEmpCount M G d D K enc (⟨z, (u.val / chW k D len + 1) * chW k D len + q0, v.val⟩, a) +
        chEmpCount M G d D K enc (⟨z, (u.val / chW k D len + 1) * chW k D len + q1, v.val⟩, a)
      set rhs : ℕ := 2 * chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a)
      have hval : (if eV.symm u = eV.symm v then (1 : ℝ) else 0) -
          (chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) : ℝ) / chM k d D K len +
          ((chEmpCount M G d D K enc
              (⟨z, (u.val / chW k D len + 1) * chW k D len + q0, v.val⟩, a) : ℝ) /
              chM k d D K len +
           (chEmpCount M G d D K enc
              (⟨z, (u.val / chW k D len + 1) * chW k D len + q1, v.val⟩, a) : ℝ) /
              chM k d D K len) / 2 =
          ((lhs : ℝ) - (rhs : ℝ)) / (2 * chM k d D K len) := by
        have hd : (if eV.symm u = eV.symm v then (1 : ℝ) else 0) =
            ((if u.val = v.val then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          by_cases heq : u.val = v.val
          · simp [hdiag_iff.mpr heq, heq]
          · simp [mt hdiag_iff.mp heq, heq]
        rw [hd]
        dsimp only [lhs, rhs]
        push_cast
        field_simp [hma_pos.ne']
        ring
      rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * chM k d D K len),
        abs_nat_sub_eq_dist, div_le_div_iff₀ (by positivity) (by positivity)]
      constructor
      · intro hnat; cast_linarith
      · intro hR
        exact_mod_cast
          (by linarith : (6 * chN k d D len * Nat.dist lhs rhs : ℝ) ≤ chM k d D K len)
    · rw [ite_eq_right hi, dite_eq_right (hui ▸ hi), add_zero, decide_eq_true_eq]
      set lhs : ℕ := chM k d D K len * (if u.val = v.val then 1 else 0)
      set rhs : ℕ := chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a)
      have hval : (if eV.symm u = eV.symm v then (1 : ℝ) else 0) -
          (chEmpCount M G d D K enc (⟨z, u.val, v.val⟩, a) : ℝ) / chM k d D K len =
          ((lhs : ℝ) - (rhs : ℝ)) / chM k d D K len := by
        have hd : (if eV.symm u = eV.symm v then (1 : ℝ) else 0) =
            ((if u.val = v.val then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          by_cases heq : u.val = v.val
          · simp [hdiag_iff.mpr heq, heq]
          · simp [mt hdiag_iff.mp heq, heq]
        rw [hd]
        dsimp only [lhs, rhs]
        push_cast
        field_simp [hma_pos.ne']
      rw [hval, abs_div, abs_of_pos hma_pos, abs_nat_sub_eq_dist,
        div_le_div_iff₀ hma_pos (by positivity)]
      constructor
      · intro hnat; cast_linarith
      · intro hR
        exact_mod_cast
          (by linarith : (12 * chN k d D len * Nat.dist lhs rhs : ℝ) ≤ chM k d D K len)
  constructor
  · intro hall uV vV
    let u := eV uV
    let v := eV vV
    have hidx_lt : u.val * chN k d D len + v.val < chN k d D len * chN k d D len := by
      have hu : u.val + 1 ≤ chN k d D len := hNc ▸ u.isLt
      have hv : v.val < chN k d D len := hNc ▸ v.isLt
      nlinarith
    have h := (hentry u v).mp (hall _ hidx_lt)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
  · intro hall idx hidx
    let u : Fin Nc := ⟨idx / chN k d D len, hNc.symm ▸ Nat.div_lt_of_lt_mul hidx⟩
    let v : Fin Nc := ⟨idx % chN k d D len, hNc.symm ▸ Nat.mod_lt _ hN_pos⟩
    have heq : u.val * chN k d D len + v.val = idx := by
      dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (chN k d D len)
    rw [← heq]
    exact (hentry u v).mpr (hall (eV.symm u) (eV.symm v))

private theorem chAcceptCountEst_inSpace (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    {cG : ℕ} (hcG : ∀ n, G.seedLen n ≤ cG * (Nat.log2 n + 1)) (c d K : ℕ)
    {α : Type} (enc : α ↪ List Bool) :
    let D := radixExponent State c
    let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
    ComputableInSpace (chAcceptCountEst M G d D K enc) (encProd encNat enc) encNat
      fun p => (encNat p.1).length + S_log p.2 := by
  intro D S_log
  obtain ⟨hT_S, hB_S, hW_S, _, hm_S, _⟩ := chSchedule_budgets enc k d D K
  have hlen_S := len_inSpace enc
  have hstart_S : ComputableInSpace (fun a => startID M.toNTM (chB D (enc a).length)) enc encNat
      S_log := startID_budget M.toNTM hB_S
  have haccTerm : ComputableInSpace (chAccTerm M G d D K enc)
      (encProd encNat (encProd encNat enc)) encNat
      fun q => let (t, (z, a)) := q; (encNat t).length + ((encNat z).length + S_log a) := by
    let γ := ℕ × (ℕ × α)
    let SG (q : γ) : ℕ :=
      let (t, (z, a)) := q
      2 * (encNat t).length + 2 * (encNat z).length + S_log a + 4
    obtain ⟨hgetA, hlogG, hS_le, hliftG, ht_G, hz_G⟩ := chTripleCtx_budgets enc
    have hlen_G := hliftG hlen_S
    have hT_G := hliftG hT_S
    have hB_G := hliftG hB_S
    have hW_G := hliftG hW_S
    have hstart_G := hliftG hstart_S
    have hbad_G := bad_budget (k := k) (State := State) hB_G hlen_G ht_G
    have hv_G := budget_natAdd (budget_natMul hT_G hW_G) ht_G
    have hemp_G := chEmpCount_eval_inSpace M G hcG c d K hgetA hlogG hS_le
      (encCHSeedPair_mk_budget hz_G hstart_G hv_G)
    exact ((budget_ite hbad_G hemp_G (budget_const 0)).of_enc_eq fun ⟨_, _, _⟩ => rfl).weaken
      ⟨4, fun ⟨t, z, a⟩ => by dsimp only [SG, S_log]; omega⟩
  have hW_p : ComputableInSpace (fun p : ℕ × α => chW k D (enc p.2).length) (encProd encNat enc)
      encNat fun p => (encNat p.1).length + S_log p.2 :=
    hW_S.comp_logSpace_context (ComputableInLogSpace.snd encNat enc)
      (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _
  obtain ⟨cwm, hcwm⟩ := (budget_natMul hW_S hm_S).length_le
  have hsum_le : (fun p : ℕ × α => (encNat (chAcceptCountEst M G d D K enc p)).length) ≼
      fun p : ℕ × α => (encNat p.1).length + S_log p.2 := by
    refine ⟨cwm, fun p => ?_⟩
    have hle : chAcceptCountEst M G d D K enc p ≤
        chW k D (enc p.2).length * chM k d D K (enc p.2).length := by
      calc chAcceptCountEst M G d D K enc p
          ≤ ∑ _t ∈ Finset.range (chW k D (enc p.2).length), chM k d D K (enc p.2).length := by
            refine Finset.sum_le_sum fun t _ => ?_
            dsimp only [chAccTerm]
            split_ifs
            · exact (List.countP_le_length).trans_eq List.length_range
            · exact Nat.zero_le _
        _ = chW k D (enc p.2).length * chM k d D K (enc p.2).length := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 := hcwm p.2
    dsimp only [S_log] at h1 ⊢
    exact (length_encNat_mono hle).trans (by nlinarith)
  exact (hW_p.sumWith haccTerm hsum_le).weaken ⟨3, fun p => by
    have := log2_length_encProd_le encNat enc p
    dsimp only [S_log] at this ⊢; omega⟩

private theorem chAcceptCountEst_eq (M : MultiTapePTM k Bool State) (G : HittingSetGenerator)
    (c d K : ℕ) {α : Type} (enc : α ↪ List Bool) (a : α)
    (hs : M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) (z : ℕ) :
    let D := radixExponent State c
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
      fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    (chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len =
      P.empiricalAcceptProb eV (chM k d D K len) gVec := by
  intro D len hB hW start P eV Nc gVec
  have hNc : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
  unfold chAcceptCountEst ReadOnceProgram.empiricalAcceptProb ReadOnceProgram.empiricalWalkMatrix
  rw [Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [chAccTerm]
  have hacc_eq : P.accept t = bad (k := k) (State := State) (chB D len) len t.val := rfl
  rw [hacc_eq]
  by_cases hb : bad (k := k) (State := State) (chB D len) len t.val = true
  · have hb' : bad (k := k) (State := State) (chB D (enc a).length) (enc a).length t.val = true :=
      hb
    rw [ite_eq_left hb', ite_eq_left hb]
    have hu_val : (eV (0, start)).val = startID M.toNTM (chB D len) := by
      rw [rowMajorCardEquiv_val]
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, start]
    have hv_val : (eV (Fin.last (chT d len), t)).val = chT d len * chW k D len + t.val := by
      rw [rowMajorCardEquiv_val]
      simp only [Fin.val_last]
    have hcnt := chEmpCount_eq M G c d K enc a hs z (eV (0, start)) (eV (Fin.last (chT d len), t))
    have hsym1 : eV.symm (eV (0, start)) = (0, start) := eV.symm_apply_apply _
    have hsym2 : eV.symm (eV (Fin.last (chT d len), t)) = (Fin.last (chT d len), t) :=
      eV.symm_apply_apply _
    change chEmpCount M G d D K enc
        (⟨z, (eV (0, start)).val, (eV (Fin.last (chT d len), t)).val⟩, a) =
        P.empiricalWalkCount eV (chM k d D K len) gVec (eV.symm (eV (0, start)))
          (eV.symm (eV (Fin.last (chT d len), t))) at hcnt
    rw [hu_val, hv_val, hsym1, hsym2] at hcnt
    exact congrArg (fun n : ℕ => (n : ℝ) / chM k d D K len) hcnt
  · have hb' : ¬ bad (k := k) (State := State) (chB D (enc a).length) (enc a).length t.val = true :=
      hb
    rw [ite_eq_right hb', ite_eq_right hb, Nat.cast_zero, zero_div]

/-- **Cheng–Hoza (CCC 2020, Theorem 1.3; ToC 2022, Theorem 1.3)**:
if there exists a space-bounded hitting-set generator `G` for standard-order read-once branching
programs with logarithmic seed length `O(log n)` and accuracy threshold `ε < 1`, then
`BPL enc = L enc` for every injective binary encoding `enc`. -/
theorem BPL_eq_L_of_hsg (G : HittingSetGenerator) (hlog : G.HasLogSeedLength)
    {α : Type} (enc : α ↪ List Bool) : BPL enc = L enc := by
  refine Set.Subset.antisymm ?_ L_subset_BPL
  intro A hA
  obtain ⟨cG, hcG⟩ := hlog
  obtain ⟨k, State, hfin, M, c, d, hlogM, hacc⟩ := exists_polyClock_of_mem_BPL hA
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  set D := radixExponent State c
  obtain ⟨K_eps, hK_gt⟩ := exists_nat_gt (1 / (1 - G.eps))
  let K : ℕ := max K_eps 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hK_inv : (1 : ℝ) / K < 1 - G.eps := by
    have hpos : 0 < 1 - G.eps := by linarith [G.eps_lt_one]
    have hlt : 1 / (1 - G.eps) < (K : ℝ) := by
      have : K_eps ≤ K := le_max_left K_eps 1
      cast_linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have := (div_lt_iff₀ hpos).mp hlt
    linarith
  let S_log (a : α) : ℕ := Nat.log2 (enc a).length + 1
  obtain ⟨_, _, _, _, hm_S, hScale_S⟩ := chSchedule_budgets enc k d D K
  obtain ⟨C_sc, E_sc, hSc_poly⟩ := chScale_poly_bound k d D K
  have hnumSeeds_S : ComputableInSpace
      (fun a => 2 ^ G.seedLen (chScale k d D K (enc a).length)) enc encNat S_log :=
    budget_twoPow (hsg_seedLen_budget G hScale_S)
      ⟨cG * (Nat.size C_sc + 2 * E_sc + 3), fun a =>
        (hsg_seedLen_poly_le G hcG hSc_poly (enc a).length).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hm_p : ComputableInSpace (fun p : ℕ × α => chM k d D K (enc p.2).length)
      (encProd encNat enc) encNat fun p => (encNat p.1).length + S_log p.2 :=
    hm_S.comp_logSpace_context (ComputableInLogSpace.snd encNat enc)
      (.of_le fun _ => Nat.le_add_left _ _) fun _ => Nat.le_succ _
  have haccEst := chAcceptCountEst_inSpace M G hcG c d K enc
  have hisLC := chIsLC_inSpace M G hcG c d K enc
  have hgt_half : ComputableInSpace
      (fun p : ℕ × α =>
        decide (chM k d D K (enc p.2).length < 2 * chAcceptCountEst M G d D K enc p))
      (encProd encNat enc) encBool fun p => (encNat p.1).length + S_log p.2 :=
    budget_natLt hm_p (budget_natMul (budget_const 2) haccEst)
  have hseedGood : ComputableInSpace
      (fun p : ℕ × α =>
        chIsLC M G d D K enc p &&
          decide (chM k d D K (enc p.2).length < 2 * chAcceptCountEst M G d D K enc p))
      (encProd encNat enc) encBool fun p => (encNat p.1).length + S_log p.2 :=
    (budget_ite hisLC hgt_half (budget_const false)).of_enc_eq fun p => by
      cases chIsLC M G d D K enc p <;> rfl
  have hdecider := hnumSeeds_S.anyWith hseedGood
  have hmem_DSPACE : A ∈ DSPACE enc Nat.log2 := by
    refine DSPACE_mono_of_le_mul_add (C := 2)
      (s₁ := fun n => (Nat.log2 n + 1) + Nat.log2 n) (fun n => by omega) ?_
    convert setOf_mem_DSPACE_of_computableInSpace hdecider
      (s := fun n => (Nat.log2 n + 1) + Nat.log2 n) fun _ => le_rfl using 1
    ext a
    simp only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    let len := (enc a).length
    have hB : 0 < chB D len := radix_pos_of_radixExponent (State := State) c len
    have hW : 0 < chW k D len := vertexBound_pos_of_pos (k := k) hB
    have hT : 0 < chT d len := polyClock_pos d len
    have hN : 0 < chN k d D len := Nat.mul_pos (Nat.succ_pos _) hW
    have hm : 0 < chM k d D K len := Nat.succ_pos _
    let start : Fin (chW k D len) :=
      ⟨startID M.toNTM (chB D len), by
        rw [← vertexID_init M.toNTM (chB D len) (enc a)]
        exact vertexID_lt (fits_of_runsInSpace c (hlogM.runsInSpace a) .refl)⟩
    let P := compactCoinProgram M (chB D len) hB (enc a) start (chT d len)
    let eV := rowMajorCardEquiv (chT d len) (chW k D len) hW
    let Nc := (chT d len + 1) * Fintype.card (Fin (chW k D len))
    let _ : Nonempty (LayeredVertex (chT d len) (Fin (chW k D len))) := ⟨(0, start)⟩
    have hP_prob : P.acceptProb = (M.acceptCoins (enc a) (chT d len) : ℝ) / 2 ^ (chT d len) :=
      acceptProb_compactCoinProgram M c (hlogM.runsInSpace a) (chT d len)
    have hN_card : Nc = chN k d D len := by simp only [Nc, Fintype.card_fin, chN]
    have hNa_pos : (0 : ℝ) < chN k d D len := Nat.cast_pos.mpr hN
    have hma_pos : (0 : ℝ) < chM k d D K len := Nat.cast_pos.mpr hm
    have hm_large :
        let N' := (chT d len + 1) * Fintype.card (Fin (chW k D len))
        let γ := (1 / 12 : ℝ) / (2 * N')
        (N' : ℝ) ^ 2 / (4 * (chM k d D K len : ℝ) * γ ^ 2) < 1 - G.eps := by
      dsimp only
      change (Nc : ℝ) ^ 2 / (4 * (chM k d D K len : ℝ) * ((1 / 12 : ℝ) / (2 * Nc)) ^ 2) < 1 - G.eps
      rw [hN_card]
      have hsimp : (chN k d D len : ℝ) ^ 2 /
            (4 * (chM k d D K len : ℝ) * ((1 / 12 : ℝ) / (2 * (chN k d D len : ℝ))) ^ 2) =
          144 * (chN k d D len : ℝ) ^ 4 / (chM k d D K len : ℝ) := by
        field_simp [hNa_pos.ne', hma_pos.ne']
        ring
      rw [hsimp]
      have hm_eq : (chM k d D K len : ℝ) = 144 * (K : ℝ) * (chN k d D len : ℝ) ^ 4 + 1 := by
        dsimp only [chM]; push_cast; ring
      have hltK : 144 * (chN k d D len : ℝ) ^ 4 / (chM k d D K len : ℝ) < 1 / (K : ℝ) := by
        rw [div_lt_div_iff₀ hma_pos (Nat.cast_pos.mpr hK_pos), hm_eq]
        linarith
      exact hltK.trans hK_inv
    let H : Finset (Fin (Nc * Nc * chM k d D K len * chT d len) → Bool) :=
      (Finset.range (2 ^ G.seedLen (chScale k d D K len))).image
        fun z idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
    have hH : ∀ Q : ReadOnceProgram (Nc * Nc * chM k d D K len * chT d len)
        (Option (Fin (chM k d D K len + 1) × Fin (chW k D len))) Bool,
        G.eps < Q.acceptProb → ∃ x ∈ H, Q.eval x = true := by
      intro Q hQ
      have hL_le : Nc * Nc * chM k d D K len * chT d len ≤ chScale k d D K len := by
        rw [hN_card]; exact Nat.le_add_right _ _
      have hw_le : Fintype.card (Option (Fin (chM k d D K len + 1) × Fin (chW k D len))) ≤
          chScale k d D K len := by
        rw [ReadOnceProgram.card_state_accuracyVerifierROBP, Fintype.card_fin]
        exact Nat.le_add_left _ _
      obtain ⟨z, hz, heval⟩ := G.hits_of_le Q hL_le hw_le hQ
      exact ⟨fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩,
        Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr hz, rfl⟩, heval⟩
    have hCH := P.chengHoza_estimate_of_hittingSet (eV := eV) hm hT (by norm_num) hm_large hH
    have h2γ : 2 * ((1 / 12 : ℝ) / (2 * (Nc : ℝ))) = 1 / (12 * (chN k d D len : ℝ)) := by
      rw [hN_card]
      field_simp [hNa_pos.ne']
    have hsound : ∀ z : ℕ, chIsLC M G d D K enc (z, a) = true →
        |(chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len - P.acceptProb| ≤
          1 / 12 := by
      intro z hzLC
      have hlc := (chIsLC_iff M G c d K enc a (hlogM.runsInSpace a) z).mp hzLC
      let gVec : Fin (Nc * Nc * chM k d D K len * chT d len) → Bool :=
        fun idx => G.bit ⟨chScale k d D K len, z, idx.val⟩
      have hest : |P.empiricalAcceptProb eV (chM k d D K len) gVec - P.acceptProb| ≤
          Fintype.card (Fin (chW k D len)) * (chT d len + 1) *
            matrixMaxNorm
              (1 - P.layeredLaplacian * P.empiricalWalkMatrix eV (chM k d D K len) gVec) :=
        P.abs_acceptEstimate_sub_acceptProb_le (P.empiricalWalkMatrix eV (chM k d D K len) gVec)
      rw [← chAcceptCountEst_eq M G c d K enc a (hlogM.runsInSpace a) z] at hest
      have hbound : (Fintype.card (Fin (chW k D len)) : ℝ) * (chT d len + 1) *
          (1 / (12 * (chN k d D len : ℝ))) = 1 / 12 := by
        have hN_cast : (chN k d D len : ℝ) = (chT d len + 1 : ℝ) * (chW k D len : ℝ) := by
          dsimp only [chN]; push_cast; ring
        rw [Fintype.card_fin, hN_cast]
        have hw_pos : (0 : ℝ) < chW k D len := Nat.cast_pos.mpr hW
        have hT1_pos : (0 : ℝ) < chT d len + 1 := by positivity
        field_simp [hw_pos.ne', hT1_pos.ne']
      exact hest.trans ((mul_le_mul_of_nonneg_left hlc (by positivity)).trans_eq hbound)
    have hex_LC : ∃ z < 2 ^ G.seedLen (chScale k d D K len),
        chIsLC M G d D K enc (z, a) = true := by
      obtain ⟨x, hxH, hxlc⟩ := hCH.1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxH
      refine ⟨z, Finset.mem_range.mp hz,
        (chIsLC_iff M G c d K enc a (hlogM.runsInSpace a) z).mpr ?_⟩
      rwa [h2γ] at hxlc
    obtain ⟨hmem_acc, hnot_acc⟩ := hacc a
    have h2T_pos : (0 : ℝ) < 2 ^ (chT d len) := by positivity
    constructor
    · intro ha
      obtain ⟨z, hz, hzLC⟩ := hex_LC
      have hdist := abs_le.mp (hsound z hzLC)
      have hge23 : (2 : ℝ) / 3 ≤ P.acceptProb := by
        rw [hP_prob, div_le_div_iff₀ (by norm_num) h2T_pos]
        have hma : 2 * 2 ^ chT d len ≤ 3 * M.acceptCoins (enc a) (chT d len) := hmem_acc ha
        exact_mod_cast (by linarith : 2 * 2 ^ chT d len ≤ M.acceptCoins (enc a) (chT d len) * 3)
      have hgt : (1 : ℝ) / 2 < (chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len := by
        linarith
      rw [div_lt_div_iff₀ (by norm_num) hma_pos] at hgt
      exact ⟨z, hz, hzLC, by
        exact_mod_cast
          (by linarith : (chM k d D K len : ℝ) < 2 * chAcceptCountEst M G d D K enc (z, a))⟩
    · rintro ⟨z, _, hzLC, hgt_nat⟩
      by_contra ha
      have hdist := abs_le.mp (hsound z hzLC)
      have hle13 : P.acceptProb ≤ 1 / 3 := by
        rw [hP_prob, div_le_div_iff₀ h2T_pos (by norm_num)]
        have hna : 3 * M.acceptCoins (enc a) (chT d len) ≤ 2 ^ chT d len := hnot_acc ha
        exact_mod_cast (by linarith : M.acceptCoins (enc a) (chT d len) * 3 ≤ 1 * 2 ^ chT d len)
      have hgt : (1 : ℝ) / 2 < (chAcceptCountEst M G d D K enc (z, a) : ℝ) / chM k d D K len := by
        rw [div_lt_div_iff₀ (by norm_num) hma_pos]
        cast_linarith
      linarith
  exact mem_L_iff_mem_DSPACE.mpr hmem_DSPACE

end ChengHozaBPL

end Cslib.Complexity
