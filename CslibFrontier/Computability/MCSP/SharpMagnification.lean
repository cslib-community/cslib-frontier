/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CriticalPath
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.MCSP.Restrictions
public import Cslib.Computability.Circuit.Full
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp Hardness Magnification and Explicit Obstructions over Full `B₂` (CLY22)

This module formalizes the probabilistic-circuit and explicit-obstruction bootstrapping framework of
Chen, Li, and Yang (CCC 2022, ECCC TR22-086) over the complete two-input Boolean basis `B₂`
(`Cslib.Circuits.fullSignature 2 Bool` / `fullInterpretation`):

1. **Explicit obstructions and probabilistic `B₂` lower bounds (§1.2.1, §4.3–4.4, Lemma 4.10):**
   An explicit obstruction `IsB2Obstruction s S target` rules out every `B₂` circuit of size at
   most `s` on the finite point set `S`. By the probabilistic averaging argument
   (`not_computesWithError_of_isB2Obstruction`, Lemma 4.10), any language agreeing with `target`
   on `S` cannot be computed by `ProbabilisticB2Circuit`s of size `s` within error `< 1 / |S|`.

2. **Explicit `2n - 2` obstruction and sparse-`P` lower bound (Theorem 1.4, Corollary 4.9,
   Lemma 4.8, Corollary 4.11):**
   For `clyTarget n x := decide (hammingWeight x = 1 ∨ hammingWeight x = n)`, the weight-bounded
   set `clyObstructionSet n` has size at most `2 * n ^ 2` (`card_clyObstructionSet_le`),
   `clyTarget n` is `(n + 1)`-sparse (`card_acceptingTables_clyTarget`), and
   `clySparseLanguage ∈ P encBits` (`clySparseLanguage_mem_P`). Applying
   `exists_lt_pair_not_isAndType_or_not_isXorType` to the all-`false` and all-`true` corners shows
   `IsB2Obstruction (2 * n - 3) (clyObstructionSet n) (clyTarget n)`
   (`isB2Obstruction_clyObstructionSet`), yielding an unconditional `2n - 2` probabilistic `B₂`
   circuit lower bound below error `1 / (2 * n ^ 2)` (`clyTarget_not_computesWithError`).

3. **Sharp hash-based bootstrapping and MCSP magnification (§4.1–4.3, Lemma 4.2, Theorems 4.1,
   4.3, and 4.5):**
   Given any `ε`-almost-universal `B₂` hash family `AlmostUniversalHashB2 n m sizeH ε`, small `B₂`
   or De Morgan circuits for the hashed image `hashedImage f H v` yield a
   `ProbabilisticB2Circuit n (sizeH + sizeD)` computing `f` with one-sided error at most
   `|acceptingTables f| * ε` (`exists_probabilisticB2Circuit_of_almostUniversalHash`, Lemma 4.2).
   Contrapositively, probabilistic `B₂` hardness of `f` (including `GapMCSP` separators and
   `mcspSquare`) or an explicit obstruction `IsB2Obstruction (sizeH + sizeD) S target` with
   `|S| * (|S| - 1) * ε < 1` forces hard small-input hashed slices
   (`exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2`,
   `exists_seed_hashedObstruction_hard`, `mcspSquare_hashedImage_hard_of_probabilisticB2_hard`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP.Restrictions Cslib.BitString Finset
open Turing.MultiTapeTM

section ProbabilisticCircuits

/-- A finite input-output set `S` is a `B₂` obstruction against size `s` for `target` if every
single-output `B₂` circuit of size at most `s` errs on some point of `S`. -/
def IsB2Obstruction {n : ℕ} (s : ℕ) (S : Finset (BitString n))
    (target : BitString n → Bool) : Prop :=
  ∀ c : Circuit (fullSignature 2 Bool) n 1, c.size ≤ s →
    ∃ x ∈ S, c.eval fullInterpretation x 0 ≠ target x

/-- A probabilistic `B₂` circuit of size at most `s` on `n` inputs, represented as a uniform
distribution over a finite nonempty seed type of deterministic `B₂` circuits. -/
structure ProbabilisticB2Circuit (n s : ℕ) where
  /-- Type of random seeds indexing the circuit distribution. -/
  seed : Type
  [fintype : Fintype seed]
  [nonempty : Nonempty seed]
  /-- Deterministic `B₂` circuit evaluated on each random seed. -/
  circuit : seed → Circuit (fullSignature 2 Bool) n 1
  /-- Every circuit in the support has size at most `s`. -/
  size_le : ∀ r, (circuit r).size ≤ s

attribute [instance] ProbabilisticB2Circuit.fintype ProbabilisticB2Circuit.nonempty

/-- Number of random seeds on which `P` errs on input `x` relative to `f`. -/
noncomputable def errorCount {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun r : P.seed => (P.circuit r).eval fullInterpretation x 0 ≠ f x).card

/-- Error probability of `P` on input `x` relative to `f`. -/
noncomputable def errorProb {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (x : BitString n) : ℝ :=
  (errorCount P f x : ℝ) / (Fintype.card P.seed : ℝ)

/-- `P` computes `f` with two-sided error at most `ε` if `errorProb P f x ≤ ε` on every input. -/
def ComputesWithError {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (ε : ℝ) : Prop :=
  ∀ x : BitString n, errorProb P f x ≤ ε

/-- `P` computes `f` with one-sided error at most `ε` if `yes`-inputs always output `true` and
`no`-inputs err with probability at most `ε`. -/
def ComputesWithOneSidedError {n s : ℕ} (P : ProbabilisticB2Circuit n s)
    (f : BitString n → Bool) (ε : ℝ) : Prop :=
  (∀ x : BitString n, f x = true → ∀ r : P.seed, (P.circuit r).eval fullInterpretation x 0 = true) ∧
    (∀ x : BitString n, f x = false → errorProb P f x ≤ ε)

/-- One-sided error at most `ε` (`0 ≤ ε`) implies two-sided error at most `ε`. -/
theorem ComputesWithOneSidedError.computesWithError {n s : ℕ} {P : ProbabilisticB2Circuit n s}
    {f : BitString n → Bool} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ComputesWithOneSidedError P f ε) : ComputesWithError P f ε := by
  classical
  intro x
  cases hx : f x
  · exact h.2 x hx
  · have hzero : errorCount P f x = 0 := by
      rw [errorCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      simpa only [not_not, hx] using h.1 x hx r
    simp [errorProb, hzero, hε]

/-- **CLY22 Lemma 4.10 (averaging argument):** if `S` is a nonempty `B₂` obstruction against size
`s` for `target`, and `f` agrees with `target` on `S`, then no `ProbabilisticB2Circuit` of size
`s` computes `f` with error `< 1 / |S|`. -/
theorem not_computesWithError_of_isB2Obstruction {n s : ℕ}
    {S : Finset (BitString n)} {target f : BitString n → Bool} {ε : ℝ}
    (hObs : IsB2Obstruction s S target) (hS : S.Nonempty)
    (hAgree : ∀ x ∈ S, f x = target x) (hε : ε < 1 / (S.card : ℝ))
    (P : ProbabilisticB2Circuit n s) : ¬ ComputesWithError P f ε := by
  classical
  intro hComp
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hseedPos : (0 : ℝ) < Fintype.card P.seed := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : ∀ x ∈ S, S.card * errorCount P f x < Fintype.card P.seed := by
    intro x _
    have hlt : errorProb P f x < 1 / (S.card : ℝ) := (hComp x).trans_lt hε
    rw [errorProb, div_lt_div_iff₀ hseedPos hSpos, one_mul, mul_comm, ← Nat.cast_mul] at hlt
    exact_mod_cast hlt
  have hsumLt : ∑ x ∈ S, S.card * errorCount P f x < ∑ _x ∈ S, Fintype.card P.seed :=
    Finset.sum_lt_sum_of_nonempty hS hmul
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsumLt
  have hsum : ∑ x ∈ S, errorCount P f x < Fintype.card P.seed := Nat.lt_of_mul_lt_mul_left hsumLt
  have hcomm : ∑ x ∈ S, errorCount P f x =
      ∑ r : P.seed, (S.filter fun x => (P.circuit r).eval fullInterpretation x 0 ≠ f x).card := by
    simp only [errorCount, Finset.card_filter]
    exact Finset.sum_comm
  have hsum' :
      ∑ r : P.seed, (S.filter fun x => (P.circuit r).eval fullInterpretation x 0 ≠ f x).card <
        ∑ _r : P.seed, 1 := by
    simpa [hcomm] using hsum
  obtain ⟨r, -, hr⟩ := Finset.exists_lt_of_sum_lt hsum'
  have hempty : (S.filter fun x => (P.circuit r).eval fullInterpretation x 0 ≠ f x) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  obtain ⟨x, hxS, hxne⟩ := hObs (P.circuit r) (P.size_le r)
  have hmem : x ∈ S.filter fun y => (P.circuit r).eval fullInterpretation y 0 ≠ f y :=
    Finset.mem_filter.mpr ⟨hxS, fun heq => hxne (heq.trans (hAgree x hxS))⟩
  rw [hempty] at hmem
  simp at hmem

end ProbabilisticCircuits

section ExplicitObstruction

/-- Hamming weight of an `n`-bit string. -/
def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- CLY22 explicit `O(n)`-sparse target function in `P`: inputs of Hamming weight `1` or `n`. -/
def clyTarget (n : ℕ) (x : BitString n) : Bool :=
  decide (hammingWeight x = 1 ∨ hammingWeight x = n)

/-- CLY22 explicit obstruction set: words of Hamming weight in `{0, 1, 2, n - 2, n - 1, n}`. -/
def clyObstructionSet (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => hammingWeight x ∈ ({0, 1, 2, n - 2, n - 1, n} : Finset ℕ)

private theorem hammingWeight_const_false (n : ℕ) :
    hammingWeight (fun _ : Fin n => false) = 0 := by
  simp [hammingWeight]

private theorem hammingWeight_const_true (n : ℕ) :
    hammingWeight (fun _ : Fin n => true) = n := by
  simp [hammingWeight]

private theorem hammingWeight_update_false {n : ℕ} (a : Fin n) :
    hammingWeight (Function.update (fun _ : Fin n => false) a true) = 1 := by
  have h : (Finset.univ.filter fun i : Fin n =>
      Function.update (fun _ : Fin n => false) a true i = true) = {a} := by
    ext i
    by_cases hi : i = a <;> simp [hi]
  simp [hammingWeight, h]

private theorem hammingWeight_update_true {n : ℕ} (a : Fin n) :
    hammingWeight (Function.update (fun _ : Fin n => true) a false) = n - 1 := by
  have h : (Finset.univ.filter fun i : Fin n =>
      Function.update (fun _ : Fin n => true) a false i = true) = Finset.univ.erase a := by
    ext i
    by_cases hi : i = a <;> simp [hi]
  simp [hammingWeight, h, Finset.card_erase_of_mem]

private theorem hammingWeight_update2_false {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    hammingWeight (Function.update (Function.update (fun _ : Fin n => false) a true) b true) =
      2 := by
  have h : (Finset.univ.filter fun i : Fin n =>
      Function.update (Function.update (fun _ : Fin n => false) a true) b true i = true) =
      {a, b} := by
    ext i
    by_cases hib : i = b <;> by_cases hia : i = a <;> simp [Function.update, hib, hia]
  simp [hammingWeight, h, Finset.card_pair hab]

private theorem hammingWeight_update2_true {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    hammingWeight (Function.update (Function.update (fun _ : Fin n => true) a false) b false) =
      n - 2 := by
  have h : (Finset.univ.filter fun i : Fin n =>
      Function.update (Function.update (fun _ : Fin n => true) a false) b false i = true) =
      (Finset.univ.erase a).erase b := by
    ext i
    by_cases hib : i = b <;> by_cases hia : i = a <;> simp [Function.update, hib, hia]
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [hammingWeight, h, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

private theorem card_filter_hammingWeight_eq (n k : ℕ) :
    (Finset.univ.filter fun x : BitString n => hammingWeight x = k).card ≤ n.choose k := by
  let supp : BitString n → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = true
  have hinj : Set.InjOn supp (Finset.univ.filter fun x : BitString n => hammingWeight x = k) := by
    intro x _ y _ hxy
    funext i
    have hi : i ∈ supp x ↔ i ∈ supp y := by rw [hxy]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hsub : (Finset.univ.filter fun x : BitString n => hammingWeight x = k).image supp ⊆
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  calc (Finset.univ.filter fun x : BitString n => hammingWeight x = k).card
      = ((Finset.univ.filter fun x : BitString n => hammingWeight x = k).image supp).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsub
    _ = n.choose k := by simp

/-- Sparsity of `clyTarget n`: at most `n + 1` inputs are accepted. -/
theorem card_acceptingTables_clyTarget (n : ℕ) :
    (acceptingTables (clyTarget n)).card ≤ n + 1 := by
  let w1 := Finset.univ.filter fun x : BitString n => hammingWeight x = 1
  let wn := Finset.univ.filter fun x : BitString n => hammingWeight x = n
  have hsub : acceptingTables (clyTarget n) ⊆ w1 ∪ wn := by
    intro x hx
    rw [mem_acceptingTables, clyTarget, decide_eq_true_eq] at hx
    rcases hx with h1 | hn'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩)
  have hc1 : w1.card ≤ n := by simpa using card_filter_hammingWeight_eq n 1
  have hcn : wn.card ≤ 1 := by simpa using card_filter_hammingWeight_eq n n
  have hu := Finset.card_union_le w1 wn
  exact (Finset.card_le_card hsub).trans (by omega)

/-- The CLY22 obstruction set is nonempty. -/
theorem clyObstructionSet_nonempty (n : ℕ) : (clyObstructionSet n).Nonempty :=
  ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight_const_false]⟩⟩

/-- Size bound on the CLY22 obstruction set: `|(clyObstructionSet n)| ≤ 2 * n ^ 2` (`4 ≤ n`). -/
theorem card_clyObstructionSet_le {n : ℕ} (hn : 4 ≤ n) :
    (clyObstructionSet n).card ≤ 2 * n ^ 2 := by
  let slice := fun k => Finset.univ.filter fun x : BitString n => hammingWeight x = k
  have hsub : clyObstructionSet n ⊆
      slice 0 ∪ slice 1 ∪ slice 2 ∪ slice (n - 2) ∪ slice (n - 1) ∪ slice n := by
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hw with
      h | h | h | h | h | h <;> simp [slice, h]
  have h0 : (slice 0).card ≤ 1 := by simpa using card_filter_hammingWeight_eq n 0
  have h1 : (slice 1).card ≤ n := by simpa using card_filter_hammingWeight_eq n 1
  have h2 : (slice 2).card ≤ n.choose 2 := card_filter_hammingWeight_eq n 2
  have hn2 : (slice (n - 2)).card ≤ n.choose (n - 2) := card_filter_hammingWeight_eq n (n - 2)
  have hn1 : (slice (n - 1)).card ≤ n.choose (n - 1) := card_filter_hammingWeight_eq n (n - 1)
  have hnn : (slice n).card ≤ 1 := by simpa using card_filter_hammingWeight_eq n n
  have hc2 : n.choose (n - 2) = n.choose 2 := Nat.choose_symm (by omega)
  have hc1 : n.choose (n - 1) = n := by rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  have hch2 : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hlin : 2 * n + 2 ≤ n * n := by nlinarith
  have hu : (clyObstructionSet n).card ≤
      (slice 0).card + (slice 1).card + (slice 2).card +
        (slice (n - 2)).card + (slice (n - 1)).card + (slice n).card := by
    have h := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (slice 0 ∪ slice 1 ∪ slice 2 ∪ slice (n - 2) ∪ slice (n - 1))
      (slice n)
    have u2 := Finset.card_union_le (slice 0 ∪ slice 1 ∪ slice 2 ∪ slice (n - 2)) (slice (n - 1))
    have u3 := Finset.card_union_le (slice 0 ∪ slice 1 ∪ slice 2) (slice (n - 2))
    have u4 := Finset.card_union_le (slice 0 ∪ slice 1) (slice 2)
    have u5 := Finset.card_union_le (slice 0) (slice 1)
    omega
  rw [Nat.pow_two]
  omega

private theorem hammingWeight_update2_false_eval {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    hammingWeight (Function.update (Function.update (fun _ : Fin n => false) x bx) y by_) =
      (if bx && by_ then 2 else if bx || by_ then 1 else 0) := by
  cases bx <;> cases by_
  · simp [hammingWeight_const_false]
  · simp [hammingWeight_update_false]
  · rw [Function.update_comm hxy]
    simp [hammingWeight_update_false]
  · simp [hammingWeight_update2_false hxy]

private theorem hammingWeight_update2_true_eval {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    hammingWeight (Function.update (Function.update (fun _ : Fin n => true) x bx) y by_) =
      (if bx && by_ then n else if bx || by_ then n - 1 else n - 2) := by
  cases bx <;> cases by_
  · simp [hammingWeight_update2_true hxy]
  · rw [Function.update_comm hxy]
    simp [hammingWeight_update_true]
  · simp [hammingWeight_update_true]
  · simp [hammingWeight_const_true]

private theorem update2_false_mem_clyObstructionSet {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    Function.update (Function.update (fun _ : Fin n => false) x bx) y by_ ∈
      clyObstructionSet n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [hammingWeight_update2_false_eval hxy]
  cases bx <;> cases by_ <;> simp

private theorem update2_true_mem_clyObstructionSet {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    Function.update (Function.update (fun _ : Fin n => true) x bx) y by_ ∈
      clyObstructionSet n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [hammingWeight_update2_true_eval hxy]
  cases bx <;> cases by_ <;> simp

private theorem clyTarget_update2_true {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    clyTarget n (Function.update (Function.update (fun _ : Fin n => true) x bx) y by_) =
      (bx && by_) := by
  rw [clyTarget, hammingWeight_update2_true_eval hxy]
  cases bx <;> cases by_ <;> simp <;> omega

private theorem clyTarget_update2_false {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} (hxy : x ≠ y)
    (bx by_ : Bool) :
    clyTarget n (Function.update (Function.update (fun _ : Fin n => false) x bx) y by_) =
      (bx ^^ by_) := by
  rw [clyTarget, hammingWeight_update2_false_eval hxy]
  cases bx <;> cases by_ <;> simp <;> omega

/-- **CLY22 Corollary 4.9 / Lemma 4.8:** for `4 ≤ n`, `clyObstructionSet n` is an explicit `B₂`
obstruction against circuits of size `2 * n - 3`. -/
theorem isB2Obstruction_clyObstructionSet {n : ℕ} (hn : 4 ≤ n) :
    IsB2Obstruction (2 * n - 3) (clyObstructionSet n) (clyTarget n) := by
  intro c hcSize
  by_contra! hAll
  let f : BitString n → Bool := fun x => c.eval fullInterpretation x 0
  have hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2 := by
    have hle := complexity_le_of_computes (I := fullInterpretation (k := 2)) c
      ((Circuit.computes_single_iff (f := f)).mpr fun _ => rfl)
    omega
  obtain ⟨x, y, hxy, hRes⟩ :=
    Cslib.Circuits.Boolean.exists_lt_pair_not_isAndType_or_not_isXorType (by omega) hlt
  rcases hRes with hNoAnd | hNoXor
  · apply hNoAnd (fun _ => true)
    have hfun : (fun bx by_ =>
        f (Function.update (Function.update (fun _ : Fin n => true) x bx) y by_)) =
        fun bx by_ => bx && by_ := funext fun bx => funext fun by_ =>
      (hAll _ (update2_true_mem_clyObstructionSet hxy.ne bx by_)).trans
        (clyTarget_update2_true hn hxy.ne bx by_)
    rw [hfun]
    decide
  · apply hNoXor (fun _ => false)
    have hfun : (fun bx by_ =>
        f (Function.update (Function.update (fun _ : Fin n => false) x bx) y by_)) =
        fun bx by_ => bx ^^ by_ := funext fun bx => funext fun by_ =>
      (hAll _ (update2_false_mem_clyObstructionSet hxy.ne bx by_)).trans
        (clyTarget_update2_false hn hxy.ne bx by_)
    rw [hfun]
    decide

/-- **CLY22 Theorem 1.4 / Corollary 4.11:** for `4 ≤ n`, `clyTarget n` cannot be computed by
probabilistic `B₂` circuits of size `2 * n - 3` (i.e., `2n - 2` lower bound) within error
`< 1 / (2 * n ^ 2)`. -/
theorem clyTarget_not_computesWithError {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    (hε : ε < 1 / (2 * (n : ℝ) ^ 2)) (P : ProbabilisticB2Circuit n (2 * n - 3)) :
    ¬ ComputesWithError P (clyTarget n) ε := by
  have hcard : ((clyObstructionSet n).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast card_clyObstructionSet_le hn
  have hpos : (0 : ℝ) < (clyObstructionSet n).card :=
    Nat.cast_pos.mpr (clyObstructionSet_nonempty n).card_pos
  have hlt : ε < 1 / ((clyObstructionSet n).card : ℝ) :=
    hε.trans_le (one_div_le_one_div_of_le hpos hcard)
  exact not_computesWithError_of_isB2Obstruction (isB2Obstruction_clyObstructionSet hn)
    (clyObstructionSet_nonempty n) (fun _ _ => rfl) hlt P

/-- The uniform `(n + 1)`-sparse language whose `n`-bit slice is `clyTarget n`. -/
def clySparseLanguage : Set (List Bool) :=
  {w | w.count true = 1 ∨ w.count true = w.length}

/-- The `n`-bit slice of `clySparseLanguage` is `clyTarget n`. -/
theorem clySparseLanguage_slice (n : ℕ) :
    Language.slice (clySparseLanguage : Language Bool) n = clyTarget n := by
  funext x
  have hcount : (List.ofFn x).count true = hammingWeight x := by
    rw [List.count_eq_countP, List.countP_ofFn]
    simp only [hammingWeight, beq_iff_eq]
  rw [Bool.eq_iff_iff, @Language.slice_eq_true_iff Bool clySparseLanguage n x]
  change (List.ofFn x ∈ {w : List Bool | w.count true = 1 ∨ w.count true = w.length}) ↔
    clyTarget n x = true
  simp [hcount, clyTarget]

/-- The `(n + 1)`-sparse hard language `clySparseLanguage` belongs to `P`. -/
theorem clySparseLanguage_mem_P :
    clySparseLanguage ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun w : List Bool => (w.count true == 1) || (w.count true == w.length), ?_, ?_⟩
  · have hcount : ComputableInPolyTime (fun w : List Bool => w.count true) encBits encUnary :=
      ComputableInPolyTime.bitsCountWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.const true)
    have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have h1 : ComputableInPolyTime (fun w : List Bool => w.count true == 1) encBits encBool :=
      ComputableInPolyTime.unary_beq hcount (ComputableInPolyTime.const 1)
    have h2 : ComputableInPolyTime (fun w : List Bool => w.count true == w.length)
        encBits encBool := ComputableInPolyTime.unary_beq hcount hlen
    exact ComputableInPolyTime.bool_or' h1 h2
  · intro w
    simp [clySparseLanguage, Bool.or_eq_true, beq_iff_eq]

end ExplicitObstruction

section SharpMagnification

/-- An `ε`-almost-universal hash family from `BitString n` to `BitString m`, realized by `B₂`
circuits of size at most `sizeBound`. -/
structure AlmostUniversalHashB2 (n m sizeBound : ℕ) (ε : ℝ) where
  /-- Type of hash seeds indexing the family. -/
  seed : Type
  [fintype : Fintype seed]
  [nonempty : Nonempty seed]
  /-- Multi-output `B₂` circuit computing the hash function for seed `v`. -/
  circuit : seed → Circuit (fullSignature 2 Bool) n m
  /-- Every hash circuit in the family has size at most `sizeBound`. -/
  size_le : ∀ v, (circuit v).size ≤ sizeBound
  /-- Nonnegativity of the collision-probability bound `ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Pairwise collision probability over a uniform random seed is at most `ε`. -/
  collision_le : ∀ x y : BitString n, x ≠ y →
    ((Finset.univ.filter fun v : seed =>
      (circuit v).eval fullInterpretation x = (circuit v).eval fullInterpretation y).card : ℝ) /
        (Fintype.card seed : ℝ) ≤ ε

attribute [instance] AlmostUniversalHashB2.fintype AlmostUniversalHashB2.nonempty

open Classical in
/-- The hashed acceptance image of `f` under seed `v` of `H`. -/
noncomputable def hashedImage {n m sizeH : ℕ} {ε : ℝ}
    (f : BitString n → Bool) (H : AlmostUniversalHashB2 n m sizeH ε) (v : H.seed) :
    BitString m → Bool :=
  fun h => decide (∃ x : BitString n, f x = true ∧ (H.circuit v).eval fullInterpretation x = h)

open Classical in
/-- The hashed target induced on an obstruction set `S`. -/
noncomputable def hashedObstructionTarget {n m sizeH : ℕ} {ε : ℝ}
    (S : Finset (BitString n)) (target : BitString n → Bool)
    (H : AlmostUniversalHashB2 n m sizeH ε) (v : H.seed) : BitString m → Bool :=
  fun h => decide (∃ x ∈ S, target x = true ∧ (H.circuit v).eval fullInterpretation x = h)

/-- Characterization of `hashedImage f H v h = true`. -/
@[simp] theorem hashedImage_eq_true_iff {n m sizeH : ℕ} {ε : ℝ}
    {f : BitString n → Bool} {H : AlmostUniversalHashB2 n m sizeH ε} {v : H.seed}
    {h : BitString m} :
    hashedImage f H v h = true ↔
      ∃ x : BitString n, f x = true ∧ (H.circuit v).eval fullInterpretation x = h := by
  classical
  simp [hashedImage]

/-- Characterization of `hashedObstructionTarget S target H v h = true`. -/
@[simp] theorem hashedObstructionTarget_eq_true_iff {n m sizeH : ℕ} {ε : ℝ}
    {S : Finset (BitString n)} {target : BitString n → Bool}
    {H : AlmostUniversalHashB2 n m sizeH ε} {v : H.seed} {h : BitString m} :
    hashedObstructionTarget S target H v h = true ↔
      ∃ x ∈ S, target x = true ∧ (H.circuit v).eval fullInterpretation x = h := by
  classical
  simp [hashedObstructionTarget]

/-- Every single-output De Morgan circuit on `m` inputs is simulated by a `B₂` circuit of at most
the same size. -/
theorem exists_b2Circuit_of_deMorgan {m : ℕ} (c : Circuit Boolean.signature m 1) :
    ∃ d : Circuit (fullSignature 2 Bool) m 1,
      d.eval fullInterpretation = c.eval Boolean.interpretation ∧ d.size ≤ c.size := by
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation (fun op => by cases op <;> simp)
  simpa only [one_mul] using c.exists_simulation_le hsim

/-- **CLY22 Lemma 4.2 + oracle replacement:** if every hashed slice `hashedImage f H v` admits a
`B₂` circuit of size at most `sizeD`, then `f` admits a `ProbabilisticB2Circuit` of size at most
`sizeH + sizeD` with one-sided error at most `S * ε`. -/
theorem exists_probabilisticB2Circuit_of_almostUniversalHash {n m sizeH sizeD S : ℕ} {ε : ℝ}
    {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hSlice : ∀ v : H.seed, ∃ d : Circuit (fullSignature 2 Bool) m 1,
      d.Computes fullInterpretation (single (hashedImage f H v)) ∧ d.size ≤ sizeD) :
    ∃ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ComputesWithOneSidedError P f ((S : ℝ) * ε) := by
  classical
  choose d hdComp hdSize using hSlice
  let P : ProbabilisticB2Circuit n (sizeH + sizeD) :=
    { seed := H.seed
      circuit := fun v => (d v).comp (H.circuit v)
      size_le := fun v => by
        rw [Circuit.size_comp]
        exact Nat.add_le_add (H.size_le v) (hdSize v) }
  refine ⟨P, ?_, ?_⟩
  · intro x hx v
    have hval := congrFun (hdComp v ((H.circuit v).eval fullInterpretation x)) 0
    change ((d v).comp (H.circuit v)).eval fullInterpretation x 0 = true
    rw [Circuit.eval_comp, hval]
    dsimp only [single]
    rw [hashedImage_eq_true_iff]
    exact ⟨x, hx, rfl⟩
  · intro x hx
    let col : BitString n → Finset H.seed := fun y => Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation x = (H.circuit v).eval fullInterpretation y
    have hsub : (Finset.univ.filter fun v : H.seed =>
        (P.circuit v).eval fullInterpretation x 0 ≠ f x) ⊆
        (acceptingTables f).biUnion col := by
      intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      have htrue : ((d v).comp (H.circuit v)).eval fullInterpretation x 0 = true := by
        cases h0 : (P.circuit v).eval fullInterpretation x 0 <;> simp_all [P]
      have hval := congrFun (hdComp v ((H.circuit v).eval fullInterpretation x)) 0
      rw [Circuit.eval_comp, hval] at htrue
      dsimp only [single] at htrue
      rw [hashedImage_eq_true_iff] at htrue
      obtain ⟨y, hy, heq⟩ := htrue
      exact Finset.mem_biUnion.mpr ⟨y, mem_acceptingTables.mpr hy,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
    have hseedPos : (0 : ℝ) < Fintype.card H.seed := Nat.cast_pos.mpr Fintype.card_pos
    have hcardNat : errorCount P f x ≤ ∑ y ∈ acceptingTables f, (col y).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcolLe : ∀ y ∈ acceptingTables f, ((col y).card : ℝ) / (Fintype.card H.seed : ℝ) ≤ ε := by
      intro y hy
      have hxy : x ≠ y := fun heq => by
        subst heq
        have hy' := mem_acceptingTables.mp hy
        rw [hx] at hy'
        cases hy'
      exact H.collision_le x y hxy
    have hcardReal : (errorCount P f x : ℝ) / (Fintype.card H.seed : ℝ) ≤
        ∑ y ∈ acceptingTables f, ((col y).card : ℝ) / (Fintype.card H.seed : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right (by exact_mod_cast hcardNat) hseedPos.le
    calc errorProb P f x
        ≤ ∑ _y ∈ acceptingTables f, ε := hcardReal.trans (Finset.sum_le_sum hcolLe)
      _ = ((acceptingTables f).card : ℝ) * ε := by simp
      _ ≤ (S : ℝ) * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hSparse) H.eps_nonneg

/-- Transfer De Morgan upper bounds on hashed slices to a `ProbabilisticB2Circuit` for `f`. -/
theorem exists_probabilisticB2Circuit_of_deMorgan_hashedImage {n m sizeH sizeD S : ℕ} {ε : ℝ}
    {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hDM : ∀ v : H.seed, complexity Boolean.interpretation (single (hashedImage f H v)) ≤ sizeD) :
    ∃ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ComputesWithOneSidedError P f ((S : ℝ) * ε) := by
  refine exists_probabilisticB2Circuit_of_almostUniversalHash H hSparse fun v => ?_
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single (hashedImage f H v))
  obtain ⟨d, hdEq, hdSize⟩ := exists_b2Circuit_of_deMorgan c
  refine ⟨d, fun x => (congrFun hdEq x).trans (hc x), hdSize.trans (hcs ▸ hDM v)⟩

/-- **CLY22 Theorem 4.1 contrapositive core:** if no `ProbabilisticB2Circuit` of size
`sizeH + sizeD` computes `f` with one-sided error `≤ S * ε`, then some hashed slice
`hashedImage f H v` has De Morgan circuit complexity strictly greater than `sizeD`. -/
theorem exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 {n m sizeH sizeD S : ℕ} {ε : ℝ}
    {f : BitString n → Bool} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hSparse : (acceptingTables f).card ≤ S)
    (hHard : ∀ P : ProbabilisticB2Circuit n (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P f ((S : ℝ) * ε)) :
    ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  by_contra! hAll
  obtain ⟨P, hP⟩ := exists_probabilisticB2Circuit_of_deMorgan_hashedImage H hSparse hAll
  exact hHard P hP

/-- **CLY22 injective-hash lemma (§4.3):** if `|S| * (|S| - 1) * ε < 1`, some seed `v : H.seed`
maps `S` injectively under `H.circuit v`. -/
theorem exists_injective_seed_of_almostUniversalHash {n m sizeH : ℕ} {ε : ℝ}
    {S : Finset (BitString n)} (H : AlmostUniversalHashB2 n m sizeH ε)
    (hEps : ((S.card * (S.card - 1) : ℕ) : ℝ) * ε < 1) :
    ∃ v : H.seed, Set.InjOn (fun x => (H.circuit v).eval fullInterpretation x) S := by
  classical
  let pairs := S.offDiag
  have hbadCard : ∀ p ∈ pairs,
      ((Finset.univ.filter fun v : H.seed =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card : ℝ) /
          (Fintype.card H.seed : ℝ) ≤ ε := fun p hp =>
    H.collision_le p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hsumReal : (∑ p ∈ pairs, (Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2).card : ℝ) < Fintype.card H.seed := by
    have hseedPos : (0 : ℝ) < Fintype.card H.seed := Nat.cast_pos.mpr Fintype.card_pos
    rw [← div_lt_one hseedPos, Finset.sum_div]
    calc ∑ p ∈ pairs, ((Finset.univ.filter fun v : H.seed =>
            (H.circuit v).eval fullInterpretation p.1 =
              (H.circuit v).eval fullInterpretation p.2).card : ℝ) / (Fintype.card H.seed : ℝ)
        ≤ ∑ _p ∈ pairs, ε := Finset.sum_le_sum hbadCard
      _ = (pairs.card : ℝ) * ε := by simp
      _ = ((S.card * (S.card - 1) : ℕ) : ℝ) * ε := by
          simp [pairs, Finset.offDiag_card, Nat.mul_sub_left_distrib]
      _ < 1 := hEps
  have hsum : ∑ p ∈ pairs, (Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2).card < Fintype.card H.seed := by
    exact_mod_cast hsumReal
  have hcomm : ∑ p ∈ pairs, (Finset.univ.filter fun v : H.seed =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2).card =
      ∑ v : H.seed, (pairs.filter fun p =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum' : ∑ v : H.seed, (pairs.filter fun p =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2).card < ∑ _v : H.seed, 1 := by
    simpa [hcomm] using hsum
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt hsum'
  have hempty : (pairs.filter fun p =>
      (H.circuit v).eval fullInterpretation p.1 =
        (H.circuit v).eval fullInterpretation p.2) = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨v, fun x hx y hy heq => ?_⟩
  by_contra hxy
  have hmem : (x, y) ∈ pairs.filter fun p =>
      (H.circuit v).eval fullInterpretation p.1 = (H.circuit v).eval fullInterpretation p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, heq⟩
  rw [hempty] at hmem
  simp at hmem

/-- **CLY22 Theorem 4.5 contrapositive core:** an explicit obstruction
`IsB2Obstruction (sizeH + sizeD) S target` together with an almost-universal `B₂` hash family with
`|S| * (|S| - 1) * ε < 1` forces some hashed target slice `hashedObstructionTarget S target H v`
to require `B₂` (and De Morgan) circuits of size strictly greater than `sizeD`. -/
theorem exists_seed_hashedObstruction_hard {n m sizeH sizeD : ℕ} {ε : ℝ}
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (H : AlmostUniversalHashB2 n m sizeH ε)
    (hObs : IsB2Obstruction (sizeH + sizeD) S target)
    (hEps : ((S.card * (S.card - 1) : ℕ) : ℝ) * ε < 1) :
    ∃ v : H.seed,
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  classical
  obtain ⟨v, hvInj⟩ := exists_injective_seed_of_almostUniversalHash H hEps
  have hB2 : sizeD < complexity (fullInterpretation (k := 2))
      (single (hashedObstructionTarget S target H v)) := by
    by_contra! hle
    obtain ⟨d, hdComp, hdSize⟩ := exists_computes_size_eq_complexity
      (I := fullInterpretation (k := 2)) (f := single (hashedObstructionTarget S target H v))
    let c := d.comp (H.circuit v)
    have hcSize : c.size ≤ sizeH + sizeD := by
      change (d.comp (H.circuit v)).size ≤ sizeH + sizeD
      rw [Circuit.size_comp]
      exact Nat.add_le_add (H.size_le v) (hdSize ▸ hle)
    obtain ⟨x, hxS, hxne⟩ := hObs c hcSize
    apply hxne
    have hval := congrFun (hdComp ((H.circuit v).eval fullInterpretation x)) 0
    change ((d.comp (H.circuit v)).eval fullInterpretation x 0) = target x
    rw [Circuit.eval_comp, hval]
    dsimp only [single]
    cases ht : target x
    · cases hb : hashedObstructionTarget S target H v ((H.circuit v).eval fullInterpretation x)
      · rfl
      · rw [hashedObstructionTarget_eq_true_iff] at hb
        obtain ⟨y, hyS, hyT, heq⟩ := hb
        have hxy : y = x := hvInj hyS hxS heq
        subst hxy
        rw [hyT] at ht
        cases ht
    · rw [hashedObstructionTarget_eq_true_iff]
      exact ⟨x, hxS, ht, rfl⟩
  have hDM : sizeD < complexity Boolean.interpretation
      (single (hashedObstructionTarget S target H v)) := by
    by_contra! hle
    obtain ⟨c, hcComp, hcSize⟩ := exists_computes_size_eq_complexity
      (I := Boolean.interpretation) (f := single (hashedObstructionTarget S target H v))
    obtain ⟨d, hdEq, hdSize⟩ := exists_b2Circuit_of_deMorgan c
    have hdB2 := complexity_le_of_computes (I := fullInterpretation (k := 2)) d
      ((Circuit.computes_single_iff (f := hashedObstructionTarget S target H v)).mpr fun x =>
        (congrFun (congrFun hdEq x) 0).trans (congrFun (hcComp x) 0))
    omega
  exact ⟨v, hB2, hDM⟩

/-- **Gap-MCSP magnification bridge:** if no `ProbabilisticB2Circuit` of size `sizeH + sizeD`
separates `GapMCSP[s₁, s₂]` at truth-table length `2 ^ m` with one-sided error `≤ 2 ^ B * ε`
(say, by failing on an exact separator `F`), then some hashed slice `hashedImage F H v` has De
Morgan circuit complexity strictly greater than `sizeD`. -/
theorem gapMCSP_hashedImage_hard_of_probabilisticB2_hard {s₂ : ℕ → ℕ} {m k sizeH sizeD : ℕ}
    {ε : ℝ} (H : AlmostUniversalHashB2 (2 ^ m) k sizeH ε)
    (F : BitString (2 ^ m) → Bool)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (hHard : ∀ P : ProbabilisticB2Circuit (2 ^ m) (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P F
        (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) * ε)) :
    ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage F H v)) :=
  exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H
    (card_accepting_le_of_rejects_noSet hNo) hHard

/-- **`mcspSquare` magnification bridge:** if `mcspSquare m` has no `ProbabilisticB2Circuit` of
size `sizeH + sizeD` with one-sided error `≤ 2 ^ descriptionBitBound m * ε`, then some hashed
slice `hashedImage (mcspSquare m) H v` has De Morgan circuit complexity `> sizeD`. -/
theorem mcspSquare_hashedImage_hard_of_probabilisticB2_hard {m k sizeH sizeD : ℕ} {ε : ℝ}
    (H : AlmostUniversalHashB2 (2 ^ m) k sizeH ε)
    (hHard : ∀ P : ProbabilisticB2Circuit (2 ^ m) (sizeH + sizeD),
      ¬ ComputesWithOneSidedError P (mcspSquare m)
        (((2 ^ descriptionBitBound m : ℕ) : ℝ) * ε)) :
    ∃ v : H.seed,
      sizeD < complexity Boolean.interpretation (single (hashedImage (mcspSquare m) H v)) :=
  exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H
    (card_accepting_mcspSquare_le m) hHard

end SharpMagnification

end Cslib.MCSP.SharpMagnification
