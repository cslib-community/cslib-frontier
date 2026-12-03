/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalPure
public import CslibFrontier.Computability.Complexity.Problems.BalancedFormula
import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A pure self-reduction for balanced formula evaluation, and its local class

Allender and Koucký reduce balanced formula evaluation to itself on inputs of `n ^ ε` bits by pure
oracle circuits of depth `O(1/ε)` with `O(n)` wires
[AllenderKoucky2010, Proposition 12, ECCC TR08-038 Revision 2, pp. 15–16]. With the number of
oracle gates counted, this puts BFE in the local class `[O(n ^ (1 - β)), n ^ β, O(1/β)]` of
constant-depth circuits with `O(n)` wires
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52].

The circuit differs from the source's in how the formula is cut up. The source reduces BFE on `n`
bits to BFE on `4 √n` bits and iterates. Here the tree of the formula is cut once, into layers of
depth `h` with the shorter layer at the top, where `h` is about `ε log₂ n`; each block of a layer
is one oracle gate for BFE on the letters of its connectives and the values below it. This gives
queries of at most `n ^ ε` bits and `O(n ^ (1 - ε))` of them for every `ε` in `(0, 1)`. As in the
source, whether the input is the word of a formula is checked by evaluating, in the same way, the
formula of the same depth with only AND whose leaves check two letters each.

* The oracle is BFE itself, so that this is a self-reduction. At input lengths below
  `2 ^ (8 / ε)` the blocks of depth one are De Morgan circuits and there are no oracle gates.
* The circuits are nonuniform; the source's Dlogtime uniformity is not formalized.
* The bounds are stated for `0 < ε < 1`. For `ε > 1` the bound `O(n ^ (1 - ε))` on the number of
  oracle gates is below one for large `n`, so that the statement would put this `NC¹`-complete
  problem in constant depth with `O(n)` wires and no oracle gates.

## Main results

* `Cslib.Circuits.Boolean.exists_pureReduction_balancedFormulaEvaluation`: Proposition 12 of
  Allender and Koucký, nonuniformly, with the number of oracle gates.
* `Cslib.Circuits.Boolean.localPureClass_balancedFormulaEvaluation`: BFE is in these local
  classes.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Cslib.Complexity.BalancedFormula

section Blocks

variable {n : ℕ} {O : Language Bool}

/-- **One block.** From the sources of the letters of the connectives of a block of depth `r`,
a circuit for the value of each node below the block and a circuit `B` for BFE on a formula of
depth `r`, a circuit for the value of the root of the block, with one copy of `B`. -/
private theorem exists_block {r δ : ℕ} (B : Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ y, B.eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (label : List Bool → Fin 3 → Fin n ⊕ Bool) (child : List Bool → Circuit oracleSignature n 1)
    (hchild : ∀ u, (child u).depth ≤ δ) :
    ∃ c : Circuit oracleSignature n 1,
      (∀ x op, (∀ p : List Bool, p.length < r → substitute (label p) x = (op p).code) →
        c.eval (oracleInterpretation O) x 0 =
          value r op fun u => (child u).eval (oracleInterpretation O) x 0) ∧
      c.depth ≤ B.depth + max 1 δ ∧
      ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
        ∀ κ, (∀ u, (child u).program.cost f ≤ κ) →
          c.program.cost f ≤ B.program.cost f + 2 ^ r * κ := by
  choose S hS hSd hSc using fun s : Fin n ⊕ Bool =>
    exists_sourceCircuit (n := n) fun _ : Fin 1 => s
  obtain ⟨G, hG⟩ : ∃ G : Fin (2 ^ (r + 1) - 1) → Fin 3 → Circuit oracleSignature n 1,
      G = fun (k : Fin (2 ^ (r + 1) - 1)) (j : Fin 3) =>
        if (k : ℕ) < 2 ^ r - 1 then S (label ((labelOrder r).getD k []) j)
        else if j = 0 then child ((paths r).getD ((k : ℕ) - (2 ^ r - 1)) [])
        else S (.inr false) :=
    ⟨_, rfl⟩
  have hsplit : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
    have := Nat.one_le_two_pow (n := r)
    rw [pow_succ]
    omega
  have hlen : (labelOrder r).length = 2 ^ r - 1 := by
    have := length_labelOrder r
    omega
  refine ⟨B.comp (Circuit.pi fun p => G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2),
    fun x op hlabel => ?_, ?_, fun f hf κ hκ => ?_⟩
  · rw [Circuit.eval_comp, hB, Bool.eq_iff_iff, Language.slice_eq_true_iff, ← word_mem_iff]
    refine iff_of_eq (congrArg (· ∈ balancedFormulaEvaluation) (eq_word_iff.2 ?_))
    have hblock (k : Fin (2 ^ (r + 1) - 1)) : BitString.listBlock 3 (List.ofFn
        ((Circuit.pi fun p => G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2).eval
          (oracleInterpretation O) x)) k =
        List.ofFn fun j => (G k j).eval (oracleInterpretation O) x 0 := by
      rw [BitString.listBlock_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      rw [BitString.block_apply, Circuit.eval_pi]
      exact congrArg (fun q : Fin (2 ^ (r + 1) - 1) × Fin 3 => (G q.1 q.2).eval
        (oracleInterpretation O) x 0) (finProdFinEquiv.symm_apply_apply (k, j))
    refine ⟨List.length_ofFn, fun p hp => ?_, fun u hu => ?_⟩
    · have hk : (labelOrder r).idxOf p < (labelOrder r).length := List.idxOf_lt_length_iff.2 hp
      refine (hblock ⟨(labelOrder r).idxOf p, by omega⟩).trans ?_
      rw [← hlabel p (mem_labelOrder.1 hp)]
      refine congrArg List.ofFn (funext fun j => ?_)
      simp only [hG, ite_eq_left (show (labelOrder r).idxOf p < 2 ^ r - 1 by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
        List.getElem_idxOf, hS]
      rfl
    · have hm : (paths r).idxOf u < (paths r).length := List.idxOf_lt_length_iff.2 hu
      have hm' : (paths r).idxOf u < 2 ^ r := by rwa [length_paths] at hm
      refine (hblock ⟨2 ^ r - 1 + (paths r).idxOf u, by omega⟩).trans
        (congrArg List.ofFn (funext fun j => ?_))
      simp only [hG, ite_eq_right (show ¬2 ^ r - 1 + (paths r).idxOf u < 2 ^ r - 1 by omega),
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
        Option.getD_some, List.getElem_idxOf]
      split_ifs with hj
      · subst hj
        rfl
      · rw [hS]
        fin_cases j
        · exact absurd rfl hj
        all_goals rfl
  · refine (Circuit.depth_comp_le _ _).trans
      (Nat.add_le_add_left (Circuit.depth_pi_le _ fun p => ?_) _)
    rw [hG]
    dsimp only
    split_ifs
    · exact (hSd _).trans (le_max_left _ _)
    · exact (hchild _).trans (le_max_right _ _)
    · exact (hSd _).trans (le_max_left _ _)
  · rw [Circuit.cost_program_comp, Circuit.cost_program_pi, Nat.add_comm (B.program.cost f)]
    refine Nat.add_le_add_right ?_ _
    have hsum : ∑ p, (G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2).program.cost f =
        ∑ k, ∑ j, (G k j).program.cost f := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun q : Fin (2 ^ (r + 1) - 1) × Fin 3 => (G q.1 q.2).program.cost f)
        (finProdFinEquiv.symm_apply_apply (k, j))
    rw [hsum]
    have hk (k : Fin (2 ^ (r + 1) - 1)) :
        ∑ j, (G k j).program.cost f ≤ if (k : ℕ) < 2 ^ r - 1 then 0 else κ := by
      split_ifs with h
      · refine (Finset.sum_eq_zero fun j _ => ?_).le
        rw [show G k j = S (label ((labelOrder r).getD k []) j) by simp [hG, h]]
        exact hSc _ f hf
      · rw [Fin.sum_univ_three,
          show G k 0 = child ((paths r).getD (k - (2 ^ r - 1)) []) by simp [hG, h],
          show G k 1 = S (.inr false) by simp [hG, h],
          show G k 2 = S (.inr false) by simp [hG, h], hSc _ f hf]
        simpa using hκ _
    refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range fun k => if k < 2 ^ r - 1 then 0 else κ, hsplit,
      Finset.sum_range_add]
    have h₁ : ∑ k ∈ Finset.range (2 ^ r - 1), (if k < 2 ^ r - 1 then 0 else κ) = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_left (Finset.mem_range.1 hk)
    have h₂ : ∑ k ∈ Finset.range (2 ^ r), (if 2 ^ r - 1 + k < 2 ^ r - 1 then 0 else κ) =
        2 ^ r * κ := by
      rw [Finset.sum_congr rfl fun k _ => ite_eq_right (show ¬2 ^ r - 1 + k < 2 ^ r - 1 by omega),
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [h₁, h₂, Nat.zero_add]

/-- The number of blocks in `k` layers of blocks of depth `h`. -/
private def blockCount (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ h * blockCount h k

private theorem blockCount_le {h : ℕ} (hh : 0 < h) (k : ℕ) :
    2 ^ h * blockCount h k + 2 ≤ 2 ^ (k * h + 1) := by
  have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow hh.ne' 2
  induction k with
  | zero => simp [blockCount]
  | succ k ih =>
    have hmul := Nat.mul_le_mul_left (2 ^ h) ih
    have hpow : 2 ^ ((k + 1) * h + 1) = 2 ^ h * 2 ^ (k * h + 1) := by
      rw [← pow_add]
      ring_nf
    rw [blockCount, hpow]
    rw [Nat.mul_add] at hmul ⊢
    omega

/-- **Layers of blocks.** `k` layers of blocks of depth `h` over circuits for the leaves. -/
private theorem exists_blocks {h D Δ : ℕ} (B : Circuit oracleSignature ((2 ^ (h + 1) - 1) * 3) 1)
    (hB : ∀ y, B.eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : B.depth ≤ D) (k : ℕ) :
    ∀ (label : List Bool → Fin 3 → Fin n ⊕ Bool) (leaf : List Bool → Circuit oracleSignature n 1),
      (∀ u, (leaf u).depth ≤ Δ) → ∃ c : Circuit oracleSignature n 1,
        (∀ x op, (∀ p : List Bool, p.length < k * h → substitute (label p) x = (op p).code) →
          c.eval (oracleInterpretation O) x 0 =
            value (k * h) op fun u => (leaf u).eval (oracleInterpretation O) x 0) ∧
        c.depth ≤ Δ + 1 + k * (D + 1) ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          ∀ M μ, B.program.cost f ≤ M → (∀ u, (leaf u).program.cost f ≤ μ) →
            c.program.cost f ≤ blockCount h k * M + 2 ^ (k * h) * μ := by
  induction k with
  | zero =>
    intro label leaf hleaf
    refine ⟨leaf [], fun x op _ => ?_, (hleaf _).trans (by omega), fun f _ M μ _ hμ => ?_⟩
    · rw [Nat.zero_mul, value_zero]
    · simpa [blockCount] using hμ []
  | succ k ih =>
    intro label leaf hleaf
    choose c hc hcd hcc using fun u : List Bool =>
      ih (fun p => label (u ++ p)) (fun v => leaf (u ++ v)) fun v => hleaf _
    obtain ⟨d, hd, hdd, hdc⟩ := exists_block B hB label c hcd
    refine ⟨d, fun x op hlabel => ?_, ?_, fun f hf M μ hM hμ => ?_⟩
    · rw [hd x op fun p hp => hlabel p (hp.trans_le (Nat.le_mul_of_pos_left h k.succ_pos)),
        show (k + 1) * h = h + k * h by ring, value_add]
      refine value_congr (fun _ _ => rfl) fun u hu => ?_
      exact hc u x (fun p => op (u ++ p)) fun p hp => hlabel _ (by
        rw [List.length_append, hu, Nat.succ_mul]
        omega)
    · refine hdd.trans ?_
      rw [Nat.succ_mul]
      omega
    · refine (hdc f hf _ fun u => hcc u f hf M μ hM fun v => hμ _).trans ?_
      have hpow : 2 ^ ((k + 1) * h) = 2 ^ h * 2 ^ (k * h) := by
        rw [← pow_add]
        ring_nf
      rw [blockCount, hpow]
      exact (Nat.add_le_add_right hM _).trans_eq (by ring)

/-- **A formula in blocks.** A formula of depth `d` over circuits for its leaves, in blocks of
depth `h` below one block of depth `d % h`. -/
private theorem exists_formulaCircuit {d h D Δ : ℕ} (hh : 0 < h)
    (B : ∀ r, Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ r y, (B r).eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : ∀ r ≤ h, (B r).depth ≤ D) (label : List Bool → Fin 3 → Fin n ⊕ Bool)
    (leaf : List Bool → Circuit oracleSignature n 1) (hleaf : ∀ u, (leaf u).depth ≤ Δ) :
    ∃ c : Circuit oracleSignature n 1,
      (∀ x op, (∀ p : List Bool, p.length < d → substitute (label p) x = (op p).code) →
        c.eval (oracleInterpretation O) x 0 =
          value d op fun u => (leaf u).eval (oracleInterpretation O) x 0) ∧
      c.depth ≤ Δ + 1 + (d / h + 1) * (D + 1) ∧
      ∃ N, 2 ^ h * N ≤ 2 ^ (d + 1) + 2 ^ h ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          ∀ M μ, (∀ r ≤ h, (B r).program.cost f ≤ M) → (∀ u, (leaf u).program.cost f ≤ μ) →
            c.program.cost f ≤ N * M + 2 ^ d * μ := by
  have hr : d % h ≤ h := (Nat.mod_lt d hh).le
  have hd : d % h + d / h * h = d := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div d h
  choose c hc hcd hcc using fun u : List Bool =>
    exists_blocks (B h) (hB h) (hBD h le_rfl) (d / h) (fun p => label (u ++ p))
      (fun v => leaf (u ++ v)) fun v => hleaf _
  obtain ⟨e, he, hed, hec⟩ := exists_block (B (d % h)) (hB _) label c hcd
  refine ⟨e, fun x op hlabel => ?_, ?_, 1 + 2 ^ (d % h) * blockCount h (d / h), ?_,
    fun f hf M μ hM hμ => ?_⟩
  · have hsplit := value_add (d % h) (d / h * h) op
      fun u => (leaf u).eval (oracleInterpretation O) x 0
    rw [hd] at hsplit
    rw [he x op fun p hp => hlabel p (hp.trans_le (Nat.mod_le _ _)), hsplit]
    refine value_congr (fun _ _ => rfl) fun u hu => ?_
    exact hc u x (fun p => op (u ++ p)) fun p hp => hlabel _ (by
      rw [List.length_append, hu]
      omega)
  · refine hed.trans ?_
    have := hBD (d % h) hr
    rw [Nat.succ_mul]
    omega
  · have hmul := Nat.mul_le_mul_left (2 ^ (d % h)) (blockCount_le hh (d / h))
    have hpow : 2 ^ (d + 1) = 2 ^ (d % h) * 2 ^ (d / h * h + 1) := by
      rw [← pow_add, ← Nat.add_assoc, hd]
    have e : 2 ^ h * (1 + 2 ^ (d % h) * blockCount h (d / h)) =
        2 ^ h + 2 ^ (d % h) * (2 ^ h * blockCount h (d / h)) := by ring
    rw [Nat.mul_add] at hmul
    omega
  · refine (hec f hf _ fun u => hcc u f hf M μ (hM h le_rfl) fun v => hμ _).trans ?_
    have hpow : 2 ^ d = 2 ^ (d % h) * 2 ^ (d / h * h) := by rw [← pow_add, hd]
    refine (Nat.add_le_add_right (hM _ hr) _).trans_eq ?_
    rw [hpow]
    ring

end Blocks

/-- A formula with only AND is true exactly when all its leaves are. -/
private theorem value_and_eq_true_iff (d : ℕ) (leaf : List Bool → Bool) :
    value d (fun _ => .and) leaf = true ↔ ∀ u : List Bool, u.length = d → leaf u = true := by
  induction d generalizing leaf with
  | zero => simp
  | succ d ih =>
    rw [value_succ]
    simp only [Connective.eval, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h₀, h₁⟩ u hu
      cases u with
      | nil => simp at hu
      | cons b u =>
        cases b
        exacts [h₀ u (by simpa using hu), h₁ u (by simpa using hu)]
    · exact fun h => ⟨fun u hu => h _ (by simpa using hu), fun u hu => h _ (by simpa using hu)⟩

/-- The sources of the bits of letter `k` of a word of `m` letters of three bits. -/
private def letterSource (m k : ℕ) (j : Fin 3) : Fin (m * 3) ⊕ Bool :=
  if h : k < m then .inl (finProdFinEquiv (⟨k, h⟩, j)) else .inr false

private theorem ofFn_substitute_letterSource {m k : ℕ} (hk : k < m) (x : BitString (m * 3)) :
    List.ofFn (substitute (letterSource m k) x) = BitString.listBlock 3 (List.ofFn x) k := by
  refine Eq.trans (congrArg List.ofFn (funext fun j => ?_))
    (BitString.listBlock_ofFn x ⟨k, hk⟩).symm
  simp [letterSource, hk, substitute, BitString.block]

open scoped Classical in
/-- **BFE on a formula of depth `d`**, from circuits `B r` for BFE on formulas of depth `r` and De
Morgan circuits `t₁` and `t₂` recognizing the letters of connectives and of bits: the formula is
evaluated in blocks, and so is the formula with only AND whose leaves check two letters each. -/
private theorem exists_evaluationCircuit {O : Language Bool} {d h D : ℕ} (hh : 0 < h)
    (B : ∀ r, Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ r y, (B r).eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : ∀ r ≤ h, (B r).depth ≤ D) (t₁ t₂ : Circuit signature 3 1)
    (ht₁ : ∀ y, t₁.eval interpretation y 0 = decide (∃ c : Connective, y = c.code))
    (ht₂ : ∀ y, t₂.eval interpretation y 0 = decide (∃ b, y = bitLetter b)) :
    ∃ c : Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1,
      (∀ x, c.eval (oracleInterpretation O) x 0 = balancedFormulaEvaluation.slice _ x) ∧
      c.depth ≤ t₁.depth + t₂.depth + 4 + (d / h + 1) * (D + 1) ∧
      ∃ N, 2 ^ h * N ≤ 2 ^ (d + 1) + 2 ^ h ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          ∀ M τ, (∀ r ≤ h, (B r).program.cost f ≤ M) →
            (t₁.mapOp toOracle).program.cost f ≤ τ → (t₂.mapOp toOracle).program.cost f ≤ τ →
              c.program.cost f ≤
                2 * (N * M) + 2 ^ d * (2 * τ + f (.base .and)) + f (.base .and) := by
  choose S hS hSd hSc using fun s : Fin ((2 ^ (d + 1) - 1) * 3) ⊕ Bool =>
    exists_sourceCircuit fun _ : Fin 1 => s
  have hSe (s) (x : BitString ((2 ^ (d + 1) - 1) * 3)) :
      (S s).eval (oracleInterpretation O) x 0 = s.elim x id :=
    congrFun (hS s O x) 0
  -- The value of the formula, assuming that the input is its word.
  obtain ⟨V, hV, hVd, NV, hNV, hVc⟩ := exists_formulaCircuit (d := d) (Δ := 1) hh B hB hBD
    (fun p => letterSource (2 ^ (d + 1) - 1) ((labelOrder d).idxOf p))
    (fun u => S (letterSource (2 ^ (d + 1) - 1) (2 ^ d - 1 + (paths d).idxOf u) 0))
    fun _ => hSd _
  -- The test of letter `k`.
  have htest (k : ℕ) : ∃ T : Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1,
      (∀ x, T.eval (oracleInterpretation O) x 0 = true ↔
        (k < 2 ^ d - 1 →
          ∃ c : Connective, BitString.listBlock 3 (List.ofFn x) k = List.ofFn c.code) ∧
        (2 ^ d - 1 ≤ k → k < 2 ^ (d + 1) - 1 →
          ∃ b, BitString.listBlock 3 (List.ofFn x) k = List.ofFn (bitLetter b))) ∧
      T.depth ≤ t₁.depth + t₂.depth + 1 ∧
      ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
        ∀ τ, (t₁.mapOp toOracle).program.cost f ≤ τ → (t₂.mapOp toOracle).program.cost f ≤ τ →
          T.program.cost f ≤ τ := by
    have hmono : 2 ^ d - 1 ≤ 2 ^ (d + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.le_succ d)) 1
    by_cases hk : k < 2 ^ (d + 1) - 1
    swap
    · refine ⟨S (.inr true), fun x => iff_of_true (hSe _ x)
        ⟨fun h => by omega, fun _ h => by omega⟩,
        (hSd _).trans (Nat.le_add_left _ _), fun f hf τ _ _ => ?_⟩
      rw [hSc _ f hf]
      exact Nat.zero_le _
    obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit (letterSource (2 ^ (d + 1) - 1) k)
    have heval (t : Circuit signature 3 1) (x : BitString ((2 ^ (d + 1) - 1) * 3)) :
        ((t.mapOp toOracle).comp s).eval (oracleInterpretation O) x 0 =
          t.eval interpretation (substitute (letterSource (2 ^ (d + 1) - 1) k) x) 0 := by
      rw [Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation), hs]
    have hdecode (x : BitString ((2 ^ (d + 1) - 1) * 3)) (w : BitString 3) :
        substitute (letterSource (2 ^ (d + 1) - 1) k) x = w ↔
          BitString.listBlock 3 (List.ofFn x) k = List.ofFn w := by
      rw [← ofFn_substitute_letterSource hk, List.ofFn_inj]
    have hdepth (t : Circuit signature 3 1) : ((t.mapOp toOracle).comp s).depth ≤ t.depth + 1 :=
      (Circuit.depth_comp_le _ _).trans (Nat.add_le_add (Circuit.depth_mapOp _).le hsd)
    have hcost (t : Circuit signature 3 1) (f : OracleOp → ℕ)
        (hf : ∀ v, f (.base (.const v)) = 0) :
        ((t.mapOp toOracle).comp s).program.cost f = (t.mapOp toOracle).program.cost f := by
      rw [Circuit.cost_program_comp, hsc f hf, Nat.zero_add]
    by_cases hint : k < 2 ^ d - 1
    · refine ⟨(t₁.mapOp toOracle).comp s, fun x => ?_, (hdepth _).trans (by omega),
        fun f hf τ h₁ _ => (hcost _ f hf).trans_le h₁⟩
      rw [heval, ht₁, decide_eq_true_iff]
      simp only [hdecode]
      exact ⟨fun h => ⟨fun _ => h, fun h' => by omega⟩, fun h => h.1 hint⟩
    · refine ⟨(t₂.mapOp toOracle).comp s, fun x => ?_, (hdepth _).trans (by omega),
        fun f hf τ _ h₂ => (hcost _ f hf).trans_le h₂⟩
      rw [heval, ht₂, decide_eq_true_iff]
      simp only [hdecode]
      exact ⟨fun h => ⟨fun h' => absurd h' hint, fun _ _ => h⟩,
        fun h => h.2 (by omega) hk⟩
  choose T hT hTd hTc using htest
  -- Pairs of tests, as the leaves of the formula with only AND.
  obtain ⟨P, hP⟩ : ∃ P : List Bool → Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1,
      P = fun u => (Circuit.oneGate (σ := oracleSignature) (.base .and) id).comp
        ((T (2 * (paths d).idxOf u)).append (T (2 * (paths d).idxOf u + 1))) := ⟨_, rfl⟩
  have hand (a b : Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1) :
      (∀ x, ((Circuit.oneGate (σ := oracleSignature) (.base .and) id).comp (a.append b)).eval
          (oracleInterpretation O) x 0 =
        (a.eval (oracleInterpretation O) x 0 && b.eval (oracleInterpretation O) x 0)) ∧
      ((Circuit.oneGate (σ := oracleSignature) (.base .and) id).comp (a.append b)).depth ≤
        1 + max a.depth b.depth ∧
      ∀ f : OracleOp → ℕ,
        ((Circuit.oneGate (σ := oracleSignature) (.base .and) id).comp (a.append b)).program.cost
          f = a.program.cost f + b.program.cost f + f (.base .and) := by
    refine ⟨fun x => ?_, ?_, fun f => ?_⟩
    · rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]
      rfl
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_oneGate]
      exact Nat.add_le_add_left (Circuit.depth_append_le _ _) 1
    · rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_oneGate]
  have hPd (u : List Bool) : (P u).depth ≤ t₁.depth + t₂.depth + 2 := by
    rw [hP]
    refine (hand _ _).2.1.trans ?_
    have h₁ := hTd (2 * (paths d).idxOf u)
    have h₂ := hTd (2 * (paths d).idxOf u + 1)
    omega
  obtain ⟨W, hW, hWd, NW, hNW, hWc⟩ := exists_formulaCircuit (d := d) hh B hB hBD
    (fun _ j => .inr (Connective.and.code j)) P hPd
  have hvalid (x : BitString ((2 ^ (d + 1) - 1) * 3)) :
      W.eval (oracleInterpretation O) x 0 = true ↔
        (∀ k < 2 ^ d - 1,
          ∃ c : Connective, BitString.listBlock 3 (List.ofFn x) k = List.ofFn c.code) ∧
        ∀ k, 2 ^ d - 1 ≤ k → k < 2 ^ (d + 1) - 1 →
          ∃ b, BitString.listBlock 3 (List.ofFn x) k = List.ofFn (bitLetter b) := by
    rw [hW x (fun _ => .and) fun _ _ => rfl, value_and_eq_true_iff]
    simp only [hP, (hand _ _).1, Bool.and_eq_true]
    constructor
    · intro h
      have hall (k : ℕ) (hk : k < 2 ^ (d + 1) - 1) :
          (T k).eval (oracleInterpretation O) x 0 = true := by
        have hs : k / 2 < (paths d).length := by
          rw [length_paths]
          rw [pow_succ] at hk
          omega
        have hu := h _ (mem_paths.1 (List.getElem_mem hs))
        rw [(nodup_paths d).idxOf_getElem _ hs] at hu
        rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
        · rw [show 2 * (k / 2) = k by omega] at hu
          exact hu.1
        · rw [show 2 * (k / 2) + 1 = k by omega] at hu
          exact hu.2
      refine ⟨fun k hk => ((hT k x).1 (hall k ?_)).1 hk,
        fun k h₁ h₂ => ((hT k x).1 (hall k h₂)).2 h₁ h₂⟩
      rw [pow_succ]
      omega
    · rintro ⟨h₁, h₂⟩ u -
      exact ⟨(hT _ x).2 ⟨h₁ _, h₂ _⟩, (hT _ x).2 ⟨h₁ _, h₂ _⟩⟩
  have hdecode (x : BitString ((2 ^ (d + 1) - 1) * 3)) (op : List Bool → Connective)
      (leaf : List Bool → Bool) (hword : List.ofFn x = word d op leaf) :
      V.eval (oracleInterpretation O) x 0 = value d op leaf := by
    obtain ⟨-, hlabel, hleaf⟩ := eq_word_iff.1 hword
    rw [hV x op fun p hp => ?_]
    · refine value_congr (fun _ _ => rfl) fun u hu => ?_
      have hu' := mem_paths.2 hu
      have hk : 2 ^ d - 1 + (paths d).idxOf u < 2 ^ (d + 1) - 1 := by
        have := List.idxOf_lt_length_iff.2 hu'
        rw [length_paths] at this
        rw [pow_succ]
        omega
      rw [hSe]
      exact congrFun (List.ofFn_injective
        ((ofFn_substitute_letterSource hk x).trans (hleaf u hu'))) 0
    · have hp' := mem_labelOrder.2 hp
      have hk : (labelOrder d).idxOf p < 2 ^ (d + 1) - 1 := by
        have := List.idxOf_lt_length_iff.2 hp'
        have := length_labelOrder d
        rw [pow_succ]
        omega
      exact List.ofFn_injective ((ofFn_substitute_letterSource hk x).trans (hlabel p hp'))
  refine ⟨(Circuit.oneGate (σ := oracleSignature) (.base .and) id).comp (V.append W),
    fun x => ?_, ?_, max NV NW, ?_, fun f hf M τ hM h₁ h₂ => ?_⟩
  · rw [Bool.eq_iff_iff, (hand V W).1, Bool.and_eq_true, hvalid, Language.slice_eq_true_iff,
      mem_balancedFormulaEvaluation_iff List.length_ofFn]
    constructor
    · rintro ⟨hv, hlabels, hbits⟩
      have hop (p : List Bool) (hp : p ∈ labelOrder d) : ∃ c : Connective,
          BitString.listBlock 3 (List.ofFn x) ((labelOrder d).idxOf p) = List.ofFn c.code := by
        refine hlabels _ ?_
        have := List.idxOf_lt_length_iff.2 hp
        have := length_labelOrder d
        omega
      have hbit (u : List Bool) (hu : u ∈ paths d) : ∃ b,
          BitString.listBlock 3 (List.ofFn x) (2 ^ d - 1 + (paths d).idxOf u) =
            List.ofFn (bitLetter b) := by
        have := List.idxOf_lt_length_iff.2 hu
        rw [length_paths] at this
        refine hbits _ (Nat.le_add_right _ _) ?_
        rw [pow_succ]
        omega
      have : Nonempty Connective := ⟨.and⟩
      choose! op hop using hop
      choose! leaf hleaf using hbit
      have hword : List.ofFn x = word d op leaf :=
        eq_word_iff.2 ⟨List.length_ofFn, hop, hleaf⟩
      exact ⟨op, leaf, hword, (hdecode x op leaf hword).symm.trans hv⟩
    · rintro ⟨op, leaf, hword, htrue⟩
      obtain ⟨-, hlabel, hleaf⟩ := eq_word_iff.1 hword
      refine ⟨(hdecode x op leaf hword).trans htrue, fun k hk => ?_, fun k hk₁ hk₂ => ?_⟩
      · have hk' : k < (labelOrder d).length := by
          have := length_labelOrder d
          omega
        have := hlabel _ (List.getElem_mem hk')
        rw [(nodup_labelOrder d).idxOf_getElem _ hk'] at this
        exact ⟨_, this⟩
      · have hk' : k - (2 ^ d - 1) < (paths d).length := by
          rw [length_paths]
          rw [pow_succ] at hk₂
          omega
        have := hleaf _ (List.getElem_mem hk')
        rw [(nodup_paths d).idxOf_getElem _ hk',
          show 2 ^ d - 1 + (k - (2 ^ d - 1)) = k by omega] at this
        exact ⟨_, this⟩
  · refine (hand V W).2.1.trans ?_
    omega
  · rcases max_choice NV NW with h | h <;> rw [h] <;> assumption
  · have hv := hVc f hf M 0 hM fun u => (hSc _ f hf).le
    have hw := hWc f hf M (2 * τ + f (.base .and)) hM fun u => by
      rw [hP]
      refine ((hand _ _).2.2 f).trans_le (Nat.add_le_add_right ?_ _)
      rw [two_mul τ]
      exact Nat.add_le_add (hTc _ f hf τ h₁ h₂) (hTc _ f hf τ h₁ h₂)
    have h₃ := Nat.mul_le_mul_right M (le_max_left NV NW)
    have h₄ := Nat.mul_le_mul_right M (le_max_right NV NW)
    rw [(hand V W).2.2 f]
    omega

open scoped Classical in
/-- **BFE reduces to itself on `n ^ ε` bits** [AllenderKoucky2010, Proposition 12,
ECCC TR08-038 Revision 2, pp. 15–16], nonuniformly and with the number of oracle gates. There is
an `A` such that for every `ε` in `(0, 1)` there is a `C` such that at every input length `n` a
pure oracle circuit with the oracle `balancedFormulaEvaluation`
- has depth at most `⌊A / ε⌋`,
- has at most `C n` wires,
- has at most `C n ^ (1 - ε)` oracle gates,
- each of fan-in at most `⌊n ^ ε⌋`,
- and decides `balancedFormulaEvaluation`. -/
theorem exists_pureReduction_balancedFormulaEvaluation :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation balancedFormulaEvaluation) x 0 =
        balancedFormulaEvaluation.slice n x := by
  -- De Morgan circuits recognizing letters, and evaluating the formulas of depth at most one.
  obtain ⟨t₁, ht₁⟩ := Interpretation.IsComplete.exists_computes (I := interpretation)
    fun y : BitString 3 => fun _ : Fin 1 => decide (∃ c : Connective, y = c.code)
  obtain ⟨t₂, ht₂⟩ := Interpretation.IsComplete.exists_computes (I := interpretation)
    fun y : BitString 3 => fun _ : Fin 1 => decide (∃ b, y = bitLetter b)
  choose E hE using fun r => Interpretation.IsComplete.exists_computes (I := interpretation)
    fun y : BitString ((2 ^ (r + 1) - 1) * 3) => fun _ : Fin 1 =>
      balancedFormulaEvaluation.slice _ y
  replace ht₁ (y) : t₁.eval interpretation y 0 = decide (∃ c : Connective, y = c.code) :=
    congrFun (ht₁ y) 0
  replace ht₂ (y) : t₂.eval interpretation y 0 = decide (∃ b, y = bitLetter b) :=
    congrFun (ht₂ y) 0
  obtain ⟨wt, hwt⟩ : ∃ wt, wt = (t₁.mapOp toOracle).program.cost OracleOp.arity +
      (t₂.mapOp toOracle).program.cost OracleOp.arity := ⟨_, rfl⟩
  obtain ⟨we, hwe⟩ : ∃ we, we = ((E 0).mapOp toOracle).program.cost OracleOp.arity +
      ((E 1).mapOp toOracle).program.cost OracleOp.arity := ⟨_, rfl⟩
  have ht0 (t : Circuit signature 3 1) (f : OracleOp → ℕ) (hf : ∀ op, f (.base op) = 0) :
      (t.mapOp toOracle).program.cost f ≤ 0 :=
    (cost_mapOp_toOracle_eq_zero t hf).le
  refine ⟨t₁.depth + t₂.depth + 13 + 9 * (max (E 0).depth (E 1).depth + 1),
    fun ε hε hε1 => ⟨((80 + 2 * wt + 2 * we : ℕ) : ℝ), fun n => ?_⟩⟩
  by_cases hn : ∃ d, n = (2 ^ (d + 1) - 1) * 3
  swap
  · refine exists_circuit_of_forall_notMem (Nat.le_floor ?_) (fun x hx => hn ?_) (Nat.cast_nonneg _)
    · rw [Nat.cast_one, le_div_iff₀ hε]
      push_cast
      have : (0 : ℝ) ≤ t₁.depth + t₂.depth + 9 * (max ((E 0).depth : ℝ) (E 1).depth) := by
        positivity
      linarith
    · obtain ⟨d, h⟩ := exists_length_of_mem_balancedFormulaEvaluation hx
      exact ⟨d, by simpa using h⟩
  obtain ⟨d, rfl⟩ := hn
  have hd1 := Nat.one_le_two_pow (n := d)
  have h3 : 3 * 2 ^ d ≤ (2 ^ (d + 1) - 1) * 3 := by
    rw [pow_succ]
    omega
  have h2 : 2 ^ (d + 1) ≤ (2 ^ (d + 1) - 1) * 3 := by
    rw [pow_succ]
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (((2 ^ (d + 1) - 1) * 3 : ℕ) : ℝ) = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hdm : ((2 : ℝ) ^ d) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).2 (show 2 ^ d ≤ (2 ^ (d + 1) - 1) * 3 by omega)
    rwa [hm, Nat.cast_pow, Nat.cast_ofNat] at this
  by_cases hbig : (2 : ℝ) ^ (8 / ε) ≤ m
  · -- Long inputs: blocks of depth about `ε log₂ n`, each one oracle gate.
    have h8 : (2 : ℝ) ^ (8 : ℕ) ≤ m ^ ε := by
      calc (2 : ℝ) ^ (8 : ℕ) = (2 : ℝ) ^ ((8 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = ((2 : ℝ) ^ (8 / ε)) ^ ε := by
          rw [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hε.ne', Nat.cast_ofNat]
        _ ≤ m ^ ε := Real.rpow_le_rpow (by positivity) hbig hε.le
    have hfl8 : 2 ^ 8 ≤ ⌊m ^ ε⌋₊ := Nat.le_floor (by exact_mod_cast h8)
    have hlog : 8 ≤ Nat.log 2 ⌊m ^ ε⌋₊ := Nat.le_log_of_pow_le one_lt_two hfl8
    obtain ⟨h, hh⟩ : ∃ h, Nat.log 2 ⌊m ^ ε⌋₊ = h + 3 :=
      ⟨Nat.log 2 ⌊m ^ ε⌋₊ - 3, by omega⟩
    have hlow : 8 * 2 ^ h ≤ ⌊m ^ ε⌋₊ := by
      have := Nat.pow_log_le_self 2 (show ⌊m ^ ε⌋₊ ≠ 0 by omega)
      rw [hh, pow_add] at this
      omega
    have hup : ⌊m ^ ε⌋₊ < 16 * 2 ^ h := by
      have := Nat.lt_pow_succ_log_self one_lt_two ⌊m ^ ε⌋₊
      rw [hh, show (h + 3).succ = h + 4 from rfl, pow_add] at this
      omega
    have hlowR : 8 * (2 : ℝ) ^ h ≤ m ^ ε := by
      have := ((Nat.cast_le (α := ℝ)).2 hlow).trans (Nat.floor_le (Real.rpow_nonneg hm0.le ε))
      simpa using this
    have hupR : m ^ ε ≤ 16 * (2 : ℝ) ^ h := by
      have h₁ := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hup)
      push_cast at h₁
      linarith [Nat.lt_floor_add_one (m ^ ε)]
    have hh0 : 0 < h := by omega
    have hfloorm : ⌊m ^ ε⌋₊ ≤ (2 ^ (d + 1) - 1) * 3 := by
      refine Nat.floor_le_of_le ?_
      rw [hm]
      exact (Real.rpow_le_rpow_of_exponent_le hm1 hε1.le).trans_eq (Real.rpow_one m)
    have h2h : 2 ^ h ≤ 2 ^ d := by omega
    have hquot : ((d / h : ℕ) : ℝ) * ε ≤ 2 := by
      have hdε : (d : ℝ) * ε ≤ h + 4 := by
        have : (2 : ℝ) ^ ((d : ℝ) * ε) ≤ (2 : ℝ) ^ ((h : ℝ) + 4) := by
          calc (2 : ℝ) ^ ((d : ℝ) * ε) = ((2 : ℝ) ^ d) ^ ε := by
                rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
            _ ≤ m ^ ε := Real.rpow_le_rpow (by positivity) hdm hε.le
            _ ≤ 16 * (2 : ℝ) ^ h := hupR
            _ = (2 : ℝ) ^ ((h : ℝ) + 4) := by
              rw [Real.rpow_add two_pos, Real.rpow_natCast]
              norm_num
              ring
        exact (Real.rpow_le_rpow_left_iff one_lt_two).1 this
      have hqh : ((d / h : ℕ) : ℝ) * h ≤ d := by exact_mod_cast Nat.div_mul_le_self d h
      have h4 : (4 : ℝ) ≤ h := by exact_mod_cast (show 4 ≤ h by omega)
      have : (((d / h : ℕ) : ℝ) * ε) * h ≤ 2 * h := by
        have := mul_le_mul_of_nonneg_right hqh hε.le
        linarith
      exact le_of_mul_le_mul_right this (by linarith)
    choose Q hQ hQd hQc using fun r =>
      exists_queryCircuit (Sum.inl : Fin ((2 ^ (r + 1) - 1) * 3) → _ ⊕ Bool)
    have hQe (r) (y : BitString ((2 ^ (r + 1) - 1) * 3)) :
        (Q r).eval (oracleInterpretation balancedFormulaEvaluation) y 0 =
          balancedFormulaEvaluation.slice _ y := by
      rw [hQ]
      rfl
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_evaluationCircuit (d := d) (D := 2) hh0 Q hQe
      (fun r _ => hQd r) t₁ t₂ ht₁ ht₂
    have hsize (r) (hr : r ≤ h) : (2 ^ (r + 1) - 1) * 3 ≤ 6 * 2 ^ h := by
      have := Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hr 1)
      rw [pow_succ 2 h] at this
      omega
    have hgate (f : OracleOp → ℕ) (hf : ∀ v, f (.base (.const v)) = 0) (M : ℕ)
        (hM : ∀ r ≤ h, f (.query ((2 ^ (r + 1) - 1) * 3)) ≤ M) (r : ℕ) (hr : r ≤ h) :
        (Q r).program.cost f ≤ M :=
      (hQc r f hf).trans_le (hM r hr)
    refine ⟨c, ?_, ?_, ?_, ?_, hc⟩
    · refine hcd.trans (Nat.le_floor ?_)
      rw [le_div_iff₀ hε]
      push_cast
      have h₁ : ((t₁.depth : ℝ) + t₂.depth + 4) * ε ≤ t₁.depth + t₂.depth + 4 :=
        mul_le_of_le_one_right (by positivity) hε1.le
      have h₂ : (0 : ℝ) ≤ max ((E 0).depth : ℝ) (E 1).depth := by positivity
      linarith
    · have hcost := hcc OracleOp.arity (fun _ => rfl) (6 * 2 ^ h) wt
        (hgate _ (fun _ => rfl) _ hsize) (by omega) (by omega)
      rw [← Nat.cast_mul, Nat.cast_le]
      refine hcost.trans ?_
      rw [show OracleOp.arity (.base .and) = 2 from rfl]
      have hNh : N * 2 ^ h ≤ 3 * 2 ^ d := by
        rw [Nat.mul_comm]
        rw [pow_succ] at hN
        omega
      calc 2 * (N * (6 * 2 ^ h)) + 2 ^ d * (2 * wt + 2) + 2
          = 12 * (N * 2 ^ h) + 2 ^ d * (2 * wt + 2) + 2 := by ring
        _ ≤ 12 * ((2 ^ (d + 1) - 1) * 3) + ((2 ^ (d + 1) - 1) * 3) * (2 * wt + 2) +
              2 * ((2 ^ (d + 1) - 1) * 3) := by
          have := Nat.mul_le_mul_right (2 * wt + 2)
            (show 2 ^ d ≤ (2 ^ (d + 1) - 1) * 3 by omega)
          omega
        _ = (16 + 2 * wt) * ((2 ^ (d + 1) - 1) * 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have hcost := hcc OracleOp.queryWeight (fun _ => rfl) 1 0
        (hgate _ (fun _ => rfl) _ fun _ _ => le_rfl) (ht0 _ _ fun _ => rfl) (ht0 _ _ fun _ => rfl)
      rw [show OracleOp.queryWeight (.base .and) = 0 from rfl] at hcost
      simp only [mul_one, mul_zero, add_zero] at hcost
      obtain ⟨p, hp⟩ : ∃ p, p = m ^ (1 - ε) := ⟨_, rfl⟩
      have hp1 : 1 ≤ p := hp ▸ Real.one_le_rpow hm1 (by linarith)
      have hpy : p * m ^ ε = m := by
        rw [hp, ← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one]
      have hNR : (2 : ℝ) ^ h * N ≤ m + 2 ^ h := by
        have := (Nat.cast_le (α := ℝ)).2 (hN.trans (Nat.add_le_add_right h2 _))
        rwa [Nat.cast_add, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
      have hNp : (N : ℝ) ≤ 18 * p := by
        have hy : 0 < m ^ ε := Real.rpow_pos_of_pos hm0 ε
        refine le_of_mul_le_mul_right ?_ hy
        have h₁ := mul_le_mul_of_nonneg_right hupR (Nat.cast_nonneg (α := ℝ) N)
        have h₂ := mul_le_mul_of_nonneg_right hp1 hy.le
        calc (N : ℝ) * m ^ ε ≤ 16 * ((2 : ℝ) ^ h * N) := by linarith
          _ ≤ 16 * m + 2 * m ^ ε := by linarith
          _ ≤ 18 * p * m ^ ε := by
            rw [mul_assoc, hpy] at *
            nlinarith
      rw [hm, ← hp]
      refine ((Nat.cast_le (α := ℝ)).2 hcost).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h₁ : (36 : ℝ) ≤ (80 + 2 * wt + 2 * we : ℕ) := by exact_mod_cast (by omega)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hp1)
      linarith
    · have hcost := hcc (fun op => if op.queryArity ≤ ⌊m ^ ε⌋₊ then 0 else 1)
        (fun _ => ite_eq_left (Nat.zero_le _)) 0 0
        (hgate _ (fun _ => ite_eq_left (Nat.zero_le _)) _ fun r hr =>
          (ite_eq_left (show (2 ^ (r + 1) - 1) * 3 ≤ ⌊m ^ ε⌋₊ from
            (hsize r hr).trans (by omega))).le)
        (ht0 _ _ fun _ => ite_eq_left (Nat.zero_le _))
        (ht0 _ _ fun _ => ite_eq_left (Nat.zero_le _))
      rw [hm]
      refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 (Nat.le_zero.1 (hcost.trans ?_))
      simp
  · -- Short inputs: blocks of depth one, evaluated by De Morgan circuits.
    rw [not_le] at hbig
    have hdε : (d : ℝ) * ε < 8 := by
      have : (2 : ℝ) ^ ((d : ℝ) * ε) < (2 : ℝ) ^ (8 : ℝ) := by
        calc (2 : ℝ) ^ ((d : ℝ) * ε) = ((2 : ℝ) ^ d) ^ ε := by
              rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
          _ < ((2 : ℝ) ^ (8 / ε)) ^ ε :=
            Real.rpow_lt_rpow (by positivity) (hdm.trans_lt hbig) hε
          _ = (2 : ℝ) ^ (8 : ℝ) := by rw [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hε.ne']
      exact (Real.rpow_lt_rpow_left_iff one_lt_two).1 this
    have hEe (r) (y : BitString ((2 ^ (r + 1) - 1) * 3)) :
        ((E r).mapOp toOracle).eval (oracleInterpretation balancedFormulaEvaluation) y 0 =
          balancedFormulaEvaluation.slice _ y := by
      rw [Circuit.eval_mapOp (I := interpretation), hE r y]
    have hEd (r : ℕ) (hr : r ≤ 1) :
        ((E r).mapOp toOracle).depth ≤ max (E 0).depth (E 1).depth := by
      rw [Circuit.depth_mapOp]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl
      exacts [le_max_left _ _, le_max_right _ _]
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_evaluationCircuit (d := d) (h := 1) one_pos
      (fun r => (E r).mapOp toOracle) hEe hEd t₁ t₂ ht₁ ht₂
    have h0 (f : OracleOp → ℕ) (hf : ∀ op, f (.base op) = 0) : c.program.cost f = 0 := by
      have := hcc f (fun _ => hf _) 0 0
        (fun r _ => (cost_mapOp_toOracle_eq_zero (E r) hf).le)
        (ht0 _ _ hf) (ht0 _ _ hf)
      rw [hf] at this
      simpa using this
    refine ⟨c, ?_, ?_, ?_, ?_, hc⟩
    · refine hcd.trans (Nat.le_floor ?_)
      rw [le_div_iff₀ hε, Nat.div_one]
      push_cast
      have h₁ : ((t₁.depth : ℝ) + t₂.depth + 4) * ε ≤ t₁.depth + t₂.depth + 4 :=
        mul_le_of_le_one_right (by positivity) hε1.le
      have h₂ : ((d : ℝ) + 1) * ε ≤ 9 := by linarith
      have h₃ := mul_le_mul_of_nonneg_right h₂
        (show (0 : ℝ) ≤ max ((E 0).depth : ℝ) (E 1).depth + 1 by positivity)
      linarith
    · have hcost := hcc OracleOp.arity (fun _ => rfl) we wt
        (fun r hr => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega)
        (by omega) (by omega)
      rw [← Nat.cast_mul, Nat.cast_le]
      refine hcost.trans ?_
      rw [show OracleOp.arity (.base .and) = 2 from rfl]
      have hNm : N ≤ (2 ^ (d + 1) - 1) * 3 := by
        rw [pow_one, pow_succ 2 d] at hN
        rw [pow_succ 2 d] at h3 ⊢
        omega
      have h₁ := Nat.mul_le_mul_right we hNm
      have h₂ := Nat.mul_le_mul_right (2 * wt + 2)
        (show 2 ^ d ≤ (2 ^ (d + 1) - 1) * 3 by omega)
      calc 2 * (N * we) + 2 ^ d * (2 * wt + 2) + 2
          ≤ 2 * (((2 ^ (d + 1) - 1) * 3) * we) + ((2 ^ (d + 1) - 1) * 3) * (2 * wt + 2) +
              2 * ((2 ^ (d + 1) - 1) * 3) := by omega
        _ = (2 * we + 2 * wt + 4) * ((2 ^ (d + 1) - 1) * 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · rw [h0 _ fun _ => rfl, Nat.cast_zero]
      positivity
    · exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2
        (h0 _ fun _ => ite_eq_left (Nat.zero_le _))

/-- **Balanced formula evaluation**, the `BFE` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, p. 13], after [AllenderKoucky2010, Proposition 12]. There is an
`A` such that for every `β` in `(0, 1)` there is a `C` such that `balancedFormulaEvaluation` is in
`[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at most
`C n` wires, all bounds rounded down. Pure circuits use AND and OR of fan-in two, NOT and oracle
gates; they are particular constant-depth threshold circuits, the source's `TC⁰`. -/
theorem localPureClass_balancedFormulaEvaluation :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊)
        balancedFormulaEvaluation balancedFormulaEvaluationᶜ := by
  obtain ⟨A, hA⟩ := exists_pureReduction_balancedFormulaEvaluation
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

end Cslib.Circuits.Boolean
