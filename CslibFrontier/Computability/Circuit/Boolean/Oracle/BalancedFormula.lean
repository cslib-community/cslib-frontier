/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalPure
public import CslibFrontier.Computability.Complexity.Problems.BalancedFormula
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Simulation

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
height `h` with the shorter layer at the top; each block of a layer is one copy of a circuit for
BFE on the letters of its connectives and the values below it. `exists_pureCircuit_of_blocks`
chooses `h`: at long inputs a block is one oracle gate on at most `n ^ ε` bits and there are
`O(n ^ (1 - ε))` of them, and at short inputs `h = 1` and the blocks are De Morgan circuits. This
works for every `ε` in `(0, 1)`. As in the source, whether the input is the word of a formula is
checked by evaluating, in the same way, the formula of the same depth with only AND whose leaves
check two letters each.

* The oracle is BFE itself, so that this is a self-reduction.
* The circuits are nonuniform; the source's Dlogtime uniformity is not formalized.
* The reduction is stated for `0 < ε < 1`, the range of Allender and Koucký. The local class for
  `β ≥ 1` needs no reduction: one oracle gate reads the whole input. At `β = 1` this meets the
  printed bounds. For `β > 1` the printed `O(n ^ (1 - β))` oracle gates are below one for large `n`
  and the printed depth `O(1/β)` is below one for large `β`; both, and the adaptivity, are read as
  at least one. Read literally, no oracle gate would be left, which would put this `NC¹`-complete
  problem in constant depth with `O(n)` wires.

## Main results

* `Cslib.Circuits.Boolean.exists_pureReduction_balancedFormulaEvaluation`: Proposition 12 of
  Allender and Koucký, nonuniformly, with the number of oracle gates.
* `Cslib.Circuits.Boolean.localPureClass_balancedFormulaEvaluation`,
  `Cslib.Circuits.Boolean.localPureClass_balancedFormulaEvaluation_of_one_le`: BFE is in these local
  classes, for `β` in `(0, 1)` and for `β ≥ 1`.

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

/-- **One block.** From the sources of the letters of the connectives of a block of height `r`,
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
  -- bit `j` of the letter at a node of the block
  let G : List Bool ⊕ List Bool → Fin 3 → Circuit oracleSignature n 1 :=
    Sum.elim (fun p j => S (label p j)) fun u j => if j = 0 then child u else S (.inr false)
  let H (i : Fin ((2 ^ (r + 1) - 1) * 3)) : Circuit oracleSignature n 1 :=
    G (node r (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  have hH (k j) : H (finProdFinEquiv (k, j)) = G (node r k) j := by
    simp only [H, Equiv.symm_apply_apply]
  have hGd (v j) : (G v j).depth ≤ max 1 δ := by
    rcases v with p | u
    · exact (hSd _).trans (le_max_left _ _)
    · simp only [G, Sum.elim_inr]
      split_ifs
      exacts [(hchild _).trans (le_max_right _ _), (hSd _).trans (le_max_left _ _)]
  refine ⟨B.comp (Circuit.pi H), fun x op hlabel => ?_,
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (Circuit.depth_pi_le _ fun _ => hGd _ _)
      _), fun f hf κ hκ => ?_⟩
  · have hword : List.ofFn ((Circuit.pi H).eval (oracleInterpretation O) x) =
        word r op fun u => (child u).eval (oracleInterpretation O) x 0 := by
      refine (ofFn_eq_word_iff _).2 fun k => funext fun j => ?_
      rw [BitString.block_apply, Circuit.eval_pi]
      dsimp only
      have hmem : node r k ∈ nodes r := List.getElem_mem _
      rw [hH]
      generalize node r k = v at hmem ⊢
      rcases v with p | u
      · exact (congrFun (hS _ O x) 0).trans (congrFun (hlabel p (inl_mem_nodes.1 hmem)) j)
      · fin_cases j
        · rfl
        all_goals exact congrFun (hS (.inr false) O x) 0
    rw [Circuit.eval_comp, hB, Bool.eq_iff_iff, Language.slice_eq_true_iff, hword, word_mem_iff]
  · have hG (v) : ∑ j, (G v j).program.cost f ≤ v.elim (fun _ => 0) fun _ => κ := by
      rcases v with p | u
      · simp [G, hSc _ f hf]
      · simpa [G, Fin.sum_univ_three, hSc _ f hf] using hκ u
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi, Nat.add_comm (B.program.cost f),
      show ∑ i, (H i).program.cost f =
          ∑ p : Fin (2 ^ (r + 1) - 1) × Fin 3, (G (node r p.1) p.2).program.cost f from
        finProdFinEquiv.symm.sum_comp fun p => (G (node r p.1) p.2).program.cost f,
      Fintype.sum_prod_type]
    refine Nat.add_le_add_right ((Finset.sum_le_sum fun k _ => hG (node r k)).trans_eq ?_) _
    rw [← List.sum_ofFn, show (List.ofFn fun k => (node r k).elim (fun _ => 0) fun _ => κ) =
      (nodes r).map (Sum.elim (fun _ => 0) fun _ => κ) by rw [← ofFn_node, List.map_ofFn]; rfl]
    simp [nodes, Function.comp_def]

/-- **A formula in layers of blocks.** A formula of depth `d ≤ (t + 1) h` over circuits for its
leaves, from circuits `B r` for BFE on formulas of depth `r ≤ h`: the layers of height `h` are cut
off from below until one block remains. -/
private theorem exists_formulaCircuit {h D : ℕ} (hh : 0 < h)
    (B : ∀ r, Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ r y, (B r).eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : ∀ r ≤ h, (B r).depth ≤ D) (d : ℕ) :
    ∀ t Δ : ℕ, d ≤ t * h + h → ∀ (label : List Bool → Fin 3 → Fin n ⊕ Bool)
      (leaf : List Bool → Circuit oracleSignature n 1), (∀ u, (leaf u).depth ≤ Δ) →
      ∃ c : Circuit oracleSignature n 1,
        (∀ x op, (∀ p : List Bool, p.length < d → substitute (label p) x = (op p).code) →
          c.eval (oracleInterpretation O) x 0 =
            value d op fun u => (leaf u).eval (oracleInterpretation O) x 0) ∧
        c.depth ≤ Δ + (t + 1) * (D + 1) ∧
        ∃ N, 2 ^ h * N ≤ 2 ^ (d + 1) + 2 ^ h ∧
          ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
            ∀ M μ, (∀ r ≤ h, (B r).program.cost f ≤ M) → (∀ u, (leaf u).program.cost f ≤ μ) →
              c.program.cost f ≤ N * M + 2 ^ d * μ := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t Δ hd label leaf hleaf
    by_cases hdh : d ≤ h
    · obtain ⟨c, hc, hcd, hcc⟩ := exists_block (B d) (hB d) label leaf hleaf
      refine ⟨c, hc, hcd.trans ?_, 1, (Nat.mul_one _).trans_le (Nat.le_add_left _ _),
        fun f hf M μ hM hμ => ?_⟩
      · have := hBD d hdh
        exact le_trans (by omega) (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ t.succ_pos) Δ)
      · rw [Nat.one_mul]
        exact (hcc f hf μ hμ).trans (Nat.add_le_add_right (hM d hdh) _)
    obtain ⟨e, rfl⟩ : ∃ e, d = e + h := ⟨d - h, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_mul, Nat.zero_add] at hd
      exact hdh hd
    choose b hb hbd hbc using fun u : List Bool =>
      exists_block (B h) (hB h) (fun p => label (u ++ p)) (fun v => leaf (u ++ v)) fun _ => hleaf _
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := ih e (by omega) t (Δ + (D + 1))
      (by rw [Nat.succ_mul] at hd; omega) label b
      fun u => (hbd u).trans (by have := hBD h le_rfl; omega)
    refine ⟨c, fun x op hlabel => ?_, hcd.trans_eq (by ring), N + 2 ^ e, ?_,
      fun f hf M μ hM hμ => ?_⟩
    · rw [hc x op fun p hp => hlabel p (hp.trans_le (Nat.le_add_right _ _)), value_add]
      refine value_congr (fun _ _ => rfl) fun u hu => ?_
      exact hb u x (fun p => op (u ++ p)) fun p hp => hlabel _ (by
        rw [List.length_append, hu]
        omega)
    · have h₁ : 2 ^ (e + 1) ≤ 2 ^ (e + h) := Nat.pow_le_pow_right two_pos (by omega)
      have h₂ : 2 ^ h * 2 ^ e = 2 ^ (e + h) := by rw [← pow_add, Nat.add_comm]
      rw [Nat.mul_add, pow_succ 2 (e + h)]
      omega
    · refine (hcc f hf M (M + 2 ^ h * μ) hM fun u => (hbc u f hf μ fun _ => hμ _).trans
        (Nat.add_le_add_right (hM h le_rfl) _)).trans_eq ?_
      rw [pow_add]
      ring

/-- **The value of a formula from its word**, in layers of blocks. -/
private theorem exists_valueCircuit {d h t D : ℕ} (hh : 0 < h) (hd : d ≤ t * h + h)
    (B : ∀ r, Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ r y, (B r).eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : ∀ r ≤ h, (B r).depth ≤ D) :
    ∃ c : Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1,
      (∀ x op leaf, List.ofFn x = word d op leaf →
        c.eval (oracleInterpretation O) x 0 = value d op leaf) ∧
      c.depth ≤ 1 + (t + 1) * (D + 1) ∧
      ∃ N, 2 ^ h * N ≤ 2 ^ (d + 1) + 2 ^ h ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          ∀ M, (∀ r ≤ h, (B r).program.cost f ≤ M) → c.program.cost f ≤ N * M := by
  let src (v : List Bool ⊕ List Bool) : Fin 3 → Fin ((2 ^ (d + 1) - 1) * 3) ⊕ Bool :=
    paddedSource Connective.and.code _ ((nodes d).idxOf v)
  choose S hS hSd hSc using fun s : Fin ((2 ^ (d + 1) - 1) * 3) ⊕ Bool =>
    exists_sourceCircuit fun _ : Fin 1 => s
  obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_formulaCircuit hh B hB hBD d t 1 hd
    (fun p => src (.inl p)) (fun u => S (src (.inr u) 0)) fun _ => hSd _
  refine ⟨c, fun x op leaf hx => ?_, hcd, N, hN, fun f hf M hM => ?_⟩
  swap
  · simpa using hcc f hf M 0 hM fun _ => (hSc _ f hf).le
  have hsrc (v) (hv : v ∈ nodes d) : substitute (src v) x = letter op leaf v := by
    have hk : (nodes d).idxOf v < 2 ^ (d + 1) - 1 :=
      (List.idxOf_lt_length_iff.2 hv).trans_eq (length_nodes d)
    refine (substitute_paddedSource_of_lt _ hk x).trans (((ofFn_eq_word_iff x).1 hx _).trans ?_)
    exact congrArg _ (List.getElem_idxOf _)
  rw [hc x op fun p hp => hsrc _ (inl_mem_nodes.2 hp)]
  refine value_congr (fun _ _ => rfl) fun u hu => ?_
  rw [hS]
  exact congrFun (hsrc _ (inr_mem_nodes.2 hu)) 0

open scoped Classical in
/-- **Recognizing words of formulas**, as in the source [AllenderKoucky2010, Proposition 12]: the
formula of depth `d` with only AND, whose leaf of index `i` checks the letters of the internal node
and of the leaf of index `i` with the circuit `G`, evaluated in layers of blocks. -/
private theorem exists_wordCircuit {d h t D : ℕ} (hh : 0 < h) (hd : d ≤ t * h + h)
    (B : ∀ r, Circuit oracleSignature ((2 ^ (r + 1) - 1) * 3) 1)
    (hB : ∀ r y, (B r).eval (oracleInterpretation O) y 0 = balancedFormulaEvaluation.slice _ y)
    (hBD : ∀ r ≤ h, (B r).depth ≤ D) (G : Circuit oracleSignature (3 + 3) 1)
    (hG : ∀ y, G.eval (oracleInterpretation O) y 0 = decide
      ((∃ c : Connective, y ∘ Fin.castAdd 3 = c.code) ∧ ∃ b, y ∘ Fin.natAdd 3 = bitLetter b)) :
    ∃ c : Circuit oracleSignature ((2 ^ (d + 1) - 1) * 3) 1,
      (∀ x, c.eval (oracleInterpretation O) x 0 = true ↔ ∃ op leaf, List.ofFn x = word d op leaf) ∧
      c.depth ≤ G.depth + 1 + (t + 1) * (D + 1) ∧
      ∃ N, 2 ^ h * N ≤ 2 ^ (d + 1) + 2 ^ h ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          ∀ M, (∀ r ≤ h, (B r).program.cost f ≤ M) →
            c.program.cost f ≤ N * M + 2 ^ d * G.program.cost f := by
  -- the two letters read by leaf `i`; beyond the internal nodes, the first is the letter of AND
  let two (i : ℕ) : Fin (3 + 3) → Fin ((2 ^ (d + 1) - 1) * 3) ⊕ Bool :=
    Fin.append (paddedSource Connective.and.code _ (if i < 2 ^ d - 1 then i else 2 ^ (d + 1) - 1))
      (paddedSource Connective.and.code _ (2 ^ d - 1 + i))
  choose S hS hSd hSc using fun i => exists_sourceCircuit (two i)
  obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_formulaCircuit hh B hB hBD d t (G.depth + 1) hd
    (fun _ => fun j => .inr (Connective.and.code j)) (fun u => G.comp (S ((paths d).idxOf u)))
    fun _ => (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (hSd _) _)
  refine ⟨c, fun x => ?_, hcd, N, hN, fun f hf M hM => hcc f hf M _ hM fun _ => ?_⟩
  swap
  · rw [Circuit.cost_program_comp, hSc _ f hf, Nat.zero_add]
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  have hbit (i : ℕ) (hi : i < 2 ^ d) : 2 ^ d - 1 + i < 2 ^ (d + 1) - 1 := by omega
  have hcheck (i : ℕ) (hi : i < 2 ^ d) : (G.comp (S i)).eval (oracleInterpretation O) x 0 = true ↔
      (∀ h : i < 2 ^ d - 1, ∃ c : Connective, BitString.block x ⟨i, by omega⟩ = c.code) ∧
        ∃ b, BitString.block x ⟨2 ^ d - 1 + i, hbit i hi⟩ = bitLetter b := by
    have h₁ : substitute (two i) x ∘ Fin.castAdd 3 = substitute (paddedSource Connective.and.code _
        (if i < 2 ^ d - 1 then i else 2 ^ (d + 1) - 1)) x :=
      funext fun j => by simp only [two, substitute, Function.comp_apply, Fin.append_left]
    have h₂ : substitute (two i) x ∘ Fin.natAdd 3 =
        substitute (paddedSource Connective.and.code _ (2 ^ d - 1 + i)) x :=
      funext fun j => by simp only [two, substitute, Function.comp_apply, Fin.append_right]
    rw [Circuit.eval_comp, hG, hS, decide_eq_true_iff, h₁, h₂,
      substitute_paddedSource_of_lt _ (hbit i hi)]
    split_ifs with h
    · rw [substitute_paddedSource_of_lt _ (show i < 2 ^ (d + 1) - 1 by omega)]
      simp [h]
    · rw [substitute_paddedSource_of_le _ le_rfl]
      exact and_congr_left' (iff_of_true ⟨_, rfl⟩ fun h' => absurd h' h)
  rw [hc x (fun _ => .and) fun _ _ => rfl, value_and_eq_true_iff, exists_ofFn_eq_word_iff]
  constructor
  · intro H k
    have hall (i : ℕ) (hi : i < 2 ^ d) :
        (G.comp (S i)).eval (oracleInterpretation O) x 0 = true := by
      have hi' : i < (paths d).length := by simpa using hi
      simpa only [(nodup_paths d).idxOf_getElem i hi'] using
        H _ (mem_paths.1 (List.getElem_mem hi'))
    have hklt := k.isLt
    split_ifs with hk
    · exact ((hcheck k (by omega)).1 (hall k (by omega))).1 hk
    · obtain ⟨i, hi⟩ : ∃ i, (k : ℕ) = 2 ^ d - 1 + i := ⟨k - (2 ^ d - 1), by omega⟩
      have hi' : i < 2 ^ d := by omega
      obtain ⟨b, hb⟩ := ((hcheck i hi').1 (hall i hi')).2
      exact ⟨b, by rwa [show k = ⟨_, hbit i hi'⟩ from Fin.ext hi]⟩
  · intro H u hu
    have hi : (paths d).idxOf u < 2 ^ d := by
      simpa using List.idxOf_lt_length_iff.2 (mem_paths.2 hu)
    refine (hcheck _ hi).2 ⟨fun h => ?_, ?_⟩
    · simpa [h] using H ⟨(paths d).idxOf u, by omega⟩
    · simpa [show ¬2 ^ d - 1 + (paths d).idxOf u < 2 ^ d - 1 by omega] using H ⟨_, hbit _ hi⟩

end Blocks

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
  -- De Morgan gadgets: the check of two letters, and the conjunction of the two formulas
  obtain ⟨G, hG, hG0⟩ := exists_deMorganCircuit fun (y : BitString (3 + 3)) (_ : Fin 1) =>
    decide ((∃ c : Connective, y ∘ Fin.castAdd 3 = c.code) ∧ ∃ b, y ∘ Fin.natAdd 3 = bitLetter b)
  obtain ⟨E, hE, hE0⟩ :=
    exists_deMorganCircuit fun (y : BitString (1 + 1)) (_ : Fin 1) => y 0 && y 1
  obtain ⟨A, hA⟩ := exists_pureCircuit_of_blocks (O := balancedFormulaEvaluation) (s := 6)
    (K := G.depth + E.depth + 4) (w := 1) (m := fun r => (2 ^ (r + 1) - 1) * 3)
    (q := fun r => (2 ^ (r + 1) - 1) * 3) (fun _ y _ => balancedFormulaEvaluation.slice _ y)
    (fun _ _ => Sum.inl) (fun _ _ _ => rfl) (fun r => by rw [pow_succ]; omega)
    (fun f => G.program.cost f + E.program.cost f) fun f hf => by rw [hG0 f hf, hE0 f hf]
  refine ⟨A, fun ε hε hε1 => ?_⟩
  obtain ⟨hA1, C, hC0, hC⟩ := hA ε hε hε1
  refine ⟨C, fun n => ?_⟩
  by_cases hn : ∃ d, n = (2 ^ (d + 1) - 1) * 3
  swap
  · exact exists_circuit_of_forall_notMem hA1
      (fun x hx => hn (by simpa using exists_length_of_mem_balancedFormulaEvaluation hx)) hC0
  obtain ⟨d, rfl⟩ := hn
  have hpos := Nat.one_le_two_pow (n := d)
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  refine hC _ 1 (fun c => ∀ x, c.eval (oracleInterpretation balancedFormulaEvaluation) x 0 =
    balancedFormulaEvaluation.slice _ x) (by omega) fun h t hh hnt B hB D hBD => ?_
  replace hB (r y) : (B r).eval (oracleInterpretation balancedFormulaEvaluation) y 0 =
      balancedFormulaEvaluation.slice _ y := congrFun (hB r y) 0
  have hd : d ≤ t * h + h := by
    have := (Nat.pow_le_pow_iff_right one_lt_two).1 ((show 2 ^ d ≤ _ by omega).trans hnt)
    rw [Nat.mul_comm]
    omega
  obtain ⟨V, hV, hVd, NV, hNV, hVc⟩ := exists_valueCircuit hh hd B hB hBD
  obtain ⟨W, hW, hWd, NW, hNW, hWc⟩ :=
    exists_wordCircuit hh hd B hB hBD G fun y => congrFun (hG _ y) 0
  refine ⟨E.comp (V.append W), fun x => ?_, ?_, NV + NW, ?_, fun f hf M hM => ?_⟩
  · have heval : (E.comp (V.append W)).eval (oracleInterpretation balancedFormulaEvaluation) x 0 =
        (V.eval (oracleInterpretation balancedFormulaEvaluation) x 0 &&
          W.eval (oracleInterpretation balancedFormulaEvaluation) x 0) := by
      rw [Circuit.eval_comp, hE, Circuit.eval_append]
      rfl
    rw [heval, Bool.eq_iff_iff, Bool.and_eq_true, hW, Language.slice_eq_true_iff,
      mem_balancedFormulaEvaluation_iff List.length_ofFn]
    exact ⟨fun ⟨hv, op, leaf, hx⟩ => ⟨op, leaf, hx, (hV x op leaf hx).symm.trans hv⟩,
      fun ⟨op, leaf, hx, hv⟩ => ⟨(hV x op leaf hx).trans hv, op, leaf, hx⟩⟩
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have := (Circuit.depth_append_le V W).trans
      (max_le (show V.depth ≤ G.depth + 1 + (t + 1) * (D + 1) by omega) hWd)
    omega
  · have h₀ := Nat.two_pow_pos h
    have h₁ : 2 ^ h ≤ (t + 1) * 2 ^ h := Nat.le_mul_of_pos_left _ t.succ_pos
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left 4 _))
    rw [Nat.mul_add]
    omega
  · have hv := hVc f hf M hM
    have hw := hWc f hf M hM
    have h₁ : E.program.cost f ≤ 2 ^ d * E.program.cost f := Nat.le_mul_of_pos_left _ (by omega)
    have h₂ := Nat.mul_le_mul_right (G.program.cost f + E.program.cost f)
      (show 2 ^ d ≤ (2 ^ (d + 1) - 1) * 3 by omega)
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Nat.add_mul NV]
    rw [Nat.mul_add (2 ^ d)] at h₂
    omega

/-- **Balanced formula evaluation**, the `BFE` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, pp. 13–14], after [AllenderKoucky2010, Proposition 12]. There
is an `A` such that for every `β` in `(0, 1)` there is a `C` such that `balancedFormulaEvaluation`
is in `[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at
most `C n` wires, all bounds rounded down. Pure circuits use AND and OR of fan-in two, NOT and
oracle gates; they are particular constant-depth threshold circuits, the source's `TC⁰`. The
proposition prints every `β > 0`; `localPureClass_balancedFormulaEvaluation_of_one_le` has
`β ≥ 1`. -/
theorem localPureClass_balancedFormulaEvaluation :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊)
        balancedFormulaEvaluation balancedFormulaEvaluationᶜ := by
  obtain ⟨A, hA⟩ := exists_pureReduction_balancedFormulaEvaluation
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

/-- **Balanced formula evaluation for `β ≥ 1`**, the rest of the range `β > 0` printed in
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet].
The language `balancedFormulaEvaluation` is in `[1, n ^ β, 1]` for pure oracle circuits of depth at
most one with at most `n` wires, by one oracle gate on the whole input. At `β = 1` this meets the
printed bounds. For `β > 1` the printed number of oracle gates `O(n ^ (1 - β))`, and for large `β`
the printed depth and adaptivity `O(1/β)`, are below one and are read as at least one. -/
theorem localPureClass_balancedFormulaEvaluation_of_one_le {β : ℝ} (hβ : 1 ≤ β) :
    LocalPureClass 1 (fun _ => 1) (fun n => ⌊(n : ℝ) ^ β⌋₊) (fun _ => 1) (fun n => n)
      balancedFormulaEvaluation balancedFormulaEvaluationᶜ :=
  localPureClass_of_one_le _ hβ

end Cslib.Circuits.Boolean
