/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional
import CslibFrontier.Computability.Circuit.DecomposableFormula
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption

/-!
# A `2 ^ O(√N)` syntactically multilinear circuit for the incidence-graph 2-CNF

The value of `P_n` at every point is a sum over the `2 ^ n` sets `x` of marked vertices
(`Cslib.Circuits.IncidenceCNF.eval_P`): the product of `ρ_v` or `1 - ρ_v` over the vertices and of
`ρ_e` over the edges not inside `x`. Each term is a product of factors on distinct inputs, so the
formula that adds up these products is syntactically multilinear. Over every commutative ring it
gives a syntactically multilinear circuit computing the multilinear representative of the 2-CNF on
`N = n + n (n - 1) / 2` bits with at most `2 ^ n (5 N + 3)` gates
(`Cslib.Circuits.IncidenceCNF.exists_size_le_of_isSyntacticallyMultilinear`). Since `n ≤ √(2 N)`,
this is `2 ^ O(√N)`, the upper bound of [Anonymous, Remark 20][Anonymous2026MonotoneCNF]. The
remark reaches it differently, through a read-once branching program with `O(2 ^ n N)` edges
(deterministic, and so also parity and algebraic) and the prefix simulation of Section 10.1. Those
branching programs and their bound are not formalized here; only the circuit bound is.

An immediate consequence, not stated in the manuscript, is that no exponent above `1 / 2` is
possible in Theorem 1: a `2 ^ (N ^ δ)` lower bound for every large `n`, in the form of
`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bound`, forces `δ ≤ 1 / 2`
(`Cslib.Circuits.IncidenceCNF.le_half_of_rpow_le_size`).

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_size_le_of_isSyntacticallyMultilinear`: a syntactically
  multilinear circuit with at most `2 ^ n (5 N + 3)` gates.
* `Cslib.Circuits.IncidenceCNF.le_half_of_rpow_le_size`: the exponent of a `2 ^ (N ^ δ)` lower bound
  is at most `1 / 2`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Remark 20][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter Formula

variable {R : Type*} [CommRing R] {k : ℕ}

/-! ### Sums and products of formulas -/

/-- The constant `c` as a formula. -/
private def constF (c : R) : Formula (arithSignature R) k :=
  .gate (.const c) fun i => Fin.elim0 i

/-- The product of `m` formulas, ending in the constant `1`. -/
private def prodF : (m : ℕ) → (Fin m → Formula (arithSignature R) k) → Formula (arithSignature R) k
  | 0, _ => constF 1
  | m + 1, f => .gate .mul ![f 0, prodF m (Fin.tail f)]

/-- The sum of `m` formulas, ending in the constant `0`. -/
private def sumF : (m : ℕ) → (Fin m → Formula (arithSignature R) k) → Formula (arithSignature R) k
  | 0, _ => constF 0
  | m + 1, f => .gate .add ![f 0, sumF m (Fin.tail f)]

/-- The inputs read by a formula. -/
private abbrev supp (F : Formula (arithSignature R) k) : Finset (Fin k) :=
  F.eval (supportInterpretation (arithSignature R) k) fun i => {i}

/-- A formula decomposing at multiplications. -/
private abbrev Dec (F : Formula (arithSignature R) k) : Prop :=
  F.DecomposesOver (· = ArithOp.mul) fun i => {i}

private theorem eval_constF (c : R) (x : Fin k → R) :
    (constF c : Formula (arithSignature R) k).eval (arithInterpretation R) x = c :=
  rfl

omit [CommRing R] in
private theorem supp_constF (c : R) : supp (constF c : Formula (arithSignature R) k) = ∅ := by
  simp [supp, constF, supportInterpretation]

omit [CommRing R] in
private theorem dec_constF (c : R) : Dec (constF c : Formula (arithSignature R) k) :=
  ⟨(fun h => nomatch h), fun a => Fin.elim0 a⟩

omit [CommRing R] in
private theorem size_constF (c : R) : (constF c : Formula (arithSignature R) k).size = 1 := by
  simp [constF]

private theorem eval_prodF (x : Fin k → R) :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k),
      (prodF m f).eval (arithInterpretation R) x = ∏ i, (f i).eval (arithInterpretation R) x
  | 0, f => by simp [prodF, eval_constF]
  | m + 1, f => by
    rw [Fin.prod_univ_succ]
    exact congrArg (fun t => (f 0).eval (arithInterpretation R) x * t) (eval_prodF x m (Fin.tail f))

private theorem eval_sumF (x : Fin k → R) :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k),
      (sumF m f).eval (arithInterpretation R) x = ∑ i, (f i).eval (arithInterpretation R) x
  | 0, f => by simp [sumF, eval_constF]
  | m + 1, f => by
    rw [Fin.sum_univ_succ]
    exact congrArg (fun t => (f 0).eval (arithInterpretation R) x + t) (eval_sumF x m (Fin.tail f))

private theorem size_prodF :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k),
      (prodF m f).size = ∑ i, (f i).size + m + 1
  | 0, f => by simp [prodF, size_constF]
  | m + 1, f => by
    rw [prodF, size_gate, Fin.sum_univ_two, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, size_prodF m (Fin.tail f), Fin.tail]
    ring

private theorem size_sumF :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k),
      (sumF m f).size = ∑ i, (f i).size + m + 1
  | 0, f => by simp [sumF, size_constF]
  | m + 1, f => by
    rw [sumF, size_gate, Fin.sum_univ_two, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, size_sumF m (Fin.tail f), Fin.tail]
    ring

/-- The two arguments of a binary node read disjoint inputs when the first and second do. -/
private theorem pairwise_two {s : Fin 2 → Finset (Fin k)} (h : Disjoint (s 0) (s 1)) :
    Pairwise fun a b => Disjoint (s a) (s b) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact h
  · exact h.symm
  · exact absurd rfl hab

/-- A product of factors reading disjoint inputs decomposes, and reads the inputs of its factors. -/
private theorem dec_prodF :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k) (T : Fin m → Finset (Fin k)),
      (∀ i, Dec (f i)) → (∀ i, supp (f i) ⊆ T i) → Pairwise (fun i j => Disjoint (T i) (T j)) →
        Dec (prodF m f) ∧ supp (prodF m f) ⊆ Finset.univ.biUnion T
  | 0, f, T, _, _, _ => ⟨dec_constF 1, by simp [prodF, supp_constF]⟩
  | m + 1, f, T, hd, hs, hT => by
    obtain ⟨hd', hs'⟩ := dec_prodF m (Fin.tail f) (Fin.tail T) (fun i => hd i.succ)
      (fun i => hs i.succ) fun i j hij => hT (Fin.succ_injective _ |>.ne hij)
    have hdisj : Disjoint (supp (f 0)) (supp (prodF m (Fin.tail f))) := by
      refine Finset.disjoint_of_subset_left (hs 0) (Finset.disjoint_of_subset_right hs' ?_)
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hT (Fin.succ_ne_zero i).symm
    refine ⟨⟨fun _ => pairwise_two (s := fun a =>
      supp (![f 0, prodF m (Fin.tail f)] a)) hdisj, ?_⟩, ?_⟩
    · intro a
      fin_cases a
      · exact hd 0
      · exact hd'
    · intro y hy
      simp only [supp, prodF, eval_gate, supportInterpretation, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨a, ha⟩ := hy
      fin_cases a
      · exact ⟨0, hs 0 ha⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hs' ha)
        exact ⟨i.succ, hi⟩

/-- A sum of decomposing formulas decomposes. -/
private theorem dec_sumF :
    ∀ (m : ℕ) (f : Fin m → Formula (arithSignature R) k), (∀ i, Dec (f i)) → Dec (sumF m f)
  | 0, _, _ => dec_constF 0
  | m + 1, f, hd => by
    refine ⟨(fun h => nomatch h), fun a => ?_⟩
    fin_cases a
    · exact hd 0
    · exact dec_sumF m (Fin.tail f) fun i => hd i.succ

/-! ### The circuit -/

variable (R) (n : ℕ)

/-- `1 - z_i` as a formula. -/
private def oneSubF (i : Fin k) : Formula (arithSignature R) k :=
  .gate .add ![constF 1, .gate .mul ![constF (-1), .input i]]

/-- The factor of input `i` in the term of the vertex set `x`: `z_v` or `1 - z_v` at a vertex as
`v` is in `x` or not, and `z_e` or `1` at an edge as it is outside `x` or inside it. -/
private noncomputable def factor (x : Fin n → Bool) (i : Fin (n + n.choose 2)) :
    Formula (arithSignature R) (n + n.choose 2) :=
  Sum.elim (fun v => if x v then .input i else oneSubF R i)
    (fun e => if Inside x e then constF 1 else .input i) (inputEquiv n i)

/-- The vertex sets of `Fin n`, numbered. -/
private noncomputable def setEquiv : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The formula adding up, over the vertex sets, the products of the factors of all inputs. -/
private noncomputable def upperFormula : Formula (arithSignature R) (n + n.choose 2) :=
  sumF (2 ^ n) fun j => prodF (n + n.choose 2) (factor R n ((setEquiv n).symm j))

variable {R n}

private theorem supp_oneSubF (i : Fin k) : supp (oneSubF R i) ⊆ {i} := by
  intro y hy
  simpa [supp, oneSubF, constF, supportInterpretation, Fin.exists_fin_two] using hy

private theorem dec_oneSubF (i : Fin k) : Dec (oneSubF R i) := by
  refine ⟨(fun h => nomatch h), fun a => ?_⟩
  fin_cases a
  · exact dec_constF 1
  · refine ⟨fun _ => pairwise_two ?_, fun b => ?_⟩
    · simp [supp_constF]
    · fin_cases b
      · exact dec_constF _
      · exact trivial

private theorem size_oneSubF (i : Fin k) : (oneSubF R i).size = 4 := by
  simp [oneSubF, constF, Fin.sum_univ_two]

private theorem eval_oneSubF (i : Fin k) (p : Fin k → R) :
    (oneSubF R i).eval (arithInterpretation R) p = 1 - p i := by
  change (1 : R) + (-1) * p i = 1 - p i
  ring

private theorem supp_factor (x : Fin n → Bool) (i : Fin (n + n.choose 2)) :
    supp (factor R n x i) ⊆ {i} := by
  unfold factor
  rcases inputEquiv n i with v | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
  · simp [supp]
  · exact supp_oneSubF i
  · simp [supp_constF]
  · simp [supp]

private theorem dec_factor (x : Fin n → Bool) (i : Fin (n + n.choose 2)) :
    Dec (factor R n x i) := by
  unfold factor
  rcases inputEquiv n i with v | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
  · exact trivial
  · exact dec_oneSubF i
  · exact dec_constF 1
  · exact trivial

private theorem size_factor_le (x : Fin n → Bool) (i : Fin (n + n.choose 2)) :
    (factor R n x i).size ≤ 4 := by
  unfold factor
  rcases inputEquiv n i with v | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
  · simp
  · rw [size_oneSubF]
  · rw [size_constF]; omega
  · simp

/-- The value of a factor: that of the vertex or edge it reads. -/
private theorem eval_factor (x : Fin n → Bool) (p : Fin (n + n.choose 2) → R)
    (i : Fin (n + n.choose 2)) :
    (factor R n x i).eval (arithInterpretation R) p =
      Sum.elim (fun v => if x v then p ((inputEquiv n).symm (.inl v))
          else 1 - p ((inputEquiv n).symm (.inl v)))
        (fun e => if Inside x e then 1 else p ((inputEquiv n).symm (.inr e))) (inputEquiv n i) := by
  unfold factor
  have hsymm : (inputEquiv n).symm (inputEquiv n i) = i := Equiv.symm_apply_apply _ _
  rcases hi : inputEquiv n i with v | e <;> rw [hi] at hsymm <;>
    simp only [Sum.elim_inl, Sum.elim_inr, hsymm] <;> split_ifs <;>
    simp only [eval_input, eval_oneSubF, eval_constF]

/-- The formula computes `P` at every point. -/
private theorem eval_upperFormula (p : Fin (n + n.choose 2) → R) :
    (upperFormula R n).eval (arithInterpretation R) p =
      MvPolynomial.eval (p ∘ (inputEquiv n).symm) (P (Fin n) R) := by
  rw [eval_P, upperFormula, eval_sumF, ← (setEquiv n).sum_comp]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.symm_apply_apply, eval_prodF, eval_factor]
  rw [(inputEquiv n).prod_comp (fun w => Sum.elim (fun v => if x v then
      p ((inputEquiv n).symm (.inl v)) else 1 - p ((inputEquiv n).symm (.inl v)))
      (fun e => if Inside x e then 1 else p ((inputEquiv n).symm (.inr e))) w),
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

private theorem dec_upperFormula : Dec (upperFormula R n) :=
  dec_sumF _ _ fun _ => (dec_prodF _ _ (fun i => {i}) (fun i => dec_factor _ i)
    (fun i => supp_factor _ i) fun _ _ hij => Finset.disjoint_singleton.2 hij).1

private theorem size_upperFormula_le :
    (upperFormula R n).size ≤ 2 ^ n * (5 * (n + n.choose 2) + 3) := by
  rw [upperFormula, size_sumF]
  have hterm (j : Fin (2 ^ n)) :
      (prodF (n + n.choose 2) (factor R n ((setEquiv n).symm j))).size ≤
        5 * (n + n.choose 2) + 1 := by
    rw [size_prodF]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      size_factor_le (R := R) ((setEquiv n).symm j) i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  nlinarith

/-! ### The upper bound -/

variable (R)

/-- **A `2 ^ O(√N)` syntactically multilinear circuit for the incidence-graph 2-CNF**, the upper
bound of [Anonymous, Remark 20][Anonymous2026MonotoneCNF] by a direct formula. Over every
commutative ring, some syntactically multilinear circuit computes the multilinear representative
of the 2-CNF on `N = n + n (n - 1) / 2` bits with at most `2 ^ n (5 N + 3)` gates: it adds up,
over the `2 ^ n` sets of marked vertices, the products of the factors of the inputs. Sizes count
gates where the remark counts wires; with fan-in at most two they differ by at most a factor of
two. The remark's read-once branching programs with `O(2 ^ n N)` edges, from which it derives this
bound through the prefix simulation of Section 10.1, are not formalized. -/
theorem exists_size_le_of_isSyntacticallyMultilinear (n : ℕ) :
    ∃ A : Circuit (arithSignature R) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear ∧
      A.ComputesMultilinear (fn n) ∧ A.size ≤ 2 ^ n * (5 * (n + n.choose 2) + 3) := by
  classical
  have hA : (upperFormula R n).toCircuit.IsSyntacticallyMultilinear :=
    dec_upperFormula.isDecomposableAt_toCircuit
  refine ⟨_, hA, (Circuit.computesMultilinear_iff hA).2 fun z => ?_, ?_⟩
  · rw [eval_toCircuit, eval_upperFormula]
    have hz : (BitString.bitPoint z ∘ (inputEquiv n).symm : Var (Fin n) → R) =
        BitString.bitPoint (z ∘ (inputEquiv n).symm) := rfl
    rw [hz, P, BitString.eval_multilinearExtension]
    rfl
  · rw [Formula.size_toCircuit]
    exact size_upperFormula_le

/-- `5 n² + 3 ≤ 8 ^ n` for `n ≥ 1`. -/
private theorem five_sq_add_three_le (n : ℕ) (hn : 1 ≤ n) : 5 * n ^ 2 + 3 ≤ 8 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 8 m]
    nlinarith

/-- **No exponent above `1 / 2`.** If, for every large `n`, every syntactically multilinear circuit
computing the multilinear representative of the 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates, the form of the conclusion of
`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bound`, then `δ ≤ 1 / 2`. The manuscript does
not state this; it is an immediate consequence of the upper bound of
[Anonymous, Remark 20][Anonymous2026MonotoneCNF] (`exists_size_le_of_isSyntacticallyMultilinear`)
for the exponent of Theorem 1. -/
theorem le_half_of_rpow_le_size {δ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature R) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size) :
    δ ≤ 1 / 2 := by
  by_contra hδ
  rw [not_le] at hδ
  obtain ⟨n, hn, h1, hpow⟩ := (h.and ((eventually_ge_atTop 1).and
    (eventually_mul_rpow_le_rpow (by linarith : (1 : ℝ) < 2 * δ) (8 * 2 ^ δ)))).exists
  obtain ⟨A, hA, hf, hs⟩ := exists_size_le_of_isSyntacticallyMultilinear R n
  have hlow := hn A hA hf
  have hδ0 : 0 ≤ δ := by linarith
  -- `n² ≤ 2 N` and `N ≤ n²`, from `2 (n choose 2) = n (n - 1)`.
  have hc : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have ⟨hN2, hNle⟩ : n ^ 2 ≤ 2 * (n + n.choose 2) ∧ n + n.choose 2 ≤ n ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hc
    constructor <;> nlinarith
  -- The circuit has at most `2 ^ (4 n)` gates.
  have hsize : (A.size : ℝ) ≤ (2 : ℝ) ^ ((4 * n : ℕ) : ℝ) := by
    have : A.size ≤ 2 ^ (4 * n) := by
      refine hs.trans ?_
      have h8 := five_sq_add_three_le n h1
      calc 2 ^ n * (5 * (n + n.choose 2) + 3) ≤ 2 ^ n * 8 ^ n := by gcongr; nlinarith
        _ = 2 ^ (4 * n) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]; ring_nf
    rw [Real.rpow_natCast]
    exact_mod_cast this
  -- But `N ^ δ ≥ (n² / 2) ^ δ = n ^ (2 δ) / 2 ^ δ ≥ 8 n > 4 n`.
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hbig : ((4 * n : ℕ) : ℝ) < ((n + n.choose 2 : ℕ) : ℝ) ^ δ := by
    have hNr : (n : ℝ) ^ 2 / 2 ≤ ((n + n.choose 2 : ℕ) : ℝ) := by
      have : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 * (n + n.choose 2) : ℕ) : ℝ) := by exact_mod_cast hN2
      push_cast at this ⊢
      linarith
    have hge : (n : ℝ) ^ (2 * δ) / 2 ^ δ ≤ ((n + n.choose 2 : ℕ) : ℝ) ^ δ := by
      calc (n : ℝ) ^ (2 * δ) / 2 ^ δ = ((n : ℝ) ^ 2 / 2) ^ δ := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
              ← Real.rpow_mul hn0.le]
            norm_num
        _ ≤ ((n + n.choose 2 : ℕ) : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hNr hδ0
    have h2δ : (0 : ℝ) < 2 ^ δ := by positivity
    have : 4 * (n : ℝ) < (n : ℝ) ^ (2 * δ) / 2 ^ δ := by
      rw [lt_div_iff₀ h2δ]
      rw [Real.rpow_one] at hpow
      nlinarith
    push_cast at hge ⊢
    linarith
  have := hlow.trans hsize
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at this
  linarith

end Cslib.Circuits.IncidenceCNF
