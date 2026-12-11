/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.ProofExt
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.LowerBounds
import CslibFrontier.Tactic.TotalDegree

/-!
# Shared Degree-3 `LOP_n` / `E-LOP_n` Primitives and DAG Utilities

This module collects the embedded directed-edge polynomials (`embEx`, `embT`, `embCyc`, `embQ`,
`embS3`), prefix vertex sets (`lopPrefixSet`, `lopPrefixA`), and zero-`boolAxiom` Polynomial
Calculus extension steps shared between the `LOP_n` dynamic-degree refutation and the `E-LOP_n`
constant-degree refutation.

## Main definitions

* `Cslib.Logic.PL.PC.BlockExclusion.lopPrefixSet`: subset `U_{k, a} = {0, ..., k - 2} ∪ {a}`.
* `Cslib.Logic.PL.PC.BlockExclusion.lopPrefixA`: prefix set `{0, ..., k - 3}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embEx`: embedded directed-edge variable `x_{ij}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embT`: complementarity polynomial `x_{ij} + x_{ji} - 1`.
* `Cslib.Logic.PL.PC.BlockExclusion.embCyc`: directed 3-cycle monomial `x_{ab} x_{bc} x_{ca}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embQ`: triangle polynomial `Q(x; u, v)`.
* `Cslib.Logic.PL.PC.BlockExclusion.embS3`: triple polynomial `S_{a, b, c}`.

## Main results

* `Cslib.Logic.PL.PC.BlockExclusion.extend_load_embT`: loads all `C(n, 2)` complementarity axioms.
* `Cslib.Logic.PL.PC.BlockExclusion.extend_embQ`: derives `embQ emb x u v` in 12 lines
  (degree `≤ 3`).
* `Cslib.Logic.PL.PC.BlockExclusion.extend_embS3`: derives `embS3 emb a b c` in 18 lines
  (degree `≤ 3`).
* `Cslib.Logic.PL.PC.BlockExclusion.extend_cancel_sum`: cancels a sum of unit axioms to derive `1`.
* `Cslib.Logic.PL.PC.BlockExclusion.sum_weighted_sq_le`: closed-form bound on
  `∑ (n + 1 - k) * k ^ 2`.

## Implementation notes

Parameterizing the edge polynomials by a literal embedding `emb : Literal (OrderedPair n) → W`
allows the same degree-3 primitives to run directly on `LOP_n` (`emb = id`) and on Tseitin-extended
`E-LOP_n` (`emb = Sum.inl`). The 18-line `extend_embS3` derivation is packaged via the private
record `EmbS3Ctx` so proof validity, monomial size, and degree accounting stay separated.
-/

public section

namespace Cslib.Logic.PL.PC.BlockExclusion

open MvPolynomial Algebraic

/-! ### Support, degree, and `Finset` utilities -/

section PolynomialBounds

variable {W R : Type*} [CommRing R]

/-- A single variable has support cardinality at most `1`. -/
theorem card_support_X_le_one (w : W) : (X w : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [X] using card_support_monomial_le_one (Finsupp.single w 1) (1 : R)

/-- The constant polynomial `1` has support cardinality at most `1`. -/
theorem card_support_one_le_one : (1 : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [show (1 : MvPolynomial W R) = monomial 0 1 from rfl] using
    card_support_monomial_le_one (0 : W →₀ ℕ) (1 : R)

/-- Multiplying a polynomial by `X w` raises its total degree by at most `1`. -/
theorem totalDegree_X_mul_le (w : W) (p : MvPolynomial W R) :
    (X w * p).totalDegree ≤ p.totalDegree + 1 := by
  total_degree

/-- Consing a line of degree `≤ d` onto a proof of degree `≤ d` preserves degree `≤ d`. -/
theorem pc_degree_cons_le {p : MvPolynomial W R} {ls : List (MvPolynomial W R)} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hls : PC.degree ls ≤ d) : PC.degree (p :: ls) ≤ d := by
  rw [PC.degree_cons]
  exact max_le hp hls

/-- Support bound for the sum of a mapped list of polynomials. -/
theorem card_support_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).support.card ≤ c) :
    ((xs.map f).sum).support.card ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := card_support_add_le (f a) (xs.map f).sum
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-- Total-degree bound for the sum of a mapped list of polynomials. -/
theorem totalDegree_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (d : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).totalDegree ≤ d) :
    ((xs.map f).sum).totalDegree ≤ d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    total_degree

/-- Erasing the middle element of `{a, b, c}` leaves `{a, c}`. -/
theorem erase_triple_mid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩

/-- Erasing the last element of `{a, b, c}` leaves `{a, b}`. -/
theorem erase_triple_last {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩

/-- Support bound for a four-fold subtraction `p₀ - p₁ - p₂ - p₃ - p₄`. -/
theorem card_support_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) :
    (p₀ - p₁ - p₂ - p₃ - p₄).support.card ≤
      p₀.support.card + p₁.support.card + p₂.support.card + p₃.support.card + p₄.support.card := by
  have := card_support_sub_le (p₀ - p₁ - p₂ - p₃) p₄
  have := card_support_sub_le (p₀ - p₁ - p₂) p₃
  have := card_support_sub_le (p₀ - p₁) p₂
  have := card_support_sub_le p₀ p₁
  omega

/-- Total-degree bound for a four-fold subtraction `p₀ - p₁ - p₂ - p₃ - p₄`. -/
theorem totalDegree_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) (d : ℕ)
    (h0 : p₀.totalDegree ≤ d) (h1 : p₁.totalDegree ≤ d) (h2 : p₂.totalDegree ≤ d)
    (h3 : p₃.totalDegree ≤ d) (h4 : p₄.totalDegree ≤ d) :
    (p₀ - p₁ - p₂ - p₃ - p₄).totalDegree ≤ d := by
  total_degree

end PolynomialBounds

/-! ### Prefix vertex sets and peeling helpers -/

section PrefixSets

variable {n : ℕ}

/-- Subset `U_{k, a} = {0, ..., k - 2} ∪ {a}` of size `k` (for `1 ≤ k`, `k - 1 ≤ a`). -/
@[expose] def lopPrefixSet (n k : ℕ) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k - 1) ∪ {a}

/-- Membership characterization for `lopPrefixSet`. -/
theorem mem_lopPrefixSet {k : ℕ} {a i : Fin n} :
    i ∈ lopPrefixSet n k a ↔ i.val < k - 1 ∨ i = a := by
  simp [lopPrefixSet, or_comm]

/-- Prefix vertex set `{i : Fin n | i.val < k - 2}` used in the LOP/E-LOP inductive step. -/
abbrev lopPrefixA (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k - 2

/-- Membership characterization for `lopPrefixA`. -/
theorem mem_lopPrefixA {k : ℕ} {i : Fin n} :
    i ∈ lopPrefixA n k ↔ i.val < k - 2 := by
  simp [lopPrefixA]

/-- Explicit triple form of `lopPrefixSet n 3 a`. -/
theorem lopPrefixSet_three (hn : 3 ≤ n) (a : Fin n) :
    lopPrefixSet n 3 a = {⟨0, by omega⟩, ⟨1, by omega⟩, a} := by
  ext i
  simp only [mem_lopPrefixSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Number of elements of `Fin n` with value strictly less than `m` (for `m ≤ n`). -/
private theorem card_filter_val_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < m).card = m := by
  let f : Fin m → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have heq : (Finset.univ.filter fun i : Fin n => i.val < m) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective Finset.univ (f := f)
      (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)),
    Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `lopPrefixSet n k a` when `1 ≤ k` and `k - 1 ≤ a.val`. -/
theorem card_lopPrefixSet {k : ℕ} {a : Fin n} (hk : 1 ≤ k) (ha : k - 1 ≤ a.val) :
    (lopPrefixSet n k a).card = k := by
  have hnot : a ∉ Finset.univ.filter fun i : Fin n => i.val < k - 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [lopPrefixSet, Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hnot,
    card_filter_val_lt n (k - 1) (by omega)]
  omega

/-- Length of the suffix of `List.finRange n` with values at least `m`. -/
theorem length_filter_ge_finRange (n m : ℕ) (hm : m ≤ n) :
    ((List.finRange n).filter fun a => decide (m ≤ a.val)).length = n - m := by
  have hnd : ((List.finRange n).filter fun a => decide (m ≤ a.val)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun a : Fin n => a.val < m)
  have hlt_c := card_filter_val_lt n m hm
  have hge_eq : ((List.finRange n).filter fun a => decide (m ≤ a.val)).toFinset =
      Finset.univ.filter fun a : Fin n => ¬ a.val < m := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hge_eq]
  simp only [Finset.card_univ, Fintype.card_fin, hlt_c] at hpart
  omega

/-- Distinctness of `0`, `1`, and any `a` with `2 ≤ a.val` in `Fin n` (`n ≥ 3`). -/
theorem lopThree_ne (hn : 3 ≤ n) {a : Fin n} (ha : 2 ≤ a.val) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ ∧
    (⟨0, by omega⟩ : Fin n) ≠ a ∧
    (⟨1, by omega⟩ : Fin n) ≠ a :=
  ⟨Fin.ne_of_val_ne (Nat.ne_of_lt Nat.zero_lt_one),
   Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha)),
   Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) ha))⟩

/-- Decomposition of `lopPrefixSet` at step `k ≥ 4` around `lopPrefixA n k` and `u = k - 2`. -/
theorem lopPrefixSet_step_decomp {k : ℕ} (hk4 : 4 ≤ k)
    {u a : Fin n} (hu : u.val = k - 2) (ha : k - 1 ≤ a.val) :
    u ≠ a ∧ u ∉ lopPrefixA n k ∧ a ∉ lopPrefixA n k ∧
    lopPrefixSet n (k - 1) u = insert u (lopPrefixA n k) ∧
    lopPrefixSet n (k - 1) a = insert a (lopPrefixA n k) ∧
    lopPrefixSet n k a = insert a (insert u (lopPrefixA n k)) ∧
    (lopPrefixA n k).card = k - 2 := by
  have huv : u ≠ a := Fin.ne_of_val_ne (by omega)
  have huA : u ∉ lopPrefixA n k := by simp [hu]
  have hvA : a ∉ lopPrefixA n k := by
    simp only [mem_lopPrefixA]
    omega
  have hWu : lopPrefixSet n (k - 1) u = insert u (lopPrefixA n k) := by
    ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, mem_lopPrefixA, Fin.ext_iff]
    omega
  have hWv : lopPrefixSet n (k - 1) a = insert a (lopPrefixA n k) := by
    ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, mem_lopPrefixA]
    tauto
  have hU : lopPrefixSet n k a = insert a (insert u (lopPrefixA n k)) := by
    ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, mem_lopPrefixA, Fin.ext_iff]
    omega
  have hA_card : (lopPrefixA n k).card = k - 2 := by
    have h1 := card_lopPrefixSet (n := n) (k := k - 1) (a := u) (by omega) (by omega)
    rw [hWu, Finset.card_insert_of_notMem huA] at h1
    omega
  exact ⟨huv, huA, hvA, hWu, hWv, hU, hA_card⟩

/-- Shared induction-step hypotheses when moving `x` from `rem` into `done` in a peeling proof. -/
theorem lopPeel_cons_hyps {α β : Type*} {A : Finset α} {x : α} {rem done : List α}
    {k : ℕ} {ls ls₀ ls₁ ls₂ : List β} {nxt : β}
    (hrem : ∀ y ∈ x :: rem, y ∈ A) (hdone : ∀ y ∈ done, y ∈ A)
    (hlen : (x :: rem).length + done.length = k)
    (hsub₀ : ls ⊆ ls₀) (hsub₁ : ls₀ ⊆ ls₁) (hsub₂ : ls₁ ⊆ ls₂) :
    (∀ y ∈ rem, y ∈ A) ∧ (∀ y ∈ x :: done, y ∈ A) ∧
    rem.length + (x :: done).length = k ∧ ls ⊆ nxt :: ls₂ :=
  ⟨fun y hy => hrem y (List.mem_cons_of_mem _ hy),
   fun y hy => by
     rcases List.mem_cons.mp hy with rfl | hy'
     · exact hrem _ List.mem_cons_self
     · exact hdone y hy',
   by
     simp only [List.length_cons] at hlen ⊢
     omega,
   List.Subset.trans hsub₀ (List.Subset.trans hsub₁ (List.Subset.trans hsub₂
     (List.subset_cons_self _ _)))⟩

end PrefixSets

/-! ### Embedded edge polynomials and degree/support bounds -/

section EmbeddedPolynomials

variable {n : ℕ} {W R : Type*} [CommRing R]

/-- Embedded directed-edge variable `X (emb (lopEdgeLit i j hij))` (`0` if `i = j`). -/
@[expose] noncomputable def embEx (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  if h : i = j then 0 else X (emb (lopEdgeLit i j h))

/-- Unfolding `embEx` on distinct vertices `i ≠ j` to a variable monomial `X`. -/
theorem embEx_eq_X (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j) :
    embEx (R := R) emb i j = X (emb (lopEdgeLit i j hij)) := by
  unfold embEx
  simp only [hij, ↓reduceDIte]

/-- Every embedded edge variable `embEx emb i j` has total degree at most `1`. -/
theorem totalDegree_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).totalDegree ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact totalDegree_X_le _

/-- Every embedded edge variable `embEx emb i j` has support size at most `1`. -/
theorem card_support_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).support.card ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact card_support_X_le_one _

/-- Multiplying by `embEx emb i j` (`i ≠ j`) does not increase support size. -/
theorem card_support_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {c : ℕ} (hp : p.support.card ≤ c) :
    (embEx (R := R) emb i j * p).support.card ≤ c := by
  rw [embEx_eq_X emb hij]
  exact (card_support_X_mul_le _ _).trans hp

/-- Multiplying by `embEx emb i j` (`i ≠ j`) increases total degree by at most `1`. -/
theorem totalDegree_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (embEx (R := R) emb i j * p).totalDegree ≤ d + 1 := by
  rw [embEx_eq_X emb hij]
  total_degree

/-- Extend `ls` with `embEx emb i j * p` (`i ≠ j`, `p ∈ ls`) in one `PC.IsProof.mulVar` step. -/
theorem isProof_embEx_mul_cons {F ls : List (MvPolynomial W R)}
    (hls : PC.IsProof F ls) (emb : Literal (OrderedPair n) → W)
    {i j : Fin n} (hij : i ≠ j) {p : MvPolynomial W R} (hp : p ∈ ls) :
    PC.IsProof F ((embEx (R := R) emb i j * p) :: ls) := by
  rw [embEx_eq_X emb hij]
  exact hls.mulVar _ hp

/-- Embedded complementarity polynomial `x_{ij} + x_{ji} - 1`. -/
@[expose] noncomputable def embT (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  embEx emb i j + embEx emb j i - 1

/-- Symmetry of the complementarity polynomial `embT emb i j`. -/
theorem embT_comm (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    embT (R := R) emb i j = embT emb j i := by
  simp only [embT, add_comm]

/-- `embT emb i j` has total degree at most `1`. -/
theorem totalDegree_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).totalDegree ≤ 1 := by
  total_degree [embT, totalDegree_embEx_le]

/-- `embT emb i j` has support size at most `3`. -/
theorem card_support_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).support.card ≤ 3 := by
  dsimp only [embT]
  have := card_support_sub_le (embEx (R := R) emb i j + embEx emb j i) 1
  have := card_support_add_le (embEx (R := R) emb i j) (embEx emb j i)
  have := card_support_embEx_le (R := R) emb i j
  have := card_support_embEx_le (R := R) emb j i
  have := card_support_one_le_one (W := W) (R := R)
  omega

/-- Embedded 3-cycle monomial `x_{ab} x_{bc} x_{ca}`. -/
@[expose] noncomputable def embCyc (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  embEx emb a b * embEx emb b c * embEx emb c a

/-- `embCyc emb a b c` has total degree at most `3`. -/
theorem totalDegree_embCyc_le (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    (embCyc (R := R) emb a b c).totalDegree ≤ 3 := by
  total_degree [embCyc, totalDegree_embEx_le]

/-- `embCyc emb a b c` is a single monomial (support size at most `1`). -/
theorem card_support_embCyc_le (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) emb a b c).support.card ≤ 1 := by
  rw [embCyc, mul_assoc]
  exact card_support_embEx_mul_le emb hab
    (card_support_embEx_mul_le emb hbc
      ((embEx_eq_X (R := R) emb hca).symm ▸ card_support_X_le_one _))

/-- Any oriented 3-cycle monomial belongs to `F` once `F` contains both orientations on all
strictly ordered triples `p < q < r`. -/
theorem embCyc_mem_of_ord {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hord : ∀ {p q r : Fin n}, p < q → q < r →
      embCyc (R := R) emb p q r ∈ F ∧ embCyc (R := R) emb p r q ∈ F)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) emb a b c ∈ F := by
  have hrot : ∀ x y z : Fin n, embCyc (R := R) emb x y z = embCyc emb y z x := by
    intro x y z
    simp only [embCyc]
    ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hca with h3 | h3
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact (hord h1 h2).1
  · rw [hrot, hrot]
    exact (hord h3 h1).1
  · exact (hord h3 h2).2
  · rw [hrot]
    exact (hord h2 h3).1
  · rw [hrot]
    exact (hord h1 h3).2
  · rw [hrot, hrot]
    exact (hord h2 h1).2
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)

/-- Embedded triangle polynomial `Q(x; u, v) = x_{uv} x_{xu} + x_{vu} x_{xv} - x_{xu} x_{xv}`. -/
@[expose] noncomputable def embQ (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    MvPolynomial W R :=
  embEx emb u v * embEx emb x u + embEx emb v u * embEx emb x v - embEx emb x u * embEx emb x v

/-- `embQ emb x u v` has total degree at most `2`. -/
theorem totalDegree_embQ_le (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    (embQ (R := R) emb x u v).totalDegree ≤ 2 := by
  total_degree [embQ, totalDegree_embEx_le]

/-- `embQ emb x u v` has support size at most `3`. -/
theorem card_support_embQ_le (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
    (embQ (R := R) emb x u v).support.card ≤ 3 := by
  dsimp only [embQ]
  have := card_support_sub_le (embEx (R := R) emb u v * embEx emb x u +
    embEx emb v u * embEx emb x v) (embEx emb x u * embEx emb x v)
  have := card_support_add_le (embEx (R := R) emb u v * embEx emb x u)
    (embEx emb v u * embEx emb x v)
  have := card_support_embEx_mul_le (R := R) emb huv (card_support_embEx_le emb x u)
  have := card_support_embEx_mul_le (R := R) emb huv.symm (card_support_embEx_le emb x v)
  have := card_support_embEx_mul_le (R := R) emb hxu
    ((embEx_eq_X (R := R) emb hxv).symm ▸ card_support_X_le_one _)
  omega

/-- Embedded triple polynomial `S_{a,b,c} = 1 - x_{ab} x_{ac} - x_{ba} x_{bc} - x_{ca} x_{cb}`. -/
@[expose] noncomputable def embS3 (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  1 - embEx emb a b * embEx emb a c - embEx emb b a * embEx emb b c -
    embEx emb c a * embEx emb c b

/-- `embS3 emb a b c` has support size at most `4`. -/
private theorem card_support_embS3_le (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) :
    (embS3 (R := R) emb a b c).support.card ≤ 4 := by
  dsimp only [embS3]
  have h4 := card_support_sub4_le (1 : MvPolynomial W R) (embEx emb a b * embEx emb a c)
    (embEx emb b a * embEx emb b c) (embEx emb c a * embEx emb c b) 0
  have := card_support_one_le_one (W := W) (R := R)
  have := card_support_embEx_mul_le (R := R) emb hab (card_support_embEx_le emb a c)
  have := card_support_embEx_mul_le (R := R) emb hab.symm (card_support_embEx_le emb b c)
  have := card_support_embEx_mul_le (R := R) emb hac.symm (card_support_embEx_le emb c b)
  simp only [sub_zero, support_zero, Finset.card_empty] at h4
  omega

end EmbeddedPolynomials

/-! ### Shared degree-3 proof-extension steps -/

section ProofExtensions

variable {n : ℕ} {W R : Type*} [CommRing R]

/-- Counting bound `2 * |{(i, j) : Fin m × Fin n | i < j}| ≤ m * (2 * n - m)`. -/
private theorem two_mul_length_strictPairs_le (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      2 * ((List.finRange m).flatMap fun i =>
        ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
          fun j => (i, j)).length ≤ m * (2 * n - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ihm =>
    intro hmn
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map]
    have hpref : (((List.finRange m).map Fin.castSucc).flatMap fun i =>
        ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
          fun j => (i, j)).length =
        ((List.finRange m).flatMap fun i =>
          ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
            fun j => (i, j)).length := by
      simp only [List.length_flatMap, List.map_map, Function.comp_def, Fin.val_castSucc,
        List.length_map]
    have hlast : ((List.finRange n).filter
        (fun j : Fin n => decide (m < j.val))).length = n - (m + 1) := by
      simpa only [Nat.lt_iff_add_one_le] using length_filter_ge_finRange n (m + 1) hmn
    have hih := ihm (by omega)
    rw [hpref, Fin.val_last, hlast, mul_add]
    have hm2n : m ≤ 2 * n := by omega
    have hm1n : m + 1 ≤ n := hmn
    have hm12n : m + 1 ≤ 2 * n := by omega
    have hsq : m * (2 * n - m) + 2 * (n - (m + 1)) + 1 = (m + 1) * (2 * n - (m + 1)) := by
      zify [hm2n, hm1n, hm12n]
      ring
    omega

/-- Load all `C(n, 2)` complementarity axioms `embT emb i j` (`i < j`) in `≤ n ^ 2 / 2` lines,
size `≤ 2 * n ^ 2`, and degree `≤ 1`. -/
theorem extend_load_embT {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hmem : ∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ F) :
    ∃ ls₀, PC.IsProof F ls₀ ∧ (∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ ls₀) ∧
      ls₀.length ≤ n ^ 2 ∧ PC.size ls₀ ≤ 2 * n ^ 2 ∧ PC.degree ls₀ ≤ 1 := by
  -- Inductively load any list of strictly ordered pairs.
  have hload : ∀ (ps : List (Fin n × Fin n)), (∀ p ∈ ps, p.1 < p.2) →
      ∃ ls₀, PC.IsProof F ls₀ ∧ (∀ p ∈ ps, embT (R := R) emb p.1 p.2 ∈ ls₀) ∧
        ls₀.length = ps.length ∧ PC.size ls₀ ≤ 3 * ps.length ∧ PC.degree ls₀ ≤ 1 := by
    intro ps
    induction ps with
    | nil =>
      intro _
      exact ⟨[], PC.IsProof.nil, (fun _ h => by cases h), rfl, by simp, by simp⟩
    | cons p ps ih =>
      intro hlt
      obtain ⟨ls₀, hpf₀, hm₀, hlen₀, hs₀, hd₀⟩ :=
        ih fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      refine ⟨embT emb p.1 p.2 :: ls₀, hpf₀.mem (hmem p.1 p.2 (hlt p List.mem_cons_self).ne), ?_,
        by simp [hlen₀], ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hm₀ q hq')
      · rw [PC.size_cons]
        simp only [List.length_cons]
        have := card_support_embT_le (R := R) emb p.1 p.2
        omega
      · rw [PC.degree_cons]
        have := totalDegree_embT_le (R := R) emb p.1 p.2
        omega
  -- Instantiate on the list of all `C(n, 2)` strictly ordered pairs `i < j`.
  let epairs : List (Fin n × Fin n) := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)
  obtain ⟨ls₀, hpf₀, hm₀, hlen₀, hs₀, hd₀⟩ := hload epairs (by
    intro p hp
    simp only [epairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hp
    obtain ⟨i, j, hij, rfl⟩ := hp
    exact hij)
  have heq : epairs.length = ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
        fun j => (i, j)).length := by
    simp only [epairs, List.length_flatMap, List.length_map]
    rfl
  have hlen : 2 * epairs.length ≤ n ^ 2 := by
    calc 2 * epairs.length
        ≤ n * (2 * n - n) := by
          rw [heq]
          exact two_mul_length_strictPairs_le n n le_rfl
      _ = n ^ 2 := by rw [Nat.two_mul, Nat.add_sub_cancel, sq]
  refine ⟨ls₀, hpf₀, ?_, by omega, by omega, hd₀⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hm₀ (i, j) (by simp [epairs, hlt])
  · rw [embT_comm]
    exact hm₀ (j, i) (by simp [epairs, hlt])

/-- **Shared primitive `DeriveQ`:** derives `embQ emb x u v` in 12 lines, degree `≤ 3`, and
monomial size `≤ 38`. -/
theorem extend_embQ {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (ht_uv : embT (R := R) emb u v ∈ ls)
    (ht_xv : embT (R := R) emb x v ∈ ls)
    (ht_xu : embT (R := R) emb x u ∈ ls)
    (hc1 : embCyc (R := R) emb x u v ∈ F)
    (hc2 : embCyc (R := R) emb x v u ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embQ (R := R) emb x u v ∈ ls' ∧
      ls'.length = ls.length + 12 ∧
      PC.size ls' ≤ PC.size ls + 38 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let t1 := embCyc (R := R) emb x u v
  let t2 := embCyc (R := R) emb x v u
  let t3a := embEx (R := R) emb x v * embT emb u v
  let t3 := embEx (R := R) emb x u * t3a
  let t4a := embEx (R := R) emb x u * embT emb x v
  let t4 := embEx (R := R) emb u v * t4a
  let t5a := embEx (R := R) emb x v * embT emb x u
  let t5 := embEx (R := R) emb v u * t5a
  let c1 := t1 + t2
  let c2 := c1 + t3
  let c3 := c2 - t4
  let c4 := c3 - t5
  have hc4_eq : c4 = embQ (R := R) emb x u v := by
    simp only [c4, c3, c2, c1, t5, t5a, t4, t4a, t3, t3a, t2, t1, embCyc, embT, embQ]
    ring
  -- Build the 12-line PC derivation from the two 3-cycles and three complementarity axioms.
  have p1 : PC.IsProof F (t1 :: ls) := hls.mem hc1
  have p2 : PC.IsProof F (t2 :: t1 :: ls) := p1.mem hc2
  have p3a : PC.IsProof F (t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p2 emb hxv (by simp [ht_uv])
  have p3 : PC.IsProof F (t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p3a emb hxu List.mem_cons_self
  have p4a : PC.IsProof F (t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p3 emb hxu (by simp [ht_xv])
  have p4 : PC.IsProof F (t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p4a emb huv List.mem_cons_self
  have p5a : PC.IsProof F (t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p4 emb hxv (by simp [ht_xu])
  have p5 : PC.IsProof F (t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_embEx_mul_cons p5a emb huv.symm List.mem_cons_self
  have pc1 : PC.IsProof F (c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_add_cons p5 (by simp) (by simp)
  have pc2 : PC.IsProof F (c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_add_cons pc1 (by simp) (by simp)
  have pc3 : PC.IsProof F
      (c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_sub_cons pc2 (by simp) (by simp)
  have pc4 : PC.IsProof F
      (c4 :: c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_sub_cons pc3 (by simp) (by simp)
  -- Support cardinality bounds (total at most 38 monomials).
  have st1 : t1.support.card ≤ 1 := card_support_embCyc_le emb hxu huv hxv.symm
  have st2 : t2.support.card ≤ 1 := card_support_embCyc_le emb hxv huv.symm hxu.symm
  have st3a : t3a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxv (card_support_embT_le emb u v)
  have st3 : t3.support.card ≤ 3 := card_support_embEx_mul_le emb hxu st3a
  have st4a : t4a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxu (card_support_embT_le emb x v)
  have st4 : t4.support.card ≤ 3 := card_support_embEx_mul_le emb huv st4a
  have st5a : t5a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxv (card_support_embT_le emb x u)
  have st5 : t5.support.card ≤ 3 := card_support_embEx_mul_le emb huv.symm st5a
  have sc1 : c1.support.card ≤ 2 := (card_support_add_le t1 t2).trans (by omega)
  have sc2 : c2.support.card ≤ 5 := (card_support_add_le c1 t3).trans (by omega)
  have sc3 : c3.support.card ≤ 8 := (card_support_sub_le c2 t4).trans (by omega)
  have sc4 : c4.support.card ≤ 3 := hc4_eq ▸ card_support_embQ_le emb hxu hxv huv
  -- Total-degree bounds (every line has degree at most 3).
  have dt1 : t1.totalDegree ≤ 3 := totalDegree_embCyc_le emb x u v
  have dt2 : t2.totalDegree ≤ 3 := totalDegree_embCyc_le emb x v u
  have dt3a : t3a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb u v)
  have dt3 : t3.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb hxu dt3a
  have dt4a : t4a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxu (totalDegree_embT_le emb x v)
  have dt4 : t4.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb huv dt4a
  have dt5a : t5a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb x u)
  have dt5 : t5.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb huv.symm dt5a
  have dc1 : c1.totalDegree ≤ 3 := by total_degree
  have dc2 : c2.totalDegree ≤ 3 := by total_degree
  have dc3 : c3.totalDegree ≤ 3 := by total_degree
  have dc4 : c4.totalDegree ≤ 3 :=
    (hc4_eq ▸ totalDegree_embQ_le (R := R) emb x u v).trans (by omega)
  refine ⟨c4 :: c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls,
    fun y hy => by simp [hy], pc4, hc4_eq ▸ List.mem_cons_self, by simp, ?_, ?_⟩
  · simp only [PC.size_cons]
    linarith
  · simp only [PC.degree_cons]
    omega

/-- Named intermediate polynomials for the 18-step `extend_embS3` derivation. -/
private structure EmbS3Ctx (W R : Type*) [CommRing R] where
  u0 : MvPolynomial W R
  m1 : MvPolynomial W R
  s1 : MvPolynomial W R
  m2a : MvPolynomial W R
  m2 : MvPolynomial W R
  s2 : MvPolynomial W R
  m3 : MvPolynomial W R
  s3 : MvPolynomial W R
  m4a : MvPolynomial W R
  m4 : MvPolynomial W R
  s4 : MvPolynomial W R
  m5a : MvPolynomial W R
  m5 : MvPolynomial W R
  s5 : MvPolynomial W R
  k1 : MvPolynomial W R
  s6 : MvPolynomial W R
  k2 : MvPolynomial W R
  s7 : MvPolynomial W R

private noncomputable def mkEmbS3Ctx (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    EmbS3Ctx W R :=
  let u0 := -embT (R := R) emb a b
  let m1 := embEx (R := R) emb a b * embT emb a c
  let s1 := u0 - m1
  let m2a := embEx (R := R) emb c a * embT emb b c
  let m2 := embEx (R := R) emb a b * m2a
  let s2 := s1 - m2
  let m3 := embEx (R := R) emb b a * embT emb b c
  let s3 := s2 - m3
  let m4a := embEx (R := R) emb c b * embT emb a c
  let m4 := embEx (R := R) emb b a * m4a
  let s4 := s3 - m4
  let m5a := embEx (R := R) emb c b * embT emb a b
  let m5 := embEx (R := R) emb c a * m5a
  let s5 := s4 + m5
  let k1 := embCyc (R := R) emb a b c
  let s6 := s5 + k1
  let k2 := embCyc (R := R) emb a c b
  let s7 := s6 + k2
  ⟨u0, m1, s1, m2a, m2, s2, m3, s3, m4a, m4, s4, m5a, m5, s5, k1, s6, k2, s7⟩

private noncomputable def EmbS3Ctx.push (t : EmbS3Ctx W R) (ls : List (MvPolynomial W R)) :
    List (MvPolynomial W R) :=
  t.s7 :: t.k2 :: t.s6 :: t.k1 :: t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 ::
    t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls

private theorem mkEmbS3Ctx_s7 (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    (mkEmbS3Ctx (R := R) emb a b c).s7 = embS3 (R := R) emb a b c := by
  simp only [mkEmbS3Ctx, embT, embCyc, embS3]
  ring

/-- Support and degree bounds for a two-term `embEx * embT` subtraction step in `EmbS3Ctx`. -/
private theorem embS3_pair_bounds (emb : Literal (OrderedPair n) → W)
    {p q r s x y z w : Fin n} (hpq : p ≠ q) (hrs : r ≠ s)
    {g : MvPolynomial W R} {m : ℕ} (hgc : g.support.card ≤ m) (hgd : g.totalDegree ≤ 3) :
    ((embEx (R := R) emb p q * embT emb z w).support.card ≤ 3 ∧
      (g - embEx (R := R) emb p q * embT emb z w).support.card ≤ m + 3 ∧
      (embEx (R := R) emb r s * embT emb x y).support.card ≤ 3 ∧
      (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).support.card ≤ 3 ∧
      (g - embEx (R := R) emb p q * embT emb z w -
        embEx emb p q * (embEx emb r s * embT emb x y)).support.card ≤ m + 6) ∧
    ((embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 ∧
      (g - embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 ∧
      (embEx (R := R) emb r s * embT emb x y).totalDegree ≤ 2 ∧
      (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3 ∧
      (g - embEx (R := R) emb p q * embT emb z w -
        embEx emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3) := by
  have c0 : (embEx (R := R) emb p q * embT emb z w).support.card ≤ 3 :=
    card_support_embEx_mul_le emb hpq (card_support_embT_le emb z w)
  have cs1 := (card_support_sub_le g _).trans (Nat.add_le_add hgc c0)
  have c1 : (embEx (R := R) emb r s * embT emb x y).support.card ≤ 3 :=
    card_support_embEx_mul_le emb hrs (card_support_embT_le emb x y)
  have c2 : (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).support.card ≤ 3 :=
    card_support_embEx_mul_le emb hpq c1
  have d0 : (embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 :=
    (totalDegree_embEx_mul_le emb hpq (totalDegree_embT_le emb z w)).trans (by omega)
  have ds1 : (g - embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 := by total_degree
  have d1 : (embEx (R := R) emb r s * embT emb x y).totalDegree ≤ 2 :=
    totalDegree_embEx_mul_le emb hrs (totalDegree_embT_le emb x y)
  have d2 : (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb hpq d1
  exact ⟨⟨c0, cs1, c1, c2, (card_support_sub_le _ _).trans (by omega)⟩,
    ⟨d0, ds1, d1, d2, by total_degree⟩⟩

private theorem embS3Push_isProof {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_ab : embT (R := R) emb a b ∈ ls) (ht_ac : embT (R := R) emb a c ∈ ls)
    (ht_bc : embT (R := R) emb b c ∈ ls)
    (hc1 : embCyc (R := R) emb a b c ∈ F) (hc2 : embCyc (R := R) emb a c b ∈ F) :
    PC.IsProof F ((mkEmbS3Ctx (R := R) emb a b c).push ls) := by
  let t := mkEmbS3Ctx (R := R) emb a b c
  change PC.IsProof F (t.push ls)
  dsimp only [EmbS3Ctx.push]
  -- Phase 1: eliminate `a`-terms (`u0` through `s2`).
  have pu0 : PC.IsProof F (t.u0 :: ls) := isProof_neg_cons hls ht_ab
  have pm1 : PC.IsProof F (t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons pu0 emb hab (List.mem_cons_of_mem _ ht_ac)
  have ps1 : PC.IsProof F (t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.u0) (q := t.m1) pm1 (by simp) (by simp)
  have pm2a : PC.IsProof F (t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons ps1 emb hac.symm (by simp [ht_bc])
  have pm2 : PC.IsProof F (t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons pm2a emb hab List.mem_cons_self
  have ps2 : PC.IsProof F (t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s1) (q := t.m2) pm2 (by simp) (by simp)
  -- Phase 2: eliminate `b`-terms (`m3` through `s4`).
  have pm3 : PC.IsProof F (t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons ps2 emb hab.symm (by simp [ht_bc])
  have ps3 : PC.IsProof F (t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s2) (q := t.m3) pm3 (by simp) (by simp)
  have pm4a : PC.IsProof F
      (t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons ps3 emb hbc.symm (by simp [ht_ac])
  have pm4 : PC.IsProof F
      (t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons pm4a emb hab.symm List.mem_cons_self
  have ps4 : PC.IsProof F (t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a ::
      t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s3) (q := t.m4) pm4 (by simp) (by simp)
  -- Phase 3: add `c`-correction and cancel both 3-cycles (`m5a` through `s7`).
  have pm5a : PC.IsProof F (t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 ::
      t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons ps4 emb hbc.symm (by simp [ht_ab])
  have pm5 : PC.IsProof F (t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 ::
      t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_embEx_mul_cons pm5a emb hac.symm List.mem_cons_self
  have ps5 : PC.IsProof F (t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 ::
      t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_add_cons (p := t.s4) (q := t.m5) pm5 (by simp) (by simp)
  have ps6 : PC.IsProof F (t.s6 :: t.k1 :: t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a ::
      t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_add_cons (p := t.s5) (q := t.k1) (ps5.mem hc1) (by simp) (by simp)
  exact isProof_add_cons (p := t.s6) (q := t.k2) (ps6.mem hc2) (by simp) (by simp)

private theorem embS3Push_size_and_deg (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ls : List (MvPolynomial W R)) :
    PC.size ((mkEmbS3Ctx (R := R) emb a b c).push ls) ≤ PC.size ls + 86 ∧
    PC.degree ((mkEmbS3Ctx (R := R) emb a b c).push ls) ≤ max (PC.degree ls) 3 := by
  let t := mkEmbS3Ctx (R := R) emb a b c
  change PC.size (t.push ls) ≤ PC.size ls + 86 ∧ PC.degree (t.push ls) ≤ max (PC.degree ls) 3
  dsimp only [EmbS3Ctx.push]
  -- Support and degree bounds for lines `u0` through `s4`.
  have cu0 : t.u0.support.card ≤ 3 :=
    support_neg (p := embT (R := R) emb a b) ▸ card_support_embT_le emb a b
  have du0 : t.u0.totalDegree ≤ 3 :=
    (totalDegree_neg (a := embT (R := R) emb a b) ▸ totalDegree_embT_le emb a b).trans (by omega)
  obtain ⟨⟨cm1, cs1, cm2a, cm2, cs2⟩, ⟨dm1, ds1, dm2a, dm2, ds2⟩⟩ :
      (t.m1.support.card ≤ 3 ∧ t.s1.support.card ≤ 6 ∧ t.m2a.support.card ≤ 3 ∧
        t.m2.support.card ≤ 3 ∧ t.s2.support.card ≤ 9) ∧
      (t.m1.totalDegree ≤ 3 ∧ t.s1.totalDegree ≤ 3 ∧ t.m2a.totalDegree ≤ 2 ∧
        t.m2.totalDegree ≤ 3 ∧ t.s2.totalDegree ≤ 3) :=
    embS3_pair_bounds emb hab hac.symm cu0 du0
  obtain ⟨⟨cm3, cs3, cm4a, cm4, cs4⟩, ⟨dm3, ds3, dm4a, dm4, ds4⟩⟩ :
      (t.m3.support.card ≤ 3 ∧ t.s3.support.card ≤ 12 ∧ t.m4a.support.card ≤ 3 ∧
        t.m4.support.card ≤ 3 ∧ t.s4.support.card ≤ 15) ∧
      (t.m3.totalDegree ≤ 3 ∧ t.s3.totalDegree ≤ 3 ∧ t.m4a.totalDegree ≤ 2 ∧
        t.m4.totalDegree ≤ 3 ∧ t.s4.totalDegree ≤ 3) :=
    embS3_pair_bounds emb hab.symm hbc.symm cs2 ds2
  -- Support and degree bounds for the final lines `m5a` through `s7` (counting back from `s7`).
  have cm5a : t.m5a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hbc.symm (card_support_embT_le emb a b)
  have cm5 : t.m5.support.card ≤ 3 := card_support_embEx_mul_le emb hac.symm cm5a
  have cs7 : t.s7.support.card ≤ 4 :=
    mkEmbS3Ctx_s7 (R := R) emb a b c ▸ card_support_embS3_le emb hab hac
  have ck1 : t.k1.support.card ≤ 1 := card_support_embCyc_le emb hab hbc hac.symm
  have ck2 : t.k2.support.card ≤ 1 := card_support_embCyc_le emb hac hbc.symm hab.symm
  have cs6 : t.s6.support.card ≤ 5 :=
    add_sub_cancel_right t.s6 t.k2 ▸ (card_support_sub_le t.s7 t.k2).trans (by omega)
  have cs5 : t.s5.support.card ≤ 6 :=
    add_sub_cancel_right t.s5 t.k1 ▸ (card_support_sub_le t.s6 t.k1).trans (by omega)
  have dm5a : t.m5a.totalDegree ≤ 2 :=
    totalDegree_embEx_mul_le emb hbc.symm (totalDegree_embT_le emb a b)
  have dm5 : t.m5.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb hac.symm dm5a
  have ds5 : t.s5.totalDegree ≤ 3 := (totalDegree_add t.s4 t.m5).trans (by omega)
  have dk1 : t.k1.totalDegree ≤ 3 := totalDegree_embCyc_le emb a b c
  have ds6 : t.s6.totalDegree ≤ 3 := (totalDegree_add t.s5 t.k1).trans (by omega)
  have dk2 : t.k2.totalDegree ≤ 3 := totalDegree_embCyc_le emb a c b
  have ds7 : t.s7.totalDegree ≤ 3 := (totalDegree_add t.s6 t.k2).trans (by omega)
  constructor
  · simp only [PC.size_cons]
    linarith
  · simp only [PC.degree_cons]
    omega

/-- **Shared primitive `DeriveS3`:** derives `embS3 emb a b c` in 18 lines, degree `≤ 3`, and
monomial size `≤ 86`. -/
theorem extend_embS3 {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_ab : embT (R := R) emb a b ∈ ls)
    (ht_ac : embT (R := R) emb a c ∈ ls)
    (ht_bc : embT (R := R) emb b c ∈ ls)
    (hc1 : embCyc (R := R) emb a b c ∈ F)
    (hc2 : embCyc (R := R) emb a c b ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embS3 (R := R) emb a b c ∈ ls' ∧
      ls'.length = ls.length + 18 ∧
      PC.size ls' ≤ PC.size ls + 86 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  have ⟨hsz, hdg⟩ := embS3Push_size_and_deg (R := R) emb hab hac hbc ls
  have hmem : embS3 (R := R) emb a b c ∈ (mkEmbS3Ctx (R := R) emb a b c).push ls := by
    dsimp only [EmbS3Ctx.push]
    exact List.mem_cons.mpr (Or.inl (mkEmbS3Ctx_s7 emb a b c).symm)
  exact ⟨(mkEmbS3Ctx (R := R) emb a b c).push ls, fun y hy => by simp [EmbS3Ctx.push, hy],
    embS3Push_isProof hls emb hab hac hbc ht_ab ht_ac ht_bc hc1 hc2, hmem,
    by simp [EmbS3Ctx.push], hsz, hdg⟩

/-- Shared final cancellation step: given `1 - (rem.map f).sum ∈ ls_c` where each `f i ∈ F` is a
single-monomial axiom of degree `≤ d`, derives `1` in `2 * rem.length` lines and size
`≤ rem.length * (rem.length + 2)`. -/
theorem extend_cancel_sum {α : Type*} {F : List (MvPolynomial W R)} {d : ℕ}
    (f : α → MvPolynomial W R) (hf_mem : ∀ a, f a ∈ F)
    (hf_card : ∀ a, (f a).support.card ≤ 1) (hf_deg : ∀ a, (f a).totalDegree ≤ d)
    (rem : List α) {ls_c : List (MvPolynomial W R)} (hpf_c : PC.IsProof F ls_c)
    (hm_c : (1 - (rem.map f).sum) ∈ ls_c) :
    ∃ ls', ls_c ⊆ ls' ∧ PC.IsProof F ls' ∧ (1 : MvPolynomial W R) ∈ ls' ∧
      ls'.length = ls_c.length + 2 * rem.length ∧
      PC.size ls' ≤ PC.size ls_c + rem.length * (rem.length + 2) ∧
      PC.degree ls' ≤ max (PC.degree ls_c) d := by
  induction rem generalizing ls_c with
  | nil =>
    exact ⟨ls_c, List.Subset.refl _, hpf_c, by simpa using hm_c, by simp, by simp, by omega⟩
  | cons a rem ih =>
    let nxt := (1 - ((a :: rem).map f).sum) + f a
    have hnxt_eq : nxt = 1 - (rem.map f).sum := by
      simp only [nxt, List.map_cons, List.sum_cons]
      ring
    have p1 : PC.IsProof F (f a :: ls_c) := hpf_c.mem (hf_mem a)
    have p2 : PC.IsProof F (nxt :: f a :: ls_c) :=
      isProof_add_cons p1 (List.mem_cons_of_mem _ hm_c) List.mem_cons_self
    have hsum_c : ((rem.map f).sum).support.card ≤ rem.length :=
      (card_support_listMap_sum_le f 1 rem fun b _ => hf_card b).trans (by rw [one_mul])
    have cnxt : nxt.support.card ≤ rem.length + 1 :=
      hnxt_eq ▸ (card_support_sub_le (1 : MvPolynomial W R) (rem.map f).sum).trans
        ((Nat.add_le_add (card_support_one_le_one (W := W) (R := R)) hsum_c).trans
          (Nat.add_comm 1 rem.length).le)
    have hsum_d : ((rem.map f).sum).totalDegree ≤ d :=
      totalDegree_listMap_sum_le f d rem fun b _ => hf_deg b
    have dnxt : nxt.totalDegree ≤ d := by
      rw [hnxt_eq]
      total_degree
    obtain ⟨ls', hsub', hpf', h1', hlen', hs', hd'⟩ := ih p2 (hnxt_eq ▸ List.mem_cons_self)
    refine ⟨ls', List.Subset.trans (fun y hy => by simp [hy]) hsub', hpf', h1', ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen' ⊢
      omega
    · simp only [PC.size_cons, List.length_cons] at hs' ⊢
      have := hf_card a
      nlinarith
    · simp only [PC.degree_cons] at hd' ⊢
      have := hf_deg a
      omega

/-- Closed-form upper bound on the weighted sum of squares arising in `LOP_n` / `E-LOP_n` DAG
size accounting. -/
theorem sum_weighted_sq_le (n : ℕ) :
    12 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2) ≤ n * (n + 1) ^ 2 * (n + 2) := by
  have hfull : ∀ m : ℕ,
      12 * (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) = m * (m + 1) ^ 2 * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsq : 6 * (∑ k ∈ Finset.range (m + 2), k ^ 2) = (m + 1) * (m + 2) * (2 * m + 3) := by
        clear ih
        induction m with
        | zero => decide
        | succ r ihr =>
          rw [Finset.sum_range_succ, mul_add, ihr]
          ring
      have hstep : (∑ k ∈ Finset.range (m + 2), (m + 2 - k) * k ^ 2) =
          (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) +
            ∑ k ∈ Finset.range (m + 2), k ^ 2 := by
        rw [Finset.sum_range_succ (f := fun k => (m + 2 - k) * k ^ 2),
          Finset.sum_range_succ (f := fun k => k ^ 2)]
        have heq : ∑ k ∈ Finset.range (m + 1), (m + 2 - k) * k ^ 2 =
            (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) +
              ∑ k ∈ Finset.range (m + 1), k ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
          have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
          rw [hsub, add_mul, one_mul]
        have hlast : m + 2 - (m + 1) = 1 := by omega
        rw [heq, hlast, one_mul]
        ring
      calc 12 * ∑ k ∈ Finset.range (m + 2), (m + 2 - k) * k ^ 2
          = 12 * ∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2 +
              2 * (6 * ∑ k ∈ Finset.range (m + 2), k ^ 2) := by
            rw [hstep]
            ring
        _ = m * (m + 1) ^ 2 * (m + 2) + 2 * ((m + 1) * (m + 2) * (2 * m + 3)) := by
            rw [ih, hsq]
        _ = (m + 1) * (m + 1 + 1) ^ 2 * (m + 1 + 2) := by ring
  have hsub : Finset.Ico 4 (n + 1) ⊆ Finset.range (n + 1) := fun k hk =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  calc 12 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2)
      ≤ 12 * (∑ k ∈ Finset.range (n + 1), (n + 1 - k) * k ^ 2) :=
        Nat.mul_le_mul_left 12 (Finset.sum_le_sum_of_subset hsub)
    _ = n * (n + 1) ^ 2 * (n + 2) := hfull n

end ProofExtensions

end Cslib.Logic.PL.PC.BlockExclusion
