/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree

/-!
# Constant-degree collapse (`PC`/`PCR` degree `= 3`) on Tseitin-extended `E-LOP_n`

This module formalizes exact constant-degree `PCR` refutations for Tseitin-extended `E-LOP_n` over
every nontrivial commutative ring `R`:

* `ELOPExtVar`, `ELOPVar`, and `elopAxioms n R`: the degree-`≤ 3`, zero-`boolAxiom` Tseitin
  extension of `LOP_n` introducing prefix-product variables `z(i; k, a)` for `U_{k, a}`.
* `PC.elop_degree_ge_three`: proves `3 ≤ d` (even with all Boolean axioms appended) for every
  `n ≥ 3` over every nontrivial commutative ring `R`, via the no-source tournament `T_1`
  (`0 → 1 → 2 → 0` beating `3 → ⋯ → n - 1`).
* `PC.elop_exact_deg_three_and_cubic_lines`: constructs an explicit zero-`boolAxiom` `PCR`
  refutation of `elopAxioms n R` achieving **exact constant degree `3`**, line count strictly less
  than `5 * n ^ 3`, and monomial size at most `n ^ 4 + 30 * n ^ 3` for all `n ≥ 3`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic PC.BlockExclusion

/-- Extension variable `z(vertex; sizeParam, topVertex)` encoding `nomin_{U_{k, a}}(i)` in
Tseitin-extended `E-LOP_n`. -/
structure ELOPExtVar (n : ℕ) where
  /-- Vertex `i ∈ U_{k, a}` whose no-source product is named. -/
  vertex : Fin n
  /-- Subset size parameter `k ∈ {0, ..., n}`. -/
  sizeParam : Fin (n + 1)
  /-- Top vertex `a ∈ Fin n` in `U_{k, a} = {0, ..., k - 2} ∪ {a}`. -/
  topVertex : Fin n
  deriving DecidableEq

instance instFintypeELOPExtVar (n : ℕ) : Fintype (ELOPExtVar n) :=
  Fintype.ofEquiv (Fin n × Fin (n + 1) × Fin n)
    { toFun := fun ⟨v, k, a⟩ => ⟨v, k, a⟩
      invFun := fun z => (z.vertex, z.sizeParam, z.topVertex)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Combined variable type of `E-LOP_n`: edge literals `Literal (OrderedPair n)` plus extension
variables `ELOPExtVar n`. -/
abbrev ELOPVar (n : ℕ) := Literal (OrderedPair n) ⊕ ELOPExtVar n

section ELOPSystem

variable {n : ℕ} {R : Type*} [CommRing R]

private noncomputable def zv (i : Fin n) (k : Fin (n + 1)) (a : Fin n) :
    MvPolynomial (ELOPVar n) R :=
  X (Sum.inr ⟨i, k, a⟩)

private noncomputable def wAVar (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n)
    (_hx : x.val < k - 2) : MvPolynomial (ELOPVar n) R :=
  if h4 : k = 4 then embEx Sum.inl x ⟨1 - x.val, by omega⟩
  else zv x ⟨k - 2, by omega⟩ ⟨k - 3, by omega⟩

private noncomputable def wAVarLit (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n)
    (_hx : x.val < k - 2) : ELOPVar n :=
  if h4 : k = 4 then
    Sum.inl (lopEdgeLit x ⟨1 - x.val, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega))
  else
    Sum.inr ⟨x, ⟨k - 2, by omega⟩, ⟨k - 3, by omega⟩⟩

private theorem wAVar_eq_X (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) (hx : x.val < k - 2) :
    wAVar (R := R) x k hk4 hkn hx = X (wAVarLit x k hk4 hkn hx) := by
  unfold wAVar wAVarLit
  split_ifs with h4
  · rw [embEx_eq_X]
  · rfl

/-- Degree-`≤ 3`, zero-`boolAxiom` Tseitin extension `elopAxioms n R` of `LOP_n`:
1. Complementarity `t_{ij}` (deg 1) and 3-cycles `cyc_{abc}` (deg 3);
2. Base `k = 3` defining equations `z(i; 3, a) - nomin_{0,1,a}(i)` (deg 2);
3. Inductive `4 ≤ k ≤ n` defining equations (deg 2);
4. Top-level unit axioms `z(i; n, n - 1)` (deg 1). -/
noncomputable def elopAxioms (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (ELOPVar n) R) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => embT (R := R) Sum.inl i j) ++
  ((List.finRange n).flatMap fun a =>
    ((List.finRange n).filter (a < ·)).flatMap fun b =>
      ((List.finRange n).filter (b < ·)).flatMap fun c =>
        [embCyc (R := R) Sum.inl a b c, embCyc (R := R) Sum.inl a c b]) ++
  (if h3 : 3 ≤ n then
    let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
    let k3 : Fin (n + 1) := ⟨3, by omega⟩
    ((List.finRange n).filter fun a => decide (2 ≤ a.val)).flatMap fun a =>
      [zv z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a,
       zv z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a,
       zv a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1]
  else []) ++
  ((List.finRange (n + 1)).flatMap fun kf =>
    if hk : 4 ≤ kf.val then
      let k := kf.val; let u : Fin n := ⟨k - 2, by omega⟩
      let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
      ((List.finRange n).filter fun a => decide (k - 1 ≤ a.val)).flatMap fun a =>
        [zv u kf a - zv u km1 u * embEx Sum.inl u a,
         zv a kf a - zv a km1 a * embEx Sum.inl a u] ++
        (((List.finRange n).filter fun x : Fin n => decide (x.val < k - 2)).pmap
          (fun x hx =>
            let wx := wAVar (R := R) x k hk (by omega) hx
            [zv x km1 u - wx * embEx Sum.inl x u,
             zv x km1 a - wx * embEx Sum.inl x a,
             zv x kf a - zv x km1 u * embEx Sum.inl x a])
          (fun _ hx => by rw [List.mem_filter] at hx; exact of_decide_eq_true hx.2)).flatten
    else []) ++
  (if h1 : 1 ≤ n then
    (List.finRange n).map fun i => zv (R := R) i ⟨n, Nat.lt_succ_self n⟩ ⟨n - 1, by omega⟩
  else [])

private theorem totalDegree_le_three_of_mem_elopAxioms {p : MvPolynomial (ELOPVar n) R}
    (hp : p ∈ elopAxioms n R) : p.totalDegree ≤ 3 := by
  have hdeg2 : ∀ (a b c : MvPolynomial (ELOPVar n) R),
      a.totalDegree ≤ 1 → b.totalDegree ≤ 1 → c.totalDegree ≤ 1 →
      (a - b * c).totalDegree ≤ 3 := fun a b c ha hb hc => by
    have := totalDegree_sub a (b * c); have := totalDegree_mul b c; omega
  have hzv : ∀ (i : Fin n) (k : Fin (n + 1)) (a : Fin n), (zv (R := R) i k a).totalDegree ≤ 1 :=
    fun _ _ _ => totalDegree_X_le _
  simp only [elopAxioms, List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h1
    obtain ⟨i, j, _, rfl⟩ := h1; exact (totalDegree_embT_le Sum.inl i j).trans (by omega)
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    obtain ⟨a, b, _, c, _, rfl | rfl⟩ := h2
    · exact totalDegree_embCyc_le Sum.inl a b c
    · exact totalDegree_embCyc_le Sum.inl a c b
  · split_ifs at h3 with hn3
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      obtain ⟨a, _, rfl | rfl | rfl⟩ := h3 <;>
        exact hdeg2 _ _ _ (hzv _ _ _) (totalDegree_embEx_le _ _ _) (totalDegree_embEx_le _ _ _)
    · cases h3
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
    obtain ⟨kf, hkf⟩ := h4
    split_ifs at hkf with hk4
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
        List.mem_pmap] at hkf
      obtain ⟨a, _, (rfl | rfl) | ⟨_, ⟨x, hx, rfl⟩, hxc⟩⟩ := hkf
      · exact hdeg2 _ _ _ (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
      · exact hdeg2 _ _ _ (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with rfl | rfl | rfl
        · exact hdeg2 _ _ _ (hzv _ _ _) (by rw [wAVar_eq_X]; exact totalDegree_X_le _)
            (totalDegree_embEx_le _ _ _)
        · exact hdeg2 _ _ _ (hzv _ _ _) (by rw [wAVar_eq_X]; exact totalDegree_X_le _)
            (totalDegree_embEx_le _ _ _)
        · exact hdeg2 _ _ _ (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
    · cases hkf
  · split_ifs at h5 with hn1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h5; exact (hzv _ _ _).trans (by omega)
    · cases h5

/-! ### 1. Degree Lower Bound `≥ 3` via No-Source Tournament `T_1` -/

private def evalT1Edge (i j : Fin n) : Bool :=
  if i.val < 3 ∧ j.val < 3 then decide ((j.val + 3 - i.val) % 3 = 1)
  else if i.val < 3 then true
  else if j.val < 3 then false
  else decide (i.val < j.val)

private theorem evalT1Edge_anti {i j : Fin n} (hij : i ≠ j) :
    evalT1Edge i j = ! evalT1Edge j i := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  unfold evalT1Edge
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp only [hi, hj, and_self, ↓reduceIte]
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases ‹i.val = 0 ∨ _› with h1 | h1 | h1 <;> rcases ‹j.val = 0 ∨ _› with h2 | h2 | h2 <;>
      simp [h1, h2] at hne ⊢
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, and_self, ↓reduceIte]
    by_cases hlt : i.val < j.val
    · simp [hlt, show ¬ j.val < i.val by omega]
    · simp [hlt, show j.val < i.val by omega]

private def evalT1Assign (n : ℕ) (R : Type*) [CommRing R] : ELOPVar n → R
  | Sum.inl l => Literal.toPolyAssignment R (fun e : OrderedPair n => evalT1Edge e.lo e.hi) l
  | Sum.inr z =>
      ∏ j ∈ (lopPrefixSet n z.sizeParam.val z.topVertex).erase z.vertex,
        if evalT1Edge z.vertex j then (1 : R) else 0

private theorem evalT1_embEx {i j : Fin n} (hij : i ≠ j) :
    MvPolynomial.eval (evalT1Assign n R) (embEx (R := R) Sum.inl i j) =
      if evalT1Edge i j then 1 else 0 := by
  rw [embEx_eq_X Sum.inl hij, eval_X, evalT1Assign]
  by_cases hlt : i < j
  · simp only [lopEdgeLit, hlt, ↓reduceDIte, Literal.toPolyAssignment_pos]
    cases evalT1Edge i j <;> simp
  · simp only [lopEdgeLit, hlt, ↓reduceDIte]
    rw [Literal.toPolyAssignment_neg_eq_one_sub, evalT1Edge_anti hij]
    dsimp only; cases evalT1Edge j i <;> simp

private theorem evalT1_isBool (v : ELOPVar n) :
    evalT1Assign n R v = 0 ∨ evalT1Assign n R v = 1 := by
  cases v with
  | inl l =>
    dsimp only [evalT1Assign]; rcases l with ⟨e, b⟩
    cases b <;> cases h : evalT1Edge e.lo e.hi <;> simp [Literal.toPolyAssignment, h]
  | inr z =>
    dsimp only [evalT1Assign]
    induction ((lopPrefixSet n z.sizeParam.val z.topVertex).erase z.vertex) using
      Finset.induction_on with
    | empty => right; simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      cases evalT1Edge z.vertex j
      · left; simp
      · simpa using ih

private theorem totalDegree_embCyc_inl_eq_three [Nontrivial R] {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) (Sum.inl : Literal (OrderedPair n) → ELOPVar n) a b c).totalDegree = 3 := by
  have hnd := lopCycClause_vars_nodup hab hbc hca
  have hfst : ∀ {x y : Fin n} (h : x ≠ y), (lopEdgeLit x y h).1 = (lopEdgeLit y x h.symm).1 :=
    fun h => by rw [← lopEdgeLit_negate h]; rfl
  simp only [lopCycClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  have h12 : lopEdgeLit a b hab ≠ lopEdgeLit b c hbc := fun h =>
    hnd.1.1 (((hfst hab).symm.trans (congrArg Prod.fst h)).trans (hfst hbc))
  have h13 : lopEdgeLit a b hab ≠ lopEdgeLit c a hca := fun h =>
    hnd.1.2 (((hfst hab).symm.trans (congrArg Prod.fst h)).trans (hfst hca))
  have h23 : lopEdgeLit b c hbc ≠ lopEdgeLit c a hca := fun h =>
    hnd.2 (((hfst hbc).symm.trans (congrArg Prod.fst h)).trans (hfst hca))
  have heq : embCyc (R := R) (Sum.inl : Literal (OrderedPair n) → ELOPVar n) a b c =
      ∏ w ∈ ({Sum.inl (lopEdgeLit a b hab), Sum.inl (lopEdgeLit b c hbc),
        Sum.inl (lopEdgeLit c a hca)} : Finset (ELOPVar n)), X w := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair (by simp [h23]),
      embCyc, embEx_eq_X _ hab, embEx_eq_X _ hbc, embEx_eq_X _ hca, mul_assoc]
  rw [heq, totalDegree_finsetProd_X_eq_card, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair (by simp [h23])]

/-- Helper: product-insertion cancellation for `evalT1Assign` on `U₁ = insert y U₂`. -/
private theorem evalT1_elop_insert_eq_zero {U₁ U₂ : Finset (Fin n)} {x y : Fin n}
    (hxy : x ≠ y) (hyU₂ : y ∉ U₂) (hU : U₁ = insert y U₂) :
    (∏ j ∈ U₁.erase x, if evalT1Edge x j then (1 : R) else 0) -
      (∏ j ∈ U₂.erase x, if evalT1Edge x j then (1 : R) else 0) *
        (if evalT1Edge x y then (1 : R) else 0) = 0 := by
  rw [hU, Finset.erase_insert_of_ne hxy.symm,
    Finset.prod_insert (fun h => hyU₂ (Finset.mem_of_mem_erase h)), mul_comm, sub_self]

/-- Helper: inductive `k ≥ 4` axioms of `elopAxioms n R` vanish under `evalT1Assign`. -/
private theorem evalT1_elop_inductive_eq_zero {p : MvPolynomial (ELOPVar n) R}
    (h4 : p ∈ (List.finRange (n + 1)).flatMap fun kf =>
      if hk : 4 ≤ kf.val then
        let k := kf.val; let u : Fin n := ⟨k - 2, by omega⟩
        let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
        ((List.finRange n).filter fun a => decide (k - 1 ≤ a.val)).flatMap fun a =>
          [zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a,
           zv a kf a - zv a km1 a * embEx Sum.inl a u] ++
          (((List.finRange n).filter fun x : Fin n => decide (x.val < k - 2)).pmap
            (fun x hx =>
              let wx := wAVar (R := R) x k hk (by omega) hx
              [zv x km1 u - wx * embEx Sum.inl x u,
               zv x km1 a - wx * embEx Sum.inl x a,
               zv x kf a - zv x km1 u * embEx Sum.inl x a])
            (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)).flatten
      else []) :
    MvPolynomial.eval (evalT1Assign n R) p = 0 := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
  obtain ⟨kf, hkf⟩ := h4
  split_ifs at hkf with hk4
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_pmap] at hkf
    let k := kf.val; let u : Fin n := ⟨k - 2, by omega⟩
    obtain ⟨a, hak, hcase⟩ := hkf
    have hua : u ≠ a := Fin.ne_of_val_ne (by dsimp only [u]; omega)
    have hUk : lopPrefixSet n k a = insert a (lopPrefixSet n (k - 1) u) := by
      ext i; simp only [lopPrefixSet, u, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]; omega
    have hUk' : lopPrefixSet n k a = insert u (lopPrefixSet n (k - 1) a) := by
      ext i; simp only [lopPrefixSet, u, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]; omega
    have ha_not : a ∉ lopPrefixSet n (k - 1) u := by
      simp only [lopPrefixSet, u, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    have hu_not : u ∉ lopPrefixSet n (k - 1) a := by
      simp only [lopPrefixSet, u, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rcases hcase with (rfl | rfl) | ⟨_, ⟨x, hx, rfl⟩, hxc⟩
    · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]; rw [evalT1_embEx hua]
      exact evalT1_elop_insert_eq_zero hua ha_not hUk
    · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]; rw [evalT1_embEx hua.symm]
      exact evalT1_elop_insert_eq_zero hua.symm hu_not hUk'
    · have hxlt : x.val < k - 2 := hx
      have hxu : x ≠ u := Fin.ne_of_val_ne (by dsimp only [u]; omega)
      have hxa : x ≠ a := Fin.ne_of_val_ne (by omega)
      let A := lopPrefixA n k
      obtain ⟨_, huA, haA, hWu, hWa, _, _⟩ :=
        lopPrefixSet_step_decomp hk4 (u := u) rfl hak
      have hwA_eval : MvPolynomial.eval (evalT1Assign n R)
          (wAVar (R := R) x k hk4 (by omega) hxlt) =
          ∏ j ∈ A.erase x, if evalT1Edge x j then (1 : R) else 0 := by
        unfold wAVar; split_ifs with h4'
        · rw [evalT1_embEx (Fin.ne_of_val_ne (by dsimp only; omega))]
          have heq : A.erase x = {⟨1 - x.val, by omega⟩} := by
            ext j; simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [heq, Finset.prod_singleton]
        · simp only [zv, eval_X, evalT1Assign]; congr 1; congr 1
          ext j; simp only [lopPrefixSet, A, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | rfl | rfl
      · rw [map_sub, map_mul, hwA_eval, evalT1_embEx hxu]; simp only [zv, eval_X, evalT1Assign]
        exact evalT1_elop_insert_eq_zero hxu huA hWu
      · rw [map_sub, map_mul, hwA_eval, evalT1_embEx hxa]; simp only [zv, eval_X, evalT1Assign]
        exact evalT1_elop_insert_eq_zero hxa haA hWa
      · rw [map_sub, map_mul, evalT1_embEx hxa]; simp only [zv, eval_X, evalT1Assign]
        exact evalT1_elop_insert_eq_zero hxa ha_not hUk
  · cases hkf

/-- **`E-LOP_n` degree lower bound (`3 ≤ d`):** for all `n ≥ 3` and every nontrivial commutative
ring `R`, every `PCR` refutation of `elopAxioms n R ++ boolAxioms (ELOPVar n) R` has degree at
least `3`. -/
theorem PC.elop_degree_ge_three
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 3 ≤ n)
    (h : PC.RefutableInDegree (elopAxioms n R ++ boolAxioms (ELOPVar n) R) d) :
    3 ≤ d := by
  by_contra hlt
  push Not at hlt
  refine PC.not_refutableInDegree_of_eval_zero (evalT1Assign n R) (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfE | hfB
  · simp only [elopAxioms, List.mem_append] at hfE
    rcases hfE with (((h1 | h2) | h3) | h4) | h5
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at h1
      obtain ⟨i, j, hij, rfl⟩ := h1
      simp only [embT, map_sub, map_add, map_one, evalT1_embEx hij.ne, evalT1_embEx hij.ne',
        evalT1Edge_anti hij.ne]
      cases evalT1Edge j i <;> simp
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h2
      obtain ⟨a, b, hab, c, hbc, rfl | rfl⟩ := h2
      · have := totalDegree_embCyc_inl_eq_three (R := R) hab.ne hbc.ne (hab.trans hbc).ne'; omega
      · have := totalDegree_embCyc_inl_eq_three (R := R) (hab.trans hbc).ne hbc.ne' hab.ne'; omega
    · simp only [hn, ↓reduceDIte, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h3
      obtain ⟨a, ha2, hcase⟩ := h3
      let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
      obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
      change z0 ≠ z1 at h01; change z0 ≠ a at h0a; change z1 ≠ a at h1a
      have hU3 : lopPrefixSet n 3 a = {z0, z1, a} := lopPrefixSet_three hn a
      rcases hcase with rfl | rfl | rfl
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h01, evalT1_embEx h0a, Finset.erase_insert (by simp [h01, h0a]),
          Finset.prod_pair h1a, sub_self]
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h01.symm, evalT1_embEx h1a, erase_triple_mid h01 h1a,
          Finset.prod_pair h0a, sub_self]
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h0a.symm, evalT1_embEx h1a.symm, erase_triple_last h0a h1a,
          Finset.prod_pair h01, sub_self]
    · exact evalT1_elop_inductive_eq_zero h4
    · simp only [show 1 ≤ n by omega, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at h5
      obtain ⟨i, hi⟩ := h5
      rw [← hi]; simp only [zv, eval_X, evalT1Assign]
      have hUn : lopPrefixSet n n ⟨n - 1, by omega⟩ = Finset.univ := by
        ext j; simp only [lopPrefixSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun _ => trivial, fun _ => by omega⟩
      rw [hUn]
      have hex : ∃ w : Fin n, w ∈ Finset.univ.erase i ∧ evalT1Edge i w = false := by
        by_cases h0 : i.val = 0
        · exact ⟨⟨2, by omega⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩, by simp [evalT1Edge, h0]⟩
        · by_cases h1 : i.val = 1
          · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩,
              by simp [evalT1Edge, h1]⟩
          · by_cases h2 : i.val = 2
            · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr
                ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩,
                by simp [evalT1Edge, h2]⟩
            · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
                ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩,
                by simp [evalT1Edge, show ¬ i.val < 3 by omega]⟩
      obtain ⟨w, hw, hwf⟩ := hex
      exact Finset.prod_eq_zero hw (by simp [hwf])
  · obtain ⟨v, rfl⟩ := mem_boolAxioms.mp hfB
    rcases evalT1_isBool (R := R) v with h0 | h1
    · simp [boolAxiom, h0]
    · simp [boolAxiom, h1]

/-! ### 2. Exact Degree `= 3`, Cubic Line Count `< 5 * n ^ 3`, & Size `≤ n ^ 4 + 30 * n ^ 3` -/

private noncomputable def Lpoly (k : Fin (n + 1)) (a : Fin n) : MvPolynomial (ELOPVar n) R :=
  1 - ∑ i ∈ lopPrefixSet n k.val a, zv i k a

private theorem card_support_Lpoly_le {k : Fin (n + 1)} {a : Fin n} (hk : 1 ≤ k.val)
    (ha : k.val - 1 ≤ a.val) :
    (Lpoly (R := R) k a).support.card ≤ k.val + 1 := by
  dsimp only [Lpoly]
  have h1 := card_support_sub_le (1 : MvPolynomial _ R) (∑ i ∈ lopPrefixSet n k.val a, zv i k a)
  have h2 := card_support_one_le_one (W := ELOPVar n) (R := R)
  have h3 : (∑ i ∈ lopPrefixSet n k.val a, zv (R := R) i k a).support.card ≤ k.val := by
    calc (∑ i ∈ lopPrefixSet n k.val a, zv (R := R) i k a).support.card
        ≤ ∑ i ∈ lopPrefixSet n k.val a, (zv (R := R) i k a).support.card :=
          card_support_finsetSum_le _ _
      _ ≤ ∑ _ ∈ lopPrefixSet n k.val a, 1 := Finset.sum_le_sum fun _ _ => card_support_X_le_one _
      _ = (lopPrefixSet n k.val a).card := by simp
      _ = k.val := card_lopPrefixSet hk ha
  omega

private theorem totalDegree_Lpoly_le (k : Fin (n + 1)) (a : Fin n) :
    (Lpoly (R := R) k a).totalDegree ≤ 1 := by
  dsimp only [Lpoly]
  have := totalDegree_sub (1 : MvPolynomial _ R) (∑ i ∈ lopPrefixSet n k.val a, zv i k a)
  have : (1 : MvPolynomial (ELOPVar n) R).totalDegree = 0 := totalDegree_one
  have : (∑ i ∈ lopPrefixSet n k.val a, zv (R := R) i k a).totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => totalDegree_X_le _)
  omega

private theorem embT_inl_mem_elop {i j : Fin n} (hij : i ≠ j) :
    embT (R := R) Sum.inl i j ∈ elopAxioms n R := by
  have hlt_mem : ∀ {p q : Fin n}, p < q → embT (R := R) Sum.inl p q ∈ elopAxioms n R := by
    intro p q hpq
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, q, hpq, rfl⟩)))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_mem hlt
  · rw [embT_comm]; exact hlt_mem hlt

private theorem embCyc_inl_mem_elop {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) Sum.inl a b c ∈ elopAxioms n R :=
  embCyc_mem_of_ord Sum.inl (fun hpq hqr => by
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inl rfl⟩))),
           Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inr rfl⟩)))⟩) hab hbc hca

private theorem card_support_elopAx2_le (p₁ p₂ p₃ : ELOPVar n) :
    (X p₁ - X p₂ * X p₃ : MvPolynomial (ELOPVar n) R).support.card ≤ 2 := by
  have := card_support_sub_le (X p₁ : MvPolynomial (ELOPVar n) R) (X p₂ * X p₃)
  have := card_support_X_le_one (R := R) p₁
  have := (card_support_X_mul_le (R := R) p₂ (X p₃)).trans (card_support_X_le_one p₃)
  omega

private noncomputable def stateL (kf km1 : Fin (n + 1)) (u v : Fin n)
    (done rem : List (Fin n)) : MvPolynomial (ELOPVar n) R :=
  1 - zv u kf v - zv v kf v - (done.map fun x => zv x kf v).sum -
    (rem.map fun x => embEx Sum.inl u v * zv x km1 u + embEx Sum.inl v u * zv x km1 v).sum

private theorem card_support_embEx_mul_zv_add_le {u v x : Fin n} (huv : u ≠ v)
    (km1 : Fin (n + 1)) :
    (embEx (R := R) Sum.inl u v * zv x km1 u +
      embEx Sum.inl v u * zv x km1 v).support.card ≤ 2 := by
  have h1 : ∀ (p q a' : Fin n), p ≠ q →
      (embEx (R := R) Sum.inl p q * zv x km1 a').support.card ≤ 1 := fun p q a' hpq => by
    rw [embEx_eq_X Sum.inl hpq]; exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  exact (card_support_add_le _ _).trans (Nat.add_le_add (h1 u v u huv) (h1 v u v huv.symm))

private theorem elop_ind_axioms_mem {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    (zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a ∈ elopAxioms n R) ∧
    (zv (R := R) a kf a - zv a km1 a * embEx Sum.inl a u ∈ elopAxioms n R) ∧
    (∀ (x : Fin n) (hx : x.val < k - 2),
      (zv (R := R) x km1 u - wAVar x k hk4 hkn hx * embEx Sum.inl x u ∈ elopAxioms n R) ∧
      (zv (R := R) x km1 a - wAVar x k hk4 hkn hx * embEx Sum.inl x a ∈ elopAxioms n R) ∧
      (zv (R := R) x kf a - zv x km1 u * embEx Sum.inl x a ∈ elopAxioms n R)) := by
  intro kf km1 u
  have hmemA : ∀ p, (p = zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a ∨
      p = zv a kf a - zv a km1 a * embEx Sum.inl a u ∨
      ∃ x : Fin n, ∃ hx : x.val < k - 2, p ∈
        [zv x km1 u - wAVar x k hk4 hkn hx * embEx Sum.inl x u,
         zv x km1 a - wAVar x k hk4 hkn hx * embEx Sum.inl x a,
         zv x kf a - zv x km1 u * embEx Sum.inl x a]) → p ∈ elopAxioms n R := by
    intro p hp
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    refine Or.inl (Or.inr ⟨kf, ?_⟩)
    simp only [show 4 ≤ kf.val from hk4, ↓reduceDIte, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatten, List.mem_pmap]
    rcases hp with rfl | rfl | ⟨x, hx, hxq⟩
    · exact ⟨a, ha, Or.inl (Or.inl rfl)⟩
    · exact ⟨a, ha, Or.inl (Or.inr rfl)⟩
    · exact ⟨a, ha, Or.inr ⟨_, ⟨x, hx, rfl⟩, hxq⟩⟩
  refine ⟨hmemA _ (Or.inl rfl), hmemA _ (Or.inr (Or.inl rfl)), fun x hx =>
    ⟨hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩)),
     hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩)),
     hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩))⟩⟩

/-- Helper: 9-line setup deriving `stateL kf km1 u a [] A.toList` in `extend_Lpoly_step`. -/
private theorem extend_Lpoly_setup {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)} (hls : PC.IsProof (elopAxioms n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls)
    (hLu : Lpoly (R := R) ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ ∈ ls)
    (hLv : Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 2
    ∃ ls₁, ls ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
      stateL (R := R) kf km1 u a [] A.toList ∈ ls₁ ∧
      ls₁.length = ls.length + 9 ∧
      PC.size ls₁ ≤ PC.size ls + (9 * k + 25) ∧
      PC.degree ls₁ ≤ max (PC.degree ls) 3 := by
  intro kf km1 u A
  obtain ⟨huv, huA, hvA, hWu, hWv, _, _⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  obtain ⟨hax_u_mem, hax_v_mem, _⟩ := elop_ind_axioms_mem (R := R) hk4 hkn ha
  let l0 : MvPolynomial (ELOPVar n) R := -embT (R := R) Sum.inl u a
  let l1 := embEx (R := R) Sum.inl u a * Lpoly km1 u; let l2 := l0 + l1
  let l3 := embEx (R := R) Sum.inl a u * Lpoly km1 a; let l4 := l2 + l3
  let axu := zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a; let l5 := l4 - axu
  let axv := zv (R := R) a kf a - zv a km1 a * embEx Sum.inl a u; let l6 := l5 - axv
  have p0 : PC.IsProof (elopAxioms n R) (l0 :: ls) := isProof_neg_cons hls (ht u a huv)
  have p2 : PC.IsProof (elopAxioms n R) (l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons
      (by dsimp only [l1]; rw [embEx_eq_X Sum.inl huv]
          exact p0.mulVar _ (List.mem_cons_of_mem _ hLu)) (by simp) (by simp)
  have p4 : PC.IsProof (elopAxioms n R) (l4 :: l3 :: l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons
      (by dsimp only [l3]; rw [embEx_eq_X Sum.inl huv.symm]
          exact p2.mulVar _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hLv)))) (by simp) (by simp)
  have p6 : PC.IsProof (elopAxioms n R)
      (l6 :: axv :: l5 :: axu :: l4 :: l3 :: l2 :: l1 :: l0 :: ls) :=
    isProof_sub_cons
      ((isProof_sub_cons (p4.mem hax_u_mem) (by simp) (by simp [axu, u, kf, km1])).mem hax_v_mem)
      (by simp) (by simp [axv, u, kf, km1])
  have hl_cd : ∀ {p q a' : Fin n} (hpq : p ≠ q), km1.val - 1 ≤ a'.val →
      (embEx (R := R) Sum.inl p q * Lpoly km1 a').support.card ≤ k ∧
      (embEx (R := R) Sum.inl p q * Lpoly km1 a').totalDegree ≤ 3 := fun {p q a'} hpq ha' => by
    rw [embEx_eq_X Sum.inl hpq]
    exact ⟨(card_support_X_mul_le _ _).trans
        ((card_support_Lpoly_le (by dsimp only [km1]; omega) ha').trans
          (by dsimp only [km1]; omega)),
      (totalDegree_X_mul_le _ _).trans (by have := totalDegree_Lpoly_le (R := R) km1 a'; omega)⟩
  obtain ⟨cl1, dl1⟩ : l1.support.card ≤ k ∧ l1.totalDegree ≤ 3 :=
    hl_cd (a' := u) huv (by dsimp only [km1, u]; omega)
  obtain ⟨cl3, dl3⟩ : l3.support.card ≤ k ∧ l3.totalDegree ≤ 3 :=
    hl_cd (a' := a) huv.symm (by dsimp only [km1]; omega)
  have cl0 : l0.support.card ≤ 3 := by
    dsimp only [l0]; rw [support_neg]; exact card_support_embT_le Sum.inl u a
  have cl2 : l2.support.card ≤ k + 3 := (card_support_add_le l0 l1).trans (by omega)
  have cl4 : l4.support.card ≤ 2 * k + 3 := (card_support_add_le l2 l3).trans (by omega)
  have caxu : axu.support.card ≤ 2 := by
    dsimp only [axu, zv]; rw [embEx_eq_X Sum.inl huv]; exact card_support_elopAx2_le _ _ _
  have cl5 : l5.support.card ≤ 2 * k + 5 := (card_support_sub_le l4 axu).trans (by omega)
  have caxv : axv.support.card ≤ 2 := by
    dsimp only [axv, zv]; rw [embEx_eq_X Sum.inl huv.symm]; exact card_support_elopAx2_le _ _ _
  have cl6 : l6.support.card ≤ 2 * k + 7 := (card_support_sub_le l5 axv).trans (by omega)
  have dl0 : l0.totalDegree ≤ 3 := by
    dsimp only [l0]; rw [totalDegree_neg]; exact (totalDegree_embT_le Sum.inl u a).trans (by omega)
  have dl2 : l2.totalDegree ≤ 3 := (totalDegree_add l0 l1).trans (by omega)
  have dl4 : l4.totalDegree ≤ 3 := (totalDegree_add l2 l3).trans (by omega)
  have daxu : axu.totalDegree ≤ 3 := totalDegree_le_three_of_mem_elopAxioms hax_u_mem
  have dl5 : l5.totalDegree ≤ 3 := (totalDegree_sub l4 axu).trans (by omega)
  have daxv : axv.totalDegree ≤ 3 := totalDegree_le_three_of_mem_elopAxioms hax_v_mem
  have dl6 : l6.totalDegree ≤ 3 := (totalDegree_sub l5 axv).trans (by omega)
  have hl6_eq : l6 = stateL kf km1 u a [] A.toList := by
    dsimp only [l6, l5, l4, l2, l0, l1, l3, axu, axv, Lpoly, embT, stateL]
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset]
    rw [show lopPrefixSet n km1.val u = insert u A from hWu,
      show lopPrefixSet n km1.val a = insert a A from hWv,
      Finset.sum_insert huA, Finset.sum_insert hvA]
    simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring
  refine ⟨l6 :: axv :: l5 :: axu :: l4 :: l3 :: l2 :: l1 :: l0 :: ls,
    fun y hy => by simp [hy], p6, hl6_eq ▸ List.mem_cons_self, by simp,
    by simp only [PC.size_cons]; linarith, ?_⟩
  have h3 : 3 ≤ max (PC.degree ls) 3 := le_max_right _ _
  exact pc_degree_cons_le (dl6.trans h3) (pc_degree_cons_le (daxv.trans h3)
    (pc_degree_cons_le (dl5.trans h3) (pc_degree_cons_le (daxu.trans h3)
    (pc_degree_cons_le (dl4.trans h3) (pc_degree_cons_le (dl3.trans h3)
    (pc_degree_cons_le (dl2.trans h3) (pc_degree_cons_le (dl1.trans h3)
    (pc_degree_cons_le (dl0.trans h3) (le_max_left _ _)))))))))

/-- Helper: 11-line derivation of the single-element correction `t4` from `embQ Sum.inl x u a`. -/
private theorem extend_Lpoly_peel_t4 {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a x : Fin n} (ha : k - 1 ≤ a.val) (hxlt : x.val < k - 2)
    {ls₁ : List (MvPolynomial (ELOPVar n) R)} (hpf₁ : PC.IsProof (elopAxioms n R) ls₁)
    (hQm₁ : embQ (R := R) Sum.inl x ⟨k - 2, by omega⟩ a ∈ ls₁) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let t4 : MvPolynomial (ELOPVar n) R :=
      embEx Sum.inl u a * zv x km1 u + embEx Sum.inl a u * zv x km1 a - zv x kf a
    ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (elopAxioms n R) ls₂ ∧ t4 ∈ ls₂ ∧
      ls₂.length = ls₁.length + 11 ∧ PC.size ls₂ ≤ PC.size ls₁ + 40 ∧
      PC.degree ls₂ ≤ max (PC.degree ls₁) 3 := by
  intro kf km1 u t4_goal
  have huv : u ≠ a := Fin.ne_of_val_ne (by dsimp only [u]; omega)
  have hxu : x ≠ u := Fin.ne_of_val_ne (by dsimp only [u]; omega)
  have hxv : x ≠ a := Fin.ne_of_val_ne (by omega)
  obtain ⟨_, _, hax_x⟩ := elop_ind_axioms_mem (R := R) hk4 hkn ha
  obtain ⟨hmem_wu, hmem_wv, hmem_uk⟩ := hax_x x hxlt
  let wx := wAVar (R := R) x k hk4 hkn hxlt
  let t0 := wx * embQ (R := R) Sum.inl x u a
  let ax_wu := zv (R := R) x km1 u - wx * embEx Sum.inl x u
  let ax_wv := zv (R := R) x km1 a - wx * embEx Sum.inl x a
  let ax_uk := zv (R := R) x kf a - zv x km1 u * embEx Sum.inl x a
  let m_wu := embEx (R := R) Sum.inl u a * ax_wu; let t1 := t0 + m_wu
  let m_wv := embEx (R := R) Sum.inl a u * ax_wv; let t2 := t1 + m_wv
  let m_xv := embEx (R := R) Sum.inl x a * ax_wu; let t3 := t2 - m_xv
  let t4 := t3 - ax_uk
  have ht4_eq : t4 = t4_goal := by
    simp only [t4, t4_goal, t3, t2, t1, t0, m_wu, m_wv, m_xv, ax_wu, ax_wv, ax_uk, embQ]; ring
  have pt0 : PC.IsProof (elopAxioms n R) (t0 :: ls₁) := by
    dsimp only [t0, wx]; rw [wAVar_eq_X]; exact hpf₁.mulVar _ hQm₁
  have pawu : PC.IsProof (elopAxioms n R) (ax_wu :: t0 :: ls₁) := pt0.mem hmem_wu
  have pmwu : PC.IsProof (elopAxioms n R) (m_wu :: ax_wu :: t0 :: ls₁) := by
    dsimp only [m_wu]; rw [embEx_eq_X Sum.inl huv]; exact pawu.mulVar _ List.mem_cons_self
  have pt1 : PC.IsProof (elopAxioms n R) (t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    isProof_add_cons pmwu (by simp) (by simp)
  have pawv : PC.IsProof (elopAxioms n R) (ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    pt1.mem hmem_wv
  have pmwv : PC.IsProof (elopAxioms n R)
      (m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) := by
    dsimp only [m_wv]; rw [embEx_eq_X Sum.inl huv.symm]; exact pawv.mulVar _ List.mem_cons_self
  have pt2 : PC.IsProof (elopAxioms n R)
      (t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    isProof_add_cons pmwv (by simp) (by simp)
  have pmxv : PC.IsProof (elopAxioms n R)
      (m_xv :: t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) := by
    dsimp only [m_xv]; rw [embEx_eq_X Sum.inl hxv]; exact pt2.mulVar _ (by simp)
  have pt3 : PC.IsProof (elopAxioms n R)
      (t3 :: m_xv :: t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    isProof_sub_cons pmxv (by simp) (by simp)
  have pauk : PC.IsProof (elopAxioms n R)
      (ax_uk :: t3 :: m_xv :: t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    pt3.mem hmem_uk
  have pt4 : PC.IsProof (elopAxioms n R)
      (t4 :: ax_uk :: t3 :: m_xv :: t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁) :=
    isProof_sub_cons pauk (by simp) (by simp)
  have ct0 : t0.support.card ≤ 3 := by
    dsimp only [t0, wx]; rw [wAVar_eq_X]
    exact (card_support_X_mul_le _ _).trans (card_support_embQ_le Sum.inl hxu hxv huv)
  have hax2 : ∀ (p₁ p₂ p₃ : ELOPVar n),
      (X p₁ - X p₂ * X p₃ : MvPolynomial (ELOPVar n) R).support.card ≤ 2 ∧
      (X p₁ - X p₂ * X p₃ : MvPolynomial (ELOPVar n) R).totalDegree ≤ 2 := fun p₁ p₂ p₃ => by
    refine ⟨card_support_elopAx2_le _ _ _, ?_⟩
    have := totalDegree_sub (X p₁ : MvPolynomial (ELOPVar n) R) (X p₂ * X p₃)
    have := totalDegree_mul (X p₂ : MvPolynomial (ELOPVar n) R) (X p₃)
    have := totalDegree_X_le (R := R) p₁; have := totalDegree_X_le (R := R) p₂
    have := totalDegree_X_le (R := R) p₃; omega
  have ⟨cawu, dawu⟩ : ax_wu.support.card ≤ 2 ∧ ax_wu.totalDegree ≤ 2 := by
    dsimp only [ax_wu, zv, wx]; rw [wAVar_eq_X, embEx_eq_X Sum.inl hxu]; exact hax2 _ _ _
  have ⟨cawv, dawv⟩ : ax_wv.support.card ≤ 2 ∧ ax_wv.totalDegree ≤ 2 := by
    dsimp only [ax_wv, zv, wx]; rw [wAVar_eq_X, embEx_eq_X Sum.inl hxv]; exact hax2 _ _ _
  have ⟨cauk, dauk⟩ : ax_uk.support.card ≤ 2 ∧ ax_uk.totalDegree ≤ 2 := by
    dsimp only [ax_uk, zv]; rw [embEx_eq_X Sum.inl hxv]; exact hax2 _ _ _
  have hmul_cd : ∀ {p q : Fin n} {g : MvPolynomial (ELOPVar n) R}, p ≠ q →
      g.support.card ≤ 2 → g.totalDegree ≤ 2 →
      (embEx (R := R) Sum.inl p q * g).support.card ≤ 2 ∧
      (embEx (R := R) Sum.inl p q * g).totalDegree ≤ 3 := fun hpq hc hd => by
    rw [embEx_eq_X Sum.inl hpq]
    exact ⟨(card_support_X_mul_le _ _).trans hc, (totalDegree_X_mul_le _ _).trans (by omega)⟩
  obtain ⟨cmwu, dmwu⟩ : m_wu.support.card ≤ 2 ∧ m_wu.totalDegree ≤ 3 := hmul_cd huv cawu dawu
  obtain ⟨cmwv, dmwv⟩ : m_wv.support.card ≤ 2 ∧ m_wv.totalDegree ≤ 3 := hmul_cd huv.symm cawv dawv
  obtain ⟨cmxv, dmxv⟩ : m_xv.support.card ≤ 2 ∧ m_xv.totalDegree ≤ 3 := hmul_cd hxv cawu dawu
  have ct1 : t1.support.card ≤ 5 := (card_support_add_le t0 m_wu).trans (by omega)
  have ct2 : t2.support.card ≤ 7 := (card_support_add_le t1 m_wv).trans (by omega)
  have ct3 : t3.support.card ≤ 9 := (card_support_sub_le t2 m_xv).trans (by omega)
  have ct4 : t4.support.card ≤ 3 := by
    rw [ht4_eq]; dsimp only [t4_goal]
    exact (card_support_sub_le _ _).trans (Nat.add_le_add
      (card_support_embEx_mul_zv_add_le (R := R) (x := x) huv km1)
      (card_support_X_le_one (R := R) (Sum.inr ⟨x, kf, a⟩ : ELOPVar n)))
  have dt0 : t0.totalDegree ≤ 3 := by
    dsimp only [t0, wx]; rw [wAVar_eq_X]
    exact (totalDegree_X_mul_le _ _).trans (by
      have := totalDegree_embQ_le (R := R)
        (Sum.inl : Literal (OrderedPair n) → ELOPVar n) x u a; omega)
  have dt1 : t1.totalDegree ≤ 3 := (totalDegree_add t0 m_wu).trans (by omega)
  have dt2 : t2.totalDegree ≤ 3 := (totalDegree_add t1 m_wv).trans (by omega)
  have dt3 : t3.totalDegree ≤ 3 := (totalDegree_sub t2 m_xv).trans (by omega)
  have dt4 : t4.totalDegree ≤ 3 := (totalDegree_sub t3 ax_uk).trans (by omega)
  refine ⟨t4 :: ax_uk :: t3 :: m_xv :: t2 :: m_wv :: ax_wv :: t1 :: m_wu :: ax_wu :: t0 :: ls₁,
    fun y hy => by simp [hy], pt4, ht4_eq ▸ List.mem_cons_self, by simp,
    by simp only [PC.size_cons]; linarith, ?_⟩
  have h3 : 3 ≤ max (PC.degree ls₁) 3 := le_max_right _ _
  exact pc_degree_cons_le (dt4.trans h3) (pc_degree_cons_le (dauk.trans (by omega))
    (pc_degree_cons_le (dt3.trans h3) (pc_degree_cons_le (dmxv.trans h3)
    (pc_degree_cons_le (dt2.trans h3) (pc_degree_cons_le (dmwv.trans h3)
    (pc_degree_cons_le (dawv.trans (by omega)) (pc_degree_cons_le (dt1.trans h3)
    (pc_degree_cons_le (dmwu.trans h3) (pc_degree_cons_le (dawu.trans (by omega))
    (pc_degree_cons_le (dt0.trans h3) (le_max_left _ _)))))))))))

/-- Helper: peeling loop over `A` in `extend_Lpoly_step` (`24` lines per element). -/
private theorem extend_Lpoly_peel {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)}
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 2
    ∀ (rem done : List (Fin n)) (ls₀ : List (MvPolynomial (ELOPVar n) R)),
      (∀ x ∈ rem, x ∈ A) → (∀ x ∈ done, x ∈ A) → rem.length + done.length = k - 2 →
      ls ⊆ ls₀ → PC.IsProof (elopAxioms n R) ls₀ → stateL kf km1 u a done rem ∈ ls₀ →
      ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
        stateL kf km1 u a (rem.reverse ++ done) [] ∈ ls' ∧
        ls'.length = ls₀.length + 24 * rem.length ∧
        PC.size ls' ≤ PC.size ls₀ + rem.length * (2 * k + 79) ∧
        PC.degree ls' ≤ max (PC.degree ls₀) 3 := by
  intro kf km1 u A
  have huv : u ≠ a := Fin.ne_of_val_ne (by dsimp only [u]; omega)
  have huA : u ∉ A := by simp [A, u]
  have hvA : a ∉ A := by simp [A]; omega
  intro rem; induction rem with
  | nil =>
    intro done ls₀ _ _ _ _ hpf₀ hm₀
    exact ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp, by omega⟩
  | cons x rem ih =>
    intro done ls₀ hrem hdone hlen hsub₀ hpf₀ hm₀
    have hxA : x ∈ A := hrem x List.mem_cons_self
    have hxlt : x.val < k - 2 := (Finset.mem_filter.mp hxA).2
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, hlen₁, hs₁, hd₁⟩ := extend_embQ hpf₀ Sum.inl hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_inl_mem_elop hxu huv hxv.symm) (embCyc_inl_mem_elop hxv huv.symm hxu.symm)
    obtain ⟨ls₂, hsub₂, hpf₂, ht4_m, hlen₂, hs₂, hd₂⟩ :=
      extend_Lpoly_peel_t4 hk4 hkn ha hxlt hpf₁ hQm₁
    let nxt := stateL (R := R) kf km1 u a (x :: done) rem
    have hnxt_eq : nxt = stateL kf km1 u a done (x :: rem) +
        (embEx Sum.inl u a * zv x km1 u + embEx Sum.inl a u * zv x km1 a - zv x kf a) := by
      dsimp only [nxt, stateL]; simp only [List.map_cons, List.sum_cons]; ring
    have pnxt : PC.IsProof (elopAxioms n R) (nxt :: ls₂) := by
      rw [hnxt_eq]; exact isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) ht4_m
    have cnxt : nxt.support.card ≤ 2 * k := by
      have h4 := card_support_sub4_le (1 : MvPolynomial _ R) (zv u kf a) (zv a kf a)
        ((x :: done).map fun y => zv y kf a).sum
        (rem.map fun y => embEx Sum.inl u a * zv y km1 u + embEx Sum.inl a u * zv y km1 a).sum
      have := card_support_one_le_one (W := ELOPVar n) (R := R)
      have : (zv (R := R) u kf a).support.card ≤ 1 := card_support_X_le_one _
      have : (zv (R := R) a kf a).support.card ≤ 1 := card_support_X_le_one _
      have hcd : (((x :: done).map fun y => zv (R := R) y kf a).sum).support.card ≤
          (x :: done).length := by
        simpa only [one_mul] using card_support_listMap_sum_le
          (fun y => zv (R := R) y kf a) 1 (x :: done) fun _ _ => card_support_X_le_one _
      have hcr : ((rem.map fun y => embEx (R := R) Sum.inl u a * zv y km1 u +
          embEx Sum.inl a u * zv y km1 a).sum).support.card ≤ 2 * rem.length :=
        card_support_listMap_sum_le _ 2 rem fun _ _ =>
          card_support_embEx_mul_zv_add_le huv km1
      dsimp only [nxt, stateL]; simp only [List.length_cons] at hlen hcd
      exact h4.trans (by omega)
    have dnxt : nxt.totalDegree ≤ 3 :=
      totalDegree_sub4_le _ _ _ _ _ 3 (by rw [totalDegree_one]; omega)
        ((totalDegree_X_le (R := R) (Sum.inr ⟨u, kf, a⟩ : ELOPVar n)).trans (by omega))
        ((totalDegree_X_le (R := R) (Sum.inr ⟨a, kf, a⟩ : ELOPVar n)).trans (by omega))
        ((totalDegree_listMap_sum_le (fun y => zv (R := R) y kf a) 1 (x :: done)
          fun _ _ => totalDegree_X_le _).trans (by omega))
        ((totalDegree_listMap_sum_le _ 2 rem fun y _ => by
          have : (embEx (R := R) Sum.inl u a * zv y km1 u).totalDegree ≤ 2 :=
            totalDegree_embEx_mul_le Sum.inl huv (totalDegree_X_le _)
          have : (embEx (R := R) Sum.inl a u * zv y km1 a).totalDegree ≤ 2 :=
            totalDegree_embEx_mul_le Sum.inl huv.symm (totalDegree_X_le _)
          exact (totalDegree_add _ _).trans (by omega)).trans (by omega))
    obtain ⟨hrem', hdone', hlen', hsub'⟩ := lopPeel_cons_hyps hrem hdone hlen hsub₀ hsub₁ hsub₂
    obtain ⟨ls_f, hsub_f, hpf_f, hm_f, hlen_f, hs_f, hd_f⟩ :=
      ih (x :: done) (nxt :: ls₂) hrem' hdone' hlen' hsub' pnxt List.mem_cons_self
    have hrev : (x :: rem).reverse ++ done = rem.reverse ++ (x :: done) := by simp
    refine ⟨ls_f, List.Subset.trans hsub₁ (List.Subset.trans hsub₂
      (List.Subset.trans (List.subset_cons_self _ _) hsub_f)), hpf_f, hrev ▸ hm_f, ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen_f ⊢; omega
    · simp only [PC.size_cons, List.length_cons, Nat.add_mul, one_mul] at hs_f ⊢; linarith
    · rw [PC.degree_cons] at hd_f; omega

/-- Inductive degree-3 step for `E-LOP_n`: derives `Lpoly ⟨k, _⟩ a` in degree `≤ 3`,
`9 + 24 * (k - 2)` lines, and size `≤ (9 * k + 25) + (k - 2) * (2 * k + 79)`. -/
private theorem extend_Lpoly_step {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)} (hls : PC.IsProof (elopAxioms n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls)
    (hLu : Lpoly (R := R) ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ ∈ ls)
    (hLv : Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
      Lpoly (R := R) ⟨k, by omega⟩ a ∈ ls' ∧
      ls'.length = ls.length + 9 + 24 * (k - 2) ∧
      PC.size ls' ≤ PC.size ls + (9 * k + 25) + (k - 2) * (2 * k + 79) ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
  let u : Fin n := ⟨k - 2, by omega⟩
  let A := lopPrefixA n k
  obtain ⟨huv, huA, hvA, _, _, hU, hA_card⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  obtain ⟨ls_setup, hsub_s, hpf_s, hm_s, hlen_s, hs_s, hd_s⟩ :=
    extend_Lpoly_setup hk4 hkn ha hls ht hLu hLv
  obtain ⟨ls_end, hsub_end, hpf_end, hm_end, hlen_end, hs_end, hd_end⟩ :=
    extend_Lpoly_peel hk4 hkn ha ht A.toList [] ls_setup (fun x hx => A.mem_toList.mp hx)
      (fun _ h => by cases h)
      (by simp only [List.length_nil, Nat.add_zero, Finset.length_toList]; exact hA_card)
      hsub_s hpf_s hm_s
  have hfin_eq : stateL (R := R) kf km1 u a (A.toList.reverse ++ []) [] = Lpoly kf a := by
    dsimp only [stateL, Lpoly]; simp only [List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ (List.nodup_reverse.mpr A.nodup_toList)]
    have hto : A.toList.reverse.toFinset = A := by ext i; simp
    rw [hto, show lopPrefixSet n kf.val a = insert a (insert u A) from hU,
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨huv.symm, hvA⟩),
      Finset.sum_insert huA]; ring
  rw [Finset.length_toList, hA_card] at hlen_end hs_end
  exact ⟨ls_end, List.Subset.trans hsub_s hsub_end, hpf_end, hfin_eq ▸ hm_end,
    by omega, by linarith, by omega⟩

/-- Helper: single base `k = 3` derivation of `Lpoly ⟨3, _⟩ a` in `24` lines and size `≤ 110`. -/
private theorem elop_step1_base_one (hn : 3 ≤ n) {a : Fin n} (ha2 : 2 ≤ a.val)
    {ls_a : List (MvPolynomial (ELOPVar n) R)} (hpf_a : PC.IsProof (elopAxioms n R) ls_a)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls_a) (hd_a : PC.degree ls_a ≤ 3) :
    ∃ ls_b, ls_a ⊆ ls_b ∧ PC.IsProof (elopAxioms n R) ls_b ∧
      Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls_b ∧
      ls_b.length ≤ ls_a.length + 25 ∧ PC.size ls_b ≤ PC.size ls_a + 110 ∧
      PC.degree ls_b ≤ 3 := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  let k3 : Fin (n + 1) := ⟨3, by omega⟩
  obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
  change z0 ≠ z1 at h01; change z0 ≠ a at h0a; change z1 ≠ a at h1a
  obtain ⟨ls_b, hsub_b, hpf_b, hS3_m, hlen_b, hs_b, hd_b⟩ := extend_embS3 hpf_a Sum.inl
    h01 h0a h1a (ht z0 z1 h01) (ht z0 a h0a) (ht z1 a h1a)
    (embCyc_inl_mem_elop h01 h1a h0a.symm) (embCyc_inl_mem_elop h0a h1a.symm h01.symm)
  let ax0 := zv (R := R) z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a
  let ax1 := zv (R := R) z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a
  let axa := zv (R := R) a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1
  have hmem : ∀ q ∈ [ax0, ax1, axa], q ∈ elopAxioms n R := fun q hq => by
    simp only [elopAxioms, List.mem_append]; refine Or.inl (Or.inl (Or.inr ?_))
    simp only [hn, ↓reduceDIte, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨a, ha2, hq⟩
  have hm0 : ax0 ∈ elopAxioms n R := hmem _ (by simp)
  have hm1 : ax1 ∈ elopAxioms n R := hmem _ (by simp)
  have hma : axa ∈ elopAxioms n R := hmem _ (by simp)
  let r1 := embS3 (R := R) Sum.inl z0 z1 a - ax0; let r2 := r1 - ax1; let r3 := r2 - axa
  have hr3_eq : r3 = Lpoly (R := R) k3 a := by
    dsimp only [Lpoly]
    rw [show lopPrefixSet n k3.val a = {z0, z1, a} from lopPrefixSet_three hn a,
      Finset.sum_insert (by simp [h01, h0a]), Finset.sum_pair h1a]
    simp only [r3, r2, r1, ax0, ax1, axa, embS3]; ring
  have p1 : PC.IsProof (elopAxioms n R) (r1 :: ax0 :: ls_b) :=
    isProof_sub_cons (hpf_b.mem hm0) (List.mem_cons_of_mem _ hS3_m) List.mem_cons_self
  have p2 : PC.IsProof (elopAxioms n R) (r2 :: ax1 :: r1 :: ax0 :: ls_b) :=
    isProof_sub_cons (p1.mem hm1) (by simp) List.mem_cons_self
  have p3 : PC.IsProof (elopAxioms n R) (r3 :: axa :: r2 :: ax1 :: r1 :: ax0 :: ls_b) :=
    isProof_sub_cons (p2.mem hma) (by simp) List.mem_cons_self
  have cax0 : ax0.support.card ≤ 2 := by
    dsimp only [ax0, zv]; rw [embEx_eq_X Sum.inl h01, embEx_eq_X Sum.inl h0a]
    exact card_support_elopAx2_le _ _ _
  have cax1 : ax1.support.card ≤ 2 := by
    dsimp only [ax1, zv]; rw [embEx_eq_X Sum.inl h01.symm, embEx_eq_X Sum.inl h1a]
    exact card_support_elopAx2_le _ _ _
  have caxa : axa.support.card ≤ 2 := by
    dsimp only [axa, zv]; rw [embEx_eq_X Sum.inl h0a.symm, embEx_eq_X Sum.inl h1a.symm]
    exact card_support_elopAx2_le _ _ _
  have cr3 : r3.support.card ≤ 4 := hr3_eq ▸ card_support_Lpoly_le (by dsimp only [k3]; omega)
    (by dsimp only [k3]; omega)
  have cr2 : r2.support.card ≤ 6 := by
    rw [show r2 = r3 + axa by simp only [r3]; ring]; have := card_support_add_le r3 axa; omega
  have cr1 : r1.support.card ≤ 8 := by
    rw [show r1 = r2 + ax1 by simp only [r2]; ring]; have := card_support_add_le r2 ax1; omega
  have dS3 : (embS3 (R := R) Sum.inl z0 z1 a).totalDegree ≤ 3 :=
    (PC.degree_le_iff.mp hd_b _ hS3_m).trans (by omega)
  have dax0 : ax0.totalDegree ≤ 3 := totalDegree_le_three_of_mem_elopAxioms hm0
  have dax1 : ax1.totalDegree ≤ 3 := totalDegree_le_three_of_mem_elopAxioms hm1
  have daxa : axa.totalDegree ≤ 3 := totalDegree_le_three_of_mem_elopAxioms hma
  have dr1 : r1.totalDegree ≤ 3 := (totalDegree_sub _ _).trans (by omega)
  have dr2 : r2.totalDegree ≤ 3 := (totalDegree_sub _ _).trans (by omega)
  have dr3 : r3.totalDegree ≤ 3 := (totalDegree_sub _ _).trans (by omega)
  refine ⟨r3 :: axa :: r2 :: ax1 :: r1 :: ax0 :: ls_b,
    List.Subset.trans hsub_b (fun y hy => by simp [hy]), p3, hr3_eq ▸ List.mem_cons_self,
    by simp only [List.length_cons]; omega, by simp only [PC.size_cons]; linarith, ?_⟩
  exact pc_degree_cons_le dr3 (pc_degree_cons_le daxa (pc_degree_cons_le dr2
    (pc_degree_cons_le dax1 (pc_degree_cons_le dr1 (pc_degree_cons_le dax0
    (hd_b.trans (max_le hd_a le_rfl)))))))

/-- Helper deriving all base `k = 3` polynomials `Lpoly ⟨3, _⟩ a` for `E-LOP_n`. -/
private theorem elop_step1_base (hn : 3 ≤ n)
    {ls₀ : List (MvPolynomial (ELOPVar n) R)} (hpf₀ : PC.IsProof (elopAxioms n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁) ∧
      ls₁.length ≤ ls₀.length + 25 * (n - 2) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 110 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  let as3 : List (Fin n) := (List.finRange n).filter fun a => decide (2 ≤ a.val)
  suffices ∀ (xs : List (Fin n)), (∀ a ∈ xs, 2 ≤ a.val) →
      ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
        (∀ a ∈ xs, Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁) ∧
        ls₁.length ≤ ls₀.length + 25 * xs.length ∧
        PC.size ls₁ ≤ PC.size ls₀ + 110 * xs.length ∧ PC.degree ls₁ ≤ 3 by
    obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hlen₁, hs₁, hd₁⟩ := this as3
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    rw [length_filter_ge_finRange n 2 (by omega)] at hlen₁ hs₁
    exact ⟨ls₁, hsub₁, hpf₁, fun a ha => hm₁ a (by simp [as3, ha]), hlen₁, hs₁, hd₁⟩
  intro xs; induction xs with
  | nil =>
    intro _
    exact ⟨ls₀, List.Subset.refl _, hpf₀, (fun _ h => by cases h), by simp, by simp, by omega⟩
  | cons a xs ih =>
    intro hxs
    obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hlen_a, hs_a, hd_a⟩ :=
      ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    obtain ⟨ls_b, hsub_b, hpf_b, hm_b, hlen_b, hs_b, hd_b⟩ := elop_step1_base_one hn
      (hxs a List.mem_cons_self) hpf_a (fun i j hij => hsub_a (ht₀ i j hij)) hd_a
    refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'; exacts [hm_b, hsub_b (hm_a b hb')],
      by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hd_b⟩

/-- Helper: single level `k` layer for `elop_step2_ind`. -/
private theorem elop_step2_layer {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {ls_p : List (MvPolynomial (ELOPVar n) R)} (hpf_p : PC.IsProof (elopAxioms n R) ls_p)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls_p)
    (hLp : ∀ a : Fin n, k - 2 ≤ a.val → Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls_p)
    (hd_p : PC.degree ls_p ≤ 3) :
    ∀ (xs : List (Fin n)), (∀ a ∈ xs, k - 1 ≤ a.val) →
      ∃ ls', ls_p ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
        (∀ a ∈ xs, Lpoly (R := R) ⟨k, by omega⟩ a ∈ ls') ∧
        ls'.length ≤ ls_p.length + xs.length * (9 + 24 * (k - 2)) ∧
        PC.size ls' ≤ PC.size ls_p + xs.length * ((9 * k + 25) + (k - 2) * (2 * k + 79)) ∧
        PC.degree ls' ≤ 3 := by
  intro xs; induction xs with
  | nil =>
    intro _
    exact ⟨ls_p, List.Subset.refl _, hpf_p, (fun _ h => by cases h), by simp, by simp, hd_p⟩
  | cons a xs ihx =>
    intro hxs
    obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hlen_a, hs_a, hd_a⟩ :=
      ihx (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    have haK : k - 1 ≤ a.val := hxs a List.mem_cons_self
    obtain ⟨ls_b, hsub_b, hpf_b, hm_b, hlen_b, hs_b, hd_b⟩ := extend_Lpoly_step (k := k)
      hk4 hkn haK hpf_a (fun i j hij => hsub_a (ht i j hij))
      (hsub_a (hLp ⟨k - 2, by omega⟩ (by simp))) (hsub_a (hLp a (by omega)))
    refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'; exacts [hm_b, hsub_b (hm_a b hb')],
      by simp only [List.length_cons, Nat.add_mul, one_mul]; omega,
      by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, by omega⟩

/-- Helper inductively deriving `Lpoly ⟨m + 3, _⟩ a` for all `m + 3 ≤ n` in `E-LOP_n`. -/
private theorem elop_step2_ind (hn : 3 ≤ n)
    {ls₀ ls₁ : List (MvPolynomial (ELOPVar n) R)}
    (hsub₁ : ls₀ ⊆ ls₁) (hpf₁ : PC.IsProof (elopAxioms n R) ls₁)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls₀)
    (hL1 : ∀ a : Fin n, 2 ≤ a.val → Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁)
    (hd₁ : PC.degree ls₁ ≤ 3) :
    ∀ (m : ℕ) (hmn : m + 3 ≤ n),
      ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (elopAxioms n R) ls₂ ∧
        (∀ a : Fin n, m + 2 ≤ a.val → Lpoly (R := R) ⟨m + 3, by omega⟩ a ∈ ls₂) ∧
        ls₂.length ≤ ls₁.length +
          ∑ k ∈ Finset.Ico 4 (m + 4), (n + 1 - k) * (9 + 24 * (k - 2)) ∧
        PC.size ls₂ ≤ PC.size ls₁ +
          ∑ k ∈ Finset.Ico 4 (m + 4),
            (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79)) ∧
        PC.degree ls₂ ≤ 3 := by
  intro m; induction m with
  | zero =>
    intro _
    exact ⟨ls₁, List.Subset.refl _, hpf₁, fun a ha => hL1 a ha, by simp, by simp, hd₁⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hLp, hlen_p, hs_p, hd_p⟩ := ihm (by omega)
    let asK : List (Fin n) := (List.finRange n).filter fun a => decide (m + 4 - 1 ≤ a.val)
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, hlen_n, hs_n, hd_n⟩ :=
      elop_step2_layer (k := m + 4) (by omega) (by omega) hpf_p
        (fun i j hij => hsub_p (hsub₁ (ht₀ i j hij))) (fun a ha => hLp a (by omega)) hd_p asK
        (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    rw [length_filter_ge_finRange n (m + 4 - 1) (by omega),
      show n - (m + 4 - 1) = n + 1 - (m + 4) by omega] at hlen_n hs_n
    have hIco : Finset.Ico 4 (m + 1 + 4) = insert (m + 4) (Finset.Ico 4 (m + 4)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    refine ⟨ls_n, List.Subset.trans hsub_p hsub_n, hpf_n,
      fun a ha => hm_n a (by simp [asK]; omega),
      by rw [hIco, Finset.sum_insert (by simp)]; omega,
      by rw [hIco, Finset.sum_insert (by simp)]; omega, hd_n⟩

/-- Helper: closed-form `Ico 4 (4 + m + 1)` sums for `E-LOP_n` line and size accounting. -/
private theorem elop_ico_sums (m : ℕ) :
    2 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) = (m + 2) * (m + 1) ∧
    6 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * (k - 2)) =
      (m + 2) * (m + 1) * (m + 6) := by
  have hIco4 : ∀ r : ℕ, Finset.Ico 4 (4 + (r + 1) + 1) =
      insert (4 + r + 1) (Finset.Ico 4 (4 + r + 1)) := fun r => by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  constructor
  · induction m with
    | zero => decide
    | succ r ihr =>
      have hinc : ∑ k ∈ Finset.Ico 4 (4 + r + 1), (4 + (r + 1) + 1 - k) =
          (∑ k ∈ Finset.Ico 4 (4 + r + 1), (4 + r + 1 - k)) +
            (Finset.Ico 4 (4 + r + 1)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk => by have := (Finset.mem_Ico.mp hk).2; omega
      rw [hIco4 r, Finset.sum_insert (by simp), hinc, mul_add, mul_add, ihr, Nat.card_Ico,
        show 4 + r + 1 - 4 = r + 1 by omega, show 4 + (r + 1) + 1 - (4 + r + 1) = 1 by omega]
      ring
  · induction m with
    | zero => decide
    | succ r ihr =>
      have hinc : ∑ k ∈ Finset.Ico 4 (4 + r + 1), (4 + (r + 1) + 1 - k) * (k - 2) =
          (∑ k ∈ Finset.Ico 4 (4 + r + 1), (4 + r + 1 - k) * (k - 2)) +
            ∑ k ∈ Finset.Ico 4 (4 + r + 1), (k - 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := (Finset.mem_Ico.mp hk).2
        rw [show 4 + (r + 1) + 1 - k = (4 + r + 1 - k) + 1 by omega, add_mul, one_mul]
      have hlin2 : 2 * (∑ k ∈ Finset.Ico 4 (4 + r + 1), (k - 2)) = (r + 1) * (r + 4) := by
        clear ihr hinc; induction r with
        | zero => decide
        | succ s ihs =>
          rw [hIco4 s, Finset.sum_insert (by simp), mul_add, ihs,
            show 4 + s + 1 - 2 = s + 3 by omega]; ring
      rw [hIco4 r, Finset.sum_insert (by simp), hinc, mul_add, mul_add, ihr,
        show 4 + (r + 1) + 1 - (4 + r + 1) = 1 by omega, one_mul,
        show 4 + r + 1 - 2 = r + 3 by omega,
        show 6 * ∑ k ∈ Finset.Ico 4 (4 + r + 1), (k - 2) =
          3 * (2 * ∑ k ∈ Finset.Ico 4 (4 + r + 1), (k - 2)) by ring, hlin2]
      ring

/-- Helper: arithmetic bounds `< 5 * n ^ 3` lines and `≤ n ^ 4 + 30 * n ^ 3` size for `E-LOP_n`. -/
private theorem elop_line_and_size_bounds {n L S : ℕ} (hn : 3 ≤ n)
    (hL : L ≤ n ^ 2 + 25 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (9 + 24 * (k - 2))) + 2 * n)
    (hS : S ≤ 2 * n ^ 2 + 110 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1),
        (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79))) + n * (n + 2)) :
    L < 5 * n ^ 3 ∧ S ≤ n ^ 4 + 30 * n ^ 3 := by
  by_cases hn3 : n = 3
  · subst hn3
    simp only [Finset.Ico_eq_empty (by decide : ¬ 4 < 4), Finset.sum_empty, add_zero] at hL hS
    omega
  · have hn4 : 4 ≤ n := by omega
    have hlin_exact : ∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (9 + 24 * (k - 2)) =
        9 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k)) +
          24 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (k - 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hstep_sz : ∑ k ∈ Finset.Ico 4 (n + 1),
        (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79)) ≤
        2 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2) +
          88 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : (9 * k + 25) + (k - 2) * (2 * k + 79) ≤ 2 * k ^ 2 + 88 * k := by
        have h2 : (k - 2) * (2 * k + 79) + 2 * (2 * k + 79) = k * (2 * k + 79) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        nlinarith
      calc (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79))
          ≤ (n + 1 - k) * (2 * k ^ 2 + 88 * k) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((n + 1 - k) * k ^ 2) + 88 * ((n + 1 - k) * k) := by ring
    have hsq := sum_weighted_sq_le n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
    obtain ⟨hc, hk2⟩ := elop_ico_sums m
    rw [show 4 + m - 2 = m + 2 by omega] at hL hS
    have hsum_k : 6 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * k) =
        (m + 2) * (m + 1) * (m + 12) := by
      have hdecomp : ∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * k =
          (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * (k - 2)) +
            2 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [show 2 * (4 + m + 1 - k) = (4 + m + 1 - k) * 2 by ring, ← mul_add,
          Nat.sub_add_cancel (by omega)]
      rw [hdecomp, mul_add, hk2,
        show 6 * (2 * ∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) =
          6 * (2 * ∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) from rfl, hc]; ring
    constructor
    · have h2 : 2 * L < 2 * (5 * (4 + m) ^ 3) := by
        have heq : 2 * (5 * (4 + m) ^ 3) =
            (2 * ((4 + m) ^ 2 + 25 * (m + 2) + 2 * (4 + m)) +
              9 * ((m + 2) * (m + 1)) + 8 * ((m + 2) * (m + 1) * (m + 6))) +
            (2 * m ^ 3 + 37 * m ^ 2 + 223 * m + 378) := by ring
        omega
      omega
    · have h6 : 6 * S ≤ 6 * ((4 + m) ^ 4 + 30 * (4 + m) ^ 3) := by
        have heq : 6 * ((4 + m) ^ 4 + 30 * (4 + m) ^ 3) =
            (6 * (2 * (4 + m) ^ 2 + 110 * (m + 2) + (4 + m) * (4 + m + 2)) +
              (4 + m) * (4 + m + 1) ^ 2 * (4 + m + 2) +
              88 * ((m + 2) * (m + 1) * (m + 12))) +
            (5 * m ^ 4 + 168 * m ^ 3 + 1249 * m ^ 2 + 5526 * m + 8688) := by ring
        omega
      omega

/-- **Exact constant `PCR` degree `= 3`, line count `< 5 * n ^ 3`, and size `≤ n ^ 4 + 30 * n ^ 3`
on `E-LOP_n`:** for every `n ≥ 3` and every nontrivial commutative ring `R`, `elopAxioms n R`
(degree `≤ 3`, zero `boolAxiom`) has `PCR` degree at least `3` (even with Boolean axioms), and
admits an explicit zero-`boolAxiom` `PCR` refutation achieving exact degree `3`, line count
strictly less than `5 * n ^ 3`, and monomial size at most `n ^ 4 + 30 * n ^ 3`. -/
theorem PC.elop_exact_deg_three_and_cubic_lines
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n) :
    (∀ d, PC.RefutableInDegree (elopAxioms n R ++ boolAxioms (ELOPVar n) R) d → 3 ≤ d) ∧
    ∃ ls : List (MvPolynomial (ELOPVar n) R),
      PC.IsProof (elopAxioms n R) ls ∧ (1 : MvPolynomial (ELOPVar n) R) ∈ ls ∧
      PC.degree ls = 3 ∧ ls.length < 5 * n ^ 3 ∧ PC.size ls ≤ n ^ 4 + 30 * n ^ 3 := by
  refine ⟨fun d hd => PC.elop_degree_ge_three R hn hd, ?_⟩
  obtain ⟨ls₀, hpf₀, ht₀, hlen₀, hs₀, hd₀⟩ :=
    extend_load_embT (F := elopAxioms n R) Sum.inl (fun _ _ hij => embT_inl_mem_elop hij)
  obtain ⟨ls₁, hsub₁, hpf₁, hL1, hlen₁, hs₁, hd₁⟩ := elop_step1_base hn hpf₀ ht₀ hd₀
  obtain ⟨ls₂, _, hpf₂, hL₂, hlen₂, hs₂, hd₂⟩ := elop_step2_ind hn hsub₁ hpf₁ ht₀ hL1 hd₁ (n - 3)
    (by omega)
  let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩; let an : Fin n := ⟨n - 1, by omega⟩
  have hLn_mem : Lpoly (R := R) kn an ∈ ls₂ :=
    (show (⟨n - 3 + 3, by omega⟩ : Fin (n + 1)) = kn from Fin.ext (by dsimp only [kn]; omega)) ▸
      hL₂ an (by dsimp only [an]; omega)
  have hunit_mem : ∀ i : Fin n, zv (R := R) i kn an ∈ elopAxioms n R := fun i => by
    simp only [elopAxioms, List.mem_append]; refine Or.inr ?_
    simp only [show 1 ≤ n by omega, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, rfl⟩
  have hLn_list : Lpoly (R := R) kn an = 1 - ((List.finRange n).map fun i => zv i kn an).sum := by
    rw [Lpoly, ← List.sum_toFinset _ (List.nodup_finRange n)]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    have hUn : lopPrefixSet n kn.val an = Finset.univ := by
      ext i; simp only [lopPrefixSet, kn, an, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff]
      exact ⟨fun _ => trivial, fun _ => by omega⟩
    rw [hto, hUn]
  obtain ⟨ls_f, _, hpf_f, h1_f, hlen_f, hs_f, hd_f⟩ := extend_cancel_sum (d := 1)
    (fun i : Fin n => zv (R := R) i kn an) hunit_mem (fun _ => card_support_X_le_one _)
    (fun _ => totalDegree_X_le _) (List.finRange n) hpf₂ (hLn_list ▸ hLn_mem)
  have hdeg_ge : 3 ≤ PC.degree ls_f :=
    PC.elop_degree_ge_three R hn ⟨ls_f, hpf_f.mono (List.subset_append_left _ _), h1_f, le_rfl⟩
  rw [show n - 3 + 4 = n + 1 by omega] at hlen₂ hs₂
  rw [List.length_finRange] at hlen_f hs_f
  obtain ⟨hlen_lt, hsize_le⟩ :=
    elop_line_and_size_bounds (L := ls_f.length) (S := PC.size ls_f) hn (by omega) (by omega)
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm (by omega) hdeg_ge, hlen_lt, hsize_le⟩

end ELOPSystem

end Cslib.Logic.PL
