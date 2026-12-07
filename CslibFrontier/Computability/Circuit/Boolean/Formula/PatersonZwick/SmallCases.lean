/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.ThetaGap

/-!
# Small-formula base cases for `Γ = 25 / 16` weighted-twig shrinkage

Exact one-step shrinkage and `kLe1` defect budgets on small clean formulas under the clean-room
rational two-weight twig potential `μ = 7 * L + 2 * tw` (`Γ = 25 / 16`, after
[Paterson and Zwick, Section 2][PatersonZwick1993]): twigs (`L = 2`), three-leaf formulas
(`L = 3`), and two-variable XOR/XNOR formulas (`L = 4`, `isXnor2Bool`).

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.litOpp`,
  `Cslib.Circuits.Boolean.PatersonZwick.isComplementaryTwigPair`,
  `Cslib.Circuits.Boolean.PatersonZwick.isXnor2Bool`: syntactic recognizers for two-variable
  XOR/XNOR formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.IsBad2Var`: defect specification shared by twigs and
  two-variable XOR/XNOR formulas.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.twig_stats`,
  `Cslib.Circuits.Boolean.PatersonZwick.three_leaf_stats`,
  `Cslib.Circuits.Boolean.PatersonZwick.xnor2_stats`: exact shrinkage and defect bounds for
  2-leaf, 3-leaf, and 2-variable 4-leaf formulas.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

/-! ## Small-case specifications: Twigs (`L=2`), `L=3`, and 2-var `XNOR/XOR` (`L=4`) -/

private theorem sum_map_add_length_mul_eq {α : Type} {V S : List α}
    (hV : V.Nodup) (hS : S.Nodup) (hsub : S ⊆ V) (c : ℕ) (f : α → ℕ)
    (hconst : ∀ x ∈ V, x ∉ S → f x = c) :
    (V.map f).sum + S.length * c = V.length * c + (S.map f).sum := by
  classical
  induction S generalizing V with
  | nil =>
    have hmap : V.map f = List.replicate V.length c := by
      rw [← List.map_const' (b := c)]
      exact List.map_congr_left fun x hx => hconst x hx (by simp)
    simp [hmap, List.sum_replicate]
  | cons a S ih =>
    obtain ⟨haS, hS'⟩ := List.nodup_cons.mp hS
    have haV : a ∈ V := hsub (List.mem_cons_self ..)
    have hperm : V.Perm (a :: V.erase a) := List.perm_cons_erase haV
    have hsumV : (V.map f).sum = f a + ((V.erase a).map f).sum := by
      rw [(hperm.map f).sum_eq, List.map_cons, List.sum_cons]
    have hlenV : V.length = (V.erase a).length + 1 := by
      simpa only [List.length_cons] using hperm.length_eq
    have hsub' : S ⊆ V.erase a := fun y hy =>
      (hV.mem_erase_iff).mpr ⟨fun hya => haS (hya ▸ hy), hsub (List.mem_cons_of_mem a hy)⟩
    have hconst' : ∀ x ∈ V.erase a, x ∉ S → f x = c := fun x hx hxS => by
      obtain ⟨hxa, hxV⟩ := (hV.mem_erase_iff).mp hx
      exact hconst x hxV (by simp [hxa, hxS])
    have hih := ih (hV.erase a) hS' hsub' hconst'
    rw [hsumV, hlenV]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Decomposition of any 2-leaf `NnfFormula` into a binary gate over two literal leaves. -/
theorem exists_twig_decomp {n : Nat} {F : NnfFormula n} (hL : F.leafCount = 2) :
    ∃ op : Bool, ∃ l1 l2 : NnfFormula n,
      (if op then NnfFormula.and l1 l2 else NnfFormula.or l1 l2) = F ∧
      isLeaf l1 = true ∧ isLeaf l2 = true := by
  cases F with
  | var _ | nvar _ => simp [NnfFormula.leafCount] at hL
  | and l1 l2 =>
    have := nnfFormula_leafCount_pos l1; have := nnfFormula_leafCount_pos l2
    simp only [NnfFormula.leafCount] at hL
    exact ⟨true, l1, l2, rfl, (leafCount_eq_one_iff_isLeaf l1).mp (by omega),
      (leafCount_eq_one_iff_isLeaf l2).mp (by omega)⟩
  | or l1 l2 =>
    have := nnfFormula_leafCount_pos l1; have := nnfFormula_leafCount_pos l2
    simp only [NnfFormula.leafCount] at hL
    exact ⟨false, l1, l2, rfl, (leafCount_eq_one_iff_isLeaf l1).mp (by omega),
      (leafCount_eq_one_iff_isLeaf l2).mp (by omega)⟩

/-- Exact restriction of a clean 2-leaf conjunction. -/
theorem cleanRestrict1_twig_and {n : Nat} {u v : NnfFormula n} {a b : Fin n} {vu vv : Bool}
    (hu : leafSat? u = some (a, vu)) (hv : leafSat? v = some (b, vv)) (hab : a ≠ b) :
    (∀ val, cleanRestrict1 a val (.core (.and u v)) =
      if val = vu then .core v else .const false) ∧
    (∀ val, cleanRestrict1 b val (.core (.and u v)) =
      if val = vv then .core u else .const false) := by
  have hocc_av : occurs a v = false := by
    rw [leafVar?_occurs (leafVar?_of_leafSat? hv) a]
    simp only [decide_eq_false_iff_not]; exact hab.symm
  have hocc_bu : occurs b u = false := by
    rw [leafVar?_occurs (leafVar?_of_leafSat? hu) b]
    simp only [decide_eq_false_iff_not]; exact hab
  constructor
  · intro val
    rw [cleanRestrict1_and,
      cleanRestrict1_of_not_occurs a val v (isClean_of_leafVar? (leafVar?_of_leafSat? hv)) hocc_av]
    rcases leafSat?_some hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases val <;>
      simp [cleanRestrict1, restrictExt, restrict1_var_self, restrict1_nvar_self, cleanExt,
        fixAnd, mkAnd]
  · intro val
    rw [cleanRestrict1_and,
      cleanRestrict1_of_not_occurs b val u (isClean_of_leafVar? (leafVar?_of_leafSat? hu)) hocc_bu]
    rcases leafSat?_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases val <;>
      simp [cleanRestrict1, restrictExt, restrict1_var_self, restrict1_nvar_self, cleanExt,
        fixAnd, mkAnd]

/-- Exact restriction of a clean 2-leaf disjunction. -/
theorem cleanRestrict1_twig_or {n : Nat} {u v : NnfFormula n} {a b : Fin n} {vu vv : Bool}
    (hu : leafSat? u = some (a, vu)) (hv : leafSat? v = some (b, vv)) (hab : a ≠ b) :
    (∀ val, cleanRestrict1 a val (.core (.or u v)) =
      if val = vu then .const true else .core v) ∧
    (∀ val, cleanRestrict1 b val (.core (.or u v)) =
      if val = vv then .const true else .core u) := by
  have hu' : leafSat? (nnfDual u) = some (a, !vu) := by simp [leafSat?_nnfDual, hu]
  have hv' : leafSat? (nnfDual v) = some (b, !vv) := by simp [leafSat?_nnfDual, hv]
  obtain ⟨ha, hb⟩ := cleanRestrict1_twig_and hu' hv' hab
  have hdual : extDual (.core (NnfFormula.and (nnfDual u) (nnfDual v))) = .core (.or u v) := by
    simp [extDual, nnfDual, nnfDual_involutive]
  constructor
  · intro val
    rw [← hdual, cleanRestrict1_extDual, ha val]
    cases val <;> cases vu <;> simp [extDual, nnfDual_involutive]
  · intro val
    rw [← hdual, cleanRestrict1_extDual, hb val]
    cases val <;> cases vv <;> simp [extDual, nnfDual_involutive]

/-- Opposite literals on the same variable. -/
@[expose] def litOpp {n : Nat} : NnfFormula n → NnfFormula n → Bool
  | .var i, .nvar j => decide (i = j)
  | .nvar i, .var j => decide (i = j)
  | _, _ => false

theorem litOpp_some {n : Nat} {u v : NnfFormula n} (h : litOpp u v = true) :
    ∃ a : Fin n, (u = .var a ∧ v = .nvar a) ∨ (u = .nvar a ∧ v = .var a) := by
  cases u with
  | var i =>
    cases v with
    | nvar j =>
      simp only [litOpp] at h
      have hij : i = j := of_decide_eq_true h
      subst hij; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    | _ => simp [litOpp] at h
  | nvar i =>
    cases v with
    | var j =>
      simp only [litOpp] at h
      have hij : i = j := of_decide_eq_true h
      subst hij; exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    | _ => simp [litOpp] at h
  | _ => simp [litOpp] at h

theorem litOpp_false_eq {n : Nat} {u v : NnfFormula n} {a : Fin n}
    (hu : leafVar? u = some a) (hv : leafVar? v = some a) (hn : litOpp u v = false) :
    u = v := by
  rcases leafVar?_some hu with rfl | rfl <;> rcases leafVar?_some hv with rfl | rfl
  · rfl
  · simp [litOpp] at hn
  · simp [litOpp] at hn
  · rfl

/-- Two twigs are complementary on their 2 variables. -/
@[expose] def isComplementaryTwigPair {n : Nat} (l1 l2 r1 r2 : NnfFormula n) : Bool :=
  (litOpp l1 r1 && litOpp l2 r2) || (litOpp l1 r2 && litOpp l2 r1)

/-- Syntactic characterization of the unique `L = 4` 2-variable extremal family (`XNOR`/`XOR`). -/
@[expose] def isXnor2Bool {n : Nat} : NnfFormula n → Bool
  | .or (.and l1 l2) (.and r1 r2) =>
    match leafVar? l1, leafVar? l2 with
    | some a, some b => decide (a ≠ b) && isComplementaryTwigPair l1 l2 r1 r2
    | _, _ => false
  | .and (.or l1 l2) (.or r1 r2) =>
    match leafVar? l1, leafVar? l2 with
    | some a, some b => decide (a ≠ b) && isComplementaryTwigPair l1 l2 r1 r2
    | _, _ => false
  | _ => false

/-- Shared interface for the two negative-`Ω` 2-variable classes (`L = 2` twigs and `L = 4`
XNOR/XOR). -/
@[expose] def IsBad2Var {n : Nat} (V : List (Fin n)) (F : NnfFormula n) : Prop :=
  (8 * muSum1 V (.core F) + 25 * mu F ≤ 16 * V.length * mu F) ∧
  (8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F + 64) ∧
  (F.leafCount = 2 ∨ isXnor2Bool F = true) ∧
  ∃ a b : Fin n, a ≠ b ∧ a ∈ V ∧ b ∈ V ∧
    (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
    (∀ val, isLe1 (cleanRestrict1 a val (.core F)) = 1) ∧
    (∀ val, isLe1 (cleanRestrict1 b val (.core F)) = 1) ∧
    (∃ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
    (∃ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a)

private theorem exists_leafSat?_of_isLeaf {n : Nat} {F : NnfFormula n} (h : isLeaf F = true) :
    ∃ a v, leafSat? F = some (a, v) := by
  cases F <;> simp [isLeaf] at h <;> first | exact ⟨_, true, rfl⟩ | exact ⟨_, false, rfl⟩

private theorem two_var_muSum1_kLe1 {n : Nat} {V : List (Fin n)} (hnd : V.Nodup)
    {F : NnfFormula n} (hc : IsClean F) (h2 : 2 ≤ F.leafCount) {a b : Fin n} (hab : a ≠ b)
    (haV : a ∈ V) (hbV : b ∈ V) (hocc : ∀ u, occurs u F = true ↔ u = a ∨ u = b)
    (hle1a : ∀ val, isLe1 (cleanRestrict1 a val (.core F)) = 1)
    (hle1b : ∀ val, isLe1 (cleanRestrict1 b val (.core F)) = 1)
    {sa sb : Nat}
    (hsa : muExt (cleanRestrict1 a false (.core F)) +
      muExt (cleanRestrict1 a true (.core F)) = sa)
    (hsb : muExt (cleanRestrict1 b false (.core F)) +
      muExt (cleanRestrict1 b true (.core F)) = sb) :
    muSum1 V (.core F) + 2 * (2 * mu F) = V.length * (2 * mu F) + (sa + sb) ∧
    kLe1 V (.core F) = 4 := by
  have hnd2 : ([a, b] : List (Fin n)).Nodup := by simp [hab]
  have hsub2 : [a, b] ⊆ V := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hnot_ab : ∀ i, i ∉ ([a, b] : List (Fin n)) → occurs i F = false := fun i hiab => by
    have hia : i ≠ a := fun h => hiab (by simp [h])
    have hib : i ≠ b := fun h => hiab (by simp [h])
    cases ho : occurs i F with
    | false => rfl
    | true =>
      exfalso
      rcases (hocc i).mp ho with rfl | rfl <;> contradiction
  have hsum_mu := sum_map_add_length_mul_eq hnd hnd2 hsub2 (2 * mu F)
    (fun i => muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F)))
    (fun i _ hiab => by
      have hne := hnot_ab i hiab
      rw [cleanRestrict1_of_not_occurs i false F hc hne,
          cleanRestrict1_of_not_occurs i true F hc hne]
      simp only [muExt]
      omega)
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hsa, hsb, Nat.add_zero] at hsum_mu
  have hsum_k := sum_map_add_length_mul_eq hnd hnd2 hsub2 0
    (fun i => isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F)))
    (fun i _ hiab => by
      have hne := hnot_ab i hiab
      rw [cleanRestrict1_of_not_occurs i false F hc hne,
          cleanRestrict1_of_not_occurs i true F hc hne,
          isLe1_of_two_le h2])
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hle1a false, hle1a true, hle1b false, hle1b true, Nat.mul_zero,
    Nat.add_zero] at hsum_k
  exact ⟨hsum_mu, hsum_k⟩

private theorem twig_var_restrict_stats {n : Nat} {F other : NnfFormula n} {u w : Fin n}
    (hleaf : isLeaf other = true) (hlv : leafVar? other = some w)
    (hpair : ∃ b0 c,
      cleanRestrict1 u b0 (.core F) = .core other ∧
      cleanRestrict1 u (!b0) (.core F) = .const c) :
    (∀ val, isLe1 (cleanRestrict1 u val (.core F)) = 1) ∧
    (∃ val lr, cleanRestrict1 u val (.core F) = .core lr ∧ leafVar? lr = some w) ∧
    muExt (cleanRestrict1 u false (.core F)) + muExt (cleanRestrict1 u true (.core F)) = 7 := by
  obtain ⟨b0, c, hcore, hconst⟩ := hpair
  refine ⟨fun val => ?_, ⟨b0, other, hcore, hlv⟩, ?_⟩
  · by_cases hv : val = b0
    · rw [hv, hcore]
      exact isLe1_of_leaf hleaf
    · have hnot : val = !b0 := by cases val <;> cases b0 <;> simp_all
      rw [hnot, hconst]
      exact isLe1_const c
  · cases b0
    · simp only [Bool.not_false] at hconst
      rw [hcore, hconst, muExt, muExt, mu_leaf hleaf]
    · simp only [Bool.not_true] at hconst
      rw [hcore, hconst, muExt, muExt, mu_leaf hleaf]

/-- One-step shrinkage and `kLe1` defect specification for clean twigs (`L = 2`, `μ = 16`). -/
theorem twig_stats {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hL : F.leafCount = 2) :
    IsBad2Var V F := by
  obtain ⟨op, l1, l2, rfl, hl1, hl2⟩ := exists_twig_decomp hL
  obtain ⟨a, vu, hu⟩ := exists_leafSat?_of_isLeaf hl1
  obtain ⟨b, vv, hv⟩ := exists_leafSat?_of_isLeaf hl2
  have hlv1 := leafVar?_of_leafSat? hu
  have hlv2 := leafVar?_of_leafSat? hv
  have hsib : SibOK l1 l2 := by cases op <;> exact hc.2.2
  have hocc_ab : occurs a l2 = false := hsib.1 a hlv1
  have hab : a ≠ b := by
    intro e
    subst e
    rw [leafVar?_occurs hlv2 a] at hocc_ab
    simp at hocc_ab
  let G := if op then l1.and l2 else l1.or l2
  change IsBad2Var V G
  have hG_clean : IsClean G := hc
  have hGL : G.leafCount = 2 := hL
  have hmu : mu G = 16 := by
    have htw := mu_twig hl1 hl2
    cases op <;> simp [G, htw.1, htw.2]
  have hocc_iff : ∀ u, occurs u G = true ↔ u = a ∨ u = b := by
    intro u
    have h1 := leafVar?_occurs hlv1 u
    have h2 := leafVar?_occurs hlv2 u
    cases op <;> simp only [G, Bool.false_eq_true, ↓reduceIte, occurs, h1, h2, Bool.or_eq_true,
      decide_eq_true_eq] <;> exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have haV : a ∈ V := hsupp a ((hocc_iff a).mpr (Or.inl rfl))
  have hbV : b ∈ V := hsupp b ((hocc_iff b).mpr (Or.inr rfl))
  have hpair_a : ∃ b0 c,
      cleanRestrict1 a b0 (.core G) = .core l2 ∧ cleanRestrict1 a (!b0) (.core G) = .const c := by
    cases op
    · obtain ⟨ra, _⟩ := cleanRestrict1_twig_or hu hv hab
      refine ⟨!vu, true, ?_, ?_⟩
      · simp only [G, Bool.false_eq_true, ↓reduceIte, ra (!vu)]
        cases vu <;> rfl
      · simp only [G, Bool.false_eq_true, ↓reduceIte, Bool.not_not, ra vu, ↓reduceIte]
    · obtain ⟨ra, _⟩ := cleanRestrict1_twig_and hu hv hab
      refine ⟨vu, false, ?_, ?_⟩
      · simp only [G, ↓reduceIte, ra vu]
      · simp only [G, ↓reduceIte, ra (!vu)]
        cases vu <;> rfl
  have hpair_b : ∃ b0 c,
      cleanRestrict1 b b0 (.core G) = .core l1 ∧ cleanRestrict1 b (!b0) (.core G) = .const c := by
    cases op
    · obtain ⟨_, rb⟩ := cleanRestrict1_twig_or hu hv hab
      refine ⟨!vv, true, ?_, ?_⟩
      · simp only [G, Bool.false_eq_true, ↓reduceIte, rb (!vv)]
        cases vv <;> rfl
      · simp only [G, Bool.false_eq_true, ↓reduceIte, Bool.not_not, rb vv, ↓reduceIte]
    · obtain ⟨_, rb⟩ := cleanRestrict1_twig_and hu hv hab
      refine ⟨vv, false, ?_, ?_⟩
      · simp only [G, ↓reduceIte, rb vv]
      · simp only [G, ↓reduceIte, rb (!vv)]
        cases vv <;> rfl
  obtain ⟨hle1a, hwa, hmua⟩ := twig_var_restrict_stats hl2 hlv2 hpair_a
  obtain ⟨hle1b, hwb, hmub⟩ := twig_var_restrict_stats hl1 hlv1 hpair_b
  obtain ⟨hsum_mu, hsum_k⟩ :=
    two_var_muSum1_kLe1 hnd hG_clean (by omega) hab haV hbV hocc_iff hle1a hle1b hmua hmub
  rw [hmu] at hsum_mu
  have hmu1 : 8 * muSum1 V (.core G) + 25 * mu G ≤ 16 * V.length * mu G := by
    rw [hmu]
    omega
  have hmu2 : 8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) ≤
      16 * V.length * mu G + 64 := by
    rw [hmu]
    omega
  exact ⟨hmu1, hmu2, Or.inl hGL, a, b, hab, haV, hbV, hocc_iff, hle1a, hle1b, hwa, hwb⟩

private theorem cleanRestrict1_threeLeaf_step {n : Nat} (isLeft op : Bool)
    (lit twig : NnfFormula n) (u : Fin n) (val : Bool) :
    let F : NnfFormula n :=
      if isLeft then (if op then lit.and twig else lit.or twig)
      else (if op then twig.and lit else twig.or lit)
    let El := cleanRestrict1 u val (.core lit)
    let Et := cleanRestrict1 u val (.core twig)
    cleanRestrict1 u val (.core F) =
      if op then (if isLeft then fixAnd (clCore (n := n)) El Et else fixAnd (clCore (n := n)) Et El)
      else (if isLeft then fixOr (clCore (n := n)) El Et else fixOr (clCore (n := n)) Et El) := by
  cases isLeft <;> cases op <;>
    simp only [Bool.false_eq_true, ↓reduceIte, cleanRestrict1_and, cleanRestrict1_or]

/-- Restriction on the literal child's variable `a` collapses a clean 3-leaf formula to `≤ 1` leaf
for one assignment and leaves a 2-leaf twig for the opposite assignment. -/
private theorem three_leaf_var_le1_a {n : Nat} (isLeft op : Bool) (lit twig : NnfFormula n)
    (a : Fin n) (hlit : leafVar? lit = some a) (htwig : twig.leafCount = 2) (hct : IsClean twig)
    (hsib : occurs a twig = false) :
    let F : NnfFormula n :=
      if isLeft then (if op then lit.and twig else lit.or twig)
      else (if op then twig.and lit else twig.or lit)
    ∃ β, isLe1 (cleanRestrict1 a β (.core F)) = 1 ∧
      isLe1 (cleanRestrict1 a (!β) (.core F)) = 0 := by
  intro F
  have hstep := cleanRestrict1_threeLeaf_step isLeft op lit twig a
  have ht0 : ∀ val, cleanRestrict1 a val (.core twig) = .core twig :=
    fun val => cleanRestrict1_of_not_occurs a val _ hct hsib
  rcases leafVar?_some hlit with rfl | rfl <;> cases op
  · refine ⟨true, ?_, ?_⟩
    · rw [hstep, ht0]
      cases isLeft <;>
        simp [cleanRestrict1, restrictExt, restrict1_var_self, cleanExt, fixOr, mkOr, isLe1_const]
    · rw [hstep, Bool.not_true, ht0]
      cases isLeft <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, cleanRestrict1, restrictExt,
          restrict1_var_self, cleanExt, fixOr, mkOr]
         exact isLe1_of_two_le (by omega))
  · refine ⟨false, ?_, ?_⟩
    · rw [hstep, ht0]
      cases isLeft <;>
        simp [cleanRestrict1, restrictExt, restrict1_var_self, cleanExt, fixAnd, mkAnd, isLe1_const]
    · rw [hstep, Bool.not_false, ht0]
      cases isLeft <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, cleanRestrict1, restrictExt,
          restrict1_var_self, cleanExt, fixAnd, mkAnd]
         exact isLe1_of_two_le (by omega))
  · refine ⟨false, ?_, ?_⟩
    · rw [hstep, ht0]
      cases isLeft <;>
        simp [cleanRestrict1, restrictExt, restrict1_nvar_self, cleanExt, fixOr, mkOr, isLe1_const]
    · rw [hstep, Bool.not_false, ht0]
      cases isLeft <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, cleanRestrict1, restrictExt,
          restrict1_nvar_self, cleanExt, fixOr, mkOr, Bool.not_true]
         exact isLe1_of_two_le (by omega))
  · refine ⟨true, ?_, ?_⟩
    · rw [hstep, ht0]
      cases isLeft <;>
        simp [cleanRestrict1, restrictExt, restrict1_nvar_self, cleanExt, fixAnd, mkAnd,
          isLe1_const]
    · rw [hstep, Bool.not_true, ht0]
      cases isLeft <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, cleanRestrict1, restrictExt,
          restrict1_nvar_self, cleanExt, fixAnd, mkAnd, Bool.not_false]
         exact isLe1_of_two_le (by omega))

private theorem isLe1_fixGate_lit_ne {n : Nat} (isLeft op : Bool) (lit x : NnfFormula n)
    (a d : Fin n) (hlit : leafVar? lit = some a) (hxd : leafVar? x = some d) (had : a ≠ d) :
    isLe1 (if op then
      (if isLeft then fixAnd (clCore (n := n)) (.core lit) (.core x)
       else fixAnd (clCore (n := n)) (.core x) (.core lit))
    else
      (if isLeft then fixOr (clCore (n := n)) (.core lit) (.core x)
       else fixOr (clCore (n := n)) (.core x) (.core lit))) = 0 := by
  have hll : isLeaf lit = true := by
    rw [isLeaf_iff_leafVar?, hlit]
    rfl
  have hocc_ax : occurs a x = false := by
    rw [leafVar?_occurs hxd a]
    simp only [decide_eq_false_iff_not]
    exact had.symm
  have hocc_dl : occurs d lit = false := by
    rw [leafVar?_occurs hlit d]
    simp only [decide_eq_false_iff_not]
    exact had
  have hlx := (leafCount_eq_one_iff_isLeaf lit).mpr hll
  have hdx := (leafCount_eq_one_iff_isLeaf x).mpr (by rw [isLeaf_iff_leafVar?, hxd]; rfl)
  obtain ⟨vl, hsl⟩ : ∃ v, leafSat? lit = some (a, v) := by
    rcases leafVar?_some hlit with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  obtain ⟨vd, hsd⟩ : ∃ v, leafSat? x = some (d, v) := by
    rcases leafVar?_some hxd with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  cases isLeft <;> cases op <;>
    simp only [Bool.false_eq_true, ↓reduceIte, fixAnd, fixAndCore, fixOr, fixOrCore,
      hsl, hsd, hocc_ax, hocc_dl] <;>
    exact isLe1_of_two_le (by simp [NnfFormula.leafCount, hlx, hdx])

private theorem isLe1_fixGate_lit_const {n : Nat} (isLeft op : Bool) (lit : NnfFormula n)
    (hll : isLeaf lit = true) (cb : Bool) :
    isLe1 (if op then
      (if isLeft then fixAnd (clCore (n := n)) (.core lit) (.const cb)
       else fixAnd (clCore (n := n)) (.const cb) (.core lit))
    else
      (if isLeft then fixOr (clCore (n := n)) (.core lit) (.const cb)
       else fixOr (clCore (n := n)) (.const cb) (.core lit))) = 1 := by
  cases isLeft <;> cases op <;> cases cb <;>
    simp [fixAnd, fixOr, mkAnd, mkOr, isLe1_const, isLe1_of_leaf hll]

private theorem three_leaf_var_le1_twig_var {n : Nat} (isLeft op opt : Bool)
    (lit twig other : NnfFormula n) (a u e : Fin n) (vu : Bool)
    (hlit : leafVar? lit = some a) (hau : a ≠ u) (hae : a ≠ e) (he : leafVar? other = some e)
    (hru : ∀ val, cleanRestrict1 u val (.core twig) =
      if opt then (if val = vu then .core other else .const false)
      else (if val = vu then .const true else .core other)) :
    let F : NnfFormula n :=
      if isLeft then (if op then lit.and twig else lit.or twig)
      else (if op then twig.and lit else twig.or lit)
    ∃ β, isLe1 (cleanRestrict1 u β (.core F)) = 1 ∧
      isLe1 (cleanRestrict1 u (!β) (.core F)) = 0 := by
  intro F
  have hll : isLeaf lit = true := by
    rw [isLeaf_iff_leafVar?, hlit]
    rfl
  have hlit_not : ∀ val, cleanRestrict1 u val (.core lit) = .core lit := fun val =>
    cleanRestrict1_of_not_occurs u val lit (isClean_of_leafVar? hlit) (by
      rw [leafVar?_occurs hlit u]
      simp only [decide_eq_false_iff_not]
      exact hau)
  have hne : (!vu) ≠ vu := by cases vu <;> decide
  have hstep := cleanRestrict1_threeLeaf_step isLeft op lit twig u
  cases opt
  · refine ⟨vu, ?_, ?_⟩
    · rw [hstep, hlit_not vu, hru vu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact isLe1_fixGate_lit_const isLeft op lit hll true
    · rw [hstep, hlit_not (!vu), hru (!vu)]
      simp only [Bool.false_eq_true, ↓reduceIte, hne]
      exact isLe1_fixGate_lit_ne isLeft op lit other a e hlit he hae
  · refine ⟨!vu, ?_, ?_⟩
    · rw [hstep, hlit_not (!vu), hru (!vu)]
      simp only [↓reduceIte, hne]
      exact isLe1_fixGate_lit_const isLeft op lit hll false
    · rw [hstep, Bool.not_not, hlit_not vu, hru vu]
      simp only [↓reduceIte]
      exact isLe1_fixGate_lit_ne isLeft op lit other a e hlit he hae

/-- Helper for `three_leaf_stats`: `kLe1 = 3` when a clean leaf on `a` meets a clean twig on
`{b, c}` on either the left (`isLeft = true`) or right (`isLeft = false`) side. -/
private theorem three_leaf_var_le1_aux {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (isLeft op : Bool) (lit twig : NnfFormula n) (a : Fin n) (hlit : leafVar? lit = some a)
    (htwig : twig.leafCount = 2) (hct : IsClean twig) (hsib : occurs a twig = false)
    (haV : a ∈ V) (hsuppt : SupportedOn V (.core twig)) :
    let F : NnfFormula n :=
      if isLeft then (if op then lit.and twig else lit.or twig)
      else (if op then twig.and lit else twig.or lit)
    ∃ b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ∈ V ∧ c ∈ V ∧
      kLe1 V (.core F) = 3 ∧
      (∃ β, isLe1 (cleanRestrict1 a β (.core F)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 b β (.core F)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 c β (.core F)) = 1) := by
  intro F
  have hk_a := three_leaf_var_le1_a isLeft op lit twig a hlit htwig hct hsib
  obtain ⟨opt, t1, t2, rfl, ht1, ht2⟩ := exists_twig_decomp htwig
  obtain ⟨b, vb, hb⟩ := exists_leafSat?_of_isLeaf ht1
  obtain ⟨c, vc, hc⟩ := exists_leafSat?_of_isLeaf ht2
  have hlb := leafVar?_of_leafSat? hb
  have hlc := leafVar?_of_leafSat? hc
  have hll : isLeaf lit = true := by
    rw [isLeaf_iff_leafVar?, hlit]
    rfl
  have hsib_t : SibOK t1 t2 := by cases opt <;> exact hct.2.2
  have hbc : b ≠ c := by
    intro e
    subst e
    have hocc := hsib_t.1 b hlb
    rw [leafVar?_occurs hlc b] at hocc
    simp at hocc
  have hocc_t : ∀ u, occurs u (if opt then t1.and t2 else t1.or t2) = true ↔ u = b ∨ u = c := by
    intro u
    have h1 := leafVar?_occurs hlb u
    have h2 := leafVar?_occurs hlc u
    cases opt <;> simp only [Bool.false_eq_true, ↓reduceIte, occurs, h1, h2, Bool.or_eq_true,
      decide_eq_true_eq] <;> exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hab : a ≠ b := fun e => by
    subst e
    have := (hocc_t a).mpr (Or.inl rfl)
    rw [hsib] at this
    exact Bool.noConfusion this
  have hac : a ≠ c := fun e => by
    subst e
    have := (hocc_t a).mpr (Or.inr rfl)
    rw [hsib] at this
    exact Bool.noConfusion this
  have hbV : b ∈ V := hsuppt b ((hocc_t b).mpr (Or.inl rfl))
  have hcV : c ∈ V := hsuppt c ((hocc_t c).mpr (Or.inr rfl))
  have hcleanF : IsClean F := by
    have htnone : leafVar? (if opt then t1.and t2 else t1.or t2) = none := by cases opt <;> rfl
    cases isLeft <;> cases op <;> simp only [F, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hct, isClean_of_leafVar? hlit, sibOK_of_litR_not_occurs htnone hlit hsib⟩
    · exact ⟨hct, isClean_of_leafVar? hlit, sibOK_of_litR_not_occurs htnone hlit hsib⟩
    · exact ⟨isClean_of_leafVar? hlit, hct, sibOK_of_litL_not_occurs hlit hsib⟩
    · exact ⟨isClean_of_leafVar? hlit, hct, sibOK_of_litL_not_occurs hlit hsib⟩
  have hk_b := three_leaf_var_le1_twig_var isLeft op opt lit
    (if opt then t1.and t2 else t1.or t2) t2 a b c vb hlit hab hac hlc
    fun val => by
      cases opt
      · simpa only [Bool.false_eq_true, ↓reduceIte] using (cleanRestrict1_twig_or hb hc hbc).1 val
      · simpa only [↓reduceIte] using (cleanRestrict1_twig_and hb hc hbc).1 val
  have hk_c := three_leaf_var_le1_twig_var isLeft op opt lit
    (if opt then t1.and t2 else t1.or t2) t1 a c b vc hlit hac hab hlb
    fun val => by
      cases opt
      · simpa only [Bool.false_eq_true, ↓reduceIte] using (cleanRestrict1_twig_or hb hc hbc).2 val
      · simpa only [↓reduceIte] using (cleanRestrict1_twig_and hb hc hbc).2 val
  have hsum_of_pair : ∀ u,
      (∃ β, isLe1 (cleanRestrict1 u β (.core F)) = 1 ∧
        isLe1 (cleanRestrict1 u (!β) (.core F)) = 0) →
      isLe1 (cleanRestrict1 u false (.core F)) + isLe1 (cleanRestrict1 u true (.core F)) = 1 := by
    rintro u ⟨β, h1, h0⟩
    cases β <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> omega
  have hnd3 : ([a, b, c] : List (Fin n)).Nodup := by simp [hab, hac, hbc]
  have hsub3 : [a, b, c] ⊆ V := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hk3 := sum_map_add_length_mul_eq hnd hnd3 hsub3 0
    (fun i => isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F)))
    (fun i _ hiabc => by
      have hia : i ≠ a := fun h => hiabc (by simp [h])
      have hib : i ≠ b := fun h => hiabc (by simp [h])
      have hic : i ≠ c := fun h => hiabc (by simp [h])
      have hne : occurs i F = false := by
        have ho1 : occurs i lit = false := by
          rw [leafVar?_occurs hlit i]
          simp only [decide_eq_false_iff_not]
          exact fun h => hia h.symm
        have ho2 : occurs i (if opt then t1.and t2 else t1.or t2) = false := by
          cases ho : occurs i (if opt then t1.and t2 else t1.or t2) with
          | false => rfl
          | true =>
            exfalso
            rcases (hocc_t i).mp ho with rfl | rfl <;> contradiction
        cases isLeft <;> cases op <;> simp [F, occurs, ho1, ho2]
      rw [cleanRestrict1_of_not_occurs i false _ hcleanF hne,
          cleanRestrict1_of_not_occurs i true _ hcleanF hne]
      have hL3 : F.leafCount = 3 := by
        cases isLeft <;> cases op <;>
          simp [F, NnfFormula.leafCount, (leafCount_eq_one_iff_isLeaf lit).mpr hll, htwig]
      rw [isLe1_of_two_le (by omega)])
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hsum_of_pair a hk_a, hsum_of_pair b hk_b, hsum_of_pair c hk_c,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hk3
  exact ⟨b, c, hab, hac, hbc, hbV, hcV, hk3, ⟨hk_a.choose, hk_a.choose_spec.1⟩,
    ⟨hk_b.choose, hk_b.choose_spec.1⟩, ⟨hk_c.choose, hk_c.choose_spec.1⟩⟩

private theorem exists_three_leaf_decomp {n : Nat} {F : NnfFormula n} (hL : F.leafCount = 3) :
    ∃ (isLeft op : Bool) (lit twig : NnfFormula n),
      (if isLeft then (if op then lit.and twig else lit.or twig)
       else (if op then twig.and lit else twig.or lit)) = F ∧
      lit.leafCount = 1 ∧ twig.leafCount = 2 := by
  cases F with
  | var _ | nvar _ => simp [NnfFormula.leafCount] at hL
  | and l r =>
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at hL
    rcases (by omega : (l.leafCount = 1 ∧ r.leafCount = 2) ∨ (l.leafCount = 2 ∧ r.leafCount = 1))
      with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨true, true, l, r, rfl, hl, hr⟩
    · exact ⟨false, true, r, l, rfl, hr, hl⟩
  | or l r =>
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at hL
    rcases (by omega : (l.leafCount = 1 ∧ r.leafCount = 2) ∨ (l.leafCount = 2 ∧ r.leafCount = 1))
      with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨true, false, l, r, rfl, hl, hr⟩
    · exact ⟨false, false, r, l, rfl, hr, hl⟩

/-- One-step shrinkage and `kLe1` defect specification for clean three-leaf formulas (`L = 3`):
potential surplus `≥ 33`, slack-adjusted defect `≤ 15`, and three distinct variables in `V`
admitting `≤ 1`-leaf restrictions. -/
theorem three_leaf_stats {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hL : F.leafCount = 3) :
    (8 * muSum1 V (.core F) + 25 * mu F + 33 ≤ 16 * V.length * mu F) ∧
    (8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F + 15) ∧
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧
      (∃ β, isLe1 (cleanRestrict1 a β (.core F)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 b β (.core F)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 c β (.core F)) = 1) := by
  obtain ⟨isLeft, op, lit, twig, rfl, hlit1, htwig2⟩ := exists_three_leaf_decomp hL
  let G : NnfFormula n :=
    if isLeft then (if op then lit.and twig else lit.or twig)
    else (if op then twig.and lit else twig.or lit)
  change (8 * muSum1 V (.core G) + 25 * mu G + 33 ≤ 16 * V.length * mu G) ∧
    (8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) ≤ 16 * V.length * mu G + 15) ∧ _
  have hll : isLeaf lit = true := (leafCount_eq_one_iff_isLeaf lit).mp hlit1
  obtain ⟨a, ha⟩ : ∃ a, leafVar? lit = some a := by
    cases lit <;> simp [isLeaf] at hll <;> exact ⟨_, rfl⟩
  have hct : IsClean twig := by cases isLeft <;> cases op <;> first | exact hc.1 | exact hc.2.1
  have hsib : occurs a twig = false := by
    cases isLeft <;> cases op
    · exact hc.2.2.2 a ha
    · exact hc.2.2.2 a ha
    · exact hc.2.2.1 a ha
    · exact hc.2.2.1 a ha
  have hsuppl : SupportedOn V (.core lit) := fun u hu => by
    dsimp only [extOccurs] at hu
    apply hsupp u
    cases isLeft <;> cases op <;> simp [extOccurs, occurs, hu]
  have hsuppt : SupportedOn V (.core twig) := fun u hu => by
    dsimp only [extOccurs] at hu
    apply hsupp u
    cases isLeft <;> cases op <;> simp [extOccurs, occurs, hu]
  have haV : a ∈ V := hsuppl a (by
    dsimp only [extOccurs]
    rw [leafVar?_occurs ha a]
    exact decide_eq_true rfl)
  have hOmt := (twig_stats V hnd twig hct hsuppt htwig2).2.1
  have hmut : mu twig = 16 := by
    have := two_mul_tw_le_leafCount twig
    have := tw_pos_of_two_le_leafCount twig (by omega)
    unfold mu
    omega
  have hOmF : 8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) ≤
      16 * V.length * mu G + 15 := by
    have hstep : 8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) + 8 * mu twig ≤
        16 * V.length * mu G + 64 + 79 := by
      cases isLeft
      · have hs := one_leaf_step_R V hnd twig lit a (by omega) ha hct hsib haV 64 hOmt
        cases op
        · exact hs.2
        · exact hs.1
      · have hs := one_leaf_step_L V hnd lit twig a ha (by omega) hct hsib haV 64 hOmt
        cases op
        · exact hs.2
        · exact hs.1
    omega
  obtain ⟨b, c, hab, hac, hbc, hbV, hcV, hk3, hba, hbb, hbc_w⟩ :=
    three_leaf_var_le1_aux V hnd isLeft op lit twig a ha htwig2 hct hsib haV hsuppt
  refine ⟨?_, hOmF, a, b, c, hab, hac, hbc, haV, hbV, hcV, hba, hbb, hbc_w⟩
  rw [hk3] at hOmF
  omega

private theorem leafCount_one_of_litOpp {n : Nat} {u v : NnfFormula n} (h : litOpp u v = true) :
    isLeaf u = true ∧ isLeaf v = true := by
  obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := litOpp_some h <;> exact ⟨rfl, rfl⟩

private theorem leafSat?_litOpp {n : Nat} {u v : NnfFormula n} {a : Fin n} {vu : Bool}
    (h : litOpp u v = true) (hu : leafSat? u = some (a, vu)) :
    leafSat? v = some (a, !vu) := by
  rcases litOpp_some h with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [leafSat?, Option.some.injEq, Prod.mk.injEq] at hu ⊢ <;>
    exact ⟨hu.1, by cases vu <;> simp_all⟩

private theorem isXnor2Bool_decomp {n : Nat} {F : NnfFormula n} (h : isXnor2Bool F = true) :
    ∃ (opOut : Bool) (l1 l2 r1 r2 : NnfFormula n) (a b : Fin n),
      F = (if opOut then .and (.or l1 l2) (.or r1 r2) else .or (.and l1 l2) (.and r1 r2)) ∧
      leafVar? l1 = some a ∧ leafVar? l2 = some b ∧ a ≠ b ∧
      isComplementaryTwigPair l1 l2 r1 r2 = true := by
  cases F with
  | var _ | nvar _ => simp [isXnor2Bool] at h
  | or l r =>
    cases l with
    | and l1 l2 =>
      cases r with
      | and r1 r2 =>
        simp only [isXnor2Bool] at h
        cases hl1 : leafVar? l1 with
        | none => simp [hl1] at h
        | some a =>
          cases hl2 : leafVar? l2 with
          | none => simp [hl1, hl2] at h
          | some b =>
            simp only [hl1, hl2, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨false, l1, l2, r1, r2, a, b, rfl, hl1, hl2, h.1, h.2⟩
      | _ => simp [isXnor2Bool] at h
    | _ => simp [isXnor2Bool] at h
  | and l r =>
    cases l with
    | or l1 l2 =>
      cases r with
      | or r1 r2 =>
        simp only [isXnor2Bool] at h
        cases hl1 : leafVar? l1 with
        | none => simp [hl1] at h
        | some a =>
          cases hl2 : leafVar? l2 with
          | none => simp [hl1, hl2] at h
          | some b =>
            simp only [hl1, hl2, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨true, l1, l2, r1, r2, a, b, rfl, hl1, hl2, h.1, h.2⟩
      | _ => simp [isXnor2Bool] at h
    | _ => simp [isXnor2Bool] at h

private theorem isXnor2Bool_leaves {n : Nat} {l1 l2 r1 r2 : NnfFormula n} {a b : Fin n}
    (hl1 : leafVar? l1 = some a) (hl2 : leafVar? l2 = some b)
    (hpair : isComplementaryTwigPair l1 l2 r1 r2 = true) :
    isLeaf l1 = true ∧ isLeaf l2 = true ∧ isLeaf r1 = true ∧ isLeaf r2 = true := by
  have hl1f : isLeaf l1 = true := by rw [isLeaf_iff_leafVar?, hl1]; rfl
  have hl2f : isLeaf l2 = true := by rw [isLeaf_iff_leafVar?, hl2]; rfl
  simp only [isComplementaryTwigPair, Bool.or_eq_true, Bool.and_eq_true] at hpair
  rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact ⟨hl1f, hl2f, (leafCount_one_of_litOpp hp1).2, (leafCount_one_of_litOpp hp2).2⟩
  · exact ⟨hl1f, hl2f, (leafCount_one_of_litOpp hp2).2, (leafCount_one_of_litOpp hp1).2⟩

theorem mu_of_isXnor2Bool {n : Nat} {F : NnfFormula n} (h : isXnor2Bool F = true) :
    mu F = 32 := by
  obtain ⟨opOut, l1, l2, r1, r2, a, b, rfl, hl1, hl2, _, hpair⟩ := isXnor2Bool_decomp h
  obtain ⟨h1f, h2f, h3f, h4f⟩ := isXnor2Bool_leaves hl1 hl2 hpair
  have h1c := (leafCount_eq_one_iff_isLeaf l1).mpr h1f
  have h2c := (leafCount_eq_one_iff_isLeaf l2).mpr h2f
  have h3c := (leafCount_eq_one_iff_isLeaf r1).mpr h3f
  have h4c := (leafCount_eq_one_iff_isLeaf r2).mpr h4f
  cases opOut
  · have hadd := (@muExt_core_add_of_two_le n (l1.and l2) (r1.and r2)
      (by simp [NnfFormula.leafCount, h1c, h2c]) (by simp [NnfFormula.leafCount, h3c, h4c])).2
    have := (mu_twig h1f h2f).1; have := (mu_twig h3f h4f).1
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hadd := (@muExt_core_add_of_two_le n (l1.or l2) (r1.or r2)
      (by simp [NnfFormula.leafCount, h1c, h2c]) (by simp [NnfFormula.leafCount, h3c, h4c])).1
    have := (mu_twig h1f h2f).2; have := (mu_twig h3f h4f).2
    simp only [↓reduceIte]; omega

theorem leafCount_of_isXnor2Bool {n : Nat} {F : NnfFormula n} (h : isXnor2Bool F = true) :
    F.leafCount = 4 := by
  obtain ⟨opOut, l1, l2, r1, r2, a, b, rfl, hl1, hl2, _, hpair⟩ := isXnor2Bool_decomp h
  obtain ⟨h1f, h2f, h3f, h4f⟩ := isXnor2Bool_leaves hl1 hl2 hpair
  cases opOut <;> simp [NnfFormula.leafCount, (leafCount_eq_one_iff_isLeaf _).mpr h1f,
    (leafCount_eq_one_iff_isLeaf _).mpr h2f, (leafCount_eq_one_iff_isLeaf _).mpr h3f,
    (leafCount_eq_one_iff_isLeaf _).mpr h4f]

private theorem xnor2_gate_restrict {n : Nat} (opOut v : Bool) (y : Fin n)
    (ly ry : NnfFormula n) (hly : leafVar? ly = some y) (hry : leafVar? ry = some y)
    (EL ER : ExtFormula n) (val : Bool)
    (hL : EL = if val = v then (if opOut then .const true else .core ly)
               else (if opOut then .core ly else .const false))
    (hR : ER = if val = !v then (if opOut then .const true else .core ry)
               else (if opOut then .core ry else .const false)) :
    ∃ lr, (if opOut then fixAnd (clCore (n := n)) EL ER
           else fixOr (clCore (n := n)) EL ER) = .core lr ∧ leafVar? lr = some y := by
  subst hL hR
  cases opOut <;> cases v <;> cases val
  all_goals first
    | exact ⟨ly, rfl, hly⟩
    | exact ⟨ry, rfl, hry⟩

private theorem xnor2_branch_spec {n : Nat} (opOut : Bool)
    (l1 l2 r1 r2 ra rb : NnfFormula n) (a b : Fin n) (v1 v2 : Bool)
    (hl1 : leafVar? l1 = some a) (hl2 : leafVar? l2 = some b) (hab : a ≠ b)
    (hsl1 : leafSat? l1 = some (a, v1)) (hsl2 : leafSat? l2 = some (b, v2))
    (hsra : leafSat? ra = some (a, !v1)) (hsrb : leafSat? rb = some (b, !v2))
    (hr_eq : (r1 = ra ∧ r2 = rb) ∨ (r1 = rb ∧ r2 = ra)) :
    let F :=
      if opOut then NnfFormula.and (.or l1 l2) (.or r1 r2)
      else NnfFormula.or (.and l1 l2) (.and r1 r2)
    (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
    (∀ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
    (∀ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a) := by
  intro F
  have hrva := leafVar?_of_leafSat? hsra
  have hrvb := leafVar?_of_leafSat? hsrb
  obtain ⟨hra_and, hrb_and, hra_or, hrb_or⟩ :
      (∀ val, cleanRestrict1 a val (.core (.and r1 r2)) =
        if val = !v1 then .core rb else .const false) ∧
      (∀ val, cleanRestrict1 b val (.core (.and r1 r2)) =
        if val = !v2 then .core ra else .const false) ∧
      (∀ val, cleanRestrict1 a val (.core (.or r1 r2)) =
        if val = !v1 then .const true else .core rb) ∧
      (∀ val, cleanRestrict1 b val (.core (.or r1 r2)) =
        if val = !v2 then .const true else .core ra) := by
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(cleanRestrict1_twig_and hsra hsrb hab).1,
        (cleanRestrict1_twig_and hsra hsrb hab).2,
        (cleanRestrict1_twig_or hsra hsrb hab).1,
        (cleanRestrict1_twig_or hsra hsrb hab).2⟩
    · exact ⟨(cleanRestrict1_twig_and hsrb hsra hab.symm).2,
        (cleanRestrict1_twig_and hsrb hsra hab.symm).1,
        (cleanRestrict1_twig_or hsrb hsra hab.symm).2,
        (cleanRestrict1_twig_or hsrb hsra hab.symm).1⟩
  have hoccF : ∀ u, occurs u F = true ↔ u = a ∨ u = b := by
    intro u
    have hFocc : occurs u F = ((occurs u l1 || occurs u l2) || (occurs u r1 || occurs u r2)) := by
      cases opOut <;> rfl
    rw [hFocc, leafVar?_occurs hl1 u, leafVar?_occurs hl2 u]
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [leafVar?_occurs hrva u, leafVar?_occurs hrvb u, Bool.or_eq_true,
        decide_eq_true_eq]
    · constructor
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl) <;> simp
    · constructor
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl) <;> simp
  have hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opOut then
        fixAnd (clCore (n := n))
          (cleanRestrict1 x val (.core (.or l1 l2)))
          (cleanRestrict1 x val (.core (.or r1 r2)))
      else
        fixOr (clCore (n := n))
          (cleanRestrict1 x val (.core (.and l1 l2)))
          (cleanRestrict1 x val (.core (.and r1 r2))) := by
    intro x val
    cases opOut <;>
      simp only [F, Bool.false_eq_true, ↓reduceIte, cleanRestrict1_or, cleanRestrict1_and]
  have hvar : ∀ (x y : Fin n) (v : Bool) (ly ry : NnfFormula n),
      leafVar? ly = some y → leafVar? ry = some y →
      (∀ val, cleanRestrict1 x val (.core (.and l1 l2)) =
        if val = v then .core ly else .const false) →
      (∀ val, cleanRestrict1 x val (.core (.and r1 r2)) =
        if val = !v then .core ry else .const false) →
      (∀ val, cleanRestrict1 x val (.core (.or l1 l2)) =
        if val = v then .const true else .core ly) →
      (∀ val, cleanRestrict1 x val (.core (.or r1 r2)) =
        if val = !v then .const true else .core ry) →
      ∀ val, ∃ w, cleanRestrict1 x val (.core F) = .core w ∧ leafVar? w = some y := by
    intro x y v ly ry hly hry hLa hRa hLo hRo val
    rw [hgate x val]
    cases opOut
    · rw [ite_eq_right Bool.false_ne_true]
      exact xnor2_gate_restrict false v y ly ry hly hry _ _ val
        (by
          rw [hLa val]
          split <;> rfl)
        (by
          rw [hRa val]
          split <;> rfl)
    · rw [ite_eq_left rfl]
      exact xnor2_gate_restrict true v y ly ry hly hry _ _ val
        (by
          rw [hLo val]
          split <;> rfl)
        (by
          rw [hRo val]
          split <;> rfl)
  exact ⟨hoccF,
    hvar a b v1 l2 rb hl2 hrvb (cleanRestrict1_twig_and hsl1 hsl2 hab).1 hra_and
      (cleanRestrict1_twig_or hsl1 hsl2 hab).1 hra_or,
    hvar b a v2 l1 ra hl1 hrva (cleanRestrict1_twig_and hsl1 hsl2 hab).2 hrb_and
      (cleanRestrict1_twig_or hsl1 hsl2 hab).2 hrb_or⟩

/-- One-step shrinkage and `kLe1` defect specification for clean two-variable four-leaf XOR/XNOR
formulas (`isXnor2Bool F = true`, `L = 4`, `μ = 32`), together with single-literal restriction
witnesses under both assignments of each variable. -/
theorem xnor2_stats {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hx : isXnor2Bool F = true) :
    IsBad2Var V F ∧
    ∃ a b : Fin n, a ≠ b ∧ a ∈ V ∧ b ∈ V ∧
      (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
      (∀ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
      (∀ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a) := by
  obtain ⟨opOut, l1, l2, r1, r2, a, b, rfl, hl1, hl2, hab, hpair⟩ := isXnor2Bool_decomp hx
  let F :=
    if opOut then NnfFormula.and (.or l1 l2) (.or r1 r2)
    else NnfFormula.or (.and l1 l2) (.and r1 r2)
  change IsBad2Var V F ∧ _
  obtain ⟨v1, hsl1⟩ : ∃ v1, leafSat? l1 = some (a, v1) := by
    rcases leafVar?_some hl1 with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  obtain ⟨v2, hsl2⟩ : ∃ v2, leafSat? l2 = some (b, v2) := by
    rcases leafVar?_some hl2 with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  simp only [isComplementaryTwigPair, Bool.or_eq_true, Bool.and_eq_true] at hpair
  have hmuF : mu F = 32 := mu_of_isXnor2Bool hx
  have hbranch :
      (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
      (∀ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
      (∀ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a) := by
    rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact xnor2_branch_spec opOut l1 l2 r1 r2 r1 r2 a b v1 v2 hl1 hl2 hab hsl1 hsl2
        (leafSat?_litOpp hp1 hsl1) (leafSat?_litOpp hp2 hsl2) (Or.inl ⟨rfl, rfl⟩)
    · exact xnor2_branch_spec opOut l1 l2 r1 r2 r2 r1 a b v1 v2 hl1 hl2 hab hsl1 hsl2
        (leafSat?_litOpp hp1 hsl1) (leafSat?_litOpp hp2 hsl2) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hocc_iff, hwa, hwb⟩ := hbranch
  have haV : a ∈ V := hsupp a ((hocc_iff a).mpr (Or.inl rfl))
  have hbV : b ∈ V := hsupp b ((hocc_iff b).mpr (Or.inr rfl))
  have hvar_stats : ∀ u v,
      (∀ val, ∃ w, cleanRestrict1 u val (.core F) = .core w ∧ leafVar? w = some v) →
      (∀ val, isLe1 (cleanRestrict1 u val (.core F)) = 1) ∧
      muExt (cleanRestrict1 u false (.core F)) + muExt (cleanRestrict1 u true (.core F)) = 14 := by
    intro u v hwu
    refine ⟨fun val => ?_, ?_⟩
    · obtain ⟨w, hw, hvw⟩ := hwu val
      rw [hw]
      exact isLe1_of_leaf (by rw [isLeaf_iff_leafVar?, hvw]; rfl)
    · obtain ⟨wf, hwf, hvwf⟩ := hwu false
      obtain ⟨wt, hwt, hvwt⟩ := hwu true
      have hlf : isLeaf wf = true := by rw [isLeaf_iff_leafVar?, hvwf]; rfl
      have hlt : isLeaf wt = true := by rw [isLeaf_iff_leafVar?, hvwt]; rfl
      rw [hwf, hwt, muExt, muExt, mu_leaf hlf, mu_leaf hlt]
  obtain ⟨hle1a, hmua⟩ := hvar_stats a b hwa
  obtain ⟨hle1b, hmub⟩ := hvar_stats b a hwb
  have hF_clean : IsClean F := hc
  have h4 : F.leafCount = 4 := leafCount_of_isXnor2Bool hx
  obtain ⟨hsum_mu, hsum_k⟩ :=
    two_var_muSum1_kLe1 hnd hF_clean (by omega) hab haV hbV hocc_iff hle1a hle1b hmua hmub
  rw [hmuF] at hsum_mu
  have hdist : 16 * V.length * 32 = V.length * (2 * 32) * 8 := by ac_rfl
  have hmu1 : 8 * muSum1 V (.core F) + 25 * mu F ≤ 16 * V.length * mu F := by
    rw [hmuF, hdist]
    omega
  have hmu2 : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
      16 * V.length * mu F + 64 := by
    rw [hmuF, hdist]
    omega
  have hbad : IsBad2Var V F := ⟨hmu1, hmu2, Or.inr hx, a, b, hab, haV, hbV, hocc_iff, hle1a, hle1b,
    ⟨false, hwa false⟩, ⟨false, hwb false⟩⟩
  exact ⟨hbad, a, b, hab, haV, hbV, hocc_iff, hwa, hwb⟩

end Cslib.Circuits.Boolean.PatersonZwick
