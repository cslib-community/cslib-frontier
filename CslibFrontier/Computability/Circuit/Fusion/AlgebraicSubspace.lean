/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Fusion.Basic
public import CslibFrontier.Computability.Circuit.Fusion.Homomorphism
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound
public import CslibFrontier.Computability.Circuit.Arithmetic.Hessian
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.SpanRank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic subspace fusion and the finite-field hyperplane dichotomy

Algebraic analogue of Wigderson's fusion method (`Cslib.Circuits.Fusion.Basic`) for arithmetic
circuits over a commutative ring or field `K`. Replacing Boolean semifilters by `K`-submodules
`V ≤ A` containing `1` and the supplied `sources` while avoiding `target` yields:

1. **Exact factor-1 completeness** (`mulPairCoverComplexity_eq_nonscalarMulComplexity`): over
   every commutative ring `K`, `mulPairCoverComplexity K f MvPolynomial.X` equals the minimum
   `Circuit.nonscalarMulCost` of any arithmetic circuit computing `f` formally (eliminating the
   quadratic `t²` compiler overhead of Boolean fusion in
   `CslibFrontier/Computability/Circuit/Fusion/Quadratic.lean`).
2. **Homomorphism/quotient transport and 2-jet Hessian recovery**
   (`mulPairCoverComplexity_map_le`, `mulPairCoverComplexity_quotient_le`,
   `hessian_rank_ceilDiv_two_le_mulPairCoverComplexity`).
3. **Sharp `k = |K|` hyperplane dichotomy**: codimension-1 hyperplane covers of length
   `k < ENat.card K` (hence all finite covers over infinite fields) force `target` into the
   static fusion closure (`mem_fusionClosure_of_hyperplanePairCover_of_lt_card`,
   `min_hyperplanePairCoverComplexity_eq_min`), whereas over every finite field `K` with
   irreducible quadratic `x² ≠ a + b x`, `DualNumber (QuadraticAlgebra K a b)` has uncomputable
   `ε` (`mulPairCoverComplexity = ⊤`) yet exact `hyperplanePairCoverComplexity = Fintype.card K`
   (`exists_hyperplanePairCover_of_uncomputable_dualQuad`).
4. **Structural barriers**: every `.mul` atom preserves every ideal (`ideal_mulAtom_preserves`),
   and point-evaluation prime-ideal complement additive covers collapse to size `≤ 1` via the
   single pair `(1, f - 1)` (`pointEvalAdditiveCover_le_one`,
   `pointEvalAdditiveCover_eq_one_of_exists_root`).

## Main definitions

* `Cslib.Circuits.Fusion.sourceSpan`, `Cslib.Circuits.Fusion.SubspaceWitness`,
  `Cslib.Circuits.Fusion.MulPairCover`, `Cslib.Circuits.Fusion.mulPairCoverComplexity`
* `Cslib.Circuits.Fusion.fusionClosureStep`, `Cslib.Circuits.Fusion.fusionClosure`
* `Cslib.Circuits.Fusion.HyperplaneWitness`, `Cslib.Circuits.Fusion.HyperplanePairCover`,
  `Cslib.Circuits.Fusion.hyperplanePairCoverComplexity`
* `Cslib.Circuits.Fusion.PointEvalAddCover`, `Cslib.Circuits.Fusion.pointEvalAddCoverComplexity`

## Main results

* `Cslib.Circuits.Fusion.mulPairCoverComplexity_eq_fusionCoverComplexity`
* `Cslib.Circuits.Fusion.fusionClosure_stable`,
  `Cslib.Circuits.Fusion.mem_fusionClosure_of_mulPairCover`,
  `Cslib.Circuits.Fusion.mulPairCoverComplexity_eq_nonscalarMulComplexity`
* `Cslib.Circuits.Fusion.mulPairCoverComplexity_map_le`,
  `Cslib.Circuits.Fusion.mulPairCoverComplexity_quotient_le`,
  `Cslib.Circuits.Fusion.hessian_rank_ceilDiv_two_le_mulPairCoverComplexity`
* `Cslib.Circuits.Fusion.mem_fusionClosure_of_hyperplanePairCover_of_lt_card`,
  `Cslib.Circuits.Fusion.min_hyperplanePairCoverComplexity_eq_min`,
  `Cslib.Circuits.Fusion.hyperplanePairCoverComplexity_eq_mulPairCoverComplexity_of_infinite`,
  `Cslib.Circuits.Fusion.exists_hyperplanePairCover_of_uncomputable_dualQuad`
* `Cslib.Circuits.Fusion.ideal_mulAtom_preserves`,
  `Cslib.Circuits.Fusion.pointEvalAdditiveCover_le_one`,
  `Cslib.Circuits.Fusion.pointEvalAdditiveCover_eq_one_of_exists_root`

## References

* Original algebraic subspace and hyperplane fusion formalization building on
  `Cslib.Circuits.Fusion.Basic` [Oliveira2018Approximation; CavalarOliveira2025;
  Schlesinger2026Algebraic] and `Cslib.Circuits.Circuit.nonscalarMulCost`
  [Strassen1973; BaurStrassen1983; BurgisserClausenShokrollahi1997].
-/

public section

namespace Cslib.Circuits.Fusion

universe u v w

/-! ### Subspace witnesses and multiplication-pair covers -/

/-- The `K`-submodule of `A` spanned by `1` and the supplied `sources`. -/
@[expose] def sourceSpan (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (sources : Fin n → A) : Submodule K A :=
  Submodule.span K (insert (1 : A) (Set.range sources))

/-- A `K`-submodule witness separating `1` and `sources` from `target`. -/
structure SubspaceWitness (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (target : A) (sources : Fin n → A) where
  /-- Candidate invariant `K`-submodule of `A`. -/
  subspace : Submodule K A
  /-- The multiplicative identity lies in `subspace`. -/
  one_mem : (1 : A) ∈ subspace
  /-- Every supplied source lies in `subspace`. -/
  source_mem : ∀ i : Fin n, sources i ∈ subspace
  /-- The target lies outside `subspace`. -/
  target_not_mem : target ∉ subspace

/-- A finite list of multiplication pairs defeating every `SubspaceWitness` separating `1` and
`sources` from `target`. -/
structure MulPairCover (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (target : A) (sources : Fin n → A) where
  /-- Multiplication pairs `(p, q)` in the cover. -/
  pairs : List (A × A)
  /-- Every subspace witness is broken by some listed pair. -/
  covers : ∀ w : SubspaceWitness K target sources,
    ∃ p ∈ pairs, p.fst ∈ w.subspace ∧ p.snd ∈ w.subspace ∧ p.fst * p.snd ∉ w.subspace

/-- Minimum length of a `MulPairCover` for `target` from `sources`, or `⊤` if none exists. -/
noncomputable def mulPairCoverComplexity (K : Type u) [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] {n : ℕ} (target : A) (sources : Fin n → A) : ℕ∞ :=
  ⨅ c : MulPairCover K target sources, (c.pairs.length : ℕ∞)

private def mulAtomPairs {K : Type u} {A : Type v} :
    List (Atom (arithSignature K) A) → List (A × A)
  | [] => []
  | ⟨.mul, args⟩ :: rest => (args 0, args 1) :: mulAtomPairs rest
  | ⟨.add, _⟩ :: rest => mulAtomPairs rest
  | ⟨.const _, _⟩ :: rest => mulAtomPairs rest

private theorem length_mulAtomPairs {K : Type u} {A : Type v}
    (ls : List (Atom (arithSignature K) A)) :
    (mulAtomPairs ls).length = (ls.map fun a => a.op.mulCost).sum := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨op, args⟩
    cases op <;> simp only [mulAtomPairs, List.length_cons, List.map_cons, List.sum_cons,
      ArithOp.mulCost, ih, zero_add]
    omega

private theorem mem_mulAtomPairs_of_mem {K : Type u} {A : Type v}
    {ls : List (Atom (arithSignature K) A)} {args : Fin 2 → A}
    (hmem : (⟨.mul, args⟩ : Atom (arithSignature K) A) ∈ ls) :
    (args 0, args 1) ∈ mulAtomPairs ls := by
  induction ls with
  | nil => cases hmem
  | cons a rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact List.mem_cons_self
    · rcases a with ⟨op, _⟩
      cases op
      · exact ih hrest
      · exact List.mem_cons_of_mem _ (ih hrest)
      · exact ih hrest

section SubspaceBasic

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A] {n : ℕ}
variable {target : A} {sources : Fin n → A}

/-- Every `SubspaceWitness` contains `sourceSpan K sources`. -/
theorem SubspaceWitness.sourceSpan_le (w : SubspaceWitness K target sources) :
    sourceSpan K sources ≤ w.subspace :=
  Submodule.span_le.mpr fun _ hx =>
    (Set.mem_insert_iff.mp hx).elim (fun h => h ▸ w.one_mem) (fun ⟨i, h⟩ => h ▸ w.source_mem i)

/-- Every scalar `algebraMap K A c` lies in any `SubspaceWitness`. -/
theorem SubspaceWitness.algebraMap_mem (w : SubspaceWitness K target sources) (c : K) :
    algebraMap K A c ∈ w.subspace := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact w.subspace.smul_mem c w.one_mem

/-- Every `MulPairCover` upper-bounds `mulPairCoverComplexity`. -/
theorem mulPairCoverComplexity_le (c : MulPairCover K target sources) :
    mulPairCoverComplexity K target sources ≤ c.pairs.length :=
  iInf_le _ c

/-- Lower bounds on `mulPairCoverComplexity` are lower bounds on every `MulPairCover`. -/
theorem le_mulPairCoverComplexity_iff {k : ℕ∞} :
    k ≤ mulPairCoverComplexity K target sources ↔
      ∀ c : MulPairCover K target sources, k ≤ c.pairs.length :=
  le_iInf_iff

/-- `mulPairCoverComplexity` coincides with generic `Fusion.coverComplexity` for the subspace
predicate family under `arithInterpretationWith K (algebraMap K A)` and `ArithOp.mulCost`. -/
theorem mulPairCoverComplexity_eq_fusionCoverComplexity (target : A) (sources : Fin n → A) :
    mulPairCoverComplexity K target sources =
      coverComplexity (arithInterpretationWith K (algebraMap K A))
        (fun w : SubspaceWitness K target sources => fun x => x ∈ w.subspace)
        ArithOp.mulCost := by
  refine le_antisymm ?_ ?_
  · refine le_coverComplexity_iff.mpr fun c => ?_
    let mc : MulPairCover K target sources :=
      { pairs := mulAtomPairs (List.ofFn c.atoms)
        covers := fun w => by
          classical
          obtain ⟨i, hi⟩ := not_forall.mp (c.isCover w)
          rcases ha : c.atoms i with ⟨op, args⟩
          rw [ha] at hi
          cases op with
          | add => exact (hi fun hargs => w.subspace.add_mem (hargs 0) (hargs 1)).elim
          | const r => exact (hi fun _ => w.algebraMap_mem r).elim
          | mul =>
            rw [Atom.Preserves, not_imp] at hi
            refine ⟨(args 0, args 1), ?_, hi.left 0, hi.left 1, hi.right⟩
            exact mem_mulAtomPairs_of_mem (ha ▸ List.mem_ofFn.mpr ⟨i, rfl⟩) }
    have hlen : mc.pairs.length = c.cost ArithOp.mulCost := by
      dsimp only [mc]
      rw [length_mulAtomPairs, List.map_ofFn, List.sum_ofFn]
      rfl
    exact (mulPairCoverComplexity_le mc).trans_eq (congrArg Nat.cast hlen)
  · refine le_mulPairCoverComplexity_iff.mpr fun mc => ?_
    let fc : Cover (arithInterpretationWith K (algebraMap K A))
        (fun w : SubspaceWitness K target sources => fun x => x ∈ w.subspace) :=
      { size := mc.pairs.length
        atoms := fun i => ⟨.mul, ![(mc.pairs.get i).fst, (mc.pairs.get i).snd]⟩
        isCover := fun w hpres => by
          obtain ⟨p, hp, h1, h2, h12⟩ := mc.covers w
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
          apply h12
          have hargs : ∀ a : Fin 2,
              (![(mc.pairs.get i).fst, (mc.pairs.get i).snd] : Fin 2 → A) a ∈ w.subspace := by
            intro a; fin_cases a
            · exact hi ▸ h1
            · exact hi ▸ h2
          simpa only [Atom.Preserves, arithInterpretationWith_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, hi] using hpres i hargs }
    have hcost : fc.cost ArithOp.mulCost = mc.pairs.length := by
      simp only [Cover.cost, fc, ArithOp.mulCost, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    exact (coverComplexity_le fc ArithOp.mulCost).trans_eq (congrArg Nat.cast hcost)

end SubspaceBasic

/-! ### Static algebraic fusion closure and stabilization -/

/-- One step of algebraic fusion closure: adjoin all products `p.fst * p.snd` of listed pairs whose
factors both already lie in `S`. -/
@[expose] noncomputable def fusionClosureStep (K : Type u) [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] (pairs : List (A × A)) (S : Submodule K A) : Submodule K A :=
  S ⊔ Submodule.span K {x | ∃ p ∈ pairs, p.fst ∈ S ∧ p.snd ∈ S ∧ x = p.fst * p.snd}

/-- Iterated algebraic fusion closure starting from `U`. -/
noncomputable def fusionClosure (K : Type u) [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] (U : Submodule K A) (pairs : List (A × A)) : ℕ → Submodule K A
  | 0 => U
  | r + 1 => fusionClosureStep K pairs (fusionClosure K U pairs r)

section FusionClosure

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

@[simp] theorem fusionClosure_zero (U : Submodule K A) (pairs : List (A × A)) :
    fusionClosure K U pairs 0 = U := by
  rfl

@[simp] theorem fusionClosure_succ (U : Submodule K A) (pairs : List (A × A)) (r : ℕ) :
    fusionClosure K U pairs (r + 1) = fusionClosureStep K pairs (fusionClosure K U pairs r) := by
  rfl

theorem le_fusionClosureStep (pairs : List (A × A)) (S : Submodule K A) :
    S ≤ fusionClosureStep K pairs S :=
  le_sup_left

theorem fusionClosure_mono (U : Submodule K A) (pairs : List (A × A)) :
    Monotone (fusionClosure K U pairs) :=
  monotone_nat_of_le_succ fun r => le_fusionClosureStep pairs (fusionClosure K U pairs r)

theorem mem_fusionClosureStep_mul {pairs : List (A × A)} {S : Submodule K A} {p : A × A}
    (hp : p ∈ pairs) (h1 : p.fst ∈ S) (h2 : p.snd ∈ S) :
    p.fst * p.snd ∈ fusionClosureStep K pairs S :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨p, hp, h1, h2, rfl⟩)

private theorem fusionClosure_eq_of_step_eq (U : Submodule K A) (pairs : List (A × A)) {r : ℕ}
    (hr : fusionClosure K U pairs (r + 1) = fusionClosure K U pairs r) :
    ∀ k, fusionClosure K U pairs (r + k) = fusionClosure K U pairs r
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, fusionClosure_succ, fusionClosure_eq_of_step_eq U pairs hr k]
    exact hr

/-- The algebraic fusion closure chain stabilizes in at most `pairs.length` steps. -/
theorem fusionClosure_stable (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (U : Submodule K A) (pairs : List (A × A)) :
    fusionClosure K U pairs (pairs.length + 1) = fusionClosure K U pairs pairs.length := by
  classical
  let done (r : ℕ) : Finset (Fin pairs.length) :=
    Finset.univ.filter fun i =>
      (pairs.get i).fst * (pairs.get i).snd ∈ fusionClosure K U pairs r
  have hdone_mono : ∀ r, done r ⊆ done (r + 1) := fun r i hi => by
    simp only [done, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fusionClosure_mono U pairs (Nat.le_succ r) hi
  have hstrict : ∀ r, fusionClosure K U pairs (r + 1) ≠ fusionClosure K U pairs r →
      (done r).card < (done (r + 1)).card := by
    intro r hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hdone_mono r, fun heq => hne ?_⟩)
    refine le_antisymm (sup_le le_rfl (Submodule.span_le.mpr ?_)) (le_fusionClosureStep pairs _)
    rintro x ⟨p, hp, h1, h2, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    have hi_next : i ∈ done (r + 1) := by
      simp only [done, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_fusionClosureStep_mul (List.get_mem pairs i) h1 h2
    rw [← heq] at hi_next
    exact (Finset.mem_filter.mp hi_next).right
  by_contra hne_final
  have hall : ∀ r ≤ pairs.length,
      fusionClosure K U pairs (r + 1) ≠ fusionClosure K U pairs r := by
    intro r hr heq
    have h1 := fusionClosure_eq_of_step_eq U pairs heq (pairs.length - r)
    have h2 := fusionClosure_eq_of_step_eq U pairs heq (pairs.length - r + 1)
    rw [Nat.add_sub_cancel' hr] at h1
    rw [← Nat.add_assoc, Nat.add_sub_cancel' hr] at h2
    exact hne_final (h2.trans h1.symm)
  have hgrow : ∀ r ≤ pairs.length + 1, r ≤ (done r).card := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have hlt := hstrict r (hall r (Nat.le_of_succ_le_succ hr))
      have hprev := ih (Nat.le_of_succ_le hr)
      omega
  have hbig := hgrow (pairs.length + 1) le_rfl
  have hbound : (done (pairs.length + 1)).card ≤ pairs.length := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (done (pairs.length + 1))
  omega

/-- Every pair in `pairs` whose factors lie in the stabilized closure has its product there too. -/
theorem mul_mem_fusionClosure_stable {U : Submodule K A} {pairs : List (A × A)} {p : A × A}
    (hp : p ∈ pairs)
    (h1 : p.fst ∈ fusionClosure K U pairs pairs.length)
    (h2 : p.snd ∈ fusionClosure K U pairs pairs.length) :
    p.fst * p.snd ∈ fusionClosure K U pairs pairs.length := by
  rw [← fusionClosure_stable K U pairs]
  exact mem_fusionClosureStep_mul hp h1 h2

/-- Every `MulPairCover` forces `target` into its stabilized fusion closure. -/
theorem mem_fusionClosure_of_mulPairCover {n : ℕ} {target : A} {sources : Fin n → A}
    (c : MulPairCover K target sources) :
    target ∈ fusionClosure K (sourceSpan K sources) c.pairs c.pairs.length := by
  by_contra hnot
  let w : SubspaceWitness K target sources :=
    { subspace := fusionClosure K (sourceSpan K sources) c.pairs c.pairs.length
      one_mem := fusionClosure_mono _ _ (Nat.zero_le _)
        (Submodule.subset_span (Set.mem_insert 1 _))
      source_mem := fun i => fusionClosure_mono _ _ (Nat.zero_le _)
        (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩))
      target_not_mem := hnot }
  obtain ⟨p, hp, h1, h2, h12⟩ := c.covers w
  exact h12 (mul_mem_fusionClosure_stable hp h1 h2)

/-- Conversely, membership in any stage of the fusion closure certifies a `MulPairCover`. -/
theorem exists_mulPairCover_of_mem_fusionClosure {n : ℕ} {target : A} {sources : Fin n → A}
    {pairs : List (A × A)} {r : ℕ}
    (hmem : target ∈ fusionClosure K (sourceSpan K sources) pairs r) :
    ∃ c : MulPairCover K target sources, c.pairs = pairs := by
  refine ⟨⟨pairs, fun w => ?_⟩, rfl⟩
  by_contra hno
  push Not at hno
  have hle : ∀ m, fusionClosure K (sourceSpan K sources) pairs m ≤ w.subspace := by
    intro m
    induction m with
    | zero => exact w.sourceSpan_le
    | succ m ih =>
      refine sup_le ih (Submodule.span_le.mpr fun _ hx => ?_)
      rcases hx with ⟨p, hp, h1, h2, rfl⟩
      exact hno p hp (ih h1) (ih h2)
  exact w.target_not_mem (hle r hmem)

end FusionClosure

/-! ### Exact factor-1 completeness for `Circuit.nonscalarMulCost` -/

section NonscalarCompleteness

variable {K : Type u} [CommRing K] {n : ℕ}

private noncomputable def wirePoly {g : ℕ} (p : Program (arithSignature K) n g) (w : Wire n g) :
    MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w

private theorem range_wirePoly_gate_subset {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    Set.range (wirePoly p) ⊆ Set.range (wirePoly (p.gate line)) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨w.castSucc, Program.trace_gate_castSucc p line _ _ w⟩

private theorem nonscalarMulCost_gate_of_op_ne_mul {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (hne : line.op ≠ .mul) :
    (p.gate line).nonscalarMulCost = p.nonscalarMulCost := by
  rw [Program.nonscalarMulCost_gate]
  have hfalse : ¬ (p.gate line).IsNonscalarMulGate (Fin.last g) := by
    rw [Program.isNonscalarMulGate_iff]
    rintro ⟨hop, -⟩
    rw [Program.lines_gate_last] at hop
    exact hne hop
  simp only [hfalse, ↓reduceIte, add_zero]

private theorem isNonscalarMulGate_gate_last_mul_iff {g : ℕ}
    (p : Program (arithSignature K) n g) (args : Fin 2 → Wire n g) :
    (p.gate ⟨.mul, args⟩).IsNonscalarMulGate (Fin.last g) ↔
      wirePoly p (args 0) ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) ∧
        wirePoly p (args 1) ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) := by
  have hw (idx : Fin 2) (hop : ((p.gate ⟨.mul, args⟩).lines (Fin.last g)).op = .mul) :
      ((p.gate ⟨.mul, args⟩).lines (Fin.last g)).wires
        (Fin.cast (congrArg (arithSignature K).Arity hop).symm idx) = (args idx).castSucc := by
    have h1 : ∀ (l : Line (arithSignature K) n (g + 1)) (h : l.op = .mul),
        l = (⟨.mul, args⟩ : Line (arithSignature K) n g).mapWires Wire.castSucc →
        l.wires (Fin.cast (congrArg (arithSignature K).Arity h).symm idx) =
          (args idx).castSucc := by
      rintro _ _ rfl; rfl
    exact h1 _ hop (Program.lines_gate_last p ⟨.mul, args⟩)
  rw [Program.isNonscalarMulGate_iff]
  refine ⟨fun ⟨hop, h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · rw [hw 0 hop, Program.trace_gate_castSucc] at h0
    rw [hw 1 hop, Program.trace_gate_castSucc] at h1
    exact ⟨h0, h1⟩
  · have hop : ((p.gate ⟨.mul, args⟩).lines (Fin.last g)).op = .mul := by
      rw [Program.lines_gate_last]; rfl
    refine ⟨hop, ?_, ?_⟩
    · rw [hw 0 hop, Program.trace_gate_castSucc]; exact h0
    · rw [hw 1 hop, Program.trace_gate_castSucc]; exact h1

private theorem nonscalarMulCost_gate_scalarMul {g : ℕ} (p : Program (arithSignature K) n g)
    (w0 w1 : Wire n g)
    (hc : wirePoly p w0 ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    (p.gate ⟨.mul, ![w0, w1]⟩).nonscalarMulCost = p.nonscalarMulCost := by
  rw [Program.nonscalarMulCost_gate]
  have hfalse : ¬ (p.gate ⟨.mul, ![w0, w1]⟩).IsNonscalarMulGate (Fin.last g) := by
    rw [isNonscalarMulGate_gate_last_mul_iff]
    exact fun h => h.left hc
  simp only [hfalse, ↓reduceIte, add_zero]

private theorem extend_of_mem_span {g : ℕ} (p : Program (arithSignature K) n g)
    {q : MvPolynomial (Fin n) K} (hq : q ∈ Submodule.span K (Set.range (wirePoly p))) :
    ∀ {g' : ℕ} (p' : Program (arithSignature K) n g'),
      Set.range (wirePoly p) ⊆ Set.range (wirePoly p') →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) n g''),
        p''.nonscalarMulCost = p'.nonscalarMulCost ∧
        Set.range (wirePoly p') ⊆ Set.range (wirePoly p'') ∧
        q ∈ Set.range (wirePoly p'') := by
  refine Submodule.span_induction (p := fun q _ =>
    ∀ {g' : ℕ} (p' : Program (arithSignature K) n g'),
      Set.range (wirePoly p) ⊆ Set.range (wirePoly p') →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) n g''),
        p''.nonscalarMulCost = p'.nonscalarMulCost ∧
        Set.range (wirePoly p') ⊆ Set.range (wirePoly p'') ∧
        q ∈ Set.range (wirePoly p'')) ?_ ?_ ?_ ?_ hq
  · intro x hx g' p' hsub
    exact ⟨g', p', rfl, Set.Subset.rfl, hsub hx⟩
  · intro g' p' _
    refine ⟨g' + 1, p'.gate ⟨.const 0, Fin.elim0⟩,
      nonscalarMulCost_gate_of_op_ne_mul p' _ (by intro h; cases h),
      range_wirePoly_gate_subset p' _, ⟨.gate (Fin.last g'), ?_⟩⟩
    change (p'.gate ⟨.const 0, Fin.elim0⟩).trace _ _ (.gate (Fin.last g')) = 0
    rw [Program.trace_gate_last]; exact map_zero MvPolynomial.C
  · intro x y _ _ ihx ihy g' p' hsub
    obtain ⟨g1, p1, hc1, hsub1, hx1⟩ := ihx p' hsub
    obtain ⟨g2, p2, hc2, hsub2, hy2⟩ := ihy p1 (hsub.trans hsub1)
    obtain ⟨w1, hw1⟩ := hsub2 hx1
    obtain ⟨w2, hw2⟩ := hy2
    refine ⟨g2 + 1, p2.gate ⟨.add, ![w1, w2]⟩,
      (nonscalarMulCost_gate_of_op_ne_mul p2 _ (by intro h; cases h)).trans (hc2.trans hc1),
      (hsub1.trans hsub2).trans (range_wirePoly_gate_subset p2 _), ⟨.gate (Fin.last g2), ?_⟩⟩
    change (p2.gate ⟨.add, ![w1, w2]⟩).trace _ _ (.gate (Fin.last g2)) = x + y
    rw [Program.trace_gate_last]
    simpa only [arithInterpretationWith_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      wirePoly] using congrArg₂ (· + ·) hw1 hw2
  · intro c x _ ihx g' p' hsub
    obtain ⟨g1, p1, hc1, hsub1, ⟨w1, hw1⟩⟩ := ihx p' hsub
    let p2 := p1.gate ⟨.const c, Fin.elim0⟩
    have hc2 : p2.nonscalarMulCost = p1.nonscalarMulCost :=
      nonscalarMulCost_gate_of_op_ne_mul p1 _ (by intro h; cases h)
    have hwc : wirePoly p2 (.gate (Fin.last g1)) = MvPolynomial.C c := by
      change (p1.gate ⟨.const c, Fin.elim0⟩).trace _ _ (.gate (Fin.last g1)) = MvPolynomial.C c
      rw [Program.trace_gate_last]; rfl
    have hwx : wirePoly p2 w1.castSucc = x :=
      (Program.trace_gate_castSucc p1 ⟨.const c, Fin.elim0⟩ _ _ w1).trans hw1
    refine ⟨g1 + 2, p2.gate ⟨.mul, ![.gate (Fin.last g1), w1.castSucc]⟩,
      (nonscalarMulCost_gate_scalarMul p2 _ _ ⟨c, hwc.symm⟩).trans (hc2.trans hc1),
      (hsub1.trans (range_wirePoly_gate_subset p1 _)).trans (range_wirePoly_gate_subset p2 _),
      ⟨.gate (Fin.last (g1 + 1)), ?_⟩⟩
    change (p2.gate ⟨.mul, ![.gate (Fin.last g1), w1.castSucc]⟩).trace _ _
        (.gate (Fin.last (g1 + 1))) = c • x
    rw [Program.trace_gate_last]
    simp only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change wirePoly p2 (.gate (Fin.last g1)) * wirePoly p2 w1.castSucc = c • x
    rw [hwc, hwx, MvPolynomial.smul_eq_C_mul]

private theorem extend_todo_pairs
    (pairs : List (MvPolynomial (Fin n) K × MvPolynomial (Fin n) K))
    (S : Submodule K (MvPolynomial (Fin n) K))
    (todo : List (Fin pairs.length)) (hnodup : todo.Nodup) :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (computed : Finset (Fin pairs.length)),
      p.nonscalarMulCost ≤ computed.card →
      S ≤ Submodule.span K (Set.range (wirePoly p)) →
      (∀ i ∈ computed, (pairs.get i).fst * (pairs.get i).snd ∈
        Submodule.span K (Set.range (wirePoly p))) →
      (∀ i ∈ todo, i ∉ computed ∧ (pairs.get i).fst ∈ S ∧ (pairs.get i).snd ∈ S) →
      ∃ (g' : ℕ) (p' : Program (arithSignature K) n g') (computed' : Finset (Fin pairs.length)),
        p'.nonscalarMulCost ≤ computed'.card ∧
        Set.range (wirePoly p) ⊆ Set.range (wirePoly p') ∧
        (∀ i ∈ computed, i ∈ computed') ∧
        (∀ i ∈ todo, i ∈ computed') ∧
        (∀ i ∈ computed', (pairs.get i).fst * (pairs.get i).snd ∈
          Submodule.span K (Set.range (wirePoly p'))) := by
  induction todo with
  | nil =>
    intro g p computed hcost _ hcomp _
    exact ⟨g, p, computed, hcost, Set.Subset.rfl, fun _ h => h,
      fun _ h => (List.not_mem_nil h).elim, hcomp⟩
  | cons i rest ih =>
    intro g p computed hcost hS hcomp htodo
    rw [List.nodup_cons] at hnodup
    obtain ⟨hi_not_comp, hi1, hi2⟩ := htodo i List.mem_cons_self
    obtain ⟨g1, p1, hc1, hsub1, hmem1⟩ := extend_of_mem_span p (hS hi1) p Set.Subset.rfl
    obtain ⟨g2, p2, hc2, hsub2, ⟨w2, hw2⟩⟩ := extend_of_mem_span p (hS hi2) p1 hsub1
    obtain ⟨w1, hw1⟩ := hsub2 hmem1
    let p3 := p2.gate ⟨.mul, ![w1, w2]⟩
    have hsub13 : Set.range (wirePoly p) ⊆ Set.range (wirePoly p3) :=
      (hsub1.trans hsub2).trans (range_wirePoly_gate_subset p2 _)
    have hprod3 : (pairs.get i).fst * (pairs.get i).snd ∈ Set.range (wirePoly p3) := by
      refine ⟨.gate (Fin.last g2), ?_⟩
      change (p2.gate ⟨.mul, ![w1, w2]⟩).trace _ _ (.gate (Fin.last g2)) = _
      rw [Program.trace_gate_last]
      simpa only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        wirePoly] using congrArg₂ (· * ·) hw1 hw2
    have hcost3 : p3.nonscalarMulCost ≤ (insert i computed).card := by
      rw [Finset.card_insert_of_notMem hi_not_comp]
      have hm : p3.nonscalarMulCost ≤ p2.nonscalarMulCost + 1 := by
        dsimp only [p3]; rw [Program.nonscalarMulCost_gate]; split_ifs <;> omega
      rw [hc2, hc1] at hm; omega
    have hcomp3 : ∀ j ∈ insert i computed, (pairs.get j).fst * (pairs.get j).snd ∈
        Submodule.span K (Set.range (wirePoly p3)) := fun j hj =>
      (Finset.mem_insert.mp hj).elim (fun h => h ▸ Submodule.subset_span hprod3)
        (fun h => Submodule.span_mono hsub13 (hcomp j h))
    have hrest : ∀ j ∈ rest,
        j ∉ insert i computed ∧ (pairs.get j).fst ∈ S ∧ (pairs.get j).snd ∈ S := by
      intro j hj
      obtain ⟨hjc, hj1, hj2⟩ := htodo j (List.mem_cons_of_mem i hj)
      exact ⟨fun hmem => (Finset.mem_insert.mp hmem).elim (fun h => hnodup.left (h ▸ hj)) hjc,
        hj1, hj2⟩
    obtain ⟨g', p', computed', hcost', hsub', hsubc, htodo', hcomp'⟩ :=
      ih hnodup.right p3 (insert i computed) hcost3 (hS.trans (Submodule.span_mono hsub13))
        hcomp3 hrest
    refine ⟨g', p', computed', hcost', hsub13.trans hsub',
      fun j hj => hsubc j (Finset.mem_insert_of_mem hj), fun j hj =>
        (List.mem_cons.mp hj).elim (fun h => h ▸ hsubc i (Finset.mem_insert_self i computed))
          (htodo' j), hcomp'⟩

private theorem compile_fusionClosure
    (pairs : List (MvPolynomial (Fin n) K × MvPolynomial (Fin n) K)) (r : ℕ) :
    ∃ (g : ℕ) (p : Program (arithSignature K) n g) (computed : Finset (Fin pairs.length)),
      p.nonscalarMulCost ≤ computed.card ∧
      fusionClosure K (sourceSpan K (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) pairs r ≤
        Submodule.span K (Set.range (wirePoly p)) ∧
      ∀ i ∈ computed, (pairs.get i).fst * (pairs.get i).snd ∈
        Submodule.span K (Set.range (wirePoly p)) := by
  classical
  induction r with
  | zero =>
    let p0 : Program (arithSignature K) n 1 :=
      (Program.empty : Program (arithSignature K) n 0).gate ⟨.const 1, Fin.elim0⟩
    refine ⟨1, p0, ∅, ?_, Submodule.span_le.mpr fun _ hx => ?_, fun _ h => by cases h⟩
    · rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by intro h; cases h),
        Program.nonscalarMulCost_empty]; exact Nat.zero_le _
    · rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · refine Submodule.subset_span ⟨.gate (Fin.last 0), ?_⟩
        change p0.trace _ _ (.gate (Fin.last 0)) = 1
        rw [Program.trace_gate_last]; exact map_one MvPolynomial.C
      · exact Submodule.subset_span ⟨.input i, rfl⟩
  | succ r ih =>
    obtain ⟨g, p, computed, hcost, hS, hcomp⟩ := ih
    let S := fusionClosure K (sourceSpan K (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))
      pairs r
    let todo : List (Fin pairs.length) :=
      (List.finRange pairs.length).filter fun i =>
        decide (i ∉ computed ∧ (pairs.get i).fst ∈ S ∧ (pairs.get i).snd ∈ S)
    have htodo : ∀ i ∈ todo, i ∉ computed ∧ (pairs.get i).fst ∈ S ∧ (pairs.get i).snd ∈ S :=
      fun i hi => by
        simpa only [todo, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hi
    obtain ⟨g', p', computed', hcost', hsub', hsubc, htodo', hcomp'⟩ :=
      extend_todo_pairs pairs S todo ((List.nodup_finRange pairs.length).filter _)
        p computed hcost hS hcomp htodo
    refine ⟨g', p', computed', hcost',
      sup_le (hS.trans (Submodule.span_mono hsub')) (Submodule.span_le.mpr ?_), hcomp'⟩
    rintro x ⟨q, hq, hq1, hq2, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    by_cases hi : i ∈ computed
    · exact hcomp' i (hsubc i hi)
    · exact hcomp' i (htodo' i (by
        simp only [todo, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨hi, hq1, hq2⟩))

/-- Exact factor-1 compilation of any `MulPairCover` into an arithmetic circuit whose
`nonscalarMulCost` is at most `c.pairs.length`. -/
theorem exists_circuit_nonscalarMulCost_le_of_mulPairCover {f : MvPolynomial (Fin n) K}
    (c : MulPairCover K f MvPolynomial.X) :
    ∃ circ : Circuit (arithSignature K) n 1,
      circ.polynomial 0 = f ∧ circ.nonscalarMulCost ≤ c.pairs.length := by
  obtain ⟨g, p, computed, hcost, hS, -⟩ := compile_fusionClosure c.pairs c.pairs.length
  obtain ⟨g', p', hc', -, ⟨wout, hwout⟩⟩ :=
    extend_of_mem_span p (hS (mem_fusionClosure_of_mulPairCover c)) p Set.Subset.rfl
  refine ⟨⟨p', fun _ => wout⟩, hwout, ?_⟩
  rw [Circuit.nonscalarMulCost_eq, hc']
  exact hcost.trans (by simpa only [Fintype.card_fin] using Finset.card_le_univ computed)

private noncomputable def nonscalarMulPairs :
    {g : ℕ} → Program (arithSignature K) n g →
    List (MvPolynomial (Fin n) K × MvPolynomial (Fin n) K)
  | _, .empty => []
  | _, .gate p line =>
    letI := Classical.propDecidable
    match line with
    | ⟨.mul, wires⟩ =>
      if wirePoly p (wires 0) ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) ∧
          wirePoly p (wires 1) ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) then
        (wirePoly p (wires 0), wirePoly p (wires 1)) :: nonscalarMulPairs p
      else
        nonscalarMulPairs p
    | ⟨.add, _⟩ | ⟨.const _, _⟩ => nonscalarMulPairs p

private theorem length_nonscalarMulPairs {g : ℕ} (p : Program (arithSignature K) n g) :
    (nonscalarMulPairs p).length = p.nonscalarMulCost := by
  classical
  induction p with
  | empty => rw [Program.nonscalarMulCost_empty]; rfl
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    cases op with
    | const _ =>
      rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by intro h; cases h)]; exact ih
    | add =>
      rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by intro h; cases h)]; exact ih
    | mul =>
      rw [Program.nonscalarMulCost_gate]; dsimp only [nonscalarMulPairs]
      have hiff := isNonscalarMulGate_gate_last_mul_iff p wires
      split_ifs with h1 h2 h2
      · simp only [List.length_cons, ih]
      · exact absurd (hiff.mpr h1) h2
      · exact absurd (hiff.mp h2) h1
      · simp only [add_zero, ih]

private theorem trace_mem_of_preserves_nonscalarMulPairs {g : ℕ}
    (p : Program (arithSignature K) n g) (V : Submodule K (MvPolynomial (Fin n) K))
    (h1 : (1 : MvPolynomial (Fin n) K) ∈ V) (hx : ∀ i : Fin n, MvPolynomial.X i ∈ V)
    (hno : ∀ pair ∈ nonscalarMulPairs p, pair.fst ∈ V → pair.snd ∈ V → pair.fst * pair.snd ∈ V) :
    ∀ u : Wire n g, wirePoly p u ∈ V := by
  induction p with
  | empty =>
    intro u; cases u with
    | input i => exact hx i
    | gate k => exact k.elim0
  | gate p line ih =>
    have ihp := ih fun pair hp => hno pair (by
      rcases line with ⟨op, _⟩; cases op with
      | const _ | add => exact hp
      | mul =>
        dsimp only [nonscalarMulPairs]
        split_ifs <;> [exact List.mem_cons_of_mem _ hp; exact hp])
    intro u; cases u with
    | input i => exact hx i
    | gate k =>
      induction k using Fin.lastCases with
      | cast j =>
        change (p.gate line).trace _ _ (Wire.gate j).castSucc ∈ V
        rw [Program.trace_gate_castSucc]; exact ihp (.gate j)
      | last =>
        change (p.gate line).trace _ _ (.gate (Fin.last _)) ∈ V
        rw [Program.trace_gate_last]
        rcases line with ⟨op, wires⟩
        cases op with
        | const r =>
          change MvPolynomial.C r ∈ V
          rw [← mul_one (MvPolynomial.C r), ← MvPolynomial.smul_eq_C_mul]
          exact V.smul_mem r h1
        | add => exact V.add_mem (ihp (wires 0)) (ihp (wires 1))
        | mul =>
          change wirePoly p (wires 0) * wirePoly p (wires 1) ∈ V
          by_cases hc0 : wirePoly p (wires 0) ∈
              Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
          · rcases hc0 with ⟨r, hr⟩
            rw [← hr, ← MvPolynomial.smul_eq_C_mul]; exact V.smul_mem r (ihp (wires 1))
          · by_cases hc1 : wirePoly p (wires 1) ∈
                Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
            · rcases hc1 with ⟨r, hr⟩
              rw [← hr, mul_comm, ← MvPolynomial.smul_eq_C_mul]
              exact V.smul_mem r (ihp (wires 0))
            · refine hno (wirePoly p (wires 0), wirePoly p (wires 1)) ?_
                (ihp (wires 0)) (ihp (wires 1))
              dsimp only [nonscalarMulPairs]
              simp only [hc0, hc1, not_false_eq_true, and_self, ↓reduceIte]
              exact List.mem_cons_self

/-- Every arithmetic circuit computing `f` yields a `MulPairCover` of length `c.nonscalarMulCost`.
-/
theorem exists_mulPairCover_of_circuit {f : MvPolynomial (Fin n) K}
    (c : Circuit (arithSignature K) n 1) (hc : c.polynomial 0 = f) :
    ∃ mc : MulPairCover K f MvPolynomial.X, mc.pairs.length = c.nonscalarMulCost := by
  refine ⟨⟨nonscalarMulPairs c.program, fun w => ?_⟩, ?_⟩
  · by_contra hno
    push Not at hno
    exact w.target_not_mem (hc ▸ trace_mem_of_preserves_nonscalarMulPairs c.program w.subspace
      w.one_mem w.source_mem hno (c.outputs 0))
  · rw [Circuit.nonscalarMulCost_eq]; exact length_nonscalarMulPairs c.program

/-- **Exact factor-1 completeness of algebraic subspace fusion**: over every commutative ring `K`,
`mulPairCoverComplexity K f MvPolynomial.X` equals the minimum `Circuit.nonscalarMulCost` of any
arithmetic circuit computing `f` formally. -/
theorem mulPairCoverComplexity_eq_nonscalarMulComplexity (f : MvPolynomial (Fin n) K) :
    mulPairCoverComplexity K f MvPolynomial.X =
      ⨅ c : {c : Circuit (arithSignature K) n 1 // c.polynomial 0 = f},
        (c.val.nonscalarMulCost : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine ENat.le_iInf_subtype_natCast_iff.mpr fun c hc => ?_
    obtain ⟨mc, hlen⟩ := exists_mulPairCover_of_circuit c hc
    exact (mulPairCoverComplexity_le mc).trans_eq (congrArg Nat.cast hlen)
  · refine le_mulPairCoverComplexity_iff.mpr fun mc => ?_
    obtain ⟨c, hc, hcost⟩ := exists_circuit_nonscalarMulCost_le_of_mulPairCover mc
    exact (ENat.iInf_subtype_natCast_le
      (d := fun c : Circuit (arithSignature K) n 1 => c.nonscalarMulCost) hc).trans
      (Nat.cast_le.mpr hcost)

end NonscalarCompleteness

/-! ### Homomorphism transport, quotient ideals, and 2-jet Hessian recovery -/

section HomomorphismAndHessian

variable {K : Type u} [CommRing K] {A : Type v} {B : Type w}
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {n : ℕ}

private def algHomFusionHom (φ : A →ₐ[K] B) :
    Homomorphism (arithInterpretationWith K (algebraMap K A))
      (arithInterpretationWith K (algebraMap K B)) where
  map := φ
  homomorphic op args := by
    cases op with
    | add => exact map_add φ (args 0) (args 1)
    | mul => exact map_mul φ (args 0) (args 1)
    | const c => exact φ.commutes c

private def comapSubspaceWitness (φ : A →ₐ[K] B) {target : A} {sources : Fin n → A}
    (w : SubspaceWitness K (φ target) (φ ∘ sources)) :
    SubspaceWitness K target sources where
  subspace := w.subspace.comap φ.toLinearMap
  one_mem := by change φ 1 ∈ w.subspace; rw [map_one]; exact w.one_mem
  source_mem i := w.source_mem i
  target_not_mem := w.target_not_mem

/-- Algebra homomorphisms cannot increase `mulPairCoverComplexity`, proved directly via
`Cslib.Circuits.Fusion.coverComplexity_le_comap`. -/
theorem mulPairCoverComplexity_map_le (φ : A →ₐ[K] B) (target : A) (sources : Fin n → A) :
    mulPairCoverComplexity K (φ target) (φ ∘ sources) ≤
      mulPairCoverComplexity K target sources := by
  rw [mulPairCoverComplexity_eq_fusionCoverComplexity,
    mulPairCoverComplexity_eq_fusionCoverComplexity]
  refine (coverComplexity_le_comap (algHomFusionHom φ)
    (fun w : SubspaceWitness K (φ target) (φ ∘ sources) => fun y => y ∈ w.subspace)
    ArithOp.mulCost).trans (le_coverComplexity_iff.mpr fun c => ?_)
  exact coverComplexity_le
    { size := c.size, atoms := c.atoms, isCover := fun w => c.isCover (comapSubspaceWitness φ w) }
    ArithOp.mulCost

/-- Passing to any quotient `A ⧸ I` cannot increase `mulPairCoverComplexity`. -/
theorem mulPairCoverComplexity_quotient_le (I : Ideal A) (target : A) (sources : Fin n → A) :
    mulPairCoverComplexity K (Ideal.Quotient.mkₐ K I target)
      (Ideal.Quotient.mkₐ K I ∘ sources) ≤
      mulPairCoverComplexity K target sources :=
  mulPairCoverComplexity_map_le (Ideal.Quotient.mkₐ K I) target sources

/-- **2-jet Hessian lower bound directly from algebraic subspace fusion**: at every point, half
the Hessian rank (rounded up) lower-bounds `mulPairCoverComplexity` (and therefore
`Circuit.nonscalarMulCost`). -/
theorem hessian_rank_ceilDiv_two_le_mulPairCoverComplexity {F : Type u} [Field F] {n : ℕ}
    (point : Fin n → F) (f : MvPolynomial (Fin n) F) :
    (((MvPolynomial.hessian point f).rank ⌈/⌉ 2 : ℕ) : ℕ∞) ≤
      mulPairCoverComplexity F f MvPolynomial.X := by
  refine le_mulPairCoverComplexity_iff.mpr fun c => ?_
  let inter (p : MvPolynomial (Fin n) F × MvPolynomial (Fin n) F) :
      (Fin n → F) →ₗ[F] (Fin n → F) :=
    Matrix.toLin'
      (Matrix.vecMulVec (MvPolynomial.gradient point p.fst) (MvPolynomial.gradient point p.snd) +
        Matrix.vecMulVec (MvPolynomial.gradient point p.snd) (MvPolynomial.gradient point p.fst))
  let family : Fin c.pairs.length → ((Fin n → F) →ₗ[F] (Fin n → F)) :=
    fun i => inter (c.pairs.get i)
  let S : Submodule F ((Fin n → F) →ₗ[F] (Fin n → F)) := Submodule.span F (Set.range family)
  have hsmul : ∀ (r : F) (g : MvPolynomial (Fin n) F),
      MvPolynomial.hessian point (r • g) = r • MvPolynomial.hessian point g := fun r g => by
    ext i j
    simp only [MvPolynomial.hessian, Matrix.smul_apply, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, smul_eq_mul]
  let Hlin : MvPolynomial (Fin n) F →ₗ[F] ((Fin n → F) →ₗ[F] (Fin n → F)) :=
    { toFun := fun g => Matrix.toLin' (MvPolynomial.hessian point g)
      map_add' := fun g h => by simp only [MvPolynomial.hessian_add, map_add]
      map_smul' := fun r g => by simp only [hsmul, map_smul, RingHom.id_apply] }
  have hf_mem : Matrix.toLin' (MvPolynomial.hessian point f) ∈ S := by
    by_contra hnot
    let w : SubspaceWitness F f MvPolynomial.X :=
      { subspace := S.comap Hlin
        one_mem := by
          change Matrix.toLin' (MvPolynomial.hessian point 1) ∈ S
          rw [← map_one MvPolynomial.C, MvPolynomial.hessian_C, map_zero]; exact S.zero_mem
        source_mem := fun i => by
          change Matrix.toLin' (MvPolynomial.hessian point (MvPolynomial.X i)) ∈ S
          rw [MvPolynomial.hessian_X, map_zero]; exact S.zero_mem
        target_not_mem := hnot }
    obtain ⟨p, hp, h1, h2, h12⟩ := c.covers w
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    apply h12
    change Matrix.toLin' (MvPolynomial.hessian point (p.fst * p.snd)) ∈ S
    rw [MvPolynomial.hessian_mul, map_add, map_add, map_smul, map_smul]
    exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2))
      (Submodule.subset_span ⟨i, by simp only [family, hi, inter]⟩)
  have hrank_inter (i : Fin c.pairs.length) : (family i).rank ≤ (2 : ℕ) := by
    have houter (a b : Fin n → F) : (Matrix.toLin' (Matrix.vecMulVec a b)).rank ≤ 1 := by
      rw [← Matrix.natCast_rank_eq_rank_toLin']; exact_mod_cast Matrix.rank_vecMulVec_le a b
    dsimp only [family, inter]; rw [map_add]
    exact (LinearMap.rank_add_le _ _).trans <| by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using add_le_add (houter _ _) (houter _ _)
  have hrank := LinearMap.rank_le_sum_of_mem_span_range
    (Matrix.toLin' (MvPolynomial.hessian point f)) family (fun _ => 2) hf_mem hrank_inter
  rw [← Matrix.natCast_rank_eq_rank_toLin', ← Nat.cast_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm] at hrank
  have hnat : (MvPolynomial.hessian point f).rank ≤ 2 * c.pairs.length := by exact_mod_cast hrank
  exact_mod_cast (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mpr
    (by simpa only [mul_comm] using hnat)

end HomomorphismAndHessian

/-! ### Codimension-1 hyperplane fusion and the sharp `k = |K|` dichotomy -/

/-- A codimension-1 (hyperplane) witness given by a `K`-linear functional vanishing on `1` and all
`sources` while taking a nonzero value on `target`. -/
structure HyperplaneWitness (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (target : A) (sources : Fin n → A) where
  /-- Witnessing `K`-linear functional whose kernel separates `sources` from `target`. -/
  functional : Module.Dual K A
  /-- The functional vanishes on `1` (and hence on all scalars). -/
  map_one : functional 1 = 0
  /-- The functional vanishes on every supplied source. -/
  map_source : ∀ i : Fin n, functional (sources i) = 0
  /-- The functional does not vanish on `target`. -/
  map_target_ne_zero : functional target ≠ 0

/-- A finite list of multiplication pairs defeating every `HyperplaneWitness` separating `1` and
`sources` from `target`. -/
structure HyperplanePairCover (K : Type u) [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (target : A) (sources : Fin n → A) where
  /-- Multiplication pairs `(p, q)` in the cover. -/
  pairs : List (A × A)
  /-- Every hyperplane witness is broken by some listed pair. -/
  covers : ∀ w : HyperplaneWitness K target sources,
    ∃ p ∈ pairs, w.functional p.fst = 0 ∧ w.functional p.snd = 0 ∧
      w.functional (p.fst * p.snd) ≠ 0

/-- Minimum length of a `HyperplanePairCover` for `target` from `sources`, or `⊤` if none exists.
-/
noncomputable def hyperplanePairCoverComplexity (K : Type u) [CommRing K] {A : Type v}
    [CommRing A] [Algebra K A] {n : ℕ} (target : A) (sources : Fin n → A) : ℕ∞ :=
  ⨅ c : HyperplanePairCover K target sources, (c.pairs.length : ℕ∞)

section HyperplaneDichotomy

variable {K : Type u}

/-- Every `HyperplaneWitness` defines a `SubspaceWitness` via its kernel. -/
@[expose] def HyperplaneWitness.toSubspaceWitness [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] {n : ℕ} {target : A} {sources : Fin n → A}
    (w : HyperplaneWitness K target sources) : SubspaceWitness K target sources where
  subspace := LinearMap.ker w.functional
  one_mem := w.map_one
  source_mem := w.map_source
  target_not_mem := w.map_target_ne_zero

/-- Every `MulPairCover` is in particular a `HyperplanePairCover`. -/
@[expose] def MulPairCover.toHyperplanePairCover [CommRing K] {A : Type v} [CommRing A]
    [Algebra K A] {n : ℕ} {target : A} {sources : Fin n → A}
    (c : MulPairCover K target sources) : HyperplanePairCover K target sources where
  pairs := c.pairs
  covers w := c.covers w.toSubspaceWitness

/-- Hyperplane cover complexity never exceeds subspace cover complexity. -/
theorem hyperplanePairCoverComplexity_le_mulPairCoverComplexity [CommRing K] {A : Type v}
    [CommRing A] [Algebra K A] {n : ℕ} (target : A) (sources : Fin n → A) :
    hyperplanePairCoverComplexity K target sources ≤
      mulPairCoverComplexity K target sources :=
  le_mulPairCoverComplexity_iff.mpr fun c =>
    iInf_le (fun h : HyperplanePairCover K target sources => (h.pairs.length : ℕ∞))
      c.toHyperplanePairCover

/-- Over any field `K`, a vector space `V` is never covered by `≤ ENat.card K` proper subspaces. -/
private theorem exists_notMem_of_card_le_enatCard [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (s : Finset (Submodule K V)) (hproper : ∀ H ∈ s, H ≠ ⊤)
    (hcard : (s.card : ℕ∞) ≤ ENat.card K) :
    ∃ v : V, ∀ H ∈ s, v ∉ H := by
  classical
  induction hsz : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨H0, hH0⟩
    · exact ⟨0, fun _ h => by cases h⟩
    · let t := s.erase H0
      have ht_card : t.card + 1 = m := hsz ▸ Finset.card_erase_add_one hH0
      obtain ⟨a, ha⟩ := ih t.card (by omega) t (fun H hH => hproper H (Finset.mem_of_mem_erase hH))
        ((Nat.cast_le.mpr (by omega : t.card ≤ s.card)).trans hcard) rfl
      by_cases ha0 : a ∈ H0
      · have hb_ex : ∃ b : V, b ∉ H0 := by
          by_contra hall; push Not at hall
          exact hproper H0 hH0 (eq_top_iff.mpr fun x _ => hall x)
        obtain ⟨b, hb⟩ := hb_ex
        by_contra hcov; push Not at hcov
        have hline : ∀ c : K, ∃ H ∈ t, b + c • a ∈ H := fun c => by
          obtain ⟨H, hHs, hmem⟩ := hcov (b + c • a)
          refine ⟨H, Finset.mem_erase.mpr ⟨fun hEq => hb ?_, hHs⟩, hmem⟩
          rw [hEq] at hmem
          simpa only [add_sub_cancel_right] using Submodule.sub_mem H0 hmem (H0.smul_mem c ha0)
        choose f hf_mem hf_in using hline
        have hf_inj : Function.Injective (fun c : K => (⟨f c, hf_mem c⟩ : {H // H ∈ t})) := by
          intro c1 c2 heq
          have hf_eq : f c1 = f c2 := congrArg Subtype.val heq
          by_contra hne
          have hdiff : (c1 - c2) • a ∈ f c1 := by
            have hsub := Submodule.sub_mem (f c1) (hf_in c1) (hf_eq ▸ hf_in c2)
            simpa only [add_sub_add_left_eq_sub, sub_smul] using hsub
          have ha_in := (f c1).smul_mem (c1 - c2)⁻¹ hdiff
          rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at ha_in
          exact ha (f c1) (hf_mem c1) ha_in
        let e := Fintype.equivFin {H // H ∈ t}
        have hcomp_inj := e.injective.comp hf_inj
        have : Finite K := Finite.of_injective _ hcomp_inj
        let : Fintype K := Fintype.ofFinite K
        have hle : Fintype.card K ≤ t.card := by
          simpa only [Fintype.card_fin, Fintype.card_coe] using
            Fintype.card_le_of_injective _ hcomp_inj
        rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hcard; omega
      · exact ⟨a, fun H hH => by
          by_cases hEq : H = H0
          · exact hEq ▸ ha0
          · exact ha H (Finset.mem_erase.mpr ⟨hEq, hH⟩)⟩

/-- Given a subspace `S` and `x ∉ S`, there is a `K`-linear functional vanishing on `S` and
nonzero on `x`. -/
private theorem exists_dual_vanishing_ne_zero [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    (S : Submodule K A) {x : A} (hx : x ∉ S) :
    ∃ ℓ : Module.Dual K A, S ≤ LinearMap.ker ℓ ∧ ℓ x ≠ 0 := by
  let q : A ⧸ S := S.mkQ x
  have hq : q ≠ 0 := fun h0 => hx ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span K ({q} : Set (A ⧸ S)))
  let proj := Submodule.projectionOnto (Submodule.span K ({q} : Set (A ⧸ S))) T hT
  let coord := (LinearEquiv.toSpanNonzeroSingleton K (A ⧸ S) q hq).symm.toLinearMap
  refine ⟨(coord.comp proj).comp S.mkQ, fun y hy => ?_, ?_⟩
  · change coord (proj (S.mkQ y)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero, map_zero]
  · change coord (proj q) ≠ 0
    have hq_mem : q ∈ Submodule.span K ({q} : Set (A ⧸ S)) :=
      Submodule.subset_span (Set.mem_singleton q)
    rw [Submodule.projectionOnto_apply_left hT ⟨q, hq_mem⟩]
    have h1 : LinearEquiv.toSpanNonzeroSingleton K (A ⧸ S) q hq 1 = ⟨q, hq_mem⟩ := by
      ext; simp only [LinearEquiv.toSpanNonzeroSingleton_apply, one_smul]
    rw [← h1]
    change (LinearEquiv.toSpanNonzeroSingleton K (A ⧸ S) q hq).symm _ ≠ 0
    rw [(LinearEquiv.toSpanNonzeroSingleton K (A ⧸ S) q hq).symm_apply_apply 1]
    exact one_ne_zero

/-- **Completeness of hyperplane fusion below `|K|`**: if `c` is a `HyperplanePairCover` of length
strictly less than `ENat.card K` (in particular, any finite cover over an infinite field), then
`target` lies in the static fusion closure of `c.pairs`. -/
theorem mem_fusionClosure_of_hyperplanePairCover_of_lt_card [Field K] {A : Type v} [CommRing A]
    [Algebra K A] {n : ℕ} {target : A} {sources : Fin n → A}
    (c : HyperplanePairCover K target sources)
    (hcard : (c.pairs.length : ℕ∞) < ENat.card K) :
    target ∈ fusionClosure K (sourceSpan K sources) c.pairs c.pairs.length := by
  classical
  by_contra hnot
  let S := fusionClosure K (sourceSpan K sources) c.pairs c.pairs.length
  let V : Submodule K (Module.Dual K A) :=
    { carrier := {ℓ | S ≤ LinearMap.ker ℓ}
      add_mem' := fun {ℓ1 ℓ2} h1 h2 x hx => by change ℓ1 x + ℓ2 x = 0; rw [h1 hx, h2 hx, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r {ℓ} hℓ x hx => by change r * ℓ x = 0; rw [hℓ hx, mul_zero] }
  let evalAt (y : A) : V →ₗ[K] K :=
    { toFun := fun ℓ => ℓ.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Htarget : Submodule K V := LinearMap.ker (evalAt target)
  let badIdx : Finset (Fin c.pairs.length) :=
    Finset.univ.filter fun i => (c.pairs.get i).fst ∉ S ∨ (c.pairs.get i).snd ∉ S
  let pairKer (i : Fin c.pairs.length) : Submodule K V :=
    LinearMap.ker (evalAt (c.pairs.get i).fst) ⊓ LinearMap.ker (evalAt (c.pairs.get i).snd)
  let s : Finset (Submodule K V) := insert Htarget (badIdx.image pairKer)
  have hs_proper : ∀ H ∈ s, H ≠ ⊤ := by
    intro H hH htop
    rcases Finset.mem_insert.mp hH with rfl | himg
    · obtain ⟨ℓ, hℓS, hℓt⟩ := exists_dual_vanishing_ne_zero S hnot
      exact hℓt (show (⟨ℓ, hℓS⟩ : V) ∈ Htarget from htop ▸ Submodule.mem_top)
    · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).right with h1 | h2
      · obtain ⟨ℓ, hℓS, hℓ1⟩ := exists_dual_vanishing_ne_zero S h1
        exact hℓ1 (show (⟨ℓ, hℓS⟩ : V) ∈ pairKer i from htop ▸ Submodule.mem_top).left
      · obtain ⟨ℓ, hℓS, hℓ2⟩ := exists_dual_vanishing_ne_zero S h2
        exact hℓ2 (show (⟨ℓ, hℓS⟩ : V) ∈ pairKer i from htop ▸ Submodule.mem_top).right
  have hs_card_le : s.card ≤ c.pairs.length + 1 := by
    have h1 : s.card ≤ (badIdx.image pairKer).card + 1 := Finset.card_insert_le _ _
    have h2 : (badIdx.image pairKer).card ≤ badIdx.card := Finset.card_image_le
    have h3 : badIdx.card ≤ c.pairs.length := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ badIdx
    omega
  have hs_enat : (s.card : ℕ∞) ≤ ENat.card K :=
    (Nat.cast_le.mpr hs_card_le).trans
      (by simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hcard)
  obtain ⟨⟨ℓ, hℓS⟩, hℓ_avoid⟩ :=
    exists_notMem_of_card_le_enatCard (K := K) (V := ↥V) s hs_proper hs_enat
  let hw : HyperplaneWitness K target sources :=
    { functional := ℓ
      map_one := hℓS (fusionClosure_mono _ _ (Nat.zero_le _)
        (Submodule.subset_span (Set.mem_insert 1 _)))
      map_source := fun i => hℓS (fusionClosure_mono _ _ (Nat.zero_le _)
        (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩)))
      map_target_ne_zero := hℓ_avoid Htarget (Finset.mem_insert_self _ _) }
  obtain ⟨p, hp, hp1, hp2, hp12⟩ := c.covers hw
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  by_cases hgood : (c.pairs.get i).fst ∈ S ∧ (c.pairs.get i).snd ∈ S
  · exact hp12 (hℓS (hi ▸ mul_mem_fusionClosure_stable (List.get_mem c.pairs i) hgood.left
      hgood.right))
  · have hi_bad : i ∈ badIdx := by
      simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact not_and_or.mp hgood
    exact hℓ_avoid (pairKer i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pairKer hi_bad))
      ⟨by change ℓ (c.pairs.get i).fst = 0; rw [hi]; exact hp1,
       by change ℓ (c.pairs.get i).snd = 0; rw [hi]; exact hp2⟩

/-- Truncated at `ENat.card K`, hyperplane cover complexity coincides with full subspace cover
complexity over every field `K`. -/
theorem min_hyperplanePairCoverComplexity_eq_min [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {n : ℕ} (target : A) (sources : Fin n → A) :
    min (hyperplanePairCoverComplexity K target sources) (ENat.card K) =
      min (mulPairCoverComplexity K target sources) (ENat.card K) := by
  refine le_antisymm
    (min_le_min_right _ (hyperplanePairCoverComplexity_le_mulPairCoverComplexity target sources)) ?_
  by_cases hlt : hyperplanePairCoverComplexity K target sources < ENat.card K
  · have : Nonempty (HyperplanePairCover K target sources) :=
      ENat.iInf_natCast_ne_top.mp (ne_top_of_lt hlt)
    obtain ⟨c, hc⟩ := ENat.exists_eq_iInf
      (fun c : HyperplanePairCover K target sources => (c.pairs.length : ℕ∞))
    obtain ⟨mc, hmc⟩ := exists_mulPairCover_of_mem_fusionClosure
      (mem_fusionClosure_of_hyperplanePairCover_of_lt_card c (hc.trans_lt hlt))
    exact min_le_min_right _ ((mulPairCoverComplexity_le mc).trans_eq (by rw [hmc]; exact hc))
  · push Not at hlt
    exact le_min ((min_le_right _ _).trans hlt) (min_le_right _ _)

/-- Over every infinite field `K`, hyperplane fusion complexity equals full subspace fusion
complexity unconditionally. -/
theorem hyperplanePairCoverComplexity_eq_mulPairCoverComplexity_of_infinite [Field K] [Infinite K]
    {A : Type v} [CommRing A] [Algebra K A] {n : ℕ} (target : A) (sources : Fin n → A) :
    hyperplanePairCoverComplexity K target sources =
      mulPairCoverComplexity K target sources := by
  have h := min_hyperplanePairCoverComplexity_eq_min (K := K) target sources
  simpa only [ENat.card_eq_top_of_infinite, min_top_right] using h

/-- **Universal sharp breakdown of hyperplane fusion at `k = Fintype.card K`**: for every finite
field `K` and irreducible quadratic parameters `a, b : K`, inside
`DualNumber (QuadraticAlgebra K a b)` the target `ε` is uncomputable from `ω`
(`mulPairCoverComplexity = ⊤`) yet has exact `hyperplanePairCoverComplexity = Fintype.card K`,
witnessed by an explicit cover of length `Fintype.card K`. -/
theorem exists_hyperplanePairCover_of_uncomputable_dualQuad [Field K] [Fintype K]
    {a b : K} (hirred : ∀ x : K, x * x ≠ a + b * x) :
    let E := QuadraticAlgebra K a b
    let target : DualNumber E := DualNumber.eps
    let sources : Fin 1 → DualNumber E := fun _ => TrivSqZeroExt.inl QuadraticAlgebra.omega
    mulPairCoverComplexity K target sources = ⊤ ∧
      hyperplanePairCoverComplexity K target sources = (Fintype.card K : ℕ∞) ∧
      ∃ c : HyperplanePairCover K target sources, c.pairs.length = Fintype.card K := by
  intro E target sources
  let U : Submodule K (DualNumber E) :=
    { carrier := {x | x.snd = 0}
      add_mem' := fun {x y} hx hy => by change x.snd + y.snd = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx => by change r • x.snd = 0; rw [hx, smul_zero] }
  let wU : SubspaceWitness K target sources :=
    { subspace := U, one_mem := rfl, source_mem := fun _ => rfl
      target_not_mem := fun h => one_ne_zero (congrArg QuadraticAlgebra.re h) }
  have hno_mul : IsEmpty (MulPairCover K target sources) := ⟨fun mc => by
    obtain ⟨p, -, hp1, hp2, hp12⟩ := mc.covers wU
    apply hp12
    change p.fst.fst * p.snd.snd + p.fst.snd * p.snd.fst = 0
    rw [hp1, hp2, mul_zero, zero_mul, add_zero]⟩
  have hmul_top : mulPairCoverComplexity K target sources = ⊤ := by
    simp only [mulPairCoverComplexity, iInf_of_empty]
  let pairOf (c : K) : DualNumber E × DualNumber E :=
    (TrivSqZeroExt.inr (QuadraticAlgebra.omega + algebraMap K E c),
      TrivSqZeroExt.inl QuadraticAlgebra.omega)
  let cover : HyperplanePairCover K target sources :=
    { pairs := Finset.univ.toList.map pairOf
      covers := fun w => by
        let ℓ := w.functional
        let α : K := ℓ (TrivSqZeroExt.inr (1 : E))
        let β : K := ℓ (TrivSqZeroExt.inr (QuadraticAlgebra.omega : E))
        have hα : α ≠ 0 := w.map_target_ne_zero
        let c : K := -(β / α)
        refine ⟨pairOf c, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩,
          ?_, w.map_source (0 : Fin 1), ?_⟩
        · have hinr : (TrivSqZeroExt.inr (QuadraticAlgebra.omega + algebraMap K E c) :
              DualNumber E) =
              TrivSqZeroExt.inr (QuadraticAlgebra.omega : E) + c • TrivSqZeroExt.inr (1 : E) := by
            rw [Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.inr_add, TrivSqZeroExt.inr_smul]
          change ℓ (TrivSqZeroExt.inr (QuadraticAlgebra.omega + algebraMap K E c)) = 0
          rw [hinr, map_add, map_smul, smul_eq_mul]
          dsimp only [c, α, β]
          rw [neg_mul, div_mul_cancel₀ _ hα, add_neg_cancel]
        · have hprod :
              TrivSqZeroExt.inr (QuadraticAlgebra.omega + algebraMap K E c) *
                TrivSqZeroExt.inl (QuadraticAlgebra.omega : E) =
              a • TrivSqZeroExt.inr (1 : E) +
                (b + c) • TrivSqZeroExt.inr (QuadraticAlgebra.omega : E) := by
            have hE : (QuadraticAlgebra.omega + algebraMap K E c) *
                (QuadraticAlgebra.omega : E) =
                a • (1 : E) + (b + c) • (QuadraticAlgebra.omega : E) := by
              rw [add_mul, QuadraticAlgebra.omega_mul_omega_eq_add, Algebra.algebraMap_eq_smul_one,
                smul_mul_assoc, one_mul, add_assoc, ← add_smul]
            apply TrivSqZeroExt.ext
            · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inl,
                zero_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, smul_zero, add_zero]
            · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
                TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, mul_zero, zero_add,
                TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, hE]
          change ℓ (TrivSqZeroExt.inr (QuadraticAlgebra.omega + algebraMap K E c) *
            TrivSqZeroExt.inl QuadraticAlgebra.omega) ≠ 0
          rw [hprod, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hβ : β = -(c * α) := by
            dsimp only [c, α, β]; rw [neg_mul, div_mul_cancel₀ _ hα, neg_neg]
          change a * α + (b + c) * β ≠ 0
          rw [hβ, show a * α + (b + c) * -(c * α) = ((a + b * (-c)) - (-c) * (-c)) * α by ring]
          exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (hirred (-c)))) hα }
  have hlen : cover.pairs.length = Fintype.card K := by
    simp only [cover, List.length_map, Finset.length_toList, Finset.card_univ]
  have hhyp_eq : hyperplanePairCoverComplexity K target sources = (Fintype.card K : ℕ∞) := by
    refine le_antisymm ((iInf_le _ cover).trans_eq (congrArg Nat.cast hlen)) ?_
    have hmin := min_hyperplanePairCoverComplexity_eq_min (K := K) target sources
    rw [hmul_top, min_top_left, ENat.card_eq_coe_fintype_card] at hmin
    exact hmin ▸ min_le_left _ _
  exact ⟨hmul_top, hhyp_eq, cover, hlen⟩

end HyperplaneDichotomy

/-! ### Barriers against naive ideal and point-evaluation algebraic fusion -/

section Barriers

variable {K : Type u}

/-- **Barrier 1 (Naive ideal multiplication-fusion vacuity)**: every `.mul` atom preserves
membership in any ideal `I` of `A` (while requiring `1 ∈ I` forces `I = ⊤`). -/
theorem ideal_mulAtom_preserves [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (I : Ideal A) (args : Fin 2 → A) :
    (⟨.mul, args⟩ : Atom (arithSignature K) A).Preserves
      (arithInterpretationWith K (algebraMap K A)) (· ∈ I) :=
  fun hargs => I.mul_mem_right (args 1) (hargs 0)

/-- An additive pair cover for point-evaluation prime-ideal complements `P_a(g) := (g(a) ≠ 0)`
over all roots `a ∈ V(f)`. -/
structure PointEvalAddCover [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K) where
  /-- Addition pairs `(p, q)` in the cover. -/
  pairs : List (MvPolynomial (Fin n) K × MvPolynomial (Fin n) K)
  /-- Every root of `f` is broken by some listed addition pair. -/
  covers : ∀ a : Fin n → K, MvPolynomial.eval a f = 0 →
    ∃ p ∈ pairs, MvPolynomial.eval a p.fst ≠ 0 ∧ MvPolynomial.eval a p.snd ≠ 0 ∧
      MvPolynomial.eval a (p.fst + p.snd) = 0

/-- Minimum length of a `PointEvalAddCover` for `f`. -/
noncomputable def pointEvalAddCoverComplexity [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ c : PointEvalAddCover f, (c.pairs.length : ℕ∞)

/-- **Barrier 2 (Point-evaluation additive-gate collapse)**: for every polynomial `f` over a field
`K`, the single addition pair `(1, f - 1)` breaks every root `a ∈ V(f)` simultaneously. -/
theorem pointEvalAdditiveCover_le_one [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    pointEvalAddCoverComplexity f ≤ 1 := by
  let c : PointEvalAddCover f :=
    { pairs := [(1, f - 1)]
      covers := fun a ha => ⟨(1, f - 1), List.mem_cons_self,
        by rw [map_one]; exact one_ne_zero,
        by rw [map_sub, ha, map_one, zero_sub]; exact neg_ne_zero.mpr one_ne_zero,
        by rw [add_sub_cancel]; exact ha⟩ }
  exact iInf_le (fun c : PointEvalAddCover f => (c.pairs.length : ℕ∞)) c

/-- Whenever `f` has at least one root, its point-evaluation additive cover complexity is strictly
non-zero and collapses to exactly `1`. -/
theorem pointEvalAdditiveCover_eq_one_of_exists_root [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hroot : ∃ a : Fin n → K, MvPolynomial.eval a f = 0) :
    pointEvalAddCoverComplexity f = 1 := by
  refine le_antisymm (pointEvalAdditiveCover_le_one f) (le_iInf fun c => ?_)
  obtain ⟨a, ha⟩ := hroot
  obtain ⟨p, hp, -⟩ := c.covers a ha
  exact_mod_cast List.length_pos_of_mem hp

end Barriers

end Cslib.Circuits.Fusion
