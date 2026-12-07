/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Partition
public import CslibFrontier.Computability.Communication.UniversalRelation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistency-Promised KRW Universal-Relation Composition and Direct Sum of Universal Relations

This file formalizes two distinct multi-level universal-relation problems:

1. **Consistency-promised KRW compositions (`KRWUniversalCompose`, `KWUniversalCompose`,
   `KRWIterUniversalRel`)** [KarchmerRazWigderson1995, §2.2]:
   Alice and Bob hold trees of bitstrings satisfying the recursive KRW consistency promise
   `∀ i, u i ≠ v i → X i ≠ Y i` (which holds automatically for block evaluations `u_i = g(X_i)` of
   a composed Boolean function `f ⋄ g`), and a valid output path need only witness a differing bit
   at the **leaf level** (`DiffersAt (X out.1) (Y out.1) out.2`, without requiring outer-coordinate
   disagreement `u out.1 ≠ v out.1`).
2. **Direct sum of `k` independent universal relations (`DirectSumUniversalRel ns`)**
   [Meir2017, Kozachinskiy2017]:
   Alice and Bob hold `k`-tuples of bitstrings `u, v` differing in **every** coordinate
   (`DirectSumAllNe u v`) and must output a differing bit index at **every** coordinate
   (`DirectSumAnswer u v out`). Using the explicit `ℚ`-inverse
   `⊗_r ((2 ^ m_r - 1)⁻¹ • J - I)` of `⊗_r (J - I)`, we prove the unconditional rank/tiling direct
   sum lower bound `∑ (m_r - 1) ≤ CC(U_{m₁} × ⋯ × U_{mₖ})`.

## Scope

* Because `KRWUniversalCompose`, `KWUniversalCompose`, and `KRWIterUniversalRel` enforce KRW's
  leaf-only output condition (never requiring differing bits at internal tree levels), the
  direct-sum Kronecker rank argument does **not** directly embed into `KRWIterUniversalRel`.
  For the consistency-promised KRW relations, this file proves the exact `blockCompose` /
  `iterBlockCompose` formula-depth reductions, matching constructive sequential upper bounds, the
  constant-block slice boundary witness (`0` bits), and the elementary outer/inner embedding
  envelope `max (formulaDepth f) n ≤ CC(KW_f ⋄_{KRW} U_n)`. For the unconditional
  `KW_f ⋄_{KRW} U_n` (`log₂ L(f) + n - O(log m)`) and `U_m ⋄_{KRW} U_n` (`m + n - O(log m)`)
  composition lower bounds of [EdmondsImpagliazzoRudichSgall2001] / [HastadWigderson1993] /
  [GavinskyMeirWeinsteinWigderson2017].

## Main definitions

* `Cslib.Communication.KRWIterInput`, `Cslib.Communication.KRWIterOutput`: tree-structured input
  and coordinate-path output types for `k`-fold KRW composition along block widths `ns : List ℕ`.
* `Cslib.Communication.KRWConsistent`, `Cslib.Communication.KRWIterAnswer`: the recursive KRW
  consistency promise and leaf-only differing-bit answer predicate.
* `Cslib.Communication.KRWIterUniversalRel`: `k`-fold consistency-promised KRW universal relation.
* `Cslib.Communication.KRWUniversalCompose`: binary consistency-promised `U_m ⋄_{KRW} U_n`.
* `Cslib.Communication.StrongKRWUniversalCompose`: original strong-output variant `U_m ⊛ U_n`
  requiring both outer and inner differing coordinates.
* `Cslib.Communication.KWUniversalCompose`: hybrid consistency-promised `KW_f ⋄_{KRW} U_n`.
* `Cslib.Communication.DirectSumInput`, `Cslib.Communication.DirectSumAllNe`,
  `Cslib.Communication.DirectSumAnswer`, `Cslib.Communication.DirectSumUniversalRel`:
  `k`-fold direct sum `U_{m₁} × ⋯ × U_{mₖ}` of independent universal relations.

## Main results

* `Cslib.Communication.formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.formulaDepth_blockCompose_le_ecomplexity_krwUniversalCompose`,
  `Cslib.Communication.formulaDepth_iterBlockCompose_le_ecomplexity_krwIterUniversalRel`:
  exact reductions from De Morgan formula depth of `f ⋄ g` and `iterBlockCompose f k` to
  leaf-only consistency-promised KRW communication complexity.
* `Cslib.Communication.two_pow_sum_sub_length_le_size_directSumUniversalRel`,
  `Cslib.Communication.sum_sub_length_le_ecomplexity_directSumUniversalRel`,
  `Cslib.Communication.add_sub_two_le_ecomplexity_directSumUniversalRel_pair`,
  `Cslib.Communication.ecomplexity_directSumUniversalRel_le`: unconditional direct-sum lower
  bounds (`∑ (m_r - 1) ≤ CC(U_{m₁} × ⋯ × U_{mₖ})`) and matching constructive upper bounds
  [Meir2017, Kozachinskiy2017].
* `Cslib.Communication.ecomplexity_krwIterUniversalRel_le`,
  `Cslib.Communication.ecomplexity_strongKRWUniversalCompose_le_add_universalRel`,
  `Cslib.Communication.ecomplexity_strongKRWUniversalCompose_le`,
  `Cslib.Communication.ecomplexity_krwUniversalCompose_le`,
  `Cslib.Communication.ecomplexity_kwUniversalCompose_le`: constructive sequential upper bounds.
* `Cslib.Communication.formulaDepth_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.le_ecomplexity_kwUniversalCompose_of_surjective`,
  `Cslib.Communication.max_formulaDepth_le_ecomplexity_kwUniversalCompose`:
  elementary outer/inner embeddings yielding the envelope
  `max (formulaDepth f) n ≤ CC(KW_f ⋄_{KRW} U_n)`.
* `Cslib.Communication.ecomplexity_krwUniversalCompose_constBlock_eq_zero`: negative boundary
  witness showing that on any fixed constant-block slice `{(u, const z)}`, consistency-promised
  `KRWUniversalCompose m n` has complexity `0`.

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*, §2.2][KarchmerRazWigderson1995]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication Complexity Towards Lower
  Bounds on Circuit Depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [O. Meir, *The Direct Sum of Universal Relations*][Meir2017]
* [O. Meir, *Toward Better Depth Lower Bounds: A KRW-like Theorem for Strong
  Composition*][Meir2023]
* [A. Kozachinskiy, *Comment on Meir's Paper "The Direct Sum of Universal
  Relations"*][Kozachinskiy2017]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean
open scoped Cslib.Circuits

section Definitions

/-- Input tree for `k`-fold consistency-promised KRW universal-relation composition along block
widths `ns : List ℕ`: at level `m :: ms`, each player holds a root `BitString m` and, for each
coordinate `i : Fin m`, a sub-input for `ms`. -/
inductive KRWIterInput : List ℕ → Type
  | nil : KRWIterInput []
  | cons {m : ℕ} {ms : List ℕ} (root : BitString m)
      (sub : Fin m → KRWIterInput ms) : KRWIterInput (m :: ms)

/-- Output coordinate path selecting one index at each level of `ns : List ℕ`. -/
inductive KRWIterOutput : List ℕ → Type
  | nil : KRWIterOutput []
  | cons {m : ℕ} {ms : List ℕ} (idx : Fin m)
      (rest : KRWIterOutput ms) : KRWIterOutput (m :: ms)

/-- **Recursive KRW consistency promise** [KarchmerRazWigderson1995, §2.2]: roots differ, and at
every differing coordinate `i : Fin m`, the `i`-th sub-inputs recursively satisfy
`KRWConsistent`. -/
def KRWConsistent : ∀ {ns : List ℕ}, KRWIterInput ns → KRWIterInput ns → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons u X, .cons v Y =>
    u ≠ v ∧ ∀ i, u i ≠ v i → KRWConsistent (X i) (Y i)

@[simp] theorem krwConsistent_nil : KRWConsistent .nil .nil :=
  trivial

@[simp] theorem krwConsistent_cons {m : ℕ} {ms : List ℕ}
    {u v : BitString m} {X Y : Fin m → KRWIterInput ms} :
    KRWConsistent (.cons u X) (.cons v Y) ↔
      u ≠ v ∧ ∀ i : Fin m, u i ≠ v i → KRWConsistent (X i) (Y i) :=
  Iff.rfl

/-- **Leaf-only valid answer predicate** for `KRWIterUniversalRel`
[KarchmerRazWigderson1995, §2.2]: follows the coordinate path `out` to the leaf block and checks
only that Alice's and Bob's leaf bits differ, without requiring disagreement at internal levels. -/
def KRWIterAnswer : ∀ {ns : List ℕ},
    KRWIterInput ns → KRWIterInput ns → KRWIterOutput ns → Prop
  | [], .nil, .nil, .nil => True
  | [_], .cons u _, .cons v _, .cons i .nil => DiffersAt u v i
  | _ :: _ :: _, .cons _ X, .cons _ Y, .cons i rest => KRWIterAnswer (X i) (Y i) rest

@[simp] theorem krwIterAnswer_nil : KRWIterAnswer .nil .nil .nil :=
  trivial

@[simp] theorem krwIterAnswer_singleton {m : ℕ}
    {u v : BitString m} {X Y : Fin m → KRWIterInput []} {i : Fin m} :
    KRWIterAnswer (ns := [m]) (.cons u X) (.cons v Y) (.cons i .nil) ↔ DiffersAt u v i :=
  Iff.rfl

@[simp] theorem krwIterAnswer_cons_cons {m m' : ℕ} {ms : List ℕ}
    {u v : BitString m} {X Y : Fin m → KRWIterInput (m' :: ms)}
    {i : Fin m} {rest : KRWIterOutput (m' :: ms)} :
    KRWIterAnswer (.cons u X) (.cons v Y) (.cons i rest) ↔ KRWIterAnswer (X i) (Y i) rest :=
  Iff.rfl

/-- **Faithful consistency-promised `k`-fold KRW universal relation**
`U_{m₁} ⋄_{KRW} ⋯ ⋄_{KRW} U_{mₖ}` with leaf-only output [KarchmerRazWigderson1995, §2.2]. -/
def KRWIterUniversalRel (ns : List ℕ)
    (a b : KRWIterInput ns) (out : KRWIterOutput ns) : Prop :=
  KRWConsistent a b → KRWIterAnswer a b out

@[simp] theorem krwIterUniversalRel_iff {ns : List ℕ}
    {a b : KRWIterInput ns} {out : KRWIterOutput ns} :
    KRWIterUniversalRel ns a b out ↔ (KRWConsistent a b → KRWIterAnswer a b out) :=
  Iff.rfl

/-- **Binary consistency-promised KRW universal relation** `U_m ⋄_{KRW} U_n`
[KarchmerRazWigderson1995, §2.2] on `BitString m × (Fin m → BitString n)`: under the consistency
promise `u ≠ v` and `∀ i, u i ≠ v i → X i ≠ Y i`, a valid answer `(i, j)` need only witness a
differing leaf bit `X i j ≠ Y i j` (without requiring `u i ≠ v i`). -/
def KRWUniversalCompose (m n : ℕ)
    (a b : BitString m × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (a.1 ≠ b.1 ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
    DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem krwUniversalCompose_iff {m n : ℕ}
    {a b : BitString m × (Fin m → BitString n)} {out : Fin m × Fin n} :
    KRWUniversalCompose m n a b out ↔
      ((a.1 ≠ b.1 ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
        DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

/-- **Consistency-promised strong universal composition** `U_m ⊛ U_n` (original strong-output
variant of `KRWUniversalCompose m n`, inspired by the strong-composition notion of
[Meir2023, §1.1, Definition 1.5]): on the exact input space `BitString m × (Fin m → BitString n)`
and consistency promise of `KRWUniversalCompose m n`, a valid output `(i, j)` must witness
**both** an outer differing coordinate `DiffersAt a.1 b.1 i` and an inner differing bit
`DiffersAt (a.2 i) (b.2 i) j`. -/
@[expose] def StrongKRWUniversalCompose (m n : ℕ)
    (a b : BitString m × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (a.1 ≠ b.1 ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
    DiffersAt a.1 b.1 out.1 ∧ DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem strongKRWUniversalCompose_iff {m n : ℕ}
    {a b : BitString m × (Fin m → BitString n)} {out : Fin m × Fin n} :
    StrongKRWUniversalCompose m n a b out ↔
      ((a.1 ≠ b.1 ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
        DiffersAt a.1 b.1 out.1 ∧ DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

/-- **Hybrid consistency-promised KRW relation** `KW_f ⋄_{KRW} U_n`
[KarchmerRazWigderson1995, §2.2]: under `f u = true`, `f v = false`, and the consistency promise
`∀ i, u i ≠ v i → X i ≠ Y i`, a valid answer `(i, j)` need only witness a differing leaf bit
`X i j ≠ Y i j` (without requiring `u i ≠ v i`). -/
def KWUniversalCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ)
    (a b : BitString m × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (f a.1 = true ∧ f b.1 = false ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
    DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem kwUniversalCompose_iff {m : ℕ} {f : BooleanFunction m} {n : ℕ}
    {a b : BitString m × (Fin m → BitString n)} {out : Fin m × Fin n} :
    KWUniversalCompose f n a b out ↔
      ((f a.1 = true ∧ f b.1 = false ∧ ∀ i : Fin m, a.1 i ≠ b.1 i → a.2 i ≠ b.2 i) →
        DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

end Definitions

section BlockComposeReductions

/-- Constant functions on `0` bits have De Morgan formula depth `0`. -/
private theorem formulaDepth_eq_zero_of_arity_eq_zero {k : ℕ} (hk : k = 0)
    (h : BooleanFunction k) : formulaDepth h = 0 := by
  subst hk
  have hcomp : (Cslib.Circuits.Formula.const (h Fin.elim0) :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature 0).Computes
      Cslib.Circuits.Boolean.interpretation h := fun x => by
    simp only [Cslib.Circuits.Formula.eval_const, Subsingleton.elim x Fin.elim0]
  exact Nat.eq_zero_of_le_zero ((formulaDepth_le hcomp).trans (by simp))

/-- **Exact `f ⋄ g` reduction to `KW_f ⋄_{KRW} U_n`**: for every `f : BooleanFunction m` and
`g : BooleanFunction n`, the consistency promise `g (block x i) ≠ g (block y i) → block x i ≠
block y i` holds automatically, so `formulaDepth (f ⋄ g) ≤ CC(KW_f ⋄_{KRW} U_n)`. -/
theorem formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose
    {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    (formulaDepth (f ⋄ g) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos (m * n) with hmn | hmn
  · rw [formulaDepth_eq_zero_of_arity_eq_zero hmn (f ⋄ g)]
    exact bot_le
  have : NeZero (m * n) := ⟨Nat.ne_of_gt hmn⟩
  rw [formulaDepth_eq_ecomplexity (f ⋄ g)]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let q : KWProtocol (Fin (m * n)) :=
    (p.comap (fun x => (fun i => g (BitString.block x i), BitString.block x))
      (fun y => (fun i => g (BitString.block y i), BitString.block y))).map finProdFinEquiv
  have hq : q.Solves DiffersAt {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} := by
    intro x hx y hy
    have hcons : ∀ i : Fin m, g (BitString.block x i) ≠ g (BitString.block y i) →
        BitString.block x i ≠ BitString.block y i :=
      fun i hne heq => hne (congrArg g heq)
    have hres := hp (fun i => g (BitString.block x i), BitString.block x) (Set.mem_univ _)
      (fun i => g (BitString.block y i), BitString.block y) (Set.mem_univ _) ⟨hx, hy, hcons⟩
    simp only [q, Protocol.run_map, Protocol.run_comap, differsAt_iff]
    exact hres
  refine (Protocol.ecomplexity_le_depth hq).trans ?_
  simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl]

/-- **Exact `f ⋄ g` reduction to `U_m ⋄_{KRW} U_n`**: every protocol solving `KRWUniversalCompose
m n` also solves `KWUniversalCompose f n`, hence bounds `formulaDepth (f ⋄ g)`. -/
theorem formulaDepth_blockCompose_le_ecomplexity_krwUniversalCompose
    {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    (formulaDepth (f ⋄ g) : ℕ∞) ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  refine (formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose f g).trans ?_
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Protocol.ecomplexity_le_depth ?_
  intro a _ b _ ⟨ha, hb, hcons⟩
  have hne : a.1 ≠ b.1 := fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb))
  exact hp a (Set.mem_univ _) b (Set.mem_univ _) ⟨hne, hcons⟩

/-- Split an output path for `pre ++ suf` into its `pre`-prefix and `suf`-suffix. -/
@[expose] def splitOutputPrefix :
    ∀ {pre suf : List ℕ}, KRWIterOutput (pre ++ suf) → KRWIterOutput pre × KRWIterOutput suf
  | [], _, out => (.nil, out)
  | _ :: _, _, .cons i rest =>
    let p := splitOutputPrefix rest
    (.cons i p.1, p.2)

/-- Equivalence splitting the head coordinate from `KRWIterOutput (m :: ms)`. -/
@[expose] def krwIterOutputConsEquiv (m : ℕ) (ms : List ℕ) :
    KRWIterOutput (m :: ms) ≃ Fin m × KRWIterOutput ms where
  toFun | .cons i rest => (i, rest)
  invFun p := .cons p.1 p.2
  left_inv | .cons _ _ => rfl
  right_inv | (_, _) => rfl

/-- Equivalence identifying `KRWIterOutput []` with `Unit`. -/
@[expose] def krwIterOutputNilEquiv : KRWIterOutput [] ≃ Unit where
  toFun | .nil => ()
  invFun _ := .nil
  left_inv | .nil => rfl
  right_inv | () => rfl

private def appendLeaf : ∀ {ns : List ℕ} {n : ℕ},
    KRWIterInput ns → (KRWIterOutput ns → BitString n) → KRWIterInput (ns ++ [n])
  | [], _, .nil, leaf => .cons (leaf .nil) fun _ => .nil
  | _ :: _, _, .cons u X, leaf =>
    .cons u fun i => appendLeaf (X i) fun rest => leaf (.cons i rest)

private def splitOutput {ns : List ℕ} {n : ℕ}
    (out : KRWIterOutput (ns ++ [n])) : KRWIterOutput ns × Fin n :=
  let p := splitOutputPrefix out
  (p.1, match p.2 with | .cons j .nil => j)

private theorem krwConsistent_appendLeaf : ∀ {ns : List ℕ} {n : ℕ}
    {a b : KRWIterInput ns} {leafA leafB : KRWIterOutput ns → BitString n},
    KRWConsistent a b →
    (∀ out, KRWIterAnswer a b out → leafA out ≠ leafB out) →
    KRWConsistent (appendLeaf a leafA) (appendLeaf b leafB)
  | [], _, .nil, .nil, _, _, _, hleaf =>
    krwConsistent_cons.mpr ⟨hleaf .nil trivial, fun _ _ => trivial⟩
  | [_], _, .cons _ X, .cons _ Y, _, _, hcons, hleaf => by
    obtain ⟨huv, _⟩ := krwConsistent_cons.mp hcons
    refine krwConsistent_cons.mpr ⟨huv, fun i hi => ?_⟩
    cases hXi : X i
    cases hYi : Y i
    exact krwConsistent_cons.mpr ⟨hleaf (.cons i .nil) hi, fun _ _ => trivial⟩
  | _ :: _ :: _, _, .cons _ _, .cons _ _, _, _, hcons, hleaf => by
    obtain ⟨huv, hsub⟩ := krwConsistent_cons.mp hcons
    exact krwConsistent_cons.mpr ⟨huv, fun i hi =>
      krwConsistent_appendLeaf (hsub i hi) fun rest hrest =>
        hleaf (.cons i rest) hrest⟩

private theorem krwIterAnswer_appendLeaf : ∀ {ns : List ℕ} {n : ℕ}
    {a b : KRWIterInput ns} {leafA leafB : KRWIterOutput ns → BitString n}
    {out : KRWIterOutput (ns ++ [n])},
    KRWIterAnswer (appendLeaf a leafA) (appendLeaf b leafB) out →
    DiffersAt (leafA (splitOutput out).1) (leafB (splitOutput out).1) (splitOutput out).2
  | [], _, .nil, .nil, _, _, .cons _ .nil, hout => hout
  | [_], _, .cons _ X, .cons _ Y, leafA, leafB, .cons i (.cons j .nil), hout =>
    krwIterAnswer_appendLeaf (a := X i) (b := Y i)
      (leafA := fun r => leafA (.cons i r)) (leafB := fun r => leafB (.cons i r))
      (out := .cons j .nil) hout
  | _ :: _ :: _, _, .cons _ X, .cons _ Y, leafA, leafB, .cons i _, hout =>
    krwIterAnswer_appendLeaf (a := X i) (b := Y i)
      (leafA := fun r => leafA (.cons i r)) (leafB := fun r => leafB (.cons i r)) hout

private theorem krwConsistent_cast {ns₁ ns₂ : List ℕ} (h : ns₁ = ns₂)
    {a b : KRWIterInput ns₁} :
    KRWConsistent (h ▸ a) (h ▸ b) ↔ KRWConsistent a b := by
  subst h; rfl

private theorem krwIterAnswer_cast {ns₁ ns₂ : List ℕ} (h : ns₁ = ns₂)
    {a b : KRWIterInput ns₁} {out : KRWIterOutput ns₂} :
    KRWIterAnswer (h ▸ a) (h ▸ b) out ↔ KRWIterAnswer a b (h.symm ▸ out) := by
  subst h; rfl

private def iterDecodeCoord (m : ℕ) :
    (k : ℕ) → KRWIterOutput (List.replicate k m) → Fin (m ^ k)
  | 0, .nil => ⟨0, Nat.zero_lt_one⟩
  | k + 1, out =>
    let out' : KRWIterOutput (List.replicate k m ++ [m]) :=
      (List.replicate_succ' (n := k) (a := m)) ▸ out
    let p := splitOutput out'
    finProdFinEquiv (iterDecodeCoord m k p.1, p.2)

private def iterEvalTree {m : ℕ} (f : BooleanFunction m) :
    (k : ℕ) → BitString (m ^ k) → KRWIterInput (List.replicate k m)
  | 0, _ => .nil
  | k + 1, x =>
    (List.replicate_succ' (n := k) (a := m)).symm ▸
      appendLeaf (iterEvalTree f k fun j => f (BitString.block x j))
        fun out => BitString.block x (iterDecodeCoord m k out)

private theorem iterEvalTree_spec {m : ℕ} (f : BooleanFunction m) :
    ∀ (k : ℕ) (x y : BitString (m ^ k)),
      iterBlockCompose f k x ≠ iterBlockCompose f k y →
      KRWConsistent (iterEvalTree f k x) (iterEvalTree f k y) ∧
        ∀ out, KRWIterAnswer (iterEvalTree f k x) (iterEvalTree f k y) out →
          x (iterDecodeCoord m k out) ≠ y (iterDecodeCoord m k out)
  | 0, x, y, hne => by
    refine ⟨trivial, fun out _ => ?_⟩
    cases out
    exact hne
  | k + 1, x, y, hne => by
    let x' : BitString (m ^ k) := fun j => f (BitString.block x j)
    let y' : BitString (m ^ k) := fun j => f (BitString.block y j)
    have hne' : iterBlockCompose f k x' ≠ iterBlockCompose f k y' := hne
    obtain ⟨hcons, hans⟩ := iterEvalTree_spec f k x' y' hne'
    have hleaf : ∀ out₁, KRWIterAnswer (iterEvalTree f k x') (iterEvalTree f k y') out₁ →
        BitString.block x (iterDecodeCoord m k out₁) ≠
          BitString.block y (iterDecodeCoord m k out₁) := by
      intro out₁ hout₁ heq
      exact hans out₁ hout₁ (congrArg f heq)
    have heq_rep : List.replicate k m ++ [m] = List.replicate (k + 1) m :=
      (List.replicate_succ' (n := k) (a := m)).symm
    refine ⟨?_, ?_⟩
    · dsimp only [iterEvalTree]
      rw [krwConsistent_cast heq_rep]
      exact krwConsistent_appendLeaf hcons hleaf
    · intro out hout
      dsimp only [iterEvalTree] at hout
      rw [krwIterAnswer_cast heq_rep] at hout
      exact krwIterAnswer_appendLeaf hout

/-- **Exact `k`-fold `iterBlockCompose` reduction to `KRWIterUniversalRel`**: for any
`f : BooleanFunction m` and `k : ℕ`, `formulaDepth (iterBlockCompose f k)` is at most the
communication complexity of `KRWIterUniversalRel (List.replicate k m)`. -/
theorem formulaDepth_iterBlockCompose_le_ecomplexity_krwIterUniversalRel
    {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    (formulaDepth (iterBlockCompose f k) : ℕ∞) ≤
      Protocol.ecomplexity (KRWIterUniversalRel (List.replicate k m)) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos (m ^ k) with hmk | hmk
  · rw [formulaDepth_eq_zero_of_arity_eq_zero hmk (iterBlockCompose f k)]
    exact bot_le
  have : NeZero (m ^ k) := ⟨Nat.ne_of_gt hmk⟩
  rw [formulaDepth_eq_ecomplexity (iterBlockCompose f k)]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let q : KWProtocol (Fin (m ^ k)) :=
    (p.comap (iterEvalTree f k) (iterEvalTree f k)).map (iterDecodeCoord m k)
  have hq : q.Solves DiffersAt {x | iterBlockCompose f k x = true}
      {y | iterBlockCompose f k y = false} := by
    intro x hx y hy
    have hne : iterBlockCompose f k x ≠ iterBlockCompose f k y := by
      rw [hx, hy]; decide
    obtain ⟨hcons, hans⟩ := iterEvalTree_spec f k x y hne
    have hres := hp (iterEvalTree f k x) (Set.mem_univ _) (iterEvalTree f k y) (Set.mem_univ _)
      hcons
    simp only [q, Protocol.run_map, Protocol.run_comap, differsAt_iff]
    exact hans _ hres
  refine (Protocol.ecomplexity_le_depth hq).trans ?_
  simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl]

end BlockComposeReductions

section DirectSumUniversalLowerBound

/-- Input tuple of independent bitstrings for the `k`-fold direct sum of universal relations
`U_{m₁} × ⋯ × U_{mₖ}` [Meir2017, Kozachinskiy2017]. -/
@[expose] def DirectSumInput : List ℕ → Type
  | [] => Unit
  | m :: ms => BitString m × DirectSumInput ms

/-- Promise predicate for `DirectSumUniversalRel`: Alice's and Bob's bitstrings differ in every
coordinate of `ns`. -/
def DirectSumAllNe : ∀ {ns : List ℕ}, DirectSumInput ns → DirectSumInput ns → Prop
  | [], (), () => True
  | _ :: _, (x, xs), (y, ys) => x ≠ y ∧ DirectSumAllNe xs ys

@[simp] theorem directSumAllNe_nil {u v : DirectSumInput []} :
    DirectSumAllNe (ns := []) u v :=
  trivial

@[simp] theorem directSumAllNe_cons {m : ℕ} {ms : List ℕ}
    {u v : DirectSumInput (m :: ms)} :
    DirectSumAllNe (ns := m :: ms) u v ↔ u.1 ≠ v.1 ∧ DirectSumAllNe u.2 v.2 :=
  Iff.rfl

/-- Output predicate for `DirectSumUniversalRel`: `out` exhibits a differing bit index at every
coordinate of `ns`. -/
def DirectSumAnswer : ∀ {ns : List ℕ},
    DirectSumInput ns → DirectSumInput ns → KRWIterOutput ns → Prop
  | [], (), (), .nil => True
  | _ :: _, (x, xs), (y, ys), .cons i rest => DiffersAt x y i ∧ DirectSumAnswer xs ys rest

@[simp] theorem directSumAnswer_nil {u v : DirectSumInput []} :
    DirectSumAnswer (ns := []) u v .nil :=
  trivial

@[simp] theorem directSumAnswer_cons {m : ℕ} {ms : List ℕ}
    {u v : DirectSumInput (m :: ms)} {i : Fin m} {rest : KRWIterOutput ms} :
    DirectSumAnswer (ns := m :: ms) u v (.cons i rest) ↔
      DiffersAt u.1 v.1 i ∧ DirectSumAnswer u.2 v.2 rest :=
  Iff.rfl

/-- **`k`-fold direct sum of independent universal relations** `U_{m₁} × ⋯ × U_{mₖ}`
[Meir2017, Kozachinskiy2017]: given component-wise distinct bitstring tuples `u, v`, players must
output a differing index at every level. -/
def DirectSumUniversalRel (ns : List ℕ)
    (u v : DirectSumInput ns) (out : KRWIterOutput ns) : Prop :=
  DirectSumAllNe u v → DirectSumAnswer u v out

@[simp] theorem directSumUniversalRel_iff {ns : List ℕ}
    {u v : DirectSumInput ns} {out : KRWIterOutput ns} :
    DirectSumUniversalRel ns u v out ↔ (DirectSumAllNe u v → DirectSumAnswer u v out) :=
  Iff.rfl

private instance instFintypeDirectSumInput : ∀ ns : List ℕ, Fintype (DirectSumInput ns)
  | [] => inferInstanceAs (Fintype Unit)
  | m :: ms =>
    letI := instFintypeDirectSumInput ms
    inferInstanceAs (Fintype (BitString m × DirectSumInput ms))

private instance instDecidableEqDirectSumInput : ∀ ns : List ℕ, DecidableEq (DirectSumInput ns)
  | [] => inferInstanceAs (DecidableEq Unit)
  | m :: ms =>
    letI := instDecidableEqDirectSumInput ms
    inferInstanceAs (DecidableEq (BitString m × DirectSumInput ms))

private theorem card_directSumInput : ∀ ns : List ℕ, Fintype.card (DirectSumInput ns) = 2 ^ ns.sum
  | [] => by change Fintype.card Unit = 1; exact Fintype.card_unique
  | m :: ms => by
    change Fintype.card (BitString m × DirectSumInput ms) = 2 ^ (m + ms.sum)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      card_directSumInput ms, pow_add]

/-- Product tuple of one bit per level in `ns`. -/
private def BitTuple : List ℕ → Type
  | [] => Unit
  | _ :: ms => Bool × BitTuple ms

private instance instFintypeBitTuple : ∀ ns : List ℕ, Fintype (BitTuple ns)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: ms =>
    letI := instFintypeBitTuple ms
    inferInstanceAs (Fintype (Bool × BitTuple ms))

private instance instDecidableEqBitTuple : ∀ ns : List ℕ, DecidableEq (BitTuple ns)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: ms =>
    letI := instDecidableEqBitTuple ms
    inferInstanceAs (DecidableEq (Bool × BitTuple ms))

private theorem card_bitTuple : ∀ ns : List ℕ, Fintype.card (BitTuple ns) = 2 ^ ns.length
  | [] => by change Fintype.card Unit = 1; exact Fintype.card_unique
  | _ :: ms => by
    change Fintype.card (Bool × BitTuple ms) = 2 ^ (ms.length + 1)
    rw [Fintype.card_prod, Fintype.card_bool, card_bitTuple ms, pow_succ, mul_comm]

private def notBitTuple : ∀ {ns : List ℕ}, BitTuple ns → BitTuple ns
  | [], () => ()
  | _ :: _, (b, bs) => (!b, notBitTuple bs)

private instance instDecidableDirectSumAllNe :
    ∀ {ns : List ℕ} (u v : DirectSumInput ns), Decidable (DirectSumAllNe u v)
  | [], (), () => isTrue trivial
  | _ :: _, (x, xs), (y, ys) =>
    letI := instDecidableDirectSumAllNe xs ys
    inferInstanceAs (Decidable (x ≠ y ∧ DirectSumAllNe xs ys))

private def evalAt : ∀ {ns : List ℕ}, DirectSumInput ns → KRWIterOutput ns → BitTuple ns
  | [], (), .nil => ()
  | _ :: _, (x, xs), .cons i rest => (x i, evalAt xs rest)

private theorem directSumAnswer_iff :
    ∀ {ns : List ℕ} (u v : DirectSumInput ns) (out : KRWIterOutput ns),
      DirectSumAnswer u v out ↔ evalAt v out = notBitTuple (evalAt u out)
  | [], (), (), .nil => ⟨fun _ => rfl, fun _ => trivial⟩
  | _ :: _, (x, xs), (y, ys), .cons i rest => by
    change (DiffersAt x y i ∧ DirectSumAnswer xs ys rest) ↔
      (y i, evalAt ys rest) = (!x i, notBitTuple (evalAt xs rest))
    rw [differsAt_iff, Prod.mk.injEq, directSumAnswer_iff xs ys rest]
    constructor
    · rintro ⟨hxy, hrest⟩
      exact ⟨by cases hx : x i <;> cases hy : y i <;> simp_all, hrest⟩
    · rintro ⟨hxy, hrest⟩
      exact ⟨by cases hx : x i <;> cases hy : y i <;> simp_all, hrest⟩

private theorem directSumAllNe_of_directSumAnswer :
    ∀ {ns : List ℕ} {u v : DirectSumInput ns} {out : KRWIterOutput ns},
      DirectSumAnswer u v out → DirectSumAllNe u v
  | [], (), (), .nil, _ => trivial
  | _ :: _, (_, _), (_, _), .cons i _, hout =>
    ⟨fun h => hout.1 (congrFun h i), directSumAllNe_of_directSumAnswer hout.2⟩

/-- Kronecker product `⊗_r (J_{2^{m_r}} - I_{2^{m_r}})` over `ℚ`. -/
private def allNeMatrix : (ns : List ℕ) → Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ
  | [] => Matrix.of fun _ _ => 1
  | _ :: ms => Matrix.of fun u v =>
    (if u.1 ≠ v.1 then (1 : ℚ) else 0) * allNeMatrix ms u.2 v.2

private theorem allNeMatrix_apply :
    ∀ (ns : List ℕ) (u v : DirectSumInput ns),
      allNeMatrix ns u v = if DirectSumAllNe u v then (1 : ℚ) else 0
  | [], (), () => rfl
  | _ :: ms, (x, xs), (y, ys) => by
    change (if x ≠ y then (1 : ℚ) else 0) * allNeMatrix ms xs ys =
      if x ≠ y ∧ DirectSumAllNe xs ys then (1 : ℚ) else 0
    rw [allNeMatrix_apply ms xs ys]
    by_cases h1 : x ≠ y <;> by_cases h2 : DirectSumAllNe xs ys <;> simp [h1, h2]

/-- Explicit Kronecker inverse `⊗_r ((2 ^ m_r - 1)⁻¹ • J - I)` over `ℚ`. -/
private noncomputable def allNeInv :
    (ns : List ℕ) → Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ
  | [] => Matrix.of fun _ _ => 1
  | m :: ms => Matrix.of fun u v =>
    (((2 : ℚ) ^ m - 1)⁻¹ - if u.1 = v.1 then 1 else 0) * allNeInv ms u.2 v.2

private theorem allNeMatrix_mul_allNeInv :
    ∀ (ns : List ℕ), (∀ m ∈ ns, 1 ≤ m) → allNeMatrix ns * allNeInv ns = 1
  | [], _ => by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases u with ⟨⟩
    rcases v with ⟨⟩
    change ∑ _ : Unit, (1 : ℚ) * 1 = 1
    simp
  | m :: ms, hpos => by
    have hm : 1 ≤ m := hpos m (by simp)
    have hms : ∀ k ∈ ms, 1 ≤ k := fun k hk => hpos k (by simp [hk])
    have ih := allNeMatrix_mul_allNeInv ms hms
    have hden_ne : ((2 : ℚ) ^ m - 1) ≠ 0 := by
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ m := by
        have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
        exact_mod_cast this
      linarith
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases u with ⟨x, xs⟩
    rcases v with ⟨y, ys⟩
    have hsplit :
        ∑ p : DirectSumInput (m :: ms),
            allNeMatrix (m :: ms) (x, xs) p * allNeInv (m :: ms) p (y, ys) =
          (∑ z : BitString m,
            (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0)) *
          (∑ zs : DirectSumInput ms, allNeMatrix ms xs zs * allNeInv ms zs ys) := by
      change ∑ p : BitString m × DirectSumInput ms, _ = _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zs _ => ?_
      change ((if x ≠ z then (1 : ℚ) else 0) * allNeMatrix ms xs zs) *
        ((((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0) * allNeInv ms zs ys) = _
      ring
    rw [hsplit]
    have h1 :
        ∑ z : BitString m,
          (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0) =
          if x = y then 1 else 0 := by
      have hsub :
          ∑ z : BitString m,
            (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0) =
            (∑ z : BitString m, (if x ≠ z then (1 : ℚ) else 0)) * ((2 : ℚ) ^ m - 1)⁻¹ -
              ∑ z : BitString m,
                (if x ≠ z then (1 : ℚ) else 0) * (if z = y then (1 : ℚ) else 0) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      have hcnt : ∑ z : BitString m, (if x ≠ z then (1 : ℚ) else 0) = (2 : ℚ) ^ m - 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hones : ∑ z ∈ Finset.univ.erase x, (if x ≠ z then (1 : ℚ) else 0) =
            ∑ _ ∈ Finset.univ.erase x, (1 : ℚ) :=
          Finset.sum_congr rfl fun z hz => by simp [(Finset.ne_of_mem_erase hz).symm]
        rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_sub (Nat.one_le_two_pow)]
        push_cast
        rfl
      have hdiag : ∑ z : BitString m,
          (if x ≠ z then (1 : ℚ) else 0) * (if z = y then (1 : ℚ) else 0) =
          if x ≠ y then 1 else 0 := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy
          simp [hzy]
        · intro hy
          exact absurd (Finset.mem_univ y) hy
      rw [hsub, hcnt, mul_inv_cancel₀ hden_ne, hdiag]
      by_cases hxy : x = y <;> simp [hxy]
    have h2 : ∑ zs : DirectSumInput ms, allNeMatrix ms xs zs * allNeInv ms zs ys =
        if xs = ys then 1 else 0 := by
      have hmul := congrFun (congrFun ih xs) ys
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
    rw [h1, h2]
    change (if x = y then (1 : ℚ) else 0) * (if xs = ys then (1 : ℚ) else 0) =
      if (x, xs) = (y, ys) then (1 : ℚ) else 0
    by_cases hxy : x = y <;> by_cases hxs : xs = ys <;> simp [hxy, hxs]

private theorem rank_allNeMatrix {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    (allNeMatrix ns).rank = 2 ^ ns.sum := by
  have hge : Fintype.card (DirectSumInput ns) ≤ (allNeMatrix ns).rank := by
    calc Fintype.card (DirectSumInput ns)
        = (1 : Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ).rank := Matrix.rank_one.symm
      _ = (allNeMatrix ns * allNeInv ns).rank := by rw [allNeMatrix_mul_allNeInv ns hpos]
      _ ≤ (allNeMatrix ns).rank := Matrix.rank_mul_le_left _ _
  have hle : (allNeMatrix ns).rank ≤ Fintype.card (DirectSumInput ns) :=
    Matrix.rank_le_card_height _
  exact (le_antisymm hle hge).trans (card_directSumInput ns)

private theorem rank_sum_le {α β ι : Type*} [Finite β]
    (s : Finset ι) (f : ι → Matrix α β ℚ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  cases nonempty_fintype β
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Unconditional Direct-Sum Rectangle-Tiling Lower Bound** [Meir2017, Kozachinskiy2017]:
every rectangle partition solving the `k`-fold direct sum `DirectSumUniversalRel ns`
(`U_{m₁} × ⋯ × U_{mₖ}`, `∀ m ∈ ns, 1 ≤ m`) has at least `2 ^ (ns.sum - ns.length)` pieces. -/
theorem two_pow_sum_sub_length_le_size_directSumUniversalRel {ns : List ℕ}
    (hpos : ∀ m ∈ ns, 1 ≤ m)
    (P : RectanglePartition (DirectSumInput ns) (DirectSumInput ns) (KRWIterOutput ns))
    (hP : P.Solves (DirectSumUniversalRel ns) Set.univ Set.univ) :
    2 ^ (ns.sum - ns.length) ≤ P.size := by
  classical
  have hP' := RectanglePartition.solves_iff.mp hP
  let U (r : Fin P.size) : Matrix (DirectSumInput ns) (BitTuple ns) ℚ :=
    Matrix.of fun u b =>
      if u ∈ P.alice r ∧ evalAt u (P.output r) = b then 1 else 0
  let V (r : Fin P.size) : Matrix (BitTuple ns) (DirectSumInput ns) ℚ :=
    Matrix.of fun b v =>
      if v ∈ P.bob r ∧ evalAt v (P.output r) = notBitTuple b then 1 else 0
  have hdecomp : allNeMatrix ns = ∑ r : Fin P.size, U r * V r := by
    ext u v
    rw [allNeMatrix_apply, Matrix.sum_apply]
    obtain ⟨r₀, hr₀, huniq⟩ := P.partition u v
    rw [Finset.sum_eq_single r₀]
    · simp only [U, V, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (evalAt u (P.output r₀))]
      · have hiff : DirectSumAllNe u v ↔
            evalAt v (P.output r₀) = notBitTuple (evalAt u (P.output r₀)) := by
          rw [← directSumAnswer_iff u v (P.output r₀)]
          exact ⟨fun hall =>
            hP' r₀ u (Set.mem_univ _) v (Set.mem_univ _) hr₀.1 hr₀.2 hall,
            directSumAllNe_of_directSumAnswer⟩
        simp only [hr₀.1, hr₀.2, true_and, ↓reduceIte, one_mul, hiff]
      · intro b _ hb
        have hne : evalAt u (P.output r₀) ≠ b := hb.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · intro r _ hne
      simp only [U, V, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ (u ∈ P.alice r ∧ v ∈ P.bob r) := fun h => hne (huniq r h)
      by_cases hA : u ∈ P.alice r
      · have hB : v ∉ P.bob r := fun hB => hnot ⟨hA, hB⟩
        simp [hB]
      · simp [hA]
    · intro hnot
      exact absurd (Finset.mem_univ r₀) hnot
  have hrank : 2 ^ ns.sum ≤ P.size * 2 ^ ns.length := by
    calc 2 ^ ns.sum
        = (allNeMatrix ns).rank := (rank_allNeMatrix hpos).symm
      _ = (∑ r : Fin P.size, U r * V r).rank := by rw [hdecomp]
      _ ≤ ∑ r : Fin P.size, (U r * V r).rank := rank_sum_le Finset.univ fun r => U r * V r
      _ ≤ ∑ _ : Fin P.size, 2 ^ ns.length := Finset.sum_le_sum fun r _ => by
          calc (U r * V r).rank ≤ (U r).rank := Matrix.rank_mul_le_left _ _
            _ ≤ Fintype.card (BitTuple ns) := Matrix.rank_le_card_width _
            _ = 2 ^ ns.length := card_bitTuple ns
      _ = P.size * 2 ^ ns.length := by simp
  have hlen : ns.length ≤ ns.sum := by
    clear P hP hP' U V hdecomp hrank
    induction ns with
    | nil => simp
    | cons m ms ih =>
      have hm : 1 ≤ m := hpos m (by simp)
      have hms : ms.length ≤ ms.sum := ih fun k hk => hpos k (by simp [hk])
      simp only [List.length_cons, List.sum_cons]
      omega
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := ns.length) (by omega : 0 < 2))
  calc 2 ^ (ns.sum - ns.length) * 2 ^ ns.length
      = 2 ^ (ns.sum - ns.length + ns.length) := (pow_add 2 _ _).symm
    _ = 2 ^ ns.sum := by rw [Nat.sub_add_cancel hlen]
    _ ≤ P.size * 2 ^ ns.length := hrank

/-- **Unconditional `k`-Fold Direct-Sum Lower Bound for Universal Relations**
[Meir2017, Kozachinskiy2017]: for any list `ns` of positive widths,
`ns.sum - ns.length ≤ CC(DirectSumUniversalRel ns)`. -/
theorem sum_sub_length_le_ecomplexity_directSumUniversalRel {ns : List ℕ}
    (hpos : ∀ m ∈ ns, 1 ≤ m) :
    ((ns.sum - ns.length : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (DirectSumUniversalRel ns) Set.univ Set.univ := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  have hsz := two_pow_sum_sub_length_le_size_directSumUniversalRel hpos
    p.toRectanglePartition hp.toRectanglePartition
  have hle : 2 ^ (ns.sum - ns.length) ≤ 2 ^ p.depth :=
    hsz.trans (by simpa only [Protocol.toRectanglePartition] using p.leafCount_le_two_pow_depth)
  exact (Nat.pow_le_pow_iff_right (by omega)).mp hle

/-- Binary specialization of `sum_sub_length_le_ecomplexity_directSumUniversalRel`:
`m + n - 2 ≤ CC(U_m × U_n)` for `1 ≤ m` and `1 ≤ n` [Meir2017, Kozachinskiy2017]. -/
theorem add_sub_two_le_ecomplexity_directSumUniversalRel_pair {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m + n - 2 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (DirectSumUniversalRel [m, n]) Set.univ Set.univ := by
  have h := sum_sub_length_le_ecomplexity_directSumUniversalRel (ns := [m, n]) fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  simpa using h

private def directSumUpperProtocol :
    (ns : List ℕ) → (∀ m ∈ ns, 1 ≤ m) →
      Protocol (DirectSumInput ns) (DirectSumInput ns) (KRWIterOutput ns)
  | [], _ => Protocol.output .nil
  | m :: ms, hpos =>
    let pHead : Protocol (DirectSumInput (m :: ms)) (DirectSumInput (m :: ms)) (Fin m) :=
      (universalRelUpperProtocol m (hpos m (by simp))).comap Prod.fst Prod.fst
    let pTail : Protocol (DirectSumInput (m :: ms)) (DirectSumInput (m :: ms)) (KRWIterOutput ms) :=
      (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap Prod.snd Prod.snd
    pHead.bind fun i => pTail.map (KRWIterOutput.cons i)

private theorem solves_directSumUpperProtocol :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (directSumUpperProtocol ns hpos).Solves (DirectSumUniversalRel ns) Set.univ Set.univ
  | [], _ => fun u _ v _ _ => by cases u; cases v; trivial
  | m :: ms, hpos => by
    intro u _ v _ ⟨hxy, hrest⟩
    rcases u with ⟨x, xs⟩
    rcases v with ⟨y, ys⟩
    let pHead : Protocol (BitString m × DirectSumInput ms) (BitString m × DirectSumInput ms)
        (Fin m) :=
      (universalRelUpperProtocol m (hpos m (by simp))).comap Prod.fst Prod.fst
    let pTail : Protocol (BitString m × DirectSumInput ms) (BitString m × DirectSumInput ms)
        (KRWIterOutput ms) :=
      (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap Prod.snd Prod.snd
    change DirectSumAnswer (ns := m :: ms) (x, xs) (y, ys)
      ((pHead.bind fun i => pTail.map (KRWIterOutput.cons i)).run (x, xs) (y, ys))
    rw [Protocol.run_bind, Protocol.run_map]
    dsimp only [pHead, pTail]
    rw [Protocol.run_comap, Protocol.run_comap]
    refine ⟨?_, ?_⟩
    · exact (universalRel_iff.mp (solves_universalRelUpperProtocol (hpos m (by simp))
        x (Set.mem_univ _) y (Set.mem_univ _))) hxy
    · exact solves_directSumUpperProtocol ms (fun k hk => hpos k (by simp [hk]))
        xs (Set.mem_univ _) ys (Set.mem_univ _) hrest

private theorem depth_directSumUpperProtocol_le :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (directSumUpperProtocol ns hpos).depth ≤ (ns.map fun n => n - 1 + Nat.clog 2 n).sum
  | [], _ => by simp [directSumUpperProtocol]
  | m :: ms, hpos => by
    dsimp only [directSumUpperProtocol]
    have h1 := depth_universalRelUpperProtocol_le (hpos m (by simp))
    have h2 := depth_directSumUpperProtocol_le ms fun k hk => hpos k (by simp [hk])
    have hb := Protocol.depth_bind_le
      (p := (universalRelUpperProtocol m (hpos m (by simp))).comap
        (Prod.fst : DirectSumInput (m :: ms) → BitString m) Prod.fst)
      (q := fun i => ((directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap
        (Prod.snd : DirectSumInput (m :: ms) → DirectSumInput ms) Prod.snd).map
        (KRWIterOutput.cons i))
      (d := (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).depth)
      fun _ => by rw [Protocol.depth_map, Protocol.depth_comap]
    rw [Protocol.depth_comap] at hb
    simp only [List.map_cons, List.sum_cons]
    exact hb.trans (Nat.add_le_add h1 h2)

/-- Matching constructive depth upper bound for `DirectSumUniversalRel ns`. -/
theorem ecomplexity_directSumUniversalRel_le {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    Protocol.ecomplexity (DirectSumUniversalRel ns) Set.univ Set.univ ≤
      (((ns.map fun n : ℕ => n - 1 + Nat.clog 2 n).sum : ℕ) : ℕ∞) :=
  (Protocol.ecomplexity_le_depth (solves_directSumUpperProtocol ns hpos)).trans
    (Nat.cast_le.mpr (depth_directSumUpperProtocol_le ns hpos))

end DirectSumUniversalLowerBound

section UpperBoundsAndBoundary

private def krwRoot {m : ℕ} {ms : List ℕ} : KRWIterInput (m :: ms) → BitString m
  | .cons u _ => u

private def krwSub {m : ℕ} {ms : List ℕ} : KRWIterInput (m :: ms) → Fin m → KRWIterInput ms
  | .cons _ X => X

private def krwIterUpperProtocol :
    (ns : List ℕ) → (∀ m ∈ ns, 1 ≤ m) →
      Protocol (KRWIterInput ns) (KRWIterInput ns) (KRWIterOutput ns)
  | [], _ => Protocol.output .nil
  | m :: ms, hpos =>
    let pOuter := (universalRelUpperProtocol m (hpos m (by simp))).comap krwRoot krwRoot
    let pInner := krwIterUpperProtocol ms fun k hk => hpos k (by simp [hk])
    pOuter.bind fun i =>
      (pInner.comap (fun a => krwSub a i) (fun b => krwSub b i)).map (KRWIterOutput.cons i)

private theorem solves_krwIterUpperProtocol :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (krwIterUpperProtocol ns hpos).Solves (KRWIterUniversalRel ns) Set.univ Set.univ
  | [], _ => fun a _ b _ _ => by cases a; cases b; trivial
  | [m], hpos => by
    intro a _ b _ hcons0
    cases a with
    | cons u X =>
      cases b with
      | cons v Y =>
        obtain ⟨huv, _⟩ := krwConsistent_cons.mp hcons0
        dsimp only [krwIterUpperProtocol]
        rw [Protocol.run_bind, Protocol.run_map, Protocol.run_comap, Protocol.run_comap]
        exact (universalRel_iff.mp (solves_universalRelUpperProtocol (hpos m (by simp))
          u (Set.mem_univ _) v (Set.mem_univ _))) huv
  | m :: m' :: ms, hpos => by
    intro a _ b _ hcons0
    cases a with
    | cons u X =>
      cases b with
      | cons v Y =>
        obtain ⟨huv, hsub⟩ := krwConsistent_cons.mp hcons0
        dsimp only [krwIterUpperProtocol]
        rw [Protocol.run_bind, Protocol.run_map, Protocol.run_comap, Protocol.run_comap]
        set i := (universalRelUpperProtocol m (hpos m (by simp))).run u v
        have hi : DiffersAt u v i :=
          (universalRel_iff.mp (solves_universalRelUpperProtocol (hpos m (by simp))
            u (Set.mem_univ _) v (Set.mem_univ _))) huv
        exact solves_krwIterUpperProtocol (m' :: ms) (fun k hk => hpos k (by simp [hk]))
          (X i) (Set.mem_univ _) (Y i) (Set.mem_univ _) (hsub i hi)

private theorem depth_krwIterUpperProtocol_le :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (krwIterUpperProtocol ns hpos).depth ≤ (ns.map fun n => n - 1 + Nat.clog 2 n).sum
  | [], _ => by simp [krwIterUpperProtocol]
  | m :: ms, hpos => by
    dsimp only [krwIterUpperProtocol]
    have h1 := depth_universalRelUpperProtocol_le (hpos m (by simp))
    have h2 := depth_krwIterUpperProtocol_le ms fun k hk => hpos k (by simp [hk])
    have hb := Protocol.depth_bind_le
      (p := (universalRelUpperProtocol m (hpos m (by simp))).comap krwRoot krwRoot)
      (q := fun i => ((krwIterUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap
        (fun a => krwSub a i) (fun b => krwSub b i)).map (KRWIterOutput.cons i))
      (d := (krwIterUpperProtocol ms fun k hk => hpos k (by simp [hk])).depth)
      fun _ => by rw [Protocol.depth_map, Protocol.depth_comap]
    rw [Protocol.depth_comap] at hb
    simp only [List.map_cons, List.sum_cons]
    exact hb.trans (Nat.add_le_add h1 h2)

/-- Matching constructive depth upper bound for `KRWIterUniversalRel ns`. -/
theorem ecomplexity_krwIterUniversalRel_le {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    Protocol.ecomplexity (KRWIterUniversalRel ns) Set.univ Set.univ ≤
      (((ns.map fun n : ℕ => n - 1 + Nat.clog 2 n).sum : ℕ) : ℕ∞) :=
  (Protocol.ecomplexity_le_depth (solves_krwIterUpperProtocol ns hpos)).trans
    (Nat.cast_le.mpr (depth_krwIterUpperProtocol_le ns hpos))

/-- Every protocol for `StrongKRWUniversalCompose m n` solves `KRWUniversalCompose m n`. -/
theorem ecomplexity_krwUniversalCompose_le_strong (m n : ℕ) :
    Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ ≤
      Protocol.ecomplexity (StrongKRWUniversalCompose m n) Set.univ Set.univ :=
  Protocol.le_ecomplexity_iff.mpr fun _ hp =>
    Protocol.ecomplexity_le_depth fun a ha b hb =>
      krwUniversalCompose_iff.mpr fun hcons =>
        (strongKRWUniversalCompose_iff.mp (hp a ha b hb) hcons).2

/-- **Compositional depth upper bound `CC(U_m ⊛ U_n) ≤ CC(U_m) + CC(U_n)`**:
running an outer `UniversalRel (Fin m)` protocol followed by an inner `UniversalRel (Fin n)`
protocol on the resulting coordinate solves `StrongKRWUniversalCompose m n`. -/
theorem ecomplexity_strongKRWUniversalCompose_le_add_universalRel (m n : ℕ) :
    Protocol.ecomplexity (StrongKRWUniversalCompose m n) Set.univ Set.univ ≤
      Protocol.ecomplexity (UniversalRel (Fin m)) Set.univ Set.univ +
        Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ := by
  conv_rhs => rw [Protocol.ecomplexity, Protocol.ecomplexity]
  rw [ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun ⟨q, hq⟩ => ?_
  let pq : Protocol (BitString m × (Fin m → BitString n))
      (BitString m × (Fin m → BitString n)) (Fin m × Fin n) :=
    (p.comap Prod.fst Prod.fst).bind fun i =>
      (q.comap (fun a => a.2 i) (fun b => b.2 i)).map (i, ·)
  have hpq : pq.Solves (StrongKRWUniversalCompose m n) Set.univ Set.univ := by
    intro a _ b _
    rw [strongKRWUniversalCompose_iff]
    rintro ⟨hab, hcons⟩
    simp only [pq, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
    have hi : DiffersAt a.1 b.1 (p.run a.1 b.1) :=
      universalRel_iff.mp (hp a.1 (Set.mem_univ _) b.1 (Set.mem_univ _)) hab
    exact ⟨hi, universalRel_iff.mp
      (hq (a.2 _) (Set.mem_univ _) (b.2 _) (Set.mem_univ _)) (hcons _ hi)⟩
  refine (Protocol.ecomplexity_le_depth hpq).trans ?_
  have hd : pq.depth ≤ p.depth + q.depth := by
    have h1 : pq.depth ≤ (p.comap Prod.fst Prod.fst).depth + q.depth :=
      Protocol.depth_bind_le fun _ => by rw [Protocol.depth_map, Protocol.depth_comap]
    simpa only [Protocol.depth_comap] using h1
  exact_mod_cast hd

/-- Constructive depth upper bound for `StrongKRWUniversalCompose m n` (`1 ≤ m`, `1 ≤ n`):
`CC(U_m ⊛ U_n) ≤ (m - 1 + ⌈log₂ m⌉) + (n - 1 + ⌈log₂ n⌉)`. -/
theorem ecomplexity_strongKRWUniversalCompose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Protocol.ecomplexity (StrongKRWUniversalCompose m n) Set.univ Set.univ ≤
      (((m - 1 + Nat.clog 2 m) + (n - 1 + Nat.clog 2 n) : ℕ) : ℕ∞) := by
  refine (ecomplexity_strongKRWUniversalCompose_le_add_universalRel m n).trans ?_
  push_cast
  exact add_le_add (ecomplexity_universalRel_le hm) (ecomplexity_universalRel_le hn)

/-- Constructive depth upper bound for `KRWUniversalCompose m n` (`1 ≤ m`, `1 ≤ n`), derived from
`ecomplexity_strongKRWUniversalCompose_le`. -/
theorem ecomplexity_krwUniversalCompose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ ≤
      (((m - 1 + Nat.clog 2 m) + (n - 1 + Nat.clog 2 n) : ℕ) : ℕ∞) :=
  (ecomplexity_krwUniversalCompose_le_strong m n).trans
    (ecomplexity_strongKRWUniversalCompose_le hm hn)

/-- Constructive depth upper bound for `KWUniversalCompose f n` (`1 ≤ m`, `1 ≤ n`), witnessing
in particular that `ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤`. -/
theorem ecomplexity_kwUniversalCompose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : BooleanFunction m) :
    Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≤
      (((m - 1 + Nat.clog 2 m) + (n - 1 + Nat.clog 2 n) : ℕ) : ℕ∞) := by
  refine (Protocol.le_ecomplexity_iff.mpr fun p hp => Protocol.ecomplexity_le_depth ?_).trans
    (ecomplexity_krwUniversalCompose_le hm hn)
  intro a _ b _ ⟨ha, hb, hcons⟩
  have hne : a.1 ≠ b.1 := fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb))
  exact hp a (Set.mem_univ _) b (Set.mem_univ _) ⟨hne, hcons⟩

/-- **Negative boundary witness (separation from uncorrelated product composition)**: on any fixed
constant-block slice `S_z = {(u, fun _ => z)}`, every pair with `u ≠ v` violates the KRW
consistency promise `∀ i, u i ≠ v i → X i ≠ Y i`, so consistency-promised `KRWUniversalCompose
m n` has communication complexity `0` (whereas requiring an outer differing coordinate on `S_z`
still embeds `UniversalRel (Fin m)` and requires at least `m` bits for `m ≥ 2`). -/
theorem ecomplexity_krwUniversalCompose_constBlock_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (z : BitString n) :
    Protocol.ecomplexity (KRWUniversalCompose m n)
      {a : BitString m × (Fin m → BitString n) | a.2 = fun _ => z}
      {b : BitString m × (Fin m → BitString n) | b.2 = fun _ => z} = 0 := by
  refine le_antisymm ?_ bot_le
  refine (Protocol.ecomplexity_le_depth
    (p := Protocol.output ((⟨0, hm⟩ : Fin m), (⟨0, hn⟩ : Fin n))) ?_).trans (by simp)
  intro a ha b hb ⟨huv, hcons⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
  exact absurd (congrFun (ha.trans hb.symm) i) (hcons i hi)

end UpperBoundsAndBoundary

section HybridKWUniversalLowerBounds

/-- **Direct outer-function embedding for `KW_f ⋄_{KRW} U_n`**: for every `1 ≤ m`, `1 ≤ n`, and
`f : BooleanFunction m`, `formulaDepth f ≤ CC(KW_f ⋄_{KRW} U_n)` via the consistency-preserving
constant-bit block embedding `u ↦ (u, i ↦ const (u i))`. -/
theorem formulaDepth_le_ecomplexity_kwUniversalCompose {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : BooleanFunction m) :
    (formulaDepth f : ℕ∞) ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ := by
  have : NeZero m := ⟨by omega⟩
  rw [formulaDepth_eq_ecomplexity f]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let q : KWProtocol (Fin m) :=
    (p.comap (fun u => (u, fun i _ => u i)) (fun v => (v, fun i _ => v i))).map Prod.fst
  have hq : q.Solves DiffersAt {x | f x = true} {y | f y = false} := by
    intro u hu v hv
    have hcons : ∀ i : Fin m, u i ≠ v i → (fun _ : Fin n => u i) ≠ (fun _ : Fin n => v i) :=
      fun i hi heq => hi (congrFun heq ⟨0, hn⟩)
    have hres := (kwUniversalCompose_iff.mp
      (hp (u, fun i _ => u i) (Set.mem_univ _) (v, fun i _ => v i) (Set.mem_univ _)))
      ⟨hu, hv, hcons⟩
    simp only [q, Protocol.run_map, Protocol.run_comap, differsAt_iff]
    exact hres
  exact (Protocol.ecomplexity_le_depth hq).trans (by
    simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])

/-- **Inner-width lower bound for `KW_f ⋄_{KRW} U_n`**: for every surjective `f : BooleanFunction
m` and `2 ≤ n`, `n ≤ CC(KW_f ⋄_{KRW} U_n)` via a consistency-preserving single-edge embedding
`(x ↦ (u₀, const x), y ↦ (v₀, const y))`. -/
theorem le_ecomplexity_kwUniversalCompose_of_surjective {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) (hn : 2 ≤ n) :
    (n : ℕ∞) ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ := by
  obtain ⟨u₀, hu₀⟩ := hf true
  obtain ⟨v₀, hv₀⟩ := hf false
  refine (le_ecomplexity_universalRel hn).trans ?_
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let q : Protocol (BitString n) (BitString n) (Fin n) :=
    (p.comap (fun x => (u₀, fun _ => x)) (fun y => (v₀, fun _ => y))).map Prod.snd
  have hq : q.Solves (UniversalRel (Fin n)) Set.univ Set.univ := by
    intro x _ y _
    rw [universalRel_iff]
    intro hxy
    have hres := hp (u₀, fun _ => x) (Set.mem_univ _) (v₀, fun _ => y) (Set.mem_univ _)
      ⟨hu₀, hv₀, fun _ _ => hxy⟩
    simp only [q, Protocol.run_map, Protocol.run_comap]
    exact hres
  refine (Protocol.ecomplexity_le_depth hq).trans ?_
  simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl]

/-- **Elementary outer/inner envelope for `KW_f ⋄_{KRW} U_n`**: combining
`formulaDepth_le_ecomplexity_kwUniversalCompose` and
`le_ecomplexity_kwUniversalCompose_of_surjective` yields
`max (formulaDepth f) n ≤ CC(KW_f ⋄_{KRW} U_n)` for all `1 ≤ m`, `2 ≤ n`, and surjective
`f : BooleanFunction m`. (For `n = 2 ^ s`, this elementary bound already implies
`D(f) / 4 + 2 * s ≤ CC + 1` with no parity-shrinkage input; for genuinely additive
`log₂ (formulaSize f) + n - O(log m)` bounds, see
`CslibFrontier.Computability.Communication.UniversalCompositionEIRSGMWW`.) -/
theorem max_formulaDepth_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    max (formulaDepth f : ℕ∞) (n : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ :=
  max_le (formulaDepth_le_ecomplexity_kwUniversalCompose hm (by omega) f)
    (le_ecomplexity_kwUniversalCompose_of_surjective hf hn)

end HybridKWUniversalLowerBounds

end Cslib.Communication
