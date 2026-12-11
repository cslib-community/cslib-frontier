/-
Copyright (c) 2026 Nissan Hajaj, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.UniversalRelation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon

/-!
# Consistency-Promised KRW Universal-Relation Composition

Formalizes the consistency-promised multi-level KRW universal relations (`KRWIterUniversalRel`,
`KRWUniversalCompose`, `KWUniversalCompose`), their exact De Morgan formula-depth reductions for
`blockCompose` and `iterBlockCompose`, matching constructive sequential upper bounds, the
constant-block slice boundary witness, and elementary outer/inner embeddings
[KarchmerRazWigderson1995, HastadWigderson1993, EdmondsImpagliazzoRudichSgall2001,
GavinskyMeirWeinsteinWigderson2017].

For the `k`-fold direct sum `DirectSumUniversalRel ns` and its Kronecker rank/tiling lower bound,
see `CslibFrontier.Computability.Communication.KRWUniversal.DirectSum`.

## Main definitions

* `Cslib.Communication.KRWIterInput`, `Cslib.Communication.KRWIterOutput`: tree-structured input
  and coordinate-path output types for `k`-fold KRW composition along block widths `ns : List ℕ`.
* `Cslib.Communication.KRWConsistent`, `Cslib.Communication.KRWIterAnswer`: the recursive KRW
  consistency promise and leaf-only differing-bit answer predicate.
* `Cslib.Communication.KRWIterUniversalRel`: `k`-fold consistency-promised KRW universal relation.
* `Cslib.Communication.KRWUniversalCompose`: binary consistency-promised `U_m ⋄_{KRW} U_n`.
* `Cslib.Communication.KWUniversalCompose`: hybrid consistency-promised `KW_f ⋄_{KRW} U_n`.

## Main results

* `Cslib.Communication.formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.formulaDepth_blockCompose_le_ecomplexity_krwUniversalCompose`,
  `Cslib.Communication.formulaDepth_iterBlockCompose_le_ecomplexity_krwIterUniversalRel`:
  exact reductions from De Morgan formula depth of `f ⋄ g` and `iterBlockCompose f k` to
  leaf-only consistency-promised KRW communication complexity.
* `Cslib.Communication.ecomplexity_krwIterUniversalRel_le`,
  `Cslib.Communication.ecomplexity_krwUniversalCompose_le_add_universalRel`,
  `Cslib.Communication.ecomplexity_krwUniversalCompose_le`,
  `Cslib.Communication.ecomplexity_kwUniversalCompose_le`: constructive sequential upper bounds.
* `Cslib.Communication.ecomplexity_krwUniversalCompose_constBlock_eq_zero`: negative boundary
  witness showing that on any fixed constant-block slice `{(u, const z)}`, consistency-promised
  `KRWUniversalCompose m n` has complexity `0`.
* `Cslib.Communication.exists_kwProtocol_of_kwUniversalCompose`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.le_ecomplexity_kwUniversalCompose_of_surjective`:
  elementary outer and inner embeddings for `KW_f ⋄_{KRW} U_n`.

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication Complexity Towards Lower
  Bounds on Circuit Depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean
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

/-- **Recursive KRW consistency promise** [KarchmerRazWigderson1995]: roots differ, and at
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
[KarchmerRazWigderson1995]: follows the coordinate path `out` to the leaf block and checks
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
`U_{m₁} ⋄_{KRW} ⋯ ⋄_{KRW} U_{mₖ}` with leaf-only output [KarchmerRazWigderson1995]. -/
def KRWIterUniversalRel (ns : List ℕ)
    (a b : KRWIterInput ns) (out : KRWIterOutput ns) : Prop :=
  KRWConsistent a b → KRWIterAnswer a b out

@[simp] theorem krwIterUniversalRel_iff {ns : List ℕ}
    {a b : KRWIterInput ns} {out : KRWIterOutput ns} :
    KRWIterUniversalRel ns a b out ↔ (KRWConsistent a b → KRWIterAnswer a b out) :=
  Iff.rfl

/-- **Binary consistency-promised KRW universal relation** `U_m ⋄_{KRW} U_n`
[KarchmerRazWigderson1995] on `BitString m × (Fin m → BitString n)`: under the consistency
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

/-- **Hybrid consistency-promised KRW relation** `KW_f ⋄_{KRW} U_n`
[EdmondsImpagliazzoRudichSgall2001, GavinskyMeirWeinsteinWigderson2017]: under `f u = true`,
`f v = false`, and the consistency promise `∀ i, u i ≠ v i → X i ≠ Y i`, a valid answer `(i, j)`
need only witness a differing leaf bit `X i j ≠ Y i j` (without requiring `u i ≠ v i`). -/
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

/-- Every protocol solving `KRWUniversalCompose m n` also solves `KWUniversalCompose f n`. -/
private theorem ecomplexity_kwUniversalCompose_le_krwUniversalCompose
    {m n : ℕ} (f : BooleanFunction m) :
    Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ :=
  ecomplexity_le_of_comap_map id id id fun _ _ _ _ _ h ⟨ha, hb, hcons⟩ =>
    h trivial trivial ⟨fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb)), hcons⟩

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
  exact ecomplexity_le_of_comap_map
    (fun x => (fun i => g (BitString.block x i), BitString.block x))
    (fun y => (fun i => g (BitString.block y i), BitString.block y))
    finProdFinEquiv
    fun x hx y hy _ hres =>
      hres trivial trivial ⟨hx, hy, fun _ hne heq => hne (congrArg g heq)⟩

/-- **Exact `f ⋄ g` reduction to `U_m ⋄_{KRW} U_n`**: every protocol solving `KRWUniversalCompose
m n` also solves `KWUniversalCompose f n`, hence bounds `formulaDepth (f ⋄ g)`. -/
theorem formulaDepth_blockCompose_le_ecomplexity_krwUniversalCompose
    {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    (formulaDepth (f ⋄ g) : ℕ∞) ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ :=
  (formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose f g).trans
    (ecomplexity_kwUniversalCompose_le_krwUniversalCompose f)

/-- Split an output path for `pre ++ suf` into its `pre`-prefix and `suf`-suffix. -/
private def splitOutputPrefix :
    ∀ {pre suf : List ℕ}, KRWIterOutput (pre ++ suf) → KRWIterOutput pre × KRWIterOutput suf
  | [], _, out => (.nil, out)
  | _ :: _, _, .cons i rest =>
    let p := splitOutputPrefix rest
    (.cons i p.1, p.2)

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
  subst h
  rfl

private theorem krwIterAnswer_cast {ns₁ ns₂ : List ℕ} (h : ns₁ = ns₂)
    {a b : KRWIterInput ns₁} {out : KRWIterOutput ns₂} :
    KRWIterAnswer (h ▸ a) (h ▸ b) out ↔ KRWIterAnswer a b (h.symm ▸ out) := by
  subst h
  rfl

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
  refine ecomplexity_le_of_comap_map (iterEvalTree f k) (iterEvalTree f k) (iterDecodeCoord m k)
    fun x hx y hy out hres => ?_
  have hne : iterBlockCompose f k x ≠ iterBlockCompose f k y := by
    rw [hx, hy]
    decide
  obtain ⟨hcons, hans⟩ := iterEvalTree_spec f k x y hne
  exact differsAt_iff.mpr (hans out (hres trivial trivial hcons))

end BlockComposeReductions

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
  | [], _ => fun a _ b _ _ => by
    cases a
    cases b
    trivial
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
  | m :: ms, hpos =>
    (depth_bind_comap_map_le (universalRelUpperProtocol m (hpos m (by simp))) krwRoot krwRoot
      (krwIterUpperProtocol ms fun k hk => hpos k (by simp [hk]))
      (fun i a => krwSub a i) (fun i b => krwSub b i) KRWIterOutput.cons).trans <|
      Nat.add_le_add (depth_universalRelUpperProtocol_le (hpos m (by simp)))
        (depth_krwIterUpperProtocol_le ms fun k hk => hpos k (by simp [hk]))

/-- Matching constructive depth upper bound for `KRWIterUniversalRel ns`. -/
theorem ecomplexity_krwIterUniversalRel_le {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    Protocol.ecomplexity (KRWIterUniversalRel ns) Set.univ Set.univ ≤
      (((ns.map fun n : ℕ => n - 1 + Nat.clog 2 n).sum : ℕ) : ℕ∞) :=
  (Protocol.ecomplexity_le_depth (solves_krwIterUpperProtocol ns hpos)).trans
    (Nat.cast_le.mpr (depth_krwIterUpperProtocol_le ns hpos))

/-- **Compositional depth upper bound `CC(U_m ⋄_{KRW} U_n) ≤ CC(U_m) + CC(U_n)`**:
running an outer `UniversalRel (Fin m)` protocol followed by an inner `UniversalRel (Fin n)`
protocol on the resulting coordinate solves `KRWUniversalCompose m n`. -/
theorem ecomplexity_krwUniversalCompose_le_add_universalRel (m n : ℕ) :
    Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ ≤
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
  have hpq : pq.Solves (KRWUniversalCompose m n) Set.univ Set.univ := by
    intro a _ b _
    rw [krwUniversalCompose_iff]
    rintro ⟨hab, hcons⟩
    simp only [pq, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
    have hi : DiffersAt a.1 b.1 (p.run a.1 b.1) :=
      universalRel_iff.mp (hp a.1 (Set.mem_univ _) b.1 (Set.mem_univ _)) hab
    exact universalRel_iff.mp
      (hq (a.2 _) (Set.mem_univ _) (b.2 _) (Set.mem_univ _)) (hcons _ hi)
  refine (Protocol.ecomplexity_le_depth hpq).trans ?_
  exact_mod_cast depth_bind_comap_map_le p Prod.fst Prod.fst q
    (fun i (a : BitString m × (Fin m → BitString n)) => a.2 i)
    (fun i (b : BitString m × (Fin m → BitString n)) => b.2 i) Prod.mk

/-- Constructive depth upper bound for `KRWUniversalCompose m n` (`1 ≤ m`, `1 ≤ n`):
`CC(U_m ⋄_{KRW} U_n) ≤ (m - 1 + ⌈log₂ m⌉) + (n - 1 + ⌈log₂ n⌉)`. -/
theorem ecomplexity_krwUniversalCompose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ ≤
      (((m - 1 + Nat.clog 2 m) + (n - 1 + Nat.clog 2 n) : ℕ) : ℕ∞) := by
  refine (ecomplexity_krwUniversalCompose_le_add_universalRel m n).trans ?_
  push_cast
  exact add_le_add (ecomplexity_universalRel_le hm) (ecomplexity_universalRel_le hn)

/-- Constructive depth upper bound for `KWUniversalCompose f n` (`1 ≤ m`, `1 ≤ n`), witnessing
in particular that `ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤`. -/
theorem ecomplexity_kwUniversalCompose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : BooleanFunction m) :
    Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≤
      (((m - 1 + Nat.clog 2 m) + (n - 1 + Nat.clog 2 n) : ℕ) : ℕ∞) :=
  (ecomplexity_kwUniversalCompose_le_krwUniversalCompose f).trans
    (ecomplexity_krwUniversalCompose_le hm hn)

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

/-- Constant-bit inner embedding: given a protocol `p` solving `KW_f ⋄_{KRW} U_n`, constructs a
`KW_f` protocol of the same depth and leaf count (vacuously when `n = 0`). -/
theorem exists_kwProtocol_of_kwUniversalCompose {m n : ℕ}
    {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) Set.univ Set.univ) :
    ∃ q : KWProtocol (Fin m),
      q.Solves DiffersAt {x | f x = true} {y | f y = false} ∧
      q.depth = p.depth ∧ q.leafCount = p.leafCount := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0
      (p.run (fun _ => false, fun _ _ => false) (fun _ => false, fun _ _ => false)).2
  refine ⟨(p.comap (fun u => (u, fun i _ => u i)) (fun v => (v, fun i _ => v i))).map Prod.fst,
    fun u hu v hv => ?_, by simp only [Protocol.depth_map, Protocol.depth_comap],
    by simp only [Protocol.leafCount_map, Protocol.leafCount_comap]⟩
  simpa only [Protocol.run_map, Protocol.run_comap, differsAt_iff] using
    (kwUniversalCompose_iff.mp
      (hp (u, fun i _ => u i) (Set.mem_univ _) (v, fun i _ => v i) (Set.mem_univ _)))
      ⟨hu, hv, fun _ hi heq => hi (congrFun heq ⟨0, hn⟩)⟩

/-- **Direct outer-function embedding for `KW_f ⋄_{KRW} U_n`**: for every `n : ℕ` and
`f : BooleanFunction m`, `formulaDepth f ≤ CC(KW_f ⋄_{KRW} U_n)` via the consistency-preserving
constant-bit block embedding `u ↦ (u, i ↦ const (u i))` (and vacuously at `n = 0`). -/
theorem formulaDepth_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (f : BooleanFunction m) :
    (formulaDepth f : ℕ∞) ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [formulaDepth_eq_zero_of_arity_eq_zero rfl f]
    exact bot_le
  have : NeZero m := ⟨by omega⟩
  rw [formulaDepth_eq_ecomplexity f]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  obtain ⟨q, hq, hdepth, _⟩ := exists_kwProtocol_of_kwUniversalCompose hp
  exact hdepth ▸ Protocol.ecomplexity_le_depth hq

/-- **Inner-width lower bound for `KW_f ⋄_{KRW} U_n`**: for every surjective `f : BooleanFunction
m` and `2 ≤ n`, `n ≤ CC(KW_f ⋄_{KRW} U_n)` via a consistency-preserving single-edge embedding
`(x ↦ (u₀, const x), y ↦ (v₀, const y))`. -/
theorem le_ecomplexity_kwUniversalCompose_of_surjective {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) (hn : 2 ≤ n) :
    (n : ℕ∞) ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ := by
  obtain ⟨u₀, hu₀⟩ := hf true
  obtain ⟨v₀, hv₀⟩ := hf false
  refine (le_ecomplexity_universalRel hn).trans ?_
  exact ecomplexity_le_of_comap_map
    (fun x => (u₀, fun _ => x)) (fun y => (v₀, fun _ => y)) Prod.snd
    fun _ _ _ _ _ hres =>
      universalRel_iff.mpr fun hxy => hres trivial trivial ⟨hu₀, hv₀, fun _ _ => hxy⟩

end HybridKWUniversalLowerBounds

end Cslib.Communication
