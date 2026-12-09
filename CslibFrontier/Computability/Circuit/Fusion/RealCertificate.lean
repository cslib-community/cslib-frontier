/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Fusion.Consistency
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
public import Mathlib.Order.WithBot
import CslibFrontier.Computability.Circuit.Fusion.Certificate
import CslibFrontier.Computability.Circuit.Fusion.Sampling
import CslibFrontier.Computability.Communication.Announce
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Triangle DAG Protocols, Real-Halfspace Interpolation, and Ordered-Value Fusion

Connects monotone ordered-value circuits (`MonRealDAG`), DAG-like real communication protocols
(`TriangleDagProtocol`), semantic real-halfspace interpolation, and the Fusion method
(`SemifilterWitness`, `PairCover`, `PairCertificate`):

1. **Exact `TriangleDagProtocol ↔ MonRealDAG` equivalence:** every `MonRealDAG m V` over
   `[LinearOrder V]` separating `A` from `B` compiles to a `TriangleDagProtocol` with exact
   inner-node count `D.binCount` (`exists_triangleDagProtocol_of_monRealDAG`), and conversely every
   `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` compiles to a separating
   `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
   (`TriangleDagProtocol.exists_monRealDAG`) [Sokolov2017],
   [Hrubeš and Pudlák][HrubesPudlak2018],
   [Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (where the
   triangle-DAG equivalence is stated without proof).
2. **Real-halfspace semantic interpolation:**
   `exists_monRealDAG_of_realTriangle_semanticRefutation` generalizes semantic interpolation
   [Krajíček][Krajicek1997], [Pudlák][Pudlak1997],
   [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016]
   from integer linear inequalities to arbitrary `[LinearOrder V]` complement-triangle proof lines
   (pairing with
   `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport` in
   `CslibFrontier/Logics/Propositional/CuttingPlanes/SemanticLowerBound.lean` and
   `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes` in
   `CslibFrontier/Logics/Propositional/StabbingPlanes/LowerBounds.lean`).
3. **Ordered-value semifilter fusion (`TrianglePairCover`) and `PairCertificate` extraction:**
   `TrianglePairCover.ofMonRealDAG` extracts `D.binCount` triangle pairs over any `[Preorder V]`;
   `TrianglePairCover.exists_realProtocol_local_exceedsAt` and
   `TrianglePairCover.exists_realProtocol_exceedsAt` extend `PairCertificate`
   [Cavalar and Oliveira][CavalarOliveira2025] to non-adaptive `RealProtocol` extraction of depth
   `≤ 2 * t` (Alice-local output) and `≤ 2 * t + Nat.clog 2 n` (public leaf output, proved tight on
   `TH_2^5` by `not_exists_realProtocol_depth_le_two_mul_th2`); and
   `exists_trianglePairCover_th2_length_one` together with `trianglePairCover_length_one_disjoint`
   establishes `t = 1` on `TH_2^n` (separating for `n ≥ 3`) alongside the disjoint-fiber criterion
   forcing `t ≥ 2` on `TH_3^4` (verified in `CslibFrontierTests`).
4. **Collapse and obstruction barriers:** formalizes the non-monotone `2 * n - 1` antichain collapse
   (`exists_monRealDAG_literals_le_two_mul_sub_one`) and co-nondeterministic `4 * n - 1` collapse
   (`exists_conondet_monRealDAG_le_four_mul_sub_one`) at exponential integer weights `2 ^ (n - 1)`,
   the non-linear `Preorder` `n - 1` collapse (`exists_monRealDAG_preorder_le_sub_one`), the `t = 1`
   threshold-free exact semi-ultrafilter collapse
   (`exists_single_chainPair_defeats_all_exact_ultra`),
   the `2K₂` diagonal intersection obstruction (`exists_two_realTriangles_inter_not_realTriangle`),
   and the `1 / (8 * n + 8)` fixed-distribution sampling transfer over any `[Preorder V]` with
   `v₀ < v₁` (`trianglePair_fixedDistribution_counting_bound`)
   [Oliveira][Oliveira2018Approximation], [Razborov][Razborov1989].

## Main definitions

* `Cslib.Circuits.Fusion.RealTriangle`, `Cslib.Circuits.Fusion.RealTriangle.mem`,
  `Cslib.Circuits.Fusion.RealTriangle.fiber`: ordered comparison triangles and complementary fibers.
* `Cslib.Circuits.Fusion.TriangleDagProtocol`, `Cslib.Circuits.Fusion.TriangleDagProtocol.Solves`:
  acyclic Triangle-DAG real communication protocols.
* `Cslib.Circuits.Fusion.TrianglePair`, `Cslib.Circuits.Fusion.TrianglePair.fiberPair`,
  `Cslib.Circuits.Fusion.TrianglePairCover`, `Cslib.Circuits.Fusion.TrianglePairCover.ofMonRealDAG`,
  `Cslib.Circuits.Fusion.PairCover.toTrianglePairCover`: ordered-value semifilter pair covers and
  circuit/Boolean embeddings.

## Main results

* `Cslib.Circuits.Fusion.exists_triangleDagProtocol_of_monRealDAG`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.exists_monRealDAG`: exact zero-loss equivalence between
  `TriangleDagProtocol` inner-node count and `MonRealDAG.binCount`.
* `Cslib.Circuits.Fusion.exists_monRealDAG_of_realTriangle_semanticRefutation`: general
  real-halfspace semantic refutation interpolation into `MonRealDAG`.
* `Cslib.Circuits.Fusion.TrianglePairCover.length_ofMonRealDAG`,
  `Cslib.Circuits.Fusion.TrianglePairCover.exists_realProtocol_local_exceedsAt`,
  `Cslib.Circuits.Fusion.TrianglePairCover.exists_realProtocol_exceedsAt`,
  `Cslib.Circuits.Fusion.not_exists_realProtocol_depth_le_two_mul_th2`: ordered-value fusion cover
  extraction, `PairCertificate` real-protocol compilation, and public-leaf depth tightness.
* `Cslib.Circuits.Fusion.exists_trianglePairCover_th2_length_one`,
  `Cslib.Circuits.Fusion.trianglePairCover_length_one_disjoint`: `t = 1` upper bound on `TH_2^n` and
  disjoint-fiber necessary condition for length-one covers.
* `Cslib.Circuits.Fusion.exists_monRealDAG_literals_le_two_mul_sub_one`,
  `Cslib.Circuits.Fusion.exists_conondet_monRealDAG_le_four_mul_sub_one`,
  `Cslib.Circuits.Fusion.exists_monRealDAG_preorder_le_sub_one`,
  `Cslib.Circuits.Fusion.exists_single_chainPair_defeats_all_exact_ultra`,
  `Cslib.Circuits.Fusion.exists_two_realTriangles_inter_not_realTriangle`,
  `Cslib.Circuits.Fusion.trianglePair_fixedDistribution_counting_bound`: exact collapse and
  geometric/sampling barriers for real-valued fusion and Stabbing Planes.

## References

* [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, and R. Robere,
  *Stabbing Planes*][BeameEtAl2018StabbingPlanes]
* [B. P. Cavalar and I. C. Oliveira, *Boolean Circuit Complexity and Two-Dimensional Cover
  Problems*][CavalarOliveira2025]
* [Y. Filmus, P. Hrubeš, and M. Lauria, *Semantic Versus Syntactic Cutting
  Planes*][FilmusHrubesLauria2016]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from Resolution*,
  Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]
* [P. Hrubeš and P. Pudlák, *A Note on Monotone Real Circuits*][HrubesPudlak2018]
* [J. Krajíček, *Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results
  for Bounded Arithmetic*][Krajicek1997]
* [I. C. Oliveira, *Notes on the Method of Approximations and the Emergence of the Fusion
  Method*][Oliveira2018Approximation]
* [P. Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*][Pudlak1997]
* [A. A. Razborov, *On the Method of Approximations*][Razborov1989]
* [D. Sokolov, *Dag-Like Communication and Its Applications*][Sokolov2017]
-/

public section

namespace Cslib.Circuits.Fusion

open Finset Cslib.Communication Cslib.Logic.PL

/-! ### Part 1: Real Triangles and `TriangleDagProtocol ↔ MonRealDAG` Equivalence -/

/-- Ordered comparison triangle between `X` and `Y` over a preorder `V`: Alice evaluates
`alice : X → V` and Bob evaluates `bob : Y → V`. -/
structure RealTriangle (X Y V : Type*) [Preorder V] where
  /-- Alice's local valuation on `X`. -/
  alice : X → V
  /-- Bob's local valuation on `Y`. -/
  bob : Y → V

/-- Strict comparison triangle membership `T.bob y < T.alice x` [Sokolov2017],
[Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]. -/
@[expose] def RealTriangle.mem {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) : Prop :=
  T.bob y < T.alice x

/-- Complementary upper-level fiber `{y : Y | T.alice x ≤ T.bob y}` at `x : X`. -/
@[expose] def RealTriangle.fiber {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) : Set Y :=
  {y | T.alice x ≤ T.bob y}

/-- Over a linear order, `y` lies outside `T.mem x` if and only if `y ∈ T.fiber x`. -/
@[simp] theorem RealTriangle.not_mem_iff_mem_fiber {X Y V : Type*} [LinearOrder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) :
    ¬ T.mem x y ↔ y ∈ T.fiber x :=
  not_lt

/-- Acyclic **Triangle-DAG real communication protocol** with `k` inner nodes and leaf answers in
`O` over `[LinearOrder V]` [Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof). Inner nodes are indexed
`0, ..., k - 1` so children in `Option (Fin j ⊕ O)` point strictly earlier (`none` denotes the
empty triangle, handling constant wires and `m = 0` or `k = 0` uniformly without dummy leaves).
Unlike `Cslib.Communication.Lifting.TriangleDag` (which counts total nodes `s` over `ℤ` on all of
`X × Y`), `TriangleDagProtocol` separates the `k` inner nodes from `O`-indexed leaves over an
arbitrary `[LinearOrder V]` and subsets `A × B`, matching `MonRealDAG.binCount` with zero constant
loss. -/
structure TriangleDagProtocol (X Y O V : Type*) [LinearOrder V] (k : ℕ) where
  /-- Strict-comparison triangle at each inner node `j : Fin k`. -/
  innerTri : Fin k → RealTriangle X Y V
  /-- Strict-comparison triangle at each leaf `o : O`. -/
  leafTri : O → RealTriangle X Y V
  /-- Left child of inner node `j` (`none` for the empty triangle). -/
  leftChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Right child of inner node `j` (`none` for the empty triangle). -/
  rightChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Root node of the protocol (`none` for the empty triangle). -/
  root : Option (Fin k ⊕ O)

/-- Embed a child reference at inner node `j : Fin k` into the global node space
`Option (Fin k ⊕ O)`. -/
@[expose] def TriangleDagProtocol.liftChild {O : Type*} {k : ℕ} (j : Fin k) :
    Option (Fin j ⊕ O) → Option (Fin k ⊕ O) :=
  Option.map (Sum.map (Fin.castLE j.isLt.le) id)

/-- Membership in a `TriangleDagProtocol` node (`False` at `none`). -/
@[expose] def TriangleDagProtocol.nodeMem {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) : Option (Fin k ⊕ O) → X → Y → Prop
  | none, _, _ => False
  | some (.inl j), x, y => (P.innerTri j).mem x y
  | some (.inr o), x, y => (P.leafTri o).mem x y

/-- `P` solves search relation `R` on `A × B` when the root covers `A × B`, each inner node's
triangle is covered on `A × B` by the union of its two children, and each leaf's triangle is
`R`-sound on `A × B`. -/
structure TriangleDagProtocol.Solves {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (R : X → Y → O → Prop)
    (A : Set X) (B : Set Y) : Prop where
  /-- The root triangle covers all of `A × B`. -/
  root_covers : ∀ x ∈ A, ∀ y ∈ B, P.nodeMem P.root x y
  /-- Every inner node is covered on `A × B` by its two earlier children. -/
  step_covers : ∀ (j : Fin k), ∀ x ∈ A, ∀ y ∈ B,
    (P.innerTri j).mem x y →
      P.nodeMem (TriangleDagProtocol.liftChild j (P.leftChild j)) x y ∨
        P.nodeMem (TriangleDagProtocol.liftChild j (P.rightChild j)) x y
  /-- Every leaf triangle is `R`-monochromatic on `A × B`. -/
  leaf_sound : ∀ (o : O), ∀ x ∈ A, ∀ y ∈ B, (P.leafTri o).mem x y → R x y o

private def binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) : List (Fin D.size) :=
  (List.finRange D.size).filter fun t => (D.gates t).isBin

private theorem length_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).length = D.binCount := by
  rw [binWires, CuttingPlanes.MonRealDAG.binCount, List.countP_eq_length_filter]

private theorem mem_binWires_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (t : Fin D.size) :
    t ∈ binWires D ↔ (D.gates t).isBin = true := by
  simp only [binWires, List.mem_filter, List.mem_finRange, true_and]

private theorem pairwise_lt_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).Pairwise (· < ·) :=
  List.pairwise_lt_finRange D.size |>.filter _

private theorem binWires_lt_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (i j : Fin (binWires D).length) :
    (binWires D)[i.val] < (binWires D)[j.val] ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    have hle : j.val ≤ i.val := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have hij : i = j := Fin.ext heq.symm
      subst hij
      exact lt_irrefl _ hlt
    · have hgt' := List.pairwise_iff_getElem.mp (pairwise_lt_binWires D) j.val i.val
        j.isLt i.isLt hgt
      exact lt_asymm hlt hgt'
  · intro hlt
    exact List.pairwise_iff_getElem.mp (pairwise_lt_binWires D) i.val j.val i.isLt j.isLt hlt

private def wireTargetAux {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) [DecidableEq (Fin D.size)]
    (t : ℕ) (ht : t < D.size) : Option (Fin (binWires D).length ⊕ Fin m) :=
  match hg : D.gates ⟨t, ht⟩ with
  | .const _ => none
  | .var e _ _ _ => some (.inr e)
  | .unary i _ _ => wireTargetAux D i.val (Nat.lt_trans i.isLt ht)
  | .bin _ _ _ _ =>
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by rw [hg]; rfl)
      some (.inl ⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩)
termination_by t
decreasing_by exact i.isLt

private theorem wireTargetAux_inl_le {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    ∀ (t : ℕ) (ht : t < D.size) (idx : Fin (binWires D).length),
      wireTargetAux D t ht = some (.inl idx) → ((binWires D)[idx.val]).val ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht idx heq
    rw [wireTargetAux] at heq
    split at heq
    · cases heq
    · cases heq
    · rename_i i f hmono hg
      exact (ih i.val i.isLt (Nat.lt_trans i.isLt ht) idx heq).trans (Nat.le_of_lt i.isLt)
    · rename_i i j g hmono hg
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by rw [hg]; rfl)
      have hidx : (⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩ :
          Fin (binWires D).length) = idx := by
        simpa only [Option.some.injEq, Sum.inl.injEq] using heq
      rw [← hidx, List.getElem_idxOf]

private def narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    Option (Fin kIdx.val ⊕ Fin m) :=
  match h : wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) with
  | none => none
  | some (.inr e) => some (.inr e)
  | some (.inl idx) =>
      have hle : ((binWires D)[idx.val]).val ≤ t :=
        wireTargetAux_inl_le D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) idx h
      have hltFin : (binWires D)[idx.val] < (binWires D)[kIdx.val] :=
        Nat.lt_of_le_of_lt hle ht
      have hltIdx : idx < kIdx := (binWires_lt_iff D idx kIdx).mp hltFin
      some (.inl ⟨idx.val, hltIdx⟩)

private theorem liftChild_narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    TriangleDagProtocol.liftChild kIdx (narrowWireTarget D kIdx t ht) =
      wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) := by
  unfold narrowWireTarget
  split
  · rename_i h; exact h.symm
  · rename_i e h; exact h.symm
  · rename_i idx h; exact h.symm

private def gateLeftChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin i _ _ _ => narrowWireTarget D kIdx i.val i.isLt
  | _ => none

private def gateRightChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin _ j _ _ => narrowWireTarget D kIdx j.val j.isLt
  | _ => none

/-- **Forward `MonRealDAG → TriangleDagProtocol` equivalence** (`innerNodes = D.binCount`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `MonRealDAG m V` over `[LinearOrder V]` strictly separating `A` from `B`
compiles to a `TriangleDagProtocol` solving `ExceedsAt` on `A × B` with exact inner-node count
`D.binCount`. -/
theorem exists_triangleDagProtocol_of_monRealDAG {m : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)} (D : CuttingPlanes.MonRealDAG m V)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, D.eval y < D.eval x) :
    ∃ P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V D.binCount,
      P.Solves ExceedsAt A B := by
  classical
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hAB
    have hvlt : D.eval y₀ < D.eval x₀ := hsep x₀ hx₀ y₀ hy₀
    let v₀ : V := D.eval y₀
    let v₁ : V := D.eval x₀
    let P₀ : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V (binWires D).length :=
      { innerTri := fun kIdx =>
          let w := (binWires D)[kIdx.val]
          ⟨fun x => D.evalWire x w, fun y => D.evalWire y w⟩
        leafTri := fun e =>
          ⟨fun x => if x e then v₁ else v₀, fun y => if y e then v₁ else v₀⟩
        leftChild := fun kIdx => gateLeftChild D kIdx (D.gates (binWires D)[kIdx.val])
        rightChild := fun kIdx => gateRightChild D kIdx (D.gates (binWires D)[kIdx.val])
        root := wireTargetAux D (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one) }
    have hleaf_iff : ∀ (e : Fin m) (x y : BitString m),
        (P₀.leafTri e).mem x y ↔ ExceedsAt x y e := by
      intro e x y
      dsimp only [P₀, RealTriangle.mem, ExceedsAt]
      cases hx : x e <;> cases hy : y e
      · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.left⟩
      · exact ⟨fun h => absurd h (not_lt_of_ge (le_of_lt hvlt)), fun h => nomatch h.left⟩
      · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hvlt⟩
      · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.right⟩
    have hwire : ∀ (t : ℕ) (ht : t < D.size) (x y : BitString m),
        D.evalWire y ⟨t, ht⟩ < D.evalWire x ⟨t, ht⟩ →
          P₀.nodeMem (wireTargetAux D t ht) x y := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht x y hlt
        rw [wireTargetAux.eq_1]
        split
        · rename_i c hg
          rw [D.evalWire_const y ⟨t, ht⟩ c hg, D.evalWire_const x ⟨t, ht⟩ c hg] at hlt
          exact absurd hlt (lt_irrefl c)
        · rename_i e u₀ u₁ hle hg
          rw [D.evalWire_var y ⟨t, ht⟩ e u₀ u₁ hle hg,
            D.evalWire_var x ⟨t, ht⟩ e u₀ u₁ hle hg] at hlt
          dsimp only [TriangleDagProtocol.nodeMem]
          rw [hleaf_iff]
          cases hx : x e <;> cases hy : y e
          · rw [hx, hy] at hlt; exact absurd hlt (lt_irrefl _)
          · rw [hx, hy] at hlt; exact absurd hlt (not_lt_of_ge hle)
          · exact ⟨hx, hy⟩
          · rw [hx, hy] at hlt; exact absurd hlt (lt_irrefl _)
        · rename_i i f hf hg
          rw [D.evalWire_unary y ⟨t, ht⟩ i f hf hg,
            D.evalWire_unary x ⟨t, ht⟩ i f hf hg] at hlt
          have hi : D.evalWire y ⟨i.val, Nat.lt_trans i.isLt ht⟩ <
              D.evalWire x ⟨i.val, Nat.lt_trans i.isLt ht⟩ :=
            not_le.mp fun hle => not_lt_of_ge (hf hle) hlt
          exact ih i.val i.isLt (Nat.lt_trans i.isLt ht) x y hi
        · rename_i i j g hgm hg
          dsimp only [TriangleDagProtocol.nodeMem, P₀, RealTriangle.mem]
          have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
            (mem_binWires_iff D ⟨t, ht⟩).mpr (by rw [hg]; rfl)
          have hget : (binWires D)[(binWires D).idxOf ⟨t, ht⟩]'(List.idxOf_lt_length_of_mem hmem) =
              ⟨t, ht⟩ := List.getElem_idxOf _
          simpa only [hget] using hlt
    have hsolves : P₀.Solves ExceedsAt A B := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy
        exact hwire (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one) x y (hsep x hx y hy)
      · intro kIdx x _ y _ hmem_k
        let w : Fin D.size := (binWires D)[kIdx.val]
        have hw_bin : (D.gates w).isBin = true :=
          (mem_binWires_iff D w).mp (List.getElem_mem kIdx.isLt)
        cases hg : D.gates w with
        | const _ => rw [hg] at hw_bin; cases hw_bin
        | var _ _ _ _ => rw [hg] at hw_bin; cases hw_bin
        | unary _ _ _ => rw [hg] at hw_bin; cases hw_bin
        | bin i j g hgm =>
          have hlt_w : D.evalWire y w < D.evalWire x w := hmem_k
          rw [D.evalWire_bin y w i j g hgm hg, D.evalWire_bin x w i j g hgm hg] at hlt_w
          have hsplit : D.evalWire y ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩ <
              D.evalWire x ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩ ∨
              D.evalWire y ⟨j.val, Nat.lt_trans j.isLt w.isLt⟩ <
              D.evalWire x ⟨j.val, Nat.lt_trans j.isLt w.isLt⟩ := by
            by_contra hnot
            rw [not_or, not_lt, not_lt] at hnot
            exact not_le_of_gt hlt_w (hgm hnot.left hnot.right)
          have hleft : P₀.leftChild kIdx = narrowWireTarget D kIdx i.val i.isLt := by
            change gateLeftChild D kIdx (D.gates w) = _
            rw [hg]
            rfl
          have hright : P₀.rightChild kIdx = narrowWireTarget D kIdx j.val j.isLt := by
            change gateRightChild D kIdx (D.gates w) = _
            rw [hg]
            rfl
          rw [hleft, liftChild_narrowWireTarget, hright, liftChild_narrowWireTarget]
          rcases hsplit with hi | hj
          · exact Or.inl (hwire i.val (Nat.lt_trans i.isLt w.isLt) x y hi)
          · exact Or.inr (hwire j.val (Nat.lt_trans j.isLt w.isLt) x y hj)
      · intro o x _ y _ hmem_o
        exact (hleaf_iff o x y).mp hmem_o
    exact length_binWires D ▸ ⟨P₀, hsolves⟩
  · let c₀ : V := D.eval (fun _ => false)
    let P_empty : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V D.binCount :=
      { innerTri := fun _ => ⟨fun _ => c₀, fun _ => c₀⟩
        leafTri := fun _ => ⟨fun _ => c₀, fun _ => c₀⟩
        leftChild := fun _ => none
        rightChild := fun _ => none
        root := none }
    refine ⟨P_empty, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB
    · intro _ x hx y hy _
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB
    · intro _ x hx y hy _
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB

private abbrev ExtVal (V : Type*) := WithBot (WithTop V)

private def embedVal {V : Type*} (v : V) : ExtVal V :=
  ((v : WithTop V) : WithBot (WithTop V))

private theorem embedVal_le_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a ≤ embedVal b ↔ a ≤ b :=
  WithBot.coe_le_coe.trans WithTop.coe_le_coe

private theorem embedVal_lt_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a < embedVal b ↔ a < b :=
  WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

private def childCond {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) :
    Option (Fin k ⊕ O) → ExtVal V → Y → Prop
  | none, _, _ => True
  | some (.inl i), α, y => α ≤ embedVal ((P.innerTri i).bob y)
  | some (.inr o), α, y => α ≤ embedVal ((P.leafTri o).bob y)

private theorem childCond_anti {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (c : Option (Fin k ⊕ O))
    {α₁ α₂ : ExtVal V} (h : α₁ ≤ α₂) (y : Y) :
    childCond P c α₂ y → childCond P c α₁ y := by
  cases c with
  | none => exact id
  | some s =>
    cases s with
    | inl i => exact fun h₂ => h.trans h₂
    | inr o => exact fun h₂ => h.trans h₂

private noncomputable def dagInnerGate {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) (α β : ExtVal V) : ExtVal V :=
  let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
  let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
  (@Finset.filter (BitString m)
    (fun y => y ∈ B ∧ childCond P c₁ α y ∧ childCond P c₂ β y)
    (Classical.decPred _) univ).inf fun y => embedVal ((P.innerTri j).bob y)

private theorem dagInnerGate_mono {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) :
    ∀ ⦃a₁ a₂ b₁ b₂ : ExtVal V⦄, a₁ ≤ a₂ → b₁ ≤ b₂ →
      dagInnerGate P B j a₁ b₁ ≤ dagInnerGate P B j a₂ b₂ := by
  intro a₁ a₂ b₁ b₂ ha hb
  apply Finset.inf_mono
  intro y hy
  have hy' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_univ y, hy'.right.left,
      childCond_anti P _ ha y hy'.right.right.left,
      childCond_anti P _ hb y hy'.right.right.right⟩

private def dagNodeWireIdx {m k : ℕ} : Option (Fin k ⊕ Fin m) → ℕ
  | none => 0
  | some (.inr e) => 1 + e.val
  | some (.inl i) => 1 + m + i.val

private theorem dagNodeWireIdx_liftChild_lt {m k : ℕ} (j : Fin k)
    (c : Option (Fin j.val ⊕ Fin m)) :
    dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < 1 + m + j.val := by
  cases c with
  | none => dsimp only [TriangleDagProtocol.liftChild, Option.map_none, dagNodeWireIdx]; omega
  | some s =>
    cases s with
    | inr e =>
      dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
        dagNodeWireIdx]
      have := e.isLt; omega
    | inl i =>
      dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
        Fin.castLE_mk, dagNodeWireIdx]
      have hi : i.val < j.val := i.isLt
      change 1 + m + i.val < 1 + m + j.val
      omega

private noncomputable def dagStepGate {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) :
    CuttingPlanes.MonRealGate m (ExtVal V) (1 + m + j.val) :=
  .bin ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.leftChild j)),
      dagNodeWireIdx_liftChild_lt j (P.leftChild j)⟩
    ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.rightChild j)),
      dagNodeWireIdx_liftChild_lt j (P.rightChild j)⟩
    (dagInnerGate P B j) (dagInnerGate_mono P B j)

private theorem dagStepGate_cast_eq {m k t : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) {j₁ j₂ : Fin k} (hj : j₁ = j₂)
    (h1 : 1 + m + j₁.val = t) (h2 : 1 + m + j₂.val = t) :
    (h1 ▸ dagStepGate P B j₁) = (h2 ▸ dagStepGate P B j₂) := by
  subst hj
  rfl

/-- **Converse `TriangleDagProtocol → MonRealDAG` equivalence** (`D.binCount ≤ k`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` over
`[LinearOrder V]` compiles to a `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
separating `A` from `B` at threshold `tau`. -/
theorem TriangleDagProtocol.exists_monRealDAG {m k : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)}
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (hP : P.Solves ExceedsAt A B) :
    ∃ (D : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      D.binCount ≤ k ∧
      (∀ x ∈ A, tau ≤ D.eval x) ∧
      (∀ y ∈ B, D.eval y < tau) := by
  classical
  let v₀ (e : Fin m) : ExtVal V :=
    (univ.filter fun x : BitString m => x ∈ A ∧ x e = false).sup
      fun x => embedVal ((P.leafTri e).alice x)
  let v₁ (e : Fin m) : ExtVal V :=
    (univ.filter fun y : BitString m => y ∈ B ∧ y e = true).inf
      fun y => embedVal ((P.leafTri e).bob y)
  have hvle (e : Fin m) : v₀ e ≤ v₁ e := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨_, hxA, hxe⟩ := mem_filter.mp hx
    apply Finset.le_inf
    intro y hy
    obtain ⟨_, hyB, _⟩ := mem_filter.mp hy
    rw [embedVal_le_iff]
    by_contra hgt
    have hmem : (P.leafTri e).mem x y := not_le.mp hgt
    have hex : ExceedsAt x y e := hP.leaf_sound e x hxA y hyB hmem
    rw [hex.left] at hxe
    exact Bool.noConfusion hxe
  have hWireLtAll (r : Option (Fin k ⊕ Fin m)) :
      dagNodeWireIdx (m := m) (k := k) r < 1 + m + k := by
    cases r with
    | none => dsimp only [dagNodeWireIdx]; omega
    | some s =>
      cases s with
      | inr e => dsimp only [dagNodeWireIdx]; have := e.isLt; omega
      | inl i => dsimp only [dagNodeWireIdx]; have := i.isLt; omega
  let totalSize : ℕ := 1 + m + k + 1
  let rootGate : CuttingPlanes.MonRealGate m (ExtVal V) (1 + m + k) :=
    match P.root with
    | none => .const (if B = ∅ then ⊤ else ⊥)
    | some r => .unary ⟨dagNodeWireIdx (m := m) (k := k) (some r), hWireLtAll (some r)⟩
        id monotone_id
  have hRootNotBin : rootGate.isBin = false := by
    dsimp only [rootGate]
    cases P.root <;> rfl
  let D : CuttingPlanes.MonRealDAG m (ExtVal V) :=
    { size := totalSize
      hPos := by dsimp only [totalSize]; omega
      gates := fun t =>
        if ht0 : t.val = 0 then
          .const ⊥
        else if htm : t.val < 1 + m then
          let e : Fin m := ⟨t.val - 1, by omega⟩
          .var e (v₀ e) (v₁ e) (hvle e)
        else if htk : t.val < 1 + m + k then
          let j : Fin k := ⟨t.val - (1 + m), by omega⟩
          (show 1 + m + j.val = t.val by dsimp only [j]; omega) ▸ dagStepGate P B j
        else
          (show 1 + m + k = t.val by have := t.isLt; dsimp only [totalSize] at this; omega) ▸
            rootGate }
  have hbin : D.binCount ≤ k := by
    unfold CuttingPlanes.MonRealDAG.binCount
    rw [List.countP_eq_length_filter]
    have hmap : ((List.finRange D.size).filter fun t => (D.gates t).isBin) ⊆
        (List.finRange k).map fun j => ⟨1 + m + j.val, by dsimp only [D, totalSize]; omega⟩ := by
      intro t ht
      have htb : (D.gates t).isBin = true := (List.mem_filter.mp ht).right
      by_cases ht_last : t.val = 1 + m + k
      · have htFin : t = ⟨1 + m + k, by dsimp only [D, totalSize]; omega⟩ := Fin.ext ht_last
        rw [htFin] at htb
        have hgl : D.gates ⟨1 + m + k, by dsimp only [D, totalSize]; omega⟩ = rootGate := by
          dsimp only [D]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hgl, hRootNotBin] at htb
        cases htb
      · dsimp only [D] at htb
        split_ifs at htb with ht0 htm htk
        · cases htb
        · cases htb
        · rw [List.mem_map]
          refine ⟨⟨t.val - (1 + m), by omega⟩, List.mem_finRange _, ?_⟩
          ext
          dsimp only
          omega
        · exfalso
          have := t.isLt
          dsimp only [D, totalSize] at this
          omega
    have hnodup : ((List.finRange D.size).filter fun t => (D.gates t).isBin).Nodup :=
      (List.nodup_finRange D.size).filter _
    calc ((List.finRange D.size).filter fun t => (D.gates t).isBin).length
        ≤ ((List.finRange k).map fun j : Fin k =>
            (⟨1 + m + j.val, by dsimp only [D, totalSize]; omega⟩ : Fin D.size)).length :=
          hnodup.length_le_of_subset hmap
      _ = k := by simp only [List.length_map, List.length_finRange]
  have hLeafInv (e : Fin m) :
      let w : Fin D.size := ⟨1 + e.val, by dsimp only [D, totalSize]; have := e.isLt; omega⟩
      (∀ x ∈ A, embedVal ((P.leafTri e).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.leafTri e).bob y)) := by
    intro w
    have hgw : D.gates w = .var e (v₀ e) (v₁ e) (hvle e) := by
      dsimp only [D, w]
      have hne0 : 1 + e.val ≠ 0 := by omega
      have hltm : 1 + e.val < 1 + m := by have := e.isLt; omega
      rw [dite_eq_right hne0, dite_eq_left hltm]
      have heq : (⟨1 + e.val - 1, by omega⟩ : Fin m) = e := by ext; dsimp only; omega
      simp only [heq]
    constructor
    · intro x hxA
      rw [D.evalWire_var x w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hxe : x e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.le_sup (f := fun x' => embedVal ((P.leafTri e).alice x'))
          (mem_filter.mpr ⟨mem_univ x, hxA, hxe⟩)
      · simp only [↓reduceIte]
        apply Finset.le_inf
        intro y hy
        obtain ⟨_, hyB, hye⟩ := mem_filter.mp hy
        rw [embedVal_le_iff]
        by_contra hgt
        have hex := hP.leaf_sound e x hxA y hyB (not_le.mp hgt)
        rw [hex.right] at hye
        exact Bool.noConfusion hye
    · intro y hyB
      rw [D.evalWire_var y w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hye : y e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Finset.sup_le
        intro x hx
        obtain ⟨_, hxA, hxe⟩ := mem_filter.mp hx
        rw [embedVal_le_iff]
        by_contra hgt
        have hex := hP.leaf_sound e x hxA y hyB (not_le.mp hgt)
        rw [hex.left] at hxe
        exact Bool.noConfusion hxe
      · simp only [↓reduceIte]
        exact Finset.inf_le (mem_filter.mpr ⟨mem_univ y, hyB, hye⟩)
  have hInnerInv : ∀ (idx : ℕ) (hidx : idx < k),
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, by dsimp only [D, totalSize]; omega⟩
      (∀ x ∈ A, embedVal ((P.innerTri j).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.innerTri j).bob y)) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, by dsimp only [D, totalSize]; omega⟩
      let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
      let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
      let w₁ : Fin (1 + m + idx) := ⟨dagNodeWireIdx (m := m) (k := k) c₁,
        dagNodeWireIdx_liftChild_lt j (P.leftChild j)⟩
      let w₂ : Fin (1 + m + idx) := ⟨dagNodeWireIdx (m := m) (k := k) c₂,
        dagNodeWireIdx_liftChild_lt j (P.rightChild j)⟩
      have hgw : D.gates w = .bin w₁ w₂ (dagInnerGate P B j) (dagInnerGate_mono P B j) := by
        change D.gates w = dagStepGate P B j
        dsimp only [D, w]
        have hne0 : 1 + m + idx ≠ 0 := by omega
        have hnotm : ¬ (1 + m + idx < 1 + m) := by omega
        have hltk : 1 + m + idx < 1 + m + k := by omega
        rw [dite_eq_right hne0, dite_eq_right hnotm, dite_eq_left hltk]
        generalize_proofs hp1 hp2
        have hj_eq : (⟨1 + m + idx - (1 + m), hp1⟩ : Fin k) = j := by
          ext; dsimp only [j]; omega
        exact dagStepGate_cast_eq P B hj_eq hp2 rfl
      have hChildB (c : Option (Fin j.val ⊕ Fin m))
          (hcLt : dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < D.size) :
          ∀ y ∈ B, childCond P (TriangleDagProtocol.liftChild j c)
            (D.evalWire y ⟨dagNodeWireIdx (m := m) (k := k)
              (TriangleDagProtocol.liftChild j c), hcLt⟩) y := by
        intro y hyB
        cases c with
        | none => trivial
        | some s =>
          cases s with
          | inr e =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              childCond, dagNodeWireIdx]
            exact (hLeafInv e).right y hyB
          | inl i =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
              Fin.castLE_mk, childCond, dagNodeWireIdx]
            exact (ih i.val i.isLt (Nat.lt_trans i.isLt hidx)).right y hyB
      have hChildA (c : Option (Fin j.val ⊕ Fin m))
          (hcLt : dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < D.size) :
          ∀ x ∈ A, ∀ y ∈ B,
            P.nodeMem (TriangleDagProtocol.liftChild j c) x y →
            ¬ childCond P (TriangleDagProtocol.liftChild j c)
              (D.evalWire x ⟨dagNodeWireIdx (m := m) (k := k)
                (TriangleDagProtocol.liftChild j c), hcLt⟩) y := by
        intro x hxA y _ hmem hcond
        cases c with
        | none => exact hmem
        | some s =>
          cases s with
          | inr e =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              TriangleDagProtocol.nodeMem, RealTriangle.mem] at hmem
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              childCond, dagNodeWireIdx] at hcond
            have ha := (hLeafInv e).left x hxA
            exact not_lt_of_ge (ha.trans hcond) (embedVal_lt_iff.mpr hmem)
          | inl i =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
              Fin.castLE_mk, TriangleDagProtocol.nodeMem, RealTriangle.mem] at hmem
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
              Fin.castLE_mk, childCond, dagNodeWireIdx] at hcond
            have ha := (ih i.val i.isLt (Nat.lt_trans i.isLt hidx)).left x hxA
            exact not_lt_of_ge (ha.trans hcond) (embedVal_lt_iff.mpr hmem)
      constructor
      · intro x hxA
        rw [D.evalWire_bin x w w₁ w₂ _ _ hgw]
        unfold dagInnerGate
        apply Finset.le_inf
        intro y hy
        have hy' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
        obtain ⟨_, hyB, hc1, hc2⟩ := hy'
        rw [embedVal_le_iff]
        by_contra hgt
        have hmem_j : (P.innerTri j).mem x y := not_le.mp hgt
        rcases hP.step_covers j x hxA y hyB hmem_j with hm1 | hm2
        · exact hChildA (P.leftChild j) (Nat.lt_trans w₁.isLt w.isLt) x hxA y hyB hm1 hc1
        · exact hChildA (P.rightChild j) (Nat.lt_trans w₂.isLt w.isLt) x hxA y hyB hm2 hc2
      · intro y hyB
        rw [D.evalWire_bin y w w₁ w₂ _ _ hgw]
        unfold dagInnerGate
        apply Finset.inf_le
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ y, hyB, ?_, ?_⟩
        · exact hChildB (P.leftChild j) (Nat.lt_trans w₁.isLt w.isLt) y hyB
        · exact hChildB (P.rightChild j) (Nat.lt_trans w₂.isLt w.isLt) y hyB
  let outW : Fin D.size := ⟨1 + m + k, by dsimp only [D, totalSize]; omega⟩
  have hEvalEq : ∀ z : BitString m, D.eval z = D.evalWire z outW := by
    intro z
    unfold CuttingPlanes.MonRealDAG.eval
    congr 1
  have hg_out_base : D.gates outW = rootGate := by
    dsimp only [D, outW]
    have hne0 : 1 + m + k ≠ 0 := by omega
    have hnotm : ¬ (1 + m + k < 1 + m) := by omega
    have hnotk : ¬ (1 + m + k < 1 + m + k) := by omega
    rw [dite_eq_right hne0, dite_eq_right hnotm, dite_eq_right hnotk]
  cases hroot : P.root with
  | none =>
    have hg_out : D.gates outW = .const (if B = ∅ then ⊤ else ⊥) := by
      rw [hg_out_base]
      dsimp only [rootGate]
      rw [hroot]
    refine ⟨D, ⊤, hbin, ?_, ?_⟩
    · intro x hxA
      rw [hEvalEq, D.evalWire_const x outW _ hg_out]
      by_cases hB0 : B = ∅
      · rw [ite_eq_left hB0]
      · obtain ⟨y, hyB⟩ := Set.ne_empty_iff_nonempty.mp hB0
        have hrc := hP.root_covers x hxA y hyB
        rw [hroot] at hrc
        exact hrc.elim
    · intro y hyB
      have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y, hyB⟩
      rw [hEvalEq, D.evalWire_const y outW _ hg_out, ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤
  | some r =>
    let rWire : Fin (1 + m + k) :=
      ⟨dagNodeWireIdx (m := m) (k := k) (some r), hWireLtAll (some r)⟩
    have hg_out : D.gates outW = .unary rWire id monotone_id := by
      rw [hg_out_base]
      dsimp only [rootGate]
      rw [hroot]
    let a_r : BitString m → V := Sum.elim (fun i => (P.innerTri i).alice)
      (fun e => (P.leafTri e).alice) r
    let b_r : BitString m → V := Sum.elim (fun i => (P.innerTri i).bob)
      (fun e => (P.leafTri e).bob) r
    have hrInv :
        let rwFin : Fin D.size := ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩
        (∀ x ∈ A, embedVal (a_r x) ≤ D.evalWire x rwFin) ∧
        (∀ y ∈ B, D.evalWire y rwFin ≤ embedVal (b_r y)) := by
      cases r with
      | inl i => exact hInnerInv i.val i.isLt
      | inr e => exact hLeafInv e
    let tau : ExtVal V := (univ.filter fun x : BitString m => x ∈ A).inf fun x => embedVal (a_r x)
    refine ⟨D, tau, hbin, ?_, ?_⟩
    · intro x hxA
      rw [hEvalEq, D.evalWire_unary x outW rWire id monotone_id hg_out, id_eq]
      exact (Finset.inf_le (mem_filter.mpr ⟨mem_univ x, hxA⟩)).trans (hrInv.left x hxA)
    · intro y hyB
      rw [hEvalEq, D.evalWire_unary y outW rWire id monotone_id hg_out, id_eq]
      have hy_le : D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ ≤ embedVal (b_r y) :=
        hrInv.right y hyB
      have hy_lt_top :
          D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ < (⊤ : ExtVal V) :=
        lt_of_le_of_lt hy_le (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (b_r y)))
      rw [Finset.lt_inf_iff hy_lt_top]
      intro x hxF
      have hxA : x ∈ A := (mem_filter.mp hxF).right
      have hrc := hP.root_covers x hxA y hyB
      rw [hroot] at hrc
      have hlt_v : b_r y < a_r x := by
        cases r with
        | inl i => exact hrc
        | inr e => exact hrc
      exact lt_of_le_of_lt hy_le (embedVal_lt_iff.mpr hlt_v)

/-! ### Part 2: General Real-Halfspace Semantic Interpolation -/

/-- **General real-halfspace semantic interpolation** [Krajíček][Krajicek1997],
[Pudlák][Pudlak1997], [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016], [Sokolov2017]: any
`k`-line semantic refutation whose lines admit complement-triangles on `Models 𝒜 × Models ℬ` over
`[LinearOrder V]` and whose `𝒜`-initial lines each solve `ExceedsAt` at a single coordinate
`e : Fin m` per `𝒜`-axiom (`hleaf`) yields a separating `MonRealDAG m (WithBot (WithTop V))` with
`C.binCount ≤ k`. -/
theorem exists_monRealDAG_of_realTriangle_semanticRefutation {m k : ℕ}
    {Y Z V : Type*} [LinearOrder V]
    {𝒜 : Set (Set (Fin m ⊕ Y → Bool))} {ℬ : Set (Set (Fin m ⊕ Z → Bool))}
    {D : Fin k → Set (Fin m ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (SemanticDerivation.initSets 𝒜 ℬ) D)
    (tri : Fin k → RealTriangle ((Fin m → Bool) × (Y → Bool)) ((Fin m → Bool) × (Z → Bool)) V)
    (htri : ∀ j a b, a ∈ SemanticDerivation.Models 𝒜 →
      b ∈ SemanticDerivation.Models ℬ →
      ((tri j).mem a b ↔ ¬ SemanticDerivation.MemRight (D j) a b))
    (hleaf : ∀ j S, S ∈ 𝒜 → SemanticDerivation.leftCylinder S = D j →
      ∃ e : Fin m, ∀ a ∈ SemanticDerivation.Models 𝒜,
        ∀ b ∈ SemanticDerivation.Models ℬ,
          (tri j).mem a b → ExceedsAt a.fst b.fst e) :
    ∃ (C : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      C.binCount ≤ k ∧
      (∀ u q, (u, q) ∈ SemanticDerivation.Models 𝒜 → tau ≤ C.eval u) ∧
      (∀ v r, (v, r) ∈ SemanticDerivation.Models ℬ → C.eval v < tau) := by
  classical
  let A : Set (BitString m) := {u | ∃ q, (u, q) ∈ SemanticDerivation.Models 𝒜}
  let B : Set (BitString m) := {v | ∃ r, (v, r) ∈ SemanticDerivation.Models ℬ}
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨u₀, q₀, hA₀⟩, ⟨v₀, r₀, hB₀⟩⟩ := hAB
    obtain ⟨hder, j₀, hj₀⟩ := hD
    have hmem_j₀ : (tri j₀).mem (u₀, q₀) (v₀, r₀) :=
      (htri j₀ (u₀, q₀) (v₀, r₀) hA₀ hB₀).mpr (by simp only [SemanticDerivation.MemRight, hj₀,
        Set.mem_empty_iff_false, not_false_eq_true])
    let v_lo : V := (tri j₀).bob (v₀, r₀)
    let v_hi : V := (tri j₀).alice (u₀, q₀)
    have hvlt : v_lo < v_hi := hmem_j₀
    let witA (u : BitString m) : Y → Bool :=
      if hu : u ∈ A then hu.choose else fun _ => false
    let witB (v : BitString m) : Z → Bool :=
      if hv : v ∈ B then hv.choose else fun _ => false
    have hwitA {u : BitString m} (hu : u ∈ A) : (u, witA u) ∈ SemanticDerivation.Models 𝒜 := by
      dsimp only [witA]
      rw [dite_eq_left hu]
      exact hu.choose_spec
    have hwitB {v : BitString m} (hv : v ∈ B) : (v, witB v) ∈ SemanticDerivation.Models ℬ := by
      dsimp only [witB]
      rw [dite_eq_left hv]
      exact hv.choose_spec
    let P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k :=
      { innerTri := fun j =>
          ⟨fun u => (tri j).alice (u, witA u), fun v => (tri j).bob (v, witB v)⟩
        leafTri := fun e =>
          ⟨fun u => if u e then v_hi else v_lo, fun v => if v e then v_hi else v_lo⟩
        leftChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose.val, hd.choose_spec.choose_spec.left⟩)
          else if hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j then
            some (.inr (hleaf j hAc.choose hAc.choose_spec.left hAc.choose_spec.right).choose)
          else
            none
        rightChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose_spec.choose.val, hd.choose_spec.choose_spec.right.left⟩)
          else
            none
        root := some (.inl j₀) }
    have hleaf_iff : ∀ (e : Fin m) (u v : BitString m),
        (P.leafTri e).mem u v ↔ ExceedsAt u v e := by
      intro e u v
      dsimp only [P, RealTriangle.mem, ExceedsAt]
      cases hu : u e <;> cases hv : v e
      · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.left⟩
      · exact ⟨fun h => absurd h (not_lt_of_ge (le_of_lt hvlt)), fun h => nomatch h.left⟩
      · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hvlt⟩
      · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.right⟩
    have hP : P.Solves ExceedsAt A B := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv
        exact (htri j₀ (u, witA u) (v, witB v) (hwitA hu) (hwitB hv)).mpr
          (by simp only [SemanticDerivation.MemRight, hj₀, Set.mem_empty_iff_false,
            not_false_eq_true])
      · intro j u hu v hv hmem_j
        have hnotj : ¬ SemanticDerivation.MemRight (D j) (u, witA u) (v, witB v) :=
          (htri j (u, witA u) (v, witB v) (hwitA hu) (hwitB hv)).mp hmem_j
        by_cases hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j
        · have hl : P.leftChild j =
              some (.inl ⟨hd.choose.val, hd.choose_spec.choose_spec.left⟩) := dite_eq_left hd
          have hr : P.rightChild j =
              some (.inl ⟨hd.choose_spec.choose.val, hd.choose_spec.choose_spec.right.left⟩) :=
            dite_eq_left hd
          rw [hl, hr]
          dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
            Fin.castLE_mk, Fin.eta, TriangleDagProtocol.nodeMem]
          have hsub := hd.choose_spec.choose_spec.right.right
          by_cases h1 : SemanticDerivation.MemRight (D hd.choose) (u, witA u) (v, witB v)
          · have hnot2 : ¬ SemanticDerivation.MemRight
                (D hd.choose_spec.choose) (u, witA u) (v, witB v) :=
              fun h2 => hnotj (hsub ⟨h1, h2⟩)
            exact Or.inr ((htri hd.choose_spec.choose (u, witA u) (v, witB v)
              (hwitA hu) (hwitB hv)).mpr hnot2)
          · exact Or.inl ((htri hd.choose (u, witA u) (v, witB v)
              (hwitA hu) (hwitB hv)).mpr h1)
        · by_cases hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j
          · have hl : P.leftChild j =
                some (.inr (hleaf j hAc.choose hAc.choose_spec.left
                  hAc.choose_spec.right).choose) := by
              dsimp only [P]
              rw [dite_eq_right hd, dite_eq_left hAc]
            rw [hl]
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              TriangleDagProtocol.nodeMem]
            rw [hleaf_iff]
            exact Or.inl ((hleaf j hAc.choose hAc.choose_spec.left
              hAc.choose_spec.right).choose_spec
              (u, witA u) (hwitA hu) (v, witB v) (hwitB hv) hmem_j)
          · rcases hder j with (hA' | ⟨S, hS, hSD⟩) | huniv | hd'
            · exact absurd hA' hAc
            · exfalso
              apply hnotj
              rw [SemanticDerivation.MemRight, ← hSD, SemanticDerivation.mem_rightCylinder]
              exact hwitB hv S hS
            · exfalso
              apply hnotj
              rw [SemanticDerivation.MemRight, huniv]
              trivial
            · exact absurd hd' hd
      · intro o u _ v _ hmem_o
        exact (hleaf_iff o u v).mp hmem_o
    obtain ⟨C, tau, hbin, hCA, hCB⟩ := P.exists_monRealDAG hP
    exact ⟨C, tau, hbin, fun u q h => hCA u ⟨q, h⟩, fun v r h => hCB v ⟨r, h⟩⟩
  · let valConst : ExtVal V := if B = ∅ then ⊤ else ⊥
    let C : CuttingPlanes.MonRealDAG m (ExtVal V) :=
      { size := 1
        hPos := Nat.zero_lt_one
        gates := fun _ => .const valConst }
    have hbin : C.binCount ≤ k := by
      have h0 : C.binCount = 0 := rfl
      rw [h0]
      exact Nat.zero_le k
    have heval : ∀ z : BitString m, C.eval z = valConst := fun z =>
      C.evalWire_const z ⟨0, Nat.zero_lt_one⟩ valConst rfl
    refine ⟨C, ⊤, hbin, ?_, ?_⟩
    · intro u q hAq
      rw [heval]
      by_cases hB0 : B = ∅
      · dsimp only [valConst]; rw [ite_eq_left hB0]
      · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hB0
        exact absurd ⟨⟨u, q, hAq⟩, ⟨v, hv⟩⟩ hAB
    · intro v r hBr
      have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨v, r, hBr⟩
      rw [heval]
      dsimp only [valConst]
      rw [ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤

/-! ### Part 3: Ordered-Value Semifilter Fusion & `PairCertificate → RealProtocol` -/

/-- A pair of ordered-comparison triangles on `X × Y`. -/
structure TrianglePair (X Y V : Type*) [Preorder V] where
  /-- First comparison triangle. -/
  leftTri : RealTriangle X Y V
  /-- Second comparison triangle. -/
  rightTri : RealTriangle X Y V

/-- Complementary upper-level fiber pair `(p.leftTri.fiber x, p.rightTri.fiber x)` at `x : X`. -/
@[expose] def TrianglePair.fiberPair {X Y V : Type*} [Preorder V]
    (p : TrianglePair X Y V) (x : X) : Set Y × Set Y :=
  (p.leftTri.fiber x, p.rightTri.fiber x)

/-- Finite list of ordered-comparison triangle pairs defeating every admissible semifilter witness
above `target`. -/
structure TrianglePairCover {U : Type*} {n : ℕ} (target : Set U)
    (input : Fin n → Set U) (V : Type*) [Preorder V]
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) where
  /-- Listed triangle pairs between `target` and `targetᶜ`. -/
  pairs : List (TrianglePair target ↥(targetᶜ) V)
  /-- Every admissible semifilter witness fails to preserve some listed triangle pair's fiber. -/
  isCover : ∀ w : SemifilterWitness target input admissible,
    ¬ ∀ p ∈ pairs, w.filter.PreservesPair (p.fiberPair w.point)

private def gateTrianglePair? {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V) (t : Fin D.size) :
    Option (TrianglePair target ↥(targetᶜ) V) :=
  match D.gates t with
  | .bin i j _ _ =>
      let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
      let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
      some ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
            ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
  | _ => none

private theorem length_filterMap_gateTrianglePair {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V) :
    ∀ ls : List (Fin D.size),
      (ls.filterMap (gateTrianglePair? (target := target) D)).length =
        ls.countP (fun t => (D.gates t).isBin)
  | [] => rfl
  | t :: ts => by
    rw [List.filterMap_cons]
    have ih := length_filterMap_gateTrianglePair (target := target) D ts
    have hgt : gateTrianglePair? (target := target) D t =
        match D.gates t with
        | .bin i j _ _ =>
            let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
            let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
            some ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
                  ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
        | _ => none := rfl
    rw [hgt]
    cases hg : D.gates t
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.length_cons, List.countP_cons_of_pos, hg,
        CuttingPlanes.MonRealGate.isBin, ih]

/-- Exact `binCount`-preserving extraction from any `MonRealDAG n V` over an arbitrary
`[Preorder V]` (constants, input wires, and monotone unary gates cost zero). -/
def TrianglePairCover.ofMonRealDAG {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V)
    (hsep : ∀ x ∈ target, ∀ y ∈ targetᶜ, ¬ D.eval x ≤ D.eval y)
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    TrianglePairCover target (fun i => {x : BitString n | x i = true}) V admissible where
  pairs := (List.finRange D.size).filterMap (gateTrianglePair? (target := target) D)
  isCover w hp := by
    have hwire : ∀ (t : ℕ) (ht : t < D.size),
        w.filter {y : ↥(targetᶜ) | D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        cases hg : D.gates ⟨t, ht⟩ with
        | const c =>
          have heq : {y : ↥(targetᶜ) |
              D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} = Set.univ := by
            ext y
            simp only [D.evalWire_const _ ⟨t, ht⟩ c hg, Set.mem_ofPred_eq, le_rfl, Set.mem_univ]
          rw [heq]
          exact w.filter.apply_univ
        | var e v₀ v₁ hle =>
          cases hxe : w.point.val e
          · have heq : {y : ↥(targetᶜ) |
                D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} = Set.univ := by
              ext y
              simp only [D.evalWire_var _ ⟨t, ht⟩ e v₀ v₁ hle hg, hxe, Bool.false_eq_true,
                ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              cases y.val e
              · exact le_rfl
              · exact hle
            rw [heq]
            exact w.filter.apply_univ
          · have habove := w.above e hxe
            refine w.filter.monotone ?_ habove
            intro y hy
            have hye : y.val e = true := hy
            simp only [D.evalWire_var _ ⟨t, ht⟩ e v₀ v₁ hle hg, hxe, hye, ↓reduceIte,
              Set.mem_ofPred_eq, le_rfl]
        | unary i f hf =>
          have hi := ih i.val i.isLt (Nat.lt_trans i.isLt ht)
          refine w.filter.monotone ?_ hi
          intro y hy
          simp only [D.evalWire_unary _ ⟨t, ht⟩ i f hf hg, Set.mem_ofPred_eq]
          exact hf hy
        | bin i j g hgm =>
          let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt ht⟩
          let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt ht⟩
          let p : TrianglePair target ↥(targetᶜ) V :=
            ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
             ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
          have hp_mem : p ∈ (List.finRange D.size).filterMap
              (gateTrianglePair? (target := target) D) := by
            rw [List.mem_filterMap]
            refine ⟨⟨t, ht⟩, List.mem_finRange _, ?_⟩
            unfold gateTrianglePair?
            rw [hg]
          have hpres := hp p hp_mem (ih i.val i.isLt wi.isLt) (ih j.val j.isLt wj.isLt)
          refine w.filter.monotone ?_ hpres
          intro y hy
          simp only [D.evalWire_bin _ ⟨t, ht⟩ i j g hgm hg, Set.mem_ofPred_eq]
          exact hgm hy.left hy.right
    have hout := hwire (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one)
    have hemp : {y : ↥(targetᶜ) |
        D.evalWire w.point.val ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩ ≤
          D.evalWire y.val ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩} = ∅ := by
      ext y
      exact ⟨fun hle => absurd hle (hsep w.point.val w.point.property y.val y.property),
        fun h => nomatch h⟩
    rw [hemp] at hout
    exact w.filter.not_apply_empty hout

/-- `TrianglePairCover.ofMonRealDAG` produces a cover of exact length `D.binCount`. -/
@[simp] theorem TrianglePairCover.length_ofMonRealDAG {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V)
    (hsep : ∀ x ∈ target, ∀ y ∈ targetᶜ, ¬ D.eval x ≤ D.eval y)
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    (TrianglePairCover.ofMonRealDAG D hsep admissible).pairs.length = D.binCount :=
  length_filterMap_gateTrianglePair D (List.finRange D.size)

private noncomputable def setTrianglePair {X Y V : Type*} [Preorder V] (v₀ v₁ : V)
    (p : Set Y × Set Y) : TrianglePair X Y V :=
  ⟨⟨fun _ => v₁, fun y => @ite _ (y ∈ p.fst) (Classical.propDecidable _) v₁ v₀⟩,
   ⟨fun _ => v₁, fun y => @ite _ (y ∈ p.snd) (Classical.propDecidable _) v₁ v₀⟩⟩

private theorem fiberPair_setTrianglePair {X Y V : Type*} [Preorder V] {v₀ v₁ : V}
    (hlt : v₀ < v₁) (p : Set Y × Set Y) (x : X) :
    (setTrianglePair (X := X) v₀ v₁ p).fiberPair x = p := by
  refine Prod.ext (Set.ext fun y => ?_) (Set.ext fun y => ?_)
  · change (v₁ ≤ @ite _ (y ∈ p.fst) (Classical.propDecidable _) v₁ v₀) ↔ y ∈ p.fst
    by_cases hy : y ∈ p.fst
    · rw [ite_eq_left hy]; exact ⟨fun _ => hy, fun _ => le_rfl⟩
    · rw [ite_eq_right hy]; exact ⟨fun h => absurd h (not_le_of_gt hlt), fun h => absurd h hy⟩
  · change (v₁ ≤ @ite _ (y ∈ p.snd) (Classical.propDecidable _) v₁ v₀) ↔ y ∈ p.snd
    by_cases hy : y ∈ p.snd
    · rw [ite_eq_left hy]; exact ⟨fun _ => hy, fun _ => le_rfl⟩
    · rw [ite_eq_right hy]; exact ⟨fun h => absurd h (not_le_of_gt hlt), fun h => absurd h hy⟩

/-- Lossless embedding of a Boolean `PairCover` into `TrianglePairCover` over `Bool`. -/
noncomputable def PairCover.toTrianglePairCover {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {admissible : Semifilter ↥(targetᶜ) → Prop}
    (c : PairCover target input admissible) :
    TrianglePairCover target input Bool admissible where
  pairs := c.pairs.map (setTrianglePair false true)
  isCover w hp :=
    c.isCover w fun p hp_mem =>
      fiberPair_setTrianglePair Bool.false_lt_true p w.point ▸
        hp _ (List.mem_map_of_mem hp_mem)

/-- `PairCover.toTrianglePairCover` preserves exact pair count. -/
@[simp] theorem PairCover.length_toTrianglePairCover {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {admissible : Semifilter ↥(targetᶜ) → Prop}
    (c : PairCover target input admissible) :
    c.toTrianglePairCover.pairs.length = c.pairs.length :=
  List.length_map _

private theorem trianglePairCover_compactInvalid {n : ℕ} {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra)
    (x : target)
    (y : Fin (PairCertificate.compactSize (c.pairs.map fun p => p.fiberPair x)) → Bool) :
    PairCertificate.compactInvalid (c.pairs.map fun p => p.fiberPair x)
      (fun i => {u : ↥(targetᶜ) | u.val i = true}) x.val y := by
  classical
  let fx := c.pairs.map fun p => p.fiberPair x
  let sources : Fin n → Set ↥(targetᶜ) := fun i => {u | u.val i = true}
  rw [← PairCertificate.invalid_expandLabels_iff]
  by_contra hnot
  obtain ⟨F, hF, hl, ha⟩ :=
    PairCertificate.exists_filter_of_not_invalid fx sources x.val
      (PairCertificate.expandLabels fx y) hnot
  have hnb := PairCertificate.not_breaksPair_expandLabels fx y
  refine c.isCover ⟨x, F, hF, fun i hi => ha i hi⟩ fun p hp hleft hright => ?_
  have hp_fx : p.fiberPair x ∈ fx := List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hp_fx
  by_contra hinter
  refine hnb ⟨idx, ?_, ?_, ?_⟩
  · exact (hl (some (PairCertificate.left fx idx))).mp
      (by simpa only [PairCertificate.sets_left, hget] using hleft)
  · exact (hl (some (PairCertificate.right fx idx))).mp
      (by simpa only [PairCertificate.sets_right, hget] using hright)
  · rw [Bool.eq_false_iff]
    intro hk
    exact hinter (by
      have hmem := (hl (some (PairCertificate.inter fx idx))).mpr hk
      simpa only [PairCertificate.sets_inter, hget] using hmem)

private noncomputable def buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)),
      ((Fin qs.length → Bool) → Z) →
      StabbingPlanes.RealProtocol X Y Z
  | [], leafFn => .output (leafFn Fin.elim0)
  | q :: qs, leafFn =>
      .query (fun x => -q.alice x) (fun y => -q.bob y)
        (buildNonAdaptiveQueries qs fun f => leafFn (Fin.cons false f))
        (buildNonAdaptiveQueries qs fun f => leafFn (Fin.cons true f))

private theorem depth_buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)) (leafFn : (Fin qs.length → Bool) → Z),
      (buildNonAdaptiveQueries qs leafFn).depth ≤ qs.length
  | [], _ => le_rfl
  | _ :: qs, leafFn => by
      dsimp only [buildNonAdaptiveQueries, StabbingPlanes.RealProtocol.depth, List.length_cons]
      have h1 := depth_buildNonAdaptiveQueries qs (fun f => leafFn (Fin.cons false f))
      have h2 := depth_buildNonAdaptiveQueries qs (fun f => leafFn (Fin.cons true f))
      omega

private theorem run_buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)) (leafFn : (Fin qs.length → Bool) → Z) (x : X) (y : Y),
      (buildNonAdaptiveQueries qs leafFn).run x y =
        leafFn (fun idx => @decide ((qs[idx.val]).alice x ≤ (qs[idx.val]).bob y)
          (Classical.propDecidable _))
  | [], leafFn, _, _ => congrArg leafFn (funext fun idx => Fin.elim0 idx)
  | q :: qs, leafFn, x, y => by
      dsimp only [buildNonAdaptiveQueries, StabbingPlanes.RealProtocol.run]
      by_cases hlt : -q.alice x < -q.bob y
      · rw [ite_eq_left hlt, run_buildNonAdaptiveQueries]
        congr 1
        funext idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · have hnotle : ¬ (q.alice x ≤ q.bob y) := by linarith
          simp only [Fin.cons_zero, Fin.val_zero, List.getElem_cons_zero]
          exact (decide_eq_false hnotle).symm
        · simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]
      · rw [ite_eq_right hlt, run_buildNonAdaptiveQueries]
        congr 1
        funext idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · have hle : q.alice x ≤ q.bob y := by linarith
          simp only [Fin.cons_zero, Fin.val_zero, List.getElem_cons_zero]
          exact (decide_eq_true hle).symm
        · simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]

/-- **Alice-local `RealProtocol` extraction from `TrianglePairCover`** (original extension of
`PairCertificate` [Cavalar and Oliveira][CavalarOliveira2025]): for `1 ≤ n`, `2 * c.pairs.length`
non-adaptive real comparisons determine an Alice-local coordinate map `BitString n → Fin n` solving
`ExceedsAt` on `target × targetᶜ`. -/
theorem TrianglePairCover.exists_realProtocol_local_exceedsAt {n : ℕ} (hn : 1 ≤ n)
    {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra) :
    ∃ P : StabbingPlanes.RealProtocol (BitString n) (BitString n) (BitString n → Fin n),
      P.depth ≤ 2 * c.pairs.length ∧
      ∀ x ∈ target, ∀ y ∈ targetᶜ, ExceedsAt x y (P.run x y x) := by
  classical
  let extendTri (T : RealTriangle target ↥(targetᶜ) ℝ) :
      RealTriangle (BitString n) (BitString n) ℝ :=
    ⟨fun x => if hx : x ∈ target then T.alice ⟨x, hx⟩ else 0,
     fun y => if hy : y ∈ targetᶜ then T.bob ⟨y, hy⟩ else 0⟩
  let qsL : List (RealTriangle (BitString n) (BitString n) ℝ) :=
    c.pairs.map fun p => extendTri p.leftTri
  let qsR : List (RealTriangle (BitString n) (BitString n) ℝ) :=
    c.pairs.map fun p => extendTri p.rightTri
  let qs := qsL ++ qsR
  have hqs_len : qs.length = 2 * c.pairs.length := by
    simp only [qs, qsL, qsR, List.length_append, List.length_map]
    omega
  let leafFn (ans : Fin qs.length → Bool) (x : BitString n) : Fin n :=
    if hx : x ∈ target then
      let fx := c.pairs.map fun p => p.fiberPair ⟨x, hx⟩
      have hfx : fx.length = c.pairs.length := List.length_map _
      let yCert : Fin (PairCertificate.compactSize fx) → Bool :=
        Fin.append
          (fun i : Fin fx.length => ans ⟨i.val, by have := i.isLt; omega⟩)
          (fun i : Fin fx.length =>
            ans ⟨c.pairs.length + i.val, by have := i.isLt; omega⟩)
      if hex' : ∃ l : Fin n, ∀ u : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u → ExceedsAt x u.val l then
        hex'.choose
      else ⟨0, hn⟩
    else ⟨0, hn⟩
  refine ⟨buildNonAdaptiveQueries qs leafFn,
    (depth_buildNonAdaptiveQueries qs leafFn).trans (le_of_eq hqs_len), ?_⟩
  intro x hx y hy
  rw [run_buildNonAdaptiveQueries]
  let ans : Fin qs.length → Bool := fun idx =>
    decide ((qs[idx.val]).alice x ≤ (qs[idx.val]).bob y)
  change ExceedsAt x y (leafFn ans x)
  dsimp only [leafFn]
  rw [dite_eq_left hx]
  let xSub : target := ⟨x, hx⟩
  let uSub : ↥(targetᶜ) := ⟨y, hy⟩
  let fx := c.pairs.map fun p => p.fiberPair xSub
  have hfx_len : fx.length = c.pairs.length := List.length_map _
  let yCert : Fin (PairCertificate.compactSize fx) → Bool :=
    Fin.append
      (fun i : Fin fx.length => ans ⟨i.val, by have := i.isLt; omega⟩)
      (fun i : Fin fx.length =>
        ans ⟨c.pairs.length + i.val, by have := i.isLt; omega⟩)
  have hyCert_eq : yCert = PairCertificate.compactPointLabels fx uSub := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [yCert, PairCertificate.compactPointLabels, Fin.append_left,
        PairCertificate.pointLabels, PairCertificate.sets_left]
      have hltL : i.val < qsL.length := by simp only [qsL, List.length_map]; omega
      have hq_get : qs[i.val]'(by have := i.isLt; omega) =
          extendTri (c.pairs[i.val]'(by omega)).leftTri := by
        dsimp only [qs]
        rw [List.getElem_append_left hltL]
        simp only [qsL, List.getElem_map]
      have hfx_get : (fx.get i).fst = (c.pairs[i.val]'(by omega)).leftTri.fiber xSub := by
        dsimp only [fx]
        rw [List.get_eq_getElem, List.getElem_map]
        rfl
      dsimp only [ans]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hq_get, hfx_get]
      dsimp only [extendTri, RealTriangle.fiber]
      rw [dite_eq_left hx, dite_eq_left hy]
      rfl
    · simp only [yCert, PairCertificate.compactPointLabels, Fin.append_right,
        PairCertificate.pointLabels, PairCertificate.sets_right]
      have hlenL : qsL.length = c.pairs.length := List.length_map _
      have hq_get : qs[c.pairs.length + i.val]'(by have := i.isLt; omega) =
          extendTri (c.pairs[i.val]'(by omega)).rightTri := by
        dsimp only [qs]
        rw [List.getElem_append_right (by rw [hlenL]; omega)]
        simp only [hlenL, Nat.add_sub_cancel_left, qsR, List.getElem_map]
      have hfx_get : (fx.get i).snd = (c.pairs[i.val]'(by omega)).rightTri.fiber xSub := by
        dsimp only [fx]
        rw [List.get_eq_getElem, List.getElem_map]
        rfl
      dsimp only [ans]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hq_get, hfx_get]
      dsimp only [extendTri, RealTriangle.fiber]
      rw [dite_eq_left hx, dite_eq_left hy]
      rfl
  have hInvX := trianglePairCover_compactInvalid c xSub yCert
  have hNotInvU : ¬ PairCertificate.compactInvalid fx
      (fun i => {z : ↥(targetᶜ) | z.val i = true}) uSub.val yCert := by
    rw [hyCert_eq, ← PairCertificate.invalid_expandLabels_iff,
      PairCertificate.expandLabels_compactPointLabels]
    exact PairCertificate.not_invalid_pointLabels fx _ uSub.val uSub (fun _ hl => hl)
  have hUnivL : ∃ l : Fin n, ∀ u' : ↥(targetᶜ),
      yCert = PairCertificate.compactPointLabels fx u' → ExceedsAt x u'.val l := by
    let sources : Fin n → Set ↥(targetᶜ) := fun i => {z | z.val i = true}
    let yExp := PairCertificate.expandLabels fx yCert
    have hNotInSet : ∀ {s : Set ↥(targetᶜ)},
        (s = ∅ ∨ (∃ i, yCert (Fin.castAdd fx.length i) = false ∧ s = (fx.get i).fst) ∨
          (∃ i, yCert (Fin.natAdd fx.length i) = false ∧ s = (fx.get i).snd)) →
        PairCertificate.conflicts fx sources x yExp s →
        ∃ l : Fin n, ∀ u' : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u' → ExceedsAt x u'.val l := by
      intro s hs hcx
      have hu_notin_s : ∀ u' : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u' → u' ∉ s := by
        intro u' hu' hmem_s
        rcases hs with rfl | ⟨i, hyi, rfl⟩ | ⟨i, hyi, rfl⟩
        · exact hmem_s
        · rw [hu'] at hyi
          simp only [PairCertificate.compactPointLabels, Fin.append_left,
            PairCertificate.pointLabels, PairCertificate.sets_left] at hyi
          exact (of_decide_eq_false hyi) hmem_s
        · rw [hu'] at hyi
          simp only [PairCertificate.compactPointLabels, Fin.append_right,
            PairCertificate.pointLabels, PairCertificate.sets_right] at hyi
          exact (of_decide_eq_false hyi) hmem_s
      have hNotConfU : ¬ PairCertificate.conflicts fx sources uSub.val yExp s := by
        intro hc_u
        rcases hs with rfl | ⟨i, hyi, rfl⟩ | ⟨i, hyi, rfl⟩
        · exact hNotInvU (Or.inl hc_u)
        · exact hNotInvU (Or.inr (Or.inl ⟨i, hyi, hc_u⟩))
        · exact hNotInvU (Or.inr (Or.inr ⟨i, hyi, hc_u⟩))
      rcases hcx with h1 | h2 | ⟨l, hsub, hxl⟩
      · exact absurd (Or.inl h1) hNotConfU
      · exact absurd (Or.inr (Or.inl h2)) hNotConfU
      · refine ⟨l, fun u' hu' => ⟨hxl, ?_⟩⟩
        have hnot_src : u' ∉ sources l := fun hm => hu_notin_s u' hu' (hsub hm)
        cases hul : u'.val l
        · rfl
        · exact absurd hul hnot_src
    rcases hInvX with hc0 | ⟨i, hyi, hci⟩ | ⟨i, hyi, hci⟩
    · exact hNotInSet (Or.inl rfl) hc0
    · exact hNotInSet (Or.inr (Or.inl ⟨i, hyi, rfl⟩)) hci
    · exact hNotInSet (Or.inr (Or.inr ⟨i, hyi, rfl⟩)) hci
  rw [dite_eq_left hUnivL]
  exact hUnivL.choose_spec uSub hyCert_eq

private def protocolToReal {X Y Z : Type*} :
    Protocol X Y Z → StabbingPlanes.RealProtocol X Y Z
  | .output z => .output z
  | .alice send p₀ p₁ =>
      .query (fun x => if send x then (1 : ℝ) else (-1 : ℝ)) (fun _ => (0 : ℝ))
        (protocolToReal p₀) (protocolToReal p₁)
  | .bob send p₀ p₁ =>
      .query (fun _ => (0 : ℝ)) (fun y => if send y then (-1 : ℝ) else (1 : ℝ))
        (protocolToReal p₀) (protocolToReal p₁)

private theorem run_protocolToReal {X Y Z : Type*} (p : Protocol X Y Z) (x : X) (y : Y) :
    (protocolToReal p).run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.run, Protocol.run]
    by_cases hs : send x = true
    · have hq : ¬ ((if send x = true then (1 : ℝ) else (-1 : ℝ)) < 0) := by
        rw [ite_eq_left hs]; norm_num
      rw [ite_eq_right hq, hs, Bool.cond_true, ih₁]
    · have hq : (if send x = true then (1 : ℝ) else (-1 : ℝ)) < 0 := by
        rw [ite_eq_right hs]; norm_num
      rw [ite_eq_left hq, Bool.eq_false_iff.mpr hs, Bool.cond_false, ih₀]
  | bob send p₀ p₁ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.run, Protocol.run]
    by_cases hs : send y = true
    · have hq : ¬ ((0 : ℝ) < (if send y = true then (-1 : ℝ) else (1 : ℝ))) := by
        rw [ite_eq_left hs]; norm_num
      rw [ite_eq_right hq, hs, Bool.cond_true, ih₁]
    · have hq : (0 : ℝ) < (if send y = true then (-1 : ℝ) else (1 : ℝ)) := by
        rw [ite_eq_right hs]; norm_num
      rw [ite_eq_left hq, Bool.eq_false_iff.mpr hs, Bool.cond_false, ih₀]

private theorem depth_protocolToReal {X Y Z : Type*} (p : Protocol X Y Z) :
    (protocolToReal p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.depth, Protocol.depth]
    omega

private def bindRealProtocol {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) :
    StabbingPlanes.RealProtocol X Y W :=
  match P with
  | .output z => kFn z
  | .query a b l r => .query a b (bindRealProtocol l kFn) (bindRealProtocol r kFn)

private theorem run_bindRealProtocol {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) (x : X) (y : Y) :
    (bindRealProtocol P kFn).run x y = (kFn (P.run x y)).run x y := by
  induction P with
  | output z => rfl
  | query a b l r ihl ihr =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.run]
    split_ifs <;> [exact ihl; exact ihr]

private theorem depth_bindRealProtocol_le {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) {d : ℕ}
    (hd : ∀ z, (kFn z).depth ≤ d) :
    (bindRealProtocol P kFn).depth ≤ P.depth + d := by
  induction P with
  | output z =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.depth]
    simpa only [zero_add] using hd z
  | query a b l r ihl ihr =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.depth]
    omega

/-- **Public-leaf `RealProtocol` extraction from `TrianglePairCover`**: for `1 ≤ n`, appending
Alice's `Nat.clog 2 n`-bit announcement (`Protocol.exists_run_eq_left`) announces Alice's witness
coordinate at a constant protocol leaf, solving `ExceedsAt` in total depth
`≤ 2 * c.pairs.length + Nat.clog 2 n`. -/
theorem TrianglePairCover.exists_realProtocol_exceedsAt {n : ℕ} (hn : 1 ≤ n)
    {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra) :
    ∃ P : StabbingPlanes.RealProtocol (BitString n) (BitString n) (Fin n),
      P.depth ≤ 2 * c.pairs.length + Nat.clog 2 n ∧
      P.Solves ExceedsAt target targetᶜ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨Ploc, hdLoc, hLoc⟩ := c.exists_realProtocol_local_exceedsAt hn
  let ann (outFn : BitString n → Fin n) :=
    Protocol.exists_run_eq_left (Y := BitString n) outFn
  let kFn (outFn : BitString n → Fin n) :
      StabbingPlanes.RealProtocol (BitString n) (BitString n) (Fin n) :=
    protocolToReal (ann outFn).choose
  refine ⟨bindRealProtocol Ploc kFn, ?_, ?_⟩
  · refine (depth_bindRealProtocol_le Ploc kFn fun outFn => ?_).trans
      (Nat.add_le_add_right hdLoc _)
    rw [depth_protocolToReal]
    simpa only [Fintype.card_fin] using (ann outFn).choose_spec.1
  · intro x hx y hy
    rw [run_bindRealProtocol]
    dsimp only [kFn]
    rw [run_protocolToReal, (ann (Ploc.run x y)).choose_spec.2 x y]
    exact hLoc x hx y hy

/-- **Unconditional `t = 1` upper bound on `TH_2^n`**: for every `n : ℕ`, a single `TrianglePair`
over `ℤ` defeats every unrestricted semifilter witness on `TH_2^n` (for `n ≥ 3`, this strictly
separates unconstrained `TrianglePairCover` (`1`) from Boolean `PairCover` (`⌈log₂ n⌉`) and
`MonRealDAG.binCount` (`n - 1`)). -/
theorem exists_trianglePairCover_th2_length_one (n : ℕ) :
    ∃ c : TrianglePairCover {x : BitString n | 2 ≤ (univ.filter fun i => x i = true).card}
      (fun i => {x : BitString n | x i = true}) ℤ (fun _ => True),
      c.pairs.length = 1 := by
  classical
  let target : Set (BitString n) := {x | 2 ≤ (univ.filter fun i => x i = true).card}
  let leftA (x : target) : ℤ :=
    let S := univ.filter fun i : Fin n => x.val i = true
    have hx2 : 2 ≤ S.card := x.property
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    (n : ℤ) - ((S.min' hS).val : ℤ)
  let rightA (x : target) : ℤ :=
    let S := univ.filter fun i : Fin n => x.val i = true
    have hx2 : 2 ≤ S.card := x.property
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    ((S.max' hS).val : ℤ) + 1
  let leftB (y : ↥(targetᶜ)) : ℤ :=
    let S := univ.filter fun i : Fin n => y.val i = true
    if hS : S.Nonempty then (n : ℤ) - ((S.min' hS).val : ℤ) else 0
  let rightB (y : ↥(targetᶜ)) : ℤ :=
    let S := univ.filter fun i : Fin n => y.val i = true
    if hS : S.Nonempty then ((S.max' hS).val : ℤ) + 1 else 0
  let p : TrianglePair target ↥(targetᶜ) ℤ := ⟨⟨leftA, leftB⟩, ⟨rightA, rightB⟩⟩
  refine ⟨⟨[p], ?_⟩, rfl⟩
  intro w hp
  have hp0 := hp p (List.mem_singleton_self p)
  let Sx := univ.filter fun i : Fin n => w.point.val i = true
  have hSx_card : 2 ≤ Sx.card := w.point.property
  have hSx_ne : Sx.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ := Sx.min' hSx_ne
  let j₀ := Sx.max' hSx_ne
  have hi₀_mem : i₀ ∈ Sx := Finset.min'_mem Sx hSx_ne
  have hj₀_mem : j₀ ∈ Sx := Finset.max'_mem Sx hSx_ne
  have hij_lt : i₀ < j₀ := by
    by_contra hnot
    have hge : j₀ ≤ i₀ := le_of_not_gt hnot
    have hsub : Sx ⊆ {i₀} := fun k hk =>
      Finset.mem_singleton.mpr (le_antisymm ((Finset.le_max' Sx k hk).trans hge)
        (Finset.min'_le Sx k hk))
    have hc1 : Sx.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp only [card_singleton, le_rfl])
    omega
  have hUniqueY : ∀ (y : ↥(targetᶜ)) (k : Fin n),
      y.val k = true → (univ.filter fun i : Fin n => y.val i = true) = {k} := by
    intro y k hyk
    let Sy := univ.filter fun i : Fin n => y.val i = true
    have hy_lt : ¬ (2 ≤ Sy.card) := y.property
    have hk_mem : k ∈ Sy := mem_filter.mpr ⟨mem_univ k, hyk⟩
    have hcard1 : Sy.card ≤ 1 := by omega
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hk_mem, fun j hj =>
      Finset.card_le_one.mp hcard1 j hj k hk_mem⟩
  have hL_acc : w.filter (p.leftTri.fiber w.point) := by
    refine w.filter.monotone ?_ (w.above i₀ (mem_filter.mp hi₀_mem).right)
    intro y hy
    have hSy := hUniqueY y i₀ hy
    dsimp only [p, RealTriangle.fiber, leftA, leftB]
    change (n : ℤ) - (i₀.val : ℤ) ≤ _
    simp only [hSy, singleton_nonempty, ↓reduceDIte, min'_singleton, le_rfl]
  have hR_acc : w.filter (p.rightTri.fiber w.point) := by
    refine w.filter.monotone ?_ (w.above j₀ (mem_filter.mp hj₀_mem).right)
    intro y hy
    have hSy := hUniqueY y j₀ hy
    dsimp only [p, RealTriangle.fiber, rightA, rightB]
    change (j₀.val : ℤ) + 1 ≤ _
    simp only [hSy, singleton_nonempty, ↓reduceDIte, max'_singleton, le_rfl]
  have hInter : p.leftTri.fiber w.point ∩ p.rightTri.fiber w.point = ∅ := by
    ext y
    refine ⟨fun ⟨hL, hR⟩ => ?_, fun h => nomatch h⟩
    let Sy := univ.filter fun i : Fin n => y.val i = true
    by_cases hSy_ne : Sy.Nonempty
    · obtain ⟨k, hk⟩ := hSy_ne
      have hSy_eq : Sy = {k} := hUniqueY y k (mem_filter.mp hk).right
      dsimp only [p, RealTriangle.fiber, leftA, leftB, rightA, rightB] at hL hR
      change (n : ℤ) - (i₀.val : ℤ) ≤
        (if h : Sy.Nonempty then (n : ℤ) - ((Sy.min' h).val : ℤ) else 0) at hL
      change (j₀.val : ℤ) + 1 ≤
        (if h : Sy.Nonempty then ((Sy.max' h).val : ℤ) + 1 else 0) at hR
      simp only [hSy_eq, singleton_nonempty, ↓reduceDIte, min'_singleton, max'_singleton] at hL hR
      have : i₀.val < j₀.val := hij_lt
      omega
    · dsimp only [p, RealTriangle.fiber, leftA, leftB] at hL
      change (n : ℤ) - (i₀.val : ℤ) ≤
        (if h : Sy.Nonempty then (n : ℤ) - ((Sy.min' h).val : ℤ) else 0) at hL
      rw [dite_eq_right hSy_ne] at hL
      have := i₀.isLt
      omega
  have hInterAcc := hp0 hL_acc hR_acc
  change w.filter (p.leftTri.fiber w.point ∩ p.rightTri.fiber w.point) at hInterAcc
  rw [hInter] at hInterAcc
  exact w.filter.not_apply_empty hInterAcc

private def protocolOutputs {X Y Z : Type*} [DecidableEq Z] :
    StabbingPlanes.RealProtocol X Y Z → Finset Z
  | .output z => {z}
  | .query _ _ l r => protocolOutputs l ∪ protocolOutputs r

private theorem run_mem_protocolOutputs {X Y Z : Type*} [DecidableEq Z]
    (P : StabbingPlanes.RealProtocol X Y Z) (x : X) (y : Y) :
    P.run x y ∈ protocolOutputs P := by
  induction P with
  | output z => exact mem_singleton_self z
  | query a b l r ihl ihr =>
    dsimp only [StabbingPlanes.RealProtocol.run, protocolOutputs]
    split_ifs
    · exact mem_union_left _ ihl
    · exact mem_union_right _ ihr

private theorem card_protocolOutputs_le {X Y Z : Type*} [DecidableEq Z]
    (P : StabbingPlanes.RealProtocol X Y Z) :
    (protocolOutputs P).card ≤ 2 ^ P.depth := by
  induction P with
  | output z => simp only [protocolOutputs, card_singleton, StabbingPlanes.RealProtocol.depth,
      Nat.pow_zero, le_rfl]
  | query a b l r ihl ihr =>
    dsimp only [protocolOutputs, StabbingPlanes.RealProtocol.depth]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc (protocolOutputs l ∪ protocolOutputs r).card
        ≤ (protocolOutputs l).card + (protocolOutputs r).card := card_union_le _ _
      _ ≤ 2 ^ l.depth + 2 ^ r.depth := Nat.add_le_add ihl ihr
      _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := Nat.add_le_add h1 h2
      _ = 2 ^ (1 + max l.depth r.depth) := by rw [Nat.add_comm 1, Nat.pow_succ]; omega

/-- **Tightness of the `+ Nat.clog 2 n` public-leaf overhead on `TH_2^5`**: `TH_2^5` admits a
`TrianglePairCover` over `ℝ` of length `1`, yet no constant-leaf `RealProtocol` of depth `≤ 2`
(`≤ 4` leaves) solves `ExceedsAt` on all `5` unique-witness coordinate pairs. -/
theorem not_exists_realProtocol_depth_le_two_mul_th2 :
    let target : Set (BitString 5) :=
      {x : BitString 5 | 2 ≤ (univ.filter fun i => x i = true).card}
    (∃ c : TrianglePairCover target (fun i => {x : BitString 5 | x i = true}) ℝ Semifilter.IsUltra,
      c.pairs.length = 1) ∧
    ¬ ∃ P : StabbingPlanes.RealProtocol (BitString 5) (BitString 5) (Fin 5),
      P.depth ≤ 2 ∧ P.Solves ExceedsAt target targetᶜ := by
  intro target
  constructor
  · obtain ⟨cZ, hcZ⟩ := exists_trianglePairCover_th2_length_one 5
    let mapTri (T : RealTriangle target ↥(targetᶜ) ℤ) : RealTriangle target ↥(targetᶜ) ℝ :=
      ⟨fun x => (T.alice x : ℝ), fun y => (T.bob y : ℝ)⟩
    let cR : TrianglePairCover target (fun i => {x : BitString 5 | x i = true}) ℝ
        Semifilter.IsUltra :=
      { pairs := cZ.pairs.map fun p => ⟨mapTri p.leftTri, mapTri p.rightTri⟩
        isCover := fun w hp => by
          refine cZ.isCover ⟨w.point, w.filter, trivial, w.above⟩ fun p hpZ => ?_
          let pR : TrianglePair target ↥(targetᶜ) ℝ := ⟨mapTri p.leftTri, mapTri p.rightTri⟩
          have hpR : pR ∈ cZ.pairs.map (fun q => ⟨mapTri q.leftTri, mapTri q.rightTri⟩) :=
            List.mem_map_of_mem hpZ
          have hfp : pR.fiberPair w.point = p.fiberPair w.point := by
            refine Prod.ext (Set.ext fun y => ?_) (Set.ext fun y => ?_)
            · dsimp only [TrianglePair.fiberPair, RealTriangle.fiber, pR, mapTri]
              exact Int.cast_le
            · dsimp only [TrianglePair.fiberPair, RealTriangle.fiber, pR, mapTri]
              exact Int.cast_le
          exact hfp ▸ hp pR hpR }
    exact ⟨cR, (List.length_map _).trans hcZ⟩
  · rintro ⟨P, hd, hP⟩
    have hcard : (protocolOutputs P).card ≤ 4 :=
      (card_protocolOutputs_le P).trans (Nat.pow_le_pow_right (by omega) hd)
    have hlt5 : (protocolOutputs P).card < (univ : Finset (Fin 5)).card := by
      simp only [card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
    let i₁ : Fin 5 := if i₀ = 0 then 1 else 0
    have hne : i₁ ≠ i₀ := by
      dsimp only [i₁]
      split_ifs with h0
      · subst h0; decide
      · exact Ne.symm h0
    let x : BitString 5 := fun j => decide (j = i₀ ∨ j = i₁)
    let y : BitString 5 := fun j => decide (j = i₁)
    have hx_mem : x ∈ target := by
      change 2 ≤ (univ.filter fun j : Fin 5 => x j = true).card
      have hsub : ({i₀, i₁} : Finset (Fin 5)) ⊆ univ.filter (fun j => x j = true) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj1
        · exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (Or.inl rfl)⟩
        · have rfl1 := mem_singleton.mp hj1
          subst rfl1
          exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (Or.inr rfl)⟩
      have hc2 : ({i₀, i₁} : Finset (Fin 5)).card = 2 := Finset.card_pair hne.symm
      rw [← hc2]
      exact Finset.card_le_card hsub
    have hy_mem : y ∈ targetᶜ := by
      change ¬ (2 ≤ (univ.filter fun j : Fin 5 => y j = true).card)
      have heq : (univ.filter fun j : Fin 5 => y j = true) = {i₁} := by
        ext j
        simp only [y, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton]
      rw [heq, card_singleton]
      omega
    have hex : ExceedsAt x y (P.run x y) := hP x hx_mem y hy_mem
    obtain ⟨hx_true, hy_false⟩ := hex
    have hor : P.run x y = i₀ ∨ P.run x y = i₁ := of_decide_eq_true hx_true
    have hnot1 : P.run x y ≠ i₁ := of_decide_eq_false hy_false
    have heq0 : P.run x y = i₀ := hor.resolve_right hnot1
    exact hi₀_not (heq0 ▸ run_mem_protocolOutputs P x y)

/-- **Disjoint-fiber necessary condition for `t = 1` covers**: if `c` has length `1` against
`Semifilter.IsUltra` and every input set containing `x` meets `targetᶜ`, then the single pair's
left and right fibers at `x` are disjoint. -/
theorem trianglePairCover_length_one_disjoint {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {V : Type*} [Preorder V]
    (c : TrianglePairCover target input V Semifilter.IsUltra)
    (h1 : c.pairs.length = 1) (p : TrianglePair target ↥(targetᶜ) V)
    (hp : p ∈ c.pairs) (x : target)
    (hne : ∀ i : Fin n, x.val ∈ input i → (Subtype.val ⁻¹' input i : Set ↥(targetᶜ)).Nonempty) :
    (p.fiberPair x).fst ∩ (p.fiberPair x).snd = ∅ := by
  by_contra hne_inter
  obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hne_inter
  let F : Semifilter ↥(targetᶜ) :=
    { toFun := fun s => y₀ ∈ s ∨ ∃ i : Fin n, x.val ∈ input i ∧ Subtype.val ⁻¹' input i ⊆ s
      monotone' := fun s t hst hs => by
        rcases hs with hy | ⟨i, hxi, hsub⟩
        · exact Or.inl (hst hy)
        · exact Or.inr ⟨i, hxi, hsub.trans hst⟩
      map_top' := propext ⟨fun _ => trivial, fun _ => Or.inl (Set.mem_univ y₀)⟩
      map_bot' := propext ⟨fun h => by
        rcases h with hy | ⟨i, hxi, hsub⟩
        · exact hy
        · obtain ⟨z, hz⟩ := hne i hxi
          exact hsub hz, False.elim⟩ }
  have hUltra : F.IsUltra := fun s => by
    by_cases hy : y₀ ∈ s
    · exact Or.inl (Or.inl hy)
    · exact Or.inr (Or.inl hy)
  have hAbove : ∀ i : Fin n, x.val ∈ input i → F (Subtype.val ⁻¹' input i) :=
    fun i hxi => Or.inr ⟨i, hxi, Set.Subset.refl _⟩
  have hPairsEq : c.pairs = [p] := by
    cases hcp : c.pairs with
    | nil => rw [hcp] at h1; cases h1
    | cons q qs =>
      rw [hcp, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at h1
      subst h1
      rw [hcp, List.mem_singleton] at hp
      subst hp
      rfl
  refine c.isCover ⟨x, F, hUltra, hAbove⟩ fun q hq => ?_
  rw [hPairsEq, List.mem_singleton] at hq
  subst hq
  exact fun _ _ => Or.inl hy₀

/-! ### Part 4: Five Collapse & Obstruction Barriers (B1–B5) -/

private structure MonRealPrefix (n : ℕ) (V : Type*) [Preorder V] where
  size : ℕ
  gates : (t : Fin size) → CuttingPlanes.MonRealGate n V t.val

private def MonRealPrefix.snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : CuttingPlanes.MonRealGate n V P.size) :
    MonRealPrefix n V where
  size := P.size + 1
  gates t :=
    if ht : t.val < P.size then P.gates ⟨t.val, ht⟩
    else
      have hEq : P.size = t.val := by have := t.isLt; omega
      hEq ▸ g

private def MonRealPrefix.evalWire {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) : V :=
  match P.gates ⟨t, ht⟩ with
  | .const c => c
  | .var e v₀ v₁ _ => if x e then v₁ else v₀
  | .unary i f _ => f (P.evalWire x i.val (Nat.lt_trans i.isLt ht))
  | .bin i j g _ =>
      g (P.evalWire x i.val (Nat.lt_trans i.isLt ht))
        (P.evalWire x j.val (Nat.lt_trans j.isLt ht))
termination_by t
decreasing_by
  all_goals first | exact i.isLt | exact j.isLt

private theorem MonRealPrefix.evalWire_snoc_lt {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : CuttingPlanes.MonRealGate n V P.size)
    (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) :
    (P.snoc g).evalWire x t (Nat.lt_succ_of_lt ht) = P.evalWire x t ht := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ht' : t < (P.snoc g).size := Nat.lt_succ_of_lt ht
    change (P.snoc g).evalWire x t ht' = P.evalWire x t ht
    rw [MonRealPrefix.evalWire, MonRealPrefix.evalWire]
    have hgate : (P.snoc g).gates ⟨t, ht'⟩ = P.gates ⟨t, ht⟩ := dite_eq_left ht
    rw [hgate]
    cases P.gates ⟨t, ht⟩ with
    | const c => rfl
    | var e v₀ v₁ hle => rfl
    | unary i f hm => exact congrArg f (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
    | bin i j op hm =>
      exact congrArg₂ op (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
        (ih j.val j.isLt (Nat.lt_trans j.isLt ht))

private theorem MonRealPrefix.evalWire_snoc_last {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : CuttingPlanes.MonRealGate n V P.size)
    (x : Fin n → Bool) :
    (P.snoc g).evalWire x P.size (Nat.lt_succ_self P.size) =
      match g with
      | .const c => c
      | .var e v₀ v₁ _ => if x e then v₁ else v₀
      | .unary i f _ => f (P.evalWire x i.val i.isLt)
      | .bin i j op _ => op (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt) := by
  have hsz : P.size < (P.snoc g).size := Nat.lt_succ_self P.size
  change (P.snoc g).evalWire x P.size hsz = _
  rw [MonRealPrefix.evalWire]
  have hgate : (P.snoc g).gates ⟨P.size, hsz⟩ = g := dite_eq_right (Nat.lt_irrefl P.size)
  rw [hgate]
  cases g with
  | const c => rfl
  | var e v₀ v₁ hle => rfl
  | unary i f hm => exact congrArg f (P.evalWire_snoc_lt _ x i.val i.isLt)
  | bin i j op hm =>
    exact congrArg₂ op (P.evalWire_snoc_lt _ x i.val i.isLt)
      (P.evalWire_snoc_lt _ x j.val j.isLt)

private def MonRealPrefix.toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) :
    CuttingPlanes.MonRealDAG n V where
  size := out + 1
  hPos := Nat.zero_lt_succ out
  gates t := P.gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hout⟩

private theorem MonRealPrefix.eval_toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) (x : Fin n → Bool) :
    (P.toDAG out hout).eval x = P.evalWire x out hout := by
  have hwire : ∀ (t : ℕ) (ht : t < out + 1),
      (P.toDAG out hout).evalWire x ⟨t, ht⟩ = P.evalWire x t (Nat.lt_of_lt_of_le ht hout) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      have htP : t < P.size := Nat.lt_of_lt_of_le ht hout
      rw [MonRealPrefix.evalWire]
      cases hg : P.gates ⟨t, htP⟩ with
      | const c => exact (P.toDAG out hout).evalWire_const x ⟨t, ht⟩ c hg
      | var e v₀ v₁ hle => exact (P.toDAG out hout).evalWire_var x ⟨t, ht⟩ e v₀ v₁ hle hg
      | unary i f hm =>
        rw [(P.toDAG out hout).evalWire_unary x ⟨t, ht⟩ i f hm hg]
        exact congrArg f (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
      | bin i j g hm =>
        rw [(P.toDAG out hout).evalWire_bin x ⟨t, ht⟩ i j g hm hg]
        exact congrArg₂ g (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
          (ih j.val j.isLt (Nat.lt_trans j.isLt ht))
  exact hwire out (Nat.lt_succ_self out)

private def prefixBinCount {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) : ℕ :=
  (List.finRange P.size).countP fun t => (P.gates t).isBin

private theorem countP_finRange_succ (n : ℕ) (f : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).countP f =
      (List.finRange n).countP (fun i => f i.castSucc) + cond (f (Fin.last n)) 1 0 := by
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  have hfn : (f ∘ Fin.castSucc) = (fun i => f i.castSucc) := rfl
  rw [hfn]
  cases f (Fin.last n) <;> simp

private theorem prefixBinCount_snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : CuttingPlanes.MonRealGate n V P.size) :
    prefixBinCount (P.snoc g) = prefixBinCount P + cond g.isBin 1 0 := by
  unfold prefixBinCount
  have h1 := countP_finRange_succ P.size (fun t => ((P.snoc g).gates t).isBin)
  change prefixBinCount (P.snoc g) = _ at h1
  unfold prefixBinCount at h1
  rw [h1]
  congr 1
  · refine List.countP_congr fun t _ => ?_
    cases t with
    | mk tv htv =>
      dsimp only [MonRealPrefix.snoc, Fin.castSucc_mk]
      rw [dite_eq_left htv]
  · dsimp only [MonRealPrefix.snoc, Fin.last]
    rw [dite_eq_right (Nat.lt_irrefl P.size)]

private theorem binCount_toDAG_snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : CuttingPlanes.MonRealGate n V P.size) :
    ((P.snoc g).toDAG P.size (Nat.lt_succ_self P.size)).binCount =
      prefixBinCount (P.snoc g) :=
  rfl

private def binValInt {n : ℕ} (x : BitString n) : ℤ :=
  ((BitString.equivFin n x : ℕ) : ℤ)

private theorem binValInt_eq_sum {n : ℕ} (x : BitString n) :
    binValInt x = ∑ i : Fin n, (2 ^ i.val : ℤ) * (x i).toInt := by
  rw [binValInt, BitString.val_equivFin_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

private theorem binValInt_add_neg :
    ∀ {n : ℕ} (x : BitString n), binValInt x + binValInt (fun i => !x i) = (2 ^ n : ℤ) - 1
  | 0, x => by
    have hx := (BitString.equivFin 0 x).isLt
    have hnx := (BitString.equivFin 0 fun i => !x i).isLt
    simp only [binValInt, pow_zero] at hx hnx ⊢
    omega
  | n + 1, x => by
    have ih := binValInt_add_neg (Fin.init x)
    have hinit : (Fin.init fun i => !x i) = fun i => !Fin.init x i := rfl
    simp only [binValInt, BitString.val_equivFin_succ, hinit, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ] at ih ⊢
    cases x (Fin.last n) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, add_zero] <;>
      linarith

private theorem binValInt_injective {n : ℕ} : Function.Injective (binValInt (n := n)) :=
  fun _ _ h => (BitString.equivFin n).injective (Fin.ext (Int.ofNat.inj h))

private noncomputable def antichainGate {n : ℕ} (f : BitString n → Bool) (u v : ℤ) : ℤ :=
  let M : ℤ := (2 ^ n : ℤ) - 1
  if u + v < M then 0
  else if u + v = M then
    @ite _ (∃ x : BitString n, binValInt x = u ∧ f x = true) (Classical.propDecidable _) 1 0
  else 1

private theorem antichainGate_mono {n : ℕ} (f : BitString n → Bool) :
    ∀ ⦃u₁ u₂ v₁ v₂ : ℤ⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      antichainGate f u₁ v₁ ≤ antichainGate f u₂ v₂ := by
  intro u₁ u₂ v₁ v₂ hu hv
  unfold antichainGate
  dsimp only
  have h01 : ∀ a b : ℤ, 0 ≤ @ite _ (∃ x : BitString n, binValInt x = a ∧ f x = true)
      (Classical.propDecidable _) (1 : ℤ) 0 ∧
      @ite _ (∃ x : BitString n, binValInt x = a ∧ f x = true)
        (Classical.propDecidable _) (1 : ℤ) 0 ≤ 1 := by
    intro a _
    split_ifs <;> omega
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | omega
    | (have := (h01 u₁ v₁).left; have := (h01 u₁ v₁).right; have := (h01 u₂ v₂).left;
       have := (h01 u₂ v₂).right; omega)
    | (have heq_u : u₁ = u₂ := by omega
       rw [heq_u] at h6; exact absurd h6 ‹_›)

private theorem antichainGate_binValInt {n : ℕ} (f : BitString n → Bool) (x : BitString n) :
    antichainGate f (binValInt x) (binValInt fun i => !x i) = if f x = true then 1 else 0 := by
  have hsum := binValInt_add_neg x
  unfold antichainGate
  have hnotlt : ¬ (binValInt x + binValInt (fun i => !x i) < (2 ^ n : ℤ) - 1) := by omega
  rw [ite_eq_right hnotlt, ite_eq_left hsum]
  have hex_iff : (∃ z : BitString n, binValInt z = binValInt x ∧ f z = true) ↔ f x = true :=
    ⟨fun ⟨z, hz, hfz⟩ => binValInt_injective hz ▸ hfz, fun hfx => ⟨x, rfl, hfx⟩⟩
  by_cases hfx : f x = true
  · rw [ite_eq_left (hex_iff.mpr hfx), ite_eq_left hfx]
  · rw [ite_eq_right (mt hex_iff.mp hfx), ite_eq_right hfx]

private theorem exists_append_binFold {m : ℕ} {V : Type*} [Preorder V]
    (op : V → V → V)
    (hop : ∀ ⦃a₁ a₂ b₁ b₂ : V⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂) :
    ∀ (len : ℕ) (P : MonRealPrefix m V) (vHead : Fin P.size)
      (vs : List (Fin P.size)),
      vs.length = len →
      ∀ (acc : BitString m → V),
        (∀ z : BitString m, acc z = P.evalWire z vHead.val vHead.isLt) →
        ∃ (P' : MonRealPrefix m V) (hsub : P.size ≤ P'.size) (w : Fin P'.size),
          prefixBinCount P' = prefixBinCount P + len ∧
          (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
            P'.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
          (∀ z : BitString m,
            P'.evalWire z w.val w.isLt =
              vs.foldl (fun cur idx => op cur (P.evalWire z idx.val idx.isLt)) (acc z)) := by
  intro len
  induction len with
  | zero =>
    intro P vHead vs hlen acc hacc
    rw [List.length_eq_zero_iff.mp hlen]
    exact ⟨P, le_rfl, vHead, by omega, fun _ _ _ => rfl, fun z => (hacc z).symm⟩
  | succ len ih =>
    intro P vHead vs hlen acc hacc
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      have hlen' : vs.length = len := by simp only [List.length_cons] at hlen; omega
      let gb : CuttingPlanes.MonRealGate m V P.size := .bin vHead v op hop
      let P₁ := P.snoc gb
      let wHead : Fin P₁.size := ⟨P.size, Nat.lt_succ_self _⟩
      let vs₁ : List (Fin P₁.size) := vs.map fun u => ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      obtain ⟨P₂, hsub₂, wOut, hbin₂, hpres₂, heval₂⟩ :=
        ih P₁ wHead vs₁ ((List.length_map _).trans hlen')
          (fun z => op (acc z) (P.evalWire z v.val v.isLt))
          (fun z => by
            rw [P.evalWire_snoc_last gb z]
            dsimp only [gb]
            rw [hacc z])
      refine ⟨P₂, (Nat.le_succ P.size).trans hsub₂, wOut, ?_, ?_, ?_⟩
      · have hb₁ : prefixBinCount P₁ = prefixBinCount P + 1 := by
          dsimp only [P₁]; rw [prefixBinCount_snoc]; rfl
        omega
      · intro t ht z
        exact (hpres₂ t (Nat.lt_succ_of_lt ht) z).trans (P.evalWire_snoc_lt gb z t ht)
      · intro z
        rw [heval₂ z]
        dsimp only [List.foldl_cons, vs₁]
        have hfold : ∀ (ls : List (Fin P.size)) (init : V),
            (ls.map fun u : Fin P.size => (⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ : Fin P₁.size)).foldl
              (fun cur idx => op cur (P₁.evalWire z idx.val idx.isLt)) init =
            ls.foldl (fun cur idx => op cur (P.evalWire z idx.val idx.isLt)) init := by
          intro ls
          induction ls with
          | nil => intro _; rfl
          | cons u us ihls =>
            intro init
            simp only [List.map_cons, List.foldl_cons]
            rw [P.evalWire_snoc_lt gb z u.val u.isLt]
            exact ihls _
        exact hfold vs _

private theorem exists_append_intBitSum {m n : ℕ} (hn : 1 ≤ n)
    (P : MonRealPrefix m ℤ) (idxMap : Fin n → Fin m) :
    ∃ (P' : MonRealPrefix m ℤ) (hsub : P.size ≤ P'.size) (w : Fin P'.size),
      prefixBinCount P' = prefixBinCount P + (n - 1) ∧
      (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
        P'.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
      (∀ z : BitString m,
        P'.evalWire z w.val w.isLt = binValInt (fun i : Fin n => z (idxMap i))) := by
  have hVars : ∀ (k : ℕ) (hkn : k ≤ n),
      ∃ (Pk : MonRealPrefix m ℤ) (hsub : P.size ≤ Pk.size)
        (ws : Fin k → Fin Pk.size),
        prefixBinCount Pk = prefixBinCount P ∧
        (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
          Pk.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
        (∀ (j : Fin k) (z : BitString m),
          Pk.evalWire z (ws j).val (ws j).isLt =
            (2 ^ j.val : ℤ) * (z (idxMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)).toInt) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P, le_rfl, fun j => Fin.elim0 j, rfl, fun _ _ _ => rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Pk, hsubk, wsk, hbink, hpresk, hevalk⟩ := ih (Nat.le_of_succ_le hkn)
      let gk : CuttingPlanes.MonRealGate m ℤ Pk.size :=
        .var (idxMap ⟨k, hkn⟩) 0 (2 ^ k : ℤ) (by positivity)
      let Pnext := Pk.snoc gk
      let wsNext : Fin (k + 1) → Fin Pnext.size := fun j =>
        if hlt : j.val < k then ⟨(wsk ⟨j.val, hlt⟩).val, Nat.lt_succ_of_lt (wsk _).isLt⟩
        else ⟨Pk.size, Nat.lt_succ_self _⟩
      refine ⟨Pnext, hsubk.trans (Nat.le_succ _), wsNext, ?_, ?_, ?_⟩
      · dsimp only [Pnext]; rw [prefixBinCount_snoc]; exact hbink
      · intro t ht z
        exact (Pk.evalWire_snoc_lt gk z _ _).trans (hpresk t ht z)
      · intro j z
        by_cases hlt : j.val < k
        · have hw : (wsNext j).val = (wsk ⟨j.val, hlt⟩).val := by
            dsimp only [wsNext]; rw [dite_eq_left hlt]
          have h1 : Pnext.evalWire z (wsNext j).val (wsNext j).isLt =
              Pk.evalWire z (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt := by
            simp_rw [hw]
            exact Pk.evalWire_snoc_lt gk z (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt
          exact h1.trans (hevalk ⟨j.val, hlt⟩ z)
        · have hj_eq : j.val = k := by have := j.isLt; omega
          have hw : wsNext j = ⟨Pk.size, Nat.lt_succ_self _⟩ := dite_eq_right hlt
          rw [hw, Pk.evalWire_snoc_last gk z]
          dsimp only [gk]
          have hidx_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n) = ⟨k, hkn⟩ :=
            Fin.ext hj_eq
          rw [hidx_eq, hj_eq]
          cases z (idxMap ⟨k, hkn⟩) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.toInt_false, Bool.toInt_true,
              mul_zero, mul_one]
  obtain ⟨Pn, hsubn, wsn, hbinn, hpresn, hevaln⟩ := hVars n le_rfl
  let vHead := wsn ⟨0, hn⟩
  let vsTail : List (Fin Pn.size) :=
    (List.finRange (n - 1)).map fun j => wsn ⟨j.val + 1, by have := j.isLt; omega⟩
  obtain ⟨Pout, hsubOut, wOut, hbinOut, hpresOut, hevalOut⟩ :=
    exists_append_binFold (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb) (n - 1) Pn vHead vsTail
      (by simp only [vsTail, List.length_map, List.length_finRange])
      (fun z => Pn.evalWire z vHead.val vHead.isLt) (fun _ => rfl)
  refine ⟨Pout, hsubn.trans hsubOut, wOut, ?_, ?_, ?_⟩
  · omega
  · intro t ht z
    exact (hpresOut t (Nat.lt_of_lt_of_le ht hsubn) z).trans (hpresn t ht z)
  · intro z
    rw [hevalOut z]
    have hfold_sum : ∀ (r : ℕ) (hr : r ≤ n - 1),
        ((List.finRange r).map fun j : Fin r =>
          wsn ⟨j.val + 1, by have := j.isLt; omega⟩).foldl
            (fun cur idx => cur + Pn.evalWire z idx.val idx.isLt)
            (Pn.evalWire z vHead.val vHead.isLt) =
        ∑ i ∈ (univ.filter fun i : Fin n => i.val < r + 1),
          (2 ^ i.val : ℤ) * (z (idxMap i)).toInt := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [List.finRange_zero, List.map_nil, List.foldl_nil]
        have hsing : (univ.filter fun i : Fin n => i.val < 1) = {⟨0, hn⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hsing, sum_singleton]
        simpa only [vHead, Fin.eta] using hevaln ⟨0, hn⟩ z
      | succ r ihr =>
        intro hr
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        have hprev := ihr (Nat.le_of_succ_le hr)
        have hfn_eq : ((fun j : Fin (r + 1) => wsn ⟨j.val + 1, by have := j.isLt; omega⟩) ∘
            Fin.castSucc) = (fun j : Fin r => wsn ⟨j.val + 1, by have := j.isLt; omega⟩) :=
          funext fun j => rfl
        rw [hfn_eq, hprev]
        have hpart : (univ.filter fun i : Fin n => i.val < r + 2) =
            insert (⟨r + 1, by omega⟩ : Fin n) (univ.filter fun i : Fin n => i.val < r + 1) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨r + 1, by omega⟩ : Fin n) ∉
            univ.filter (fun i : Fin n => i.val < r + 1) := by
          simp only [mem_filter, mem_univ, true_and, lt_irrefl, not_false_eq_true]
        rw [hpart, Finset.sum_insert hnotmem]
        have hlast_ev := hevaln ⟨r + 1, by omega⟩ z
        simp only [Fin.last] at hlast_ev ⊢
        rw [hlast_ev]
        ring
    have hfull := hfold_sum (n - 1) le_rfl
    have huniv : (univ.filter fun i : Fin n => i.val < n - 1 + 1) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have hiLt : i.val < n := i.isLt
      omega
    rw [huniv] at hfull
    exact hfull.trans (binValInt_eq_sum _).symm

/-- **Barrier B1 (Non-monotone `MonRealDAG` antichain collapse):** every Boolean function
`f : BitString n → Bool` (`1 ≤ n`) is computed on `AltFormula.literals x` by a
`MonRealDAG (n + n) ℤ` with `D.binCount ≤ 2 * n - 1` using exponential weights `2 ^ (n - 1)`. -/
theorem exists_monRealDAG_literals_le_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) :
    ∃ D : CuttingPlanes.MonRealDAG (n + n) ℤ,
      D.binCount ≤ 2 * n - 1 ∧
      ∀ x : BitString n, (1 ≤ D.eval (Boolean.AltFormula.literals x)) ↔ f x = true := by
  let P₀ : MonRealPrefix (n + n) ℤ := ⟨0, fun t => Fin.elim0 t⟩
  obtain ⟨P₁, _, wPos, hbin₁, _, hev₁⟩ :=
    exists_append_intBitSum hn P₀ (fun i => Fin.castAdd n i)
  obtain ⟨P₂, hsub₂, wNeg, hbin₂, hpres₂, hev₂⟩ :=
    exists_append_intBitSum hn P₁ (fun i => Fin.natAdd n i)
  let wPos₂ : Fin P₂.size := ⟨wPos.val, Nat.lt_of_lt_of_le wPos.isLt hsub₂⟩
  let gOut : CuttingPlanes.MonRealGate (n + n) ℤ P₂.size :=
    .bin wPos₂ wNeg (antichainGate f) (antichainGate_mono f)
  let P₃ := P₂.snoc gOut
  let D := P₃.toDAG P₂.size (Nat.lt_succ_self _)
  refine ⟨D, ?_, ?_⟩
  · rw [binCount_toDAG_snoc P₂ gOut, prefixBinCount_snoc]
    have hb₀ : prefixBinCount P₀ = 0 := rfl
    change prefixBinCount P₂ + 1 ≤ 2 * n - 1
    omega
  · intro x
    let lit := Boolean.AltFormula.literals x
    rw [P₃.eval_toDAG P₂.size (Nat.lt_succ_self _) lit, P₂.evalWire_snoc_last gOut lit]
    dsimp only [gOut]
    have hp_val : P₂.evalWire lit wPos₂.val wPos₂.isLt = binValInt x := by
      rw [hpres₂ wPos.val wPos.isLt lit, hev₁ lit]
      congr 1; funext i; exact Fin.append_left x _ i
    have hn_val : P₂.evalWire lit wNeg.val wNeg.isLt = binValInt (fun i => !x i) := by
      rw [hev₂ lit]
      congr 1; funext i; exact Fin.append_right x _ i
    rw [hp_val, hn_val, antichainGate_binValInt]
    by_cases hfx : f x = true
    · rw [ite_eq_left hfx]
      exact ⟨fun _ => hfx, fun _ => le_rfl⟩
    · rw [ite_eq_right hfx]
      exact ⟨fun h10 => absurd h10 (by omega), fun h => absurd h hfx⟩

/-- **Barrier B2 (Co-nondeterministic `MonRealDAG` collapse):** every monotone Boolean function
`f : BitString n → Bool` (`1 ≤ n`) has a universal `MonRealDAG (n + (n + n)) ℤ` (monotone in `x`,
both literal polarities in `y`, using exponential weights `2 ^ (n - 1)`) with
`D.binCount ≤ 4 * n - 1`, refuting superlinear co-nondeterministic monotone real lower bounds. -/
theorem exists_conondet_monRealDAG_le_four_mul_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) (hf : Monotone f) :
    ∃ D : CuttingPlanes.MonRealDAG (n + (n + n)) ℤ,
      D.binCount ≤ 4 * n - 1 ∧
      ∀ x : BitString n,
        (∀ y : BitString n, 1 ≤ D.eval (Fin.append x (Boolean.AltFormula.literals y))) ↔
          f x = true := by
  let P₀ : MonRealPrefix (n + (n + n)) ℤ := ⟨0, fun t => Fin.elim0 t⟩
  obtain ⟨P₁, _, wPosY, hbin₁, _, hev₁⟩ :=
    exists_append_intBitSum hn P₀ (fun i => Fin.natAdd n (Fin.castAdd n i))
  obtain ⟨P₂, hsub₂, wNegY, hbin₂, hpres₂, hev₂⟩ :=
    exists_append_intBitSum hn P₁ (fun i => Fin.natAdd n (Fin.natAdd n i))
  let wPosY₂ : Fin P₂.size := ⟨wPosY.val, Nat.lt_of_lt_of_le wPosY.isLt hsub₂⟩
  let gFy : CuttingPlanes.MonRealGate (n + (n + n)) ℤ P₂.size :=
    .bin wPosY₂ wNegY (antichainGate f) (antichainGate_mono f)
  let P₃ := P₂.snoc gFy
  let wFy : Fin P₃.size := ⟨P₂.size, Nat.lt_succ_self _⟩
  have hViolPairs : ∀ (k : ℕ) (hkn : k ≤ n),
      ∃ (Pk : MonRealPrefix (n + (n + n)) ℤ) (hsub : P₃.size ≤ Pk.size)
        (ws : Fin k → Fin Pk.size),
        prefixBinCount Pk = prefixBinCount P₃ + k ∧
        (∀ (t : ℕ) (ht : t < P₃.size) (z : BitString (n + (n + n))),
          Pk.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P₃.evalWire z t ht) ∧
        (∀ (j : Fin k) (z : BitString (n + (n + n))),
          Pk.evalWire z (ws j).val (ws j).isLt =
            let idx : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
            min (if z (Fin.castAdd (n + n) idx) then (1 : ℤ) else 0)
              (if z (Fin.natAdd n (Fin.natAdd n idx)) then (1 : ℤ) else 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P₃, le_rfl, fun j => Fin.elim0 j, by omega, fun _ _ _ => rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Pk, hsubk, wsk, hbink, hpresk, hevalk⟩ := ih (Nat.le_of_succ_le hkn)
      let idx : Fin n := ⟨k, hkn⟩
      let gx : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Pk.size :=
        .var (Fin.castAdd (n + n) idx) 0 1 (by omega)
      let Qa := Pk.snoc gx
      let gny : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Qa.size :=
        .var (Fin.natAdd n (Fin.natAdd n idx)) 0 1 (by omega)
      let Qb := Qa.snoc gny
      let gmin : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Qb.size :=
        .bin ⟨Pk.size, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
          ⟨Qa.size, Nat.lt_succ_self _⟩ min (fun _ _ _ _ ha hb => min_le_min ha hb)
      let Qc := Qb.snoc gmin
      let wsNext : Fin (k + 1) → Fin Qc.size := fun j =>
        if hlt : j.val < k then
          ⟨(wsk ⟨j.val, hlt⟩).val,
            Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk _).isLt))⟩
        else ⟨Qb.size, Nat.lt_succ_self _⟩
      refine ⟨Qc, hsubk.trans (by dsimp only [Qc, Qb, Qa, MonRealPrefix.snoc]; omega),
        wsNext, ?_, ?_, ?_⟩
      · have hba : prefixBinCount Qa = prefixBinCount Pk := by
          dsimp only [Qa]; rw [prefixBinCount_snoc]; rfl
        have hbb : prefixBinCount Qb = prefixBinCount Qa := by
          dsimp only [Qb]; rw [prefixBinCount_snoc]; rfl
        have hbc : prefixBinCount Qc = prefixBinCount Qb + 1 := by
          dsimp only [Qc]; rw [prefixBinCount_snoc]; rfl
        omega
      · intro t ht z
        have htPk : t < Pk.size := Nat.lt_of_lt_of_le ht hsubk
        have htQa : t < Qa.size := Nat.lt_succ_of_lt htPk
        have htQb : t < Qb.size := Nat.lt_succ_of_lt htQa
        calc Qc.evalWire z t (Nat.lt_succ_of_lt htQb)
            = Qb.evalWire z t htQb := Qb.evalWire_snoc_lt gmin z t htQb
          _ = Qa.evalWire z t htQa := Qa.evalWire_snoc_lt gny z t htQa
          _ = Pk.evalWire z t htPk := Pk.evalWire_snoc_lt gx z t htPk
          _ = P₃.evalWire z t ht := hpresk t ht z
      · intro j z
        by_cases hlt : j.val < k
        · have hw : wsNext j = ⟨(wsk ⟨j.val, hlt⟩).val,
              Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk _).isLt))⟩ :=
            dite_eq_left hlt
          rw [hw]
          have h1 := Qb.evalWire_snoc_lt gmin z _
            (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk ⟨j.val, hlt⟩).isLt))
          have h2 := Qa.evalWire_snoc_lt gny z _ (Nat.lt_succ_of_lt (wsk ⟨j.val, hlt⟩).isLt)
          have h3 := Pk.evalWire_snoc_lt gx z _ (wsk ⟨j.val, hlt⟩).isLt
          exact ((h1.trans h2).trans h3).trans (hevalk ⟨j.val, hlt⟩ z)
        · have hj_eq : j.val = k := by have := j.isLt; omega
          have hw : wsNext j = ⟨Qb.size, Nat.lt_succ_self _⟩ := dite_eq_right hlt
          rw [hw, Qb.evalWire_snoc_last gmin z]
          dsimp only [gmin]
          have hwx : Qb.evalWire z Pk.size (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) =
              if z (Fin.castAdd (n + n) idx) then (1 : ℤ) else 0 :=
            (Qa.evalWire_snoc_lt gny z Pk.size (Nat.lt_succ_self _)).trans
              (Pk.evalWire_snoc_last gx z)
          have hwy : Qb.evalWire z Qa.size (Nat.lt_succ_self _) =
              if z (Fin.natAdd n (Fin.natAdd n idx)) then (1 : ℤ) else 0 :=
            Qa.evalWire_snoc_last gny z
          rw [hwx, hwy]
          have hidx_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n) = idx := Fin.ext hj_eq
          rw [hidx_eq]
  obtain ⟨Pn, hsubn, wsn, hbinn, hpresn, hevaln⟩ := hViolPairs n le_rfl
  let wFyN : Fin Pn.size := ⟨wFy.val, Nat.lt_of_lt_of_le wFy.isLt hsubn⟩
  let vsViol : List (Fin Pn.size) := (List.finRange n).map wsn
  obtain ⟨Pout, _, wOut, hbinOut, _, hevalOut⟩ :=
    exists_append_binFold max (fun _ _ _ _ ha hb => max_le_max ha hb) n Pn wFyN vsViol
      (by simp only [vsViol, List.length_map, List.length_finRange])
      (fun z => Pn.evalWire z wFyN.val wFyN.isLt) (fun _ => rfl)
  let gId : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Pout.size :=
    .unary wOut id monotone_id
  let Ptop := Pout.snoc gId
  let D := Ptop.toDAG Pout.size (Nat.lt_succ_self _)
  refine ⟨D, ?_, ?_⟩
  · rw [binCount_toDAG_snoc Pout gId, prefixBinCount_snoc]
    have hb₀ : prefixBinCount P₀ = 0 := rfl
    have hb₃ : prefixBinCount P₃ = prefixBinCount P₂ + 1 := by
      dsimp only [P₃]; rw [prefixBinCount_snoc]; rfl
    change prefixBinCount Pout + 0 ≤ 4 * n - 1
    omega
  · intro x
    have hEvalXY : ∀ y : BitString n,
        (1 ≤ D.eval (Fin.append x (Boolean.AltFormula.literals y))) ↔
          (f y = true ∨ ∃ i : Fin n, x i = true ∧ y i = false) := by
      intro y
      let z := Fin.append x (Boolean.AltFormula.literals y)
      rw [Ptop.eval_toDAG Pout.size (Nat.lt_succ_self _) z, Pout.evalWire_snoc_last gId z]
      dsimp only [gId, id_eq]
      rw [hevalOut z]
      have hFyVal : Pn.evalWire z wFyN.val wFyN.isLt = if f y = true then 1 else 0 := by
        rw [hpresn wFy.val wFy.isLt z, P₂.evalWire_snoc_last gFy z]
        dsimp only [gFy]
        have hp_val : P₂.evalWire z wPosY₂.val wPosY₂.isLt = binValInt y := by
          rw [hpres₂ wPosY.val wPosY.isLt z, hev₁ z]
          congr 1; funext i
          dsimp only [z, Boolean.AltFormula.literals]
          rw [Fin.append_right, Fin.append_left]
        have hn_val : P₂.evalWire z wNegY.val wNegY.isLt = binValInt (fun i => !y i) := by
          rw [hev₂ z]
          congr 1; funext i
          dsimp only [z, Boolean.AltFormula.literals]
          rw [Fin.append_right, Fin.append_right]
        rw [hp_val, hn_val, antichainGate_binValInt]
      have hViolVal : ∀ i : Fin n,
          Pn.evalWire z (wsn i).val (wsn i).isLt =
            if (x i = true ∧ y i = false) then 1 else 0 := by
        intro i
        rw [hevaln i z]
        simp only [Fin.eta, z, Boolean.AltFormula.literals, Fin.append_left, Fin.append_right]
        cases x i <;> cases y i <;> decide
      have hFoldGe1 : ∀ (ls : List (Fin n)) (init : ℤ),
          (init = 0 ∨ init = 1) →
          (1 ≤ (ls.map wsn).foldl (fun cur idx => max cur (Pn.evalWire z idx.val idx.isLt)) init ↔
            (1 ≤ init ∨ ∃ i ∈ ls, x i = true ∧ y i = false)) := by
        intro ls
        induction ls with
        | nil =>
          intro init _
          simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, false_and, exists_false,
            or_false]
        | cons a as ihas =>
          intro init hinit
          simp only [List.map_cons, List.foldl_cons, List.mem_cons]
          rw [hViolVal a]
          have hnext01 : max init (if x a = true ∧ y a = false then 1 else 0) = 0 ∨
              max init (if x a = true ∧ y a = false then 1 else 0) = 1 := by
            rcases hinit with rfl | rfl <;> split_ifs <;> omega
          rw [ihas _ hnext01]
          constructor
          · rintro (hmax | ⟨i, hmem, hxy⟩)
            · by_cases hxa : x a = true ∧ y a = false
              · exact Or.inr ⟨a, Or.inl rfl, hxa⟩
              · rw [ite_eq_right hxa] at hmax
                exact Or.inl (by rcases hinit with rfl | rfl <;> omega)
            · exact Or.inr ⟨i, Or.inr hmem, hxy⟩
          · rintro (hi1 | ⟨i, hmem, hxy⟩)
            · exact Or.inl (le_trans hi1 (le_max_left _ _))
            · rcases hmem with rfl | hi
              · rw [ite_eq_left hxy]
                exact Or.inl (le_max_right _ _)
              · exact Or.inr ⟨i, hi, hxy⟩
      have hinit01 : Pn.evalWire z wFyN.val wFyN.isLt = 0 ∨
          Pn.evalWire z wFyN.val wFyN.isLt = 1 := by
        rw [hFyVal]; split_ifs <;> omega
      rw [hFoldGe1 (List.finRange n) _ hinit01]
      simp only [List.mem_finRange, true_and, hFyVal]
      constructor
      · rintro (hfy1 | hex)
        · split_ifs at hfy1 with hfy
          · exact Or.inl hfy
          · omega
        · exact Or.inr hex
      · rintro (hfy | hex)
        · rw [ite_eq_left hfy]; exact Or.inl le_rfl
        · exact Or.inr hex
    simp_rw [hEvalXY]
    constructor
    · intro hall
      rcases hall x with hfx | ⟨i, hxi, hxf⟩
      · exact hfx
      · rw [hxi] at hxf; exact Bool.noConfusion hxf
    · intro hfx y
      by_cases hle : x ≤ y
      · have hfy : f x ≤ f y := hf hle
        rw [hfx] at hfy
        exact Or.inl (Bool.eq_true_of_not_eq_false fun hff => by
          rw [hff] at hfy; exact absurd hfy (by decide))
      · refine Or.inr ?_
        by_contra! hno
        apply hle
        intro i
        cases hxi : x i <;> cases hyi : y i
        · exact le_rfl
        · exact Bool.false_le true
        · exact absurd hyi (hno i hxi)
        · exact le_rfl

/-- **Barrier B3 (Non-linear `Preorder` `MonRealDAG` collapse):** over the product-order Boolean
cube `BitString n` (a `[Preorder V]` that is not a `[LinearOrder V]` for `n ≥ 2`), every monotone
`f : BitString n → Bool` (`1 ≤ n`) has a `MonRealDAG n (BitString n)` with `D.binCount ≤ n - 1`,
proving `[LinearOrder V]` in
`CslibFrontier/Logics/Propositional/CuttingPlanes/MonotoneReal.lean` is strictly required. -/
theorem exists_monRealDAG_preorder_le_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) (hf : Monotone f) :
    ∃ D : CuttingPlanes.MonRealDAG n (BitString n),
      D.binCount ≤ n - 1 ∧
      ∀ x : BitString n, D.eval x = (fun _ => f x) := by
  let P₀ : MonRealPrefix n (BitString n) := ⟨0, fun t => Fin.elim0 t⟩
  have hVars : ∀ (k : ℕ) (hkn : k ≤ n),
      ∃ (Pk : MonRealPrefix n (BitString n)) (ws : Fin k → Fin Pk.size),
        prefixBinCount Pk = 0 ∧
        (∀ (j : Fin k) (x : BitString n),
          Pk.evalWire x (ws j).val (ws j).isLt =
            fun idx : Fin n =>
              if idx = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ then x idx else false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P₀, fun j => Fin.elim0 j, rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Pk, wsk, hbink, hevalk⟩ := ih (Nat.le_of_succ_le hkn)
      let e : Fin n := ⟨k, hkn⟩
      let gk : CuttingPlanes.MonRealGate n (BitString n) Pk.size :=
        .var e (fun _ => false) (fun idx => decide (idx = e)) (fun _ => Bool.false_le _)
      let Pnext := Pk.snoc gk
      let wsNext : Fin (k + 1) → Fin Pnext.size := fun j =>
        if hlt : j.val < k then ⟨(wsk ⟨j.val, hlt⟩).val, Nat.lt_succ_of_lt (wsk _).isLt⟩
        else ⟨Pk.size, Nat.lt_succ_self _⟩
      refine ⟨Pnext, wsNext, ?_, ?_⟩
      · dsimp only [Pnext]; rw [prefixBinCount_snoc]; exact hbink
      · intro j x
        by_cases hlt : j.val < k
        · have hw : (wsNext j).val = (wsk ⟨j.val, hlt⟩).val := by
            dsimp only [wsNext]; rw [dite_eq_left hlt]
          have h1 : Pnext.evalWire x (wsNext j).val (wsNext j).isLt =
              Pk.evalWire x (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt := by
            simp_rw [hw]
            exact Pk.evalWire_snoc_lt gk x (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt
          exact h1.trans (hevalk ⟨j.val, hlt⟩ x)
        · have hj_eq : j.val = k := by have := j.isLt; omega
          have hw : wsNext j = ⟨Pk.size, Nat.lt_succ_self _⟩ := dite_eq_right hlt
          rw [hw, Pk.evalWire_snoc_last gk x]
          dsimp only [gk]
          have he_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n) = e := Fin.ext hj_eq
          rw [he_eq]
          funext idx
          by_cases hidx : idx = e
          · rw [hidx, ite_eq_left rfl]
            cases x e <;> simp
          · rw [ite_eq_right hidx]
            cases x e <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_false hidx]
  obtain ⟨Pn, wsn, hbinn, hevaln⟩ := hVars n le_rfl
  let vHead := wsn ⟨0, hn⟩
  let vsTail : List (Fin Pn.size) :=
    (List.finRange (n - 1)).map fun j => wsn ⟨j.val + 1, by have := j.isLt; omega⟩
  obtain ⟨Pjoin, _, wJoin, hbinJoin, _, hevalJoin⟩ :=
    exists_append_binFold (· ⊔ ·) (fun _ _ _ _ ha hb => sup_le_sup ha hb) (n - 1) Pn vHead vsTail
      (by simp only [vsTail, List.length_map, List.length_finRange])
      (fun x => Pn.evalWire x vHead.val vHead.isLt) (fun _ => rfl)
  let uFn (u : BitString n) : BitString n := fun _ => f u
  have huMono : Monotone uFn := fun _ _ hle _ => hf hle
  let gTop : CuttingPlanes.MonRealGate n (BitString n) Pjoin.size := .unary wJoin uFn huMono
  let Ptop := Pjoin.snoc gTop
  let D := Ptop.toDAG Pjoin.size (Nat.lt_succ_self _)
  refine ⟨D, ?_, ?_⟩
  · rw [binCount_toDAG_snoc Pjoin gTop, prefixBinCount_snoc]
    change prefixBinCount Pjoin + 0 ≤ n - 1
    omega
  · intro x
    rw [Ptop.eval_toDAG Pjoin.size (Nat.lt_succ_self _) x, Pjoin.evalWire_snoc_last gTop x]
    dsimp only [gTop, uFn]
    have hId : Pjoin.evalWire x wJoin.val wJoin.isLt = x := by
      rw [hevalJoin x]
      have hfold : ∀ (r : ℕ) (hr : r ≤ n - 1),
          ((List.finRange r).map fun j : Fin r =>
            wsn ⟨j.val + 1, by have := j.isLt; omega⟩).foldl
              (fun cur idx => cur ⊔ Pn.evalWire x idx.val idx.isLt)
              (Pn.evalWire x vHead.val vHead.isLt) =
          fun idx : Fin n => if idx.val < r + 1 then x idx else false := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [List.finRange_zero, List.map_nil, List.foldl_nil]
          rw [hevaln ⟨0, hn⟩ x]
          funext idx
          simp only [Fin.ext_iff]
          by_cases h0 : idx.val = 0
          · have hlt1 : idx.val < 1 := by omega
            rw [ite_eq_left h0, ite_eq_left hlt1]
          · have hnot1 : ¬ (idx.val < 1) := by omega
            rw [ite_eq_right h0, ite_eq_right hnot1]
        | succ r ihr =>
          intro hr
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
          simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          have hfn_eq : ((fun j : Fin (r + 1) => wsn ⟨j.val + 1, by have := j.isLt; omega⟩) ∘
              Fin.castSucc) = (fun j : Fin r => wsn ⟨j.val + 1, by have := j.isLt; omega⟩) :=
            funext fun _ => rfl
          rw [hfn_eq, ihr (Nat.le_of_succ_le hr)]
          simp only [Fin.last]
          rw [hevaln ⟨r + 1, by omega⟩ x]
          funext idx
          change (if idx.val < r + 1 then x idx else false) ⊔
              (if idx = ⟨r + 1, _⟩ then x idx else false) =
            if idx.val < r + 2 then x idx else false
          simp only [Fin.ext_iff]
          by_cases hlt1 : idx.val < r + 1
          · have hne1 : idx.val ≠ r + 1 := by omega
            have hlt2 : idx.val < r + 2 := by omega
            rw [ite_eq_left hlt1, ite_eq_right hne1, ite_eq_left hlt2]
            exact sup_bot_eq (x idx)
          · by_cases heq1 : idx.val = r + 1
            · have hlt2 : idx.val < r + 2 := by omega
              rw [ite_eq_right hlt1, ite_eq_left heq1, ite_eq_left hlt2]
              exact bot_sup_eq (x idx)
            · have hnot2 : ¬ (idx.val < r + 2) := by omega
              rw [ite_eq_right hlt1, ite_eq_right heq1, ite_eq_right hnot2]
              rfl
      rw [hfold (n - 1) le_rfl]
      funext idx
      have hlt : idx.val < n - 1 + 1 := by have := idx.isLt; omega
      rw [ite_eq_left hlt]
    rw [hId]

/-- **Barrier B4 (Threshold-free chain-pair collapse):** a single fixed pair of valuations
`(b, d) : ↥(targetᶜ) → ℤ` defeats every exact semi-ultrafilter witness (`IsUltra ∧ IsExact`) when
arbitrary witness-dependent thresholds `(α, γ)` are allowed. -/
theorem exists_single_chainPair_defeats_all_exact_ultra {n : ℕ}
    (f : BitString n → Bool) :
    ∃ b d : ↥({x : BitString n | f x = true}ᶜ) → ℤ,
      ∀ w : SemifilterWitness {x | f x = true}
          (fun i => {x : BitString n | Boolean.AltFormula.literals x i = true})
          Semifilter.IsUltra,
        w.IsExact →
        ∃ α γ : ℤ, ¬ w.filter.PreservesPair ({y | α ≤ b y}, {y | γ ≤ d y}) := by
  classical
  let target : Set (BitString n) := {x | f x = true}
  let b (y : ↥(targetᶜ)) : ℤ := binValInt y.val
  let d (y : ↥(targetᶜ)) : ℤ := -binValInt y.val
  refine ⟨b, d, fun w hw => ?_⟩
  have huniv_ne : (univ : Finset ↥(targetᶜ)).Nonempty := by
    by_contra hemp
    have hEqEmpty : (Set.univ : Set ↥(targetᶜ)) = ∅ := by
      ext y
      exact ⟨fun _ => absurd (mem_univ y) (Finset.not_nonempty_iff_eq_empty.mp hemp ▸
        Finset.notMem_empty y), fun h => nomatch h⟩
    exact w.filter.not_apply_empty (hEqEmpty ▸ w.filter.apply_univ)
  obtain ⟨yMin, _, hyMin_le⟩ := Finset.exists_min_image univ b huniv_ne
  let S : Finset ↥(targetᶜ) := univ.filter fun y => w.filter {z | b y ≤ b z}
  have hSne : S.Nonempty := by
    refine ⟨yMin, mem_filter.mpr ⟨mem_univ yMin, ?_⟩⟩
    have heqU : {z : ↥(targetᶜ) | b yMin ≤ b z} = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => hyMin_le z (mem_univ z)⟩
    rw [heqU]
    exact w.filter.apply_univ
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := Finset.exists_max_image S b hSne
  have hAccL : w.filter {z : ↥(targetᶜ) | b yStar ≤ b z} := (mem_filter.mp hyStar_mem).right
  have hRejGt : ¬ w.filter {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} := by
    intro hAccGt
    let T : Finset ↥(targetᶜ) := univ.filter fun z => b yStar + 1 ≤ b z
    by_cases hTne : T.Nonempty
    · obtain ⟨zMin, hzMin_T, hzMin_le⟩ := Finset.exists_min_image T b hTne
      have hz_gt : b yStar + 1 ≤ b zMin := (mem_filter.mp hzMin_T).right
      have hSub : {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} ⊆ {z : ↥(targetᶜ) | b zMin ≤ b z} :=
        fun z hz => hzMin_le z (mem_filter.mpr ⟨mem_univ z, hz⟩)
      have hz_in_S : zMin ∈ S := mem_filter.mpr ⟨mem_univ zMin, w.filter.monotone hSub hAccGt⟩
      have hz_le : b zMin ≤ b yStar := hyStar_max zMin hz_in_S
      omega
    · have hEmpty : {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} = ∅ := by
        ext z
        refine ⟨fun hz => ?_, fun h => nomatch h⟩
        exact hTne ⟨z, mem_filter.mpr ⟨mem_univ z, hz⟩⟩
      rw [hEmpty] at hAccGt
      exact w.filter.not_apply_empty hAccGt
  have hAccR : w.filter {z : ↥(targetᶜ) | -b yStar ≤ d z} := by
    rcases w.admissible_filter {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} with h1 | h2
    · exact absurd h1 hRejGt
    · refine w.filter.monotone ?_ h2
      intro z hz
      have hnot : ¬ (b yStar + 1 ≤ b z) := hz
      change -b yStar ≤ -b z
      omega
  refine ⟨b yStar, -b yStar, fun hpres => ?_⟩
  have hInter : ({z : ↥(targetᶜ) | b yStar ≤ b z} ∩ {z : ↥(targetᶜ) | -b yStar ≤ d z}) =
      {yStar} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hb_eq : b z = b yStar := by dsimp only [b, d] at h1 h2 ⊢; omega
      exact Subtype.ext (binValInt_injective hb_eq)
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
  have hSing : w.filter {yStar} := hInter ▸ hpres hAccL hAccR
  have hne_pts : w.point.val ≠ yStar.val := fun heq => yStar.property (heq ▸ w.point.property)
  have hex_diff : ∃ i : Fin n, w.point.val i ≠ yStar.val i := by
    by_contra hall
    push Not at hall
    exact hne_pts (funext hall)
  obtain ⟨i, hi_diff⟩ := hex_diff
  cases hxi : w.point.val i <;> cases hyi : yStar.val i
  · exact hi_diff (hxi.trans hyi.symm)
  · let l : Fin (n + n) := Fin.castAdd n i
    have hnot_in : w.point.val ∉ {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      simp only [Set.mem_ofPred_eq, l, Boolean.AltFormula.literals, Fin.append_left, hxi,
        Bool.false_eq_true, not_false_eq_true]
    have hRejLit : ¬ w.filter
        (Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true}) :=
      fun hF => hnot_in ((hw l).mp hF)
    have hSub : ({yStar} : Set ↥(targetᶜ)) ⊆
        Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, l, Boolean.AltFormula.literals,
        Fin.append_left, hyi]
    exact hRejLit (w.filter.monotone hSub hSing)
  · let l : Fin (n + n) := Fin.natAdd n i
    have hnot_in : w.point.val ∉ {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      simp only [Set.mem_ofPred_eq, l, Boolean.AltFormula.literals, Fin.append_right, hxi,
        Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    have hRejLit : ¬ w.filter
        (Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true}) :=
      fun hF => hnot_in ((hw l).mp hF)
    have hSub : ({yStar} : Set ↥(targetᶜ)) ⊆
        Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, l, Boolean.AltFormula.literals,
        Fin.append_right, hyi, Bool.not_false]
    exact hRejLit (w.filter.monotone hSub hSing)
  · exact hi_diff (hxi.trans hyi.symm)

/-- **Barrier B5a (`2K₂` polytope intersection obstruction):** the intersection of two integer
`RealTriangle`s on `Fin 2 × Fin 2` equals the identity relation `i = j`, which is not representable
by any single `RealTriangle` over any `[LinearOrder V]`, blocking node-by-node `TriangleDagProtocol`
compilation of depth-`≥ 2` `RealProtocol` / `StabbingPlanes.Tree` proofs. -/
theorem exists_two_realTriangles_inter_not_realTriangle :
    ∃ (T₁ T₂ : RealTriangle (Fin 2) (Fin 2) ℤ),
      (∀ i j : Fin 2, (T₁.mem i j ∧ T₂.mem i j) ↔ i = j) ∧
      ∀ (V : Type*) [LinearOrder V] (T : RealTriangle (Fin 2) (Fin 2) V),
        ¬ ∀ i j : Fin 2, T.mem i j ↔ (T₁.mem i j ∧ T₂.mem i j) := by
  let T₁ : RealTriangle (Fin 2) (Fin 2) ℤ :=
    ⟨fun i => if i = 0 then 1 else 3, fun j => if j = 0 then 0 else 2⟩
  let T₂ : RealTriangle (Fin 2) (Fin 2) ℤ :=
    ⟨fun i => if i = 0 then 3 else 1, fun j => if j = 0 then 2 else 0⟩
  have hdiag : ∀ i j : Fin 2, (T₁.mem i j ∧ T₂.mem i j) ↔ i = j := by
    dsimp only [T₁, T₂, RealTriangle.mem]
    decide
  refine ⟨T₁, T₂, hdiag, fun V _ T hT => ?_⟩
  have hiff : ∀ i j : Fin 2, T.mem i j ↔ i = j := fun i j => (hT i j).trans (hdiag i j)
  have h00 : T.bob 0 < T.alice 0 := (hiff 0 0).mpr rfl
  have h01 : T.alice 0 ≤ T.bob 1 := not_lt.mp fun h => absurd ((hiff 0 1).mp h) (by decide)
  have h11 : T.bob 1 < T.alice 1 := (hiff 1 1).mpr rfl
  have h10 : T.alice 1 ≤ T.bob 0 := not_lt.mp fun h => absurd ((hiff 1 0).mp h) (by decide)
  exact lt_irrefl (T.bob 0) (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h00 h01) h11) h10)

open Classical in
/-- **Barrier B5b (Fixed-distribution counting barrier transfer)**
[Oliveira][Oliveira2018Approximation], [Razborov][Razborov1989]: over any `[Preorder V]` with
`v₀ < v₁`, no probability distribution over a finite family of matching-literal semifilter
witnesses on `BitString n` achieves reciprocal covering bound larger than `8 * n + 8` against
`V`-valued `TrianglePair`s. -/
theorem trianglePair_fixedDistribution_counting_bound {n : ℕ} {target : Set (Fin n → Bool)}
    {V : Type*} [Preorder V] {v₀ v₁ : V} (hlt : v₀ < v₁)
    {W : Type*} [Fintype W]
    (F : W → Semifilter ↥(targetᶜ)) (v : W → target)
    (hv : ∀ w i, F w {x | x.val i = (v w).val i})
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hprob : ∑ w, μ w = 1)
    {d : ℝ} (hd : ∀ tp : TrianglePair target ↥(targetᶜ) V,
      ∑ w, μ w * (if ¬ (F w).PreservesPair (tp.fiberPair (v w)) then 1 else 0) ≤ d) :
    0 < d ∧ 1 / d ≤ 8 * n + 8 := by
  classical
  apply fixedDistribution_counting_bound F v hv μ hμ hprob
  intro p
  simpa only [fiberPair_setTrianglePair hlt p] using hd (setTrianglePair v₀ v₁ p)

end Cslib.Circuits.Fusion
