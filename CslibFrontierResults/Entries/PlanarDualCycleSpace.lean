/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PlanarFaceCycleSpace

/-!
# Collected results: Dual-tree clockwise-odd face orientations on rotation systems

Registers the claimed Little (1973), Section 2, Lemma 1 planar-dual face-orbit odd-orientation
endpoints in `CslibFrontier.Foundations.Combinatorics.SimpleGraph.PlanarFaceCycleSpace`
(alongside supporting face-sum and dual-tree corollaries), explicitly documenting how the bottom-up
dual face-orbit construction differs from Little's primal vertex-outvalency Lemma 1 and citing
Theorem 1 strictly as background context.

## Attribution

Registers Apache-2.0 modules in `cslib-community/cslib-frontier`
(`https://github.com/cslib-community/cslib-frontier`, base commit
`5254e8fa416bddf7860043efdfc6f37998daa2e8`):

* `CslibFrontierResults/Registry.lean` (Christian Reitwiessner, Samuel Schlesinger).
* `CslibFrontier/Foundations/Combinatorics/SimpleGraph/Orientation.lean` (Samuel Schlesinger).
* `CslibFrontier/Foundations/Combinatorics/SimpleGraph/PlanarDualSpanningTree.lean` and
  `CslibFrontier/Foundations/Combinatorics/SimpleGraph/PlanarFaceCycleSpace.lean`
  (Samuel Schlesinger, Erik Demaine).
-/

register_result "planar-dual-tree-odd-face-orientation" where
  title := "Bottom-up dual-spanning-tree clockwise-odd face orientation \
    (dual form of Little 1973, Lemma 1)"
  topic := "combinatorics"
  sources := [
    { paper := Little1973,
      theorem := "Section 2, Lemma 1 (odd outvalency at each non-root vertex of a finite \
        connected graph), formalized in its planar-dual face-orbit counterpart",
      locator := "Canad. J. Math. 25(4), pp. 758-764 (1973), DOI 10.4153/CJM-1973-077-1; \
        Cambridge Core open-access PDF (7 pp., SHA-256 9bf0581a): §2, Lemma 1, printed p. 759 \
        (Theorem 1, pp. 759-760, cited strictly as background context)" }
  ]
  theorems := [
    Cslib.Combinatorics.PlanarAndRotationSystems.odd_faceForwardCount_orientFromDualTree,
    Cslib.Combinatorics.PlanarAndRotationSystems.odd_faceForwardCount_dualTreeOddFaceOrientation,
    Cslib.Combinatorics.PlanarAndRotationSystems.exists_oddFaceOrientation
  ]
  corollaries := [
    Cslib.Combinatorics.PlanarAndRotationSystems.sum_faceForwardCount_eq,
    Cslib.Combinatorics.PlanarAndRotationSystems.dual_connected_of_connected,
    Cslib.Combinatorics.PlanarAndRotationSystems.exists_dualBFSTree
  ]
  review := .recorded
  reviewNote := "Edition and locators recorded from manual/sources/pfaffian-kasteleyn.md \
    (Little1973 Cambridge Core open-access PDF, Canad. J. Math. 25(4), pp. 758-764, \
    DOI 10.4153/CJM-1973-077-1, SHA-256 \
    9bf0581a023e97eb5e2b1a2614e5146b20db5dc8304148dfda0befe1b087141c; registered endpoint scoped \
    strictly to Section 2, Lemma 1, printed p. 759, with Theorem 1 on pp. 759-760 cited strictly \
    as background context). Not yet separately human-reviewed."
  scope := "Difference from cited statement: this entry scopes its formalized endpoints strictly \
    to Little (1973), Section 2, Lemma 1 (printed p. 759), which states the primal \
    vertex-outvalency form (orienting edges of a finite connected graph so every vertex other than \
    a distinguished root v has odd outvalency, proved non-constructively by minimizing \
    even-outvalency vertices and flipping paths to v). By contrast, orientFromDualTree (def, not \
    Prop) and odd_faceForwardCount_orientFromDualTree prove the planar-dual face-orbit counterpart \
    directly on a combinatorial rotation system R : GraphRotationSystem G using the shared \
    Cslib.ForMathlib.SimpleGraph.GraphOrientation G API via an explicit bottom-up fold along a \
    rooted dual spanning tree T : DualBFSTree R f₀, orienting every non-root dart-face orbit \
    f ∈ (dartFaceSet R).erase f₀ to have odd clockwise-forward dart count faceForwardCount. \
    Background context: Little (1973), Section 2, Theorem 1 (pp. 759-760) gives the outgoing \
    boundary parity identity for every non-root vertex subset before deriving Kasteleyn's planar \
    theorem by duality (Theorem 2 and Remark); our corollary sum_faceForwardCount_eq proves the \
    exact counting identity ∑ f ∈ X, faceForwardCount D f = (interiorEdges R X).card + \
    boundaryForwardCount R D X for any X ⊆ dartFaceSet R used to derive a face-subset parity \
    statement, while the subset-parity theorem itself (the dual counterpart of Theorem 1) is not \
    registered here. DualBFSTree accepts any rooted-tree depth function whose parent edge \
    decreases depth by 1 and whose order is non-increasing in depth; DualBFSTree.build constructs \
    exact BFS dualDepth on a [LinearOrder V] vertex type, giving the computable specialization \
    dualTreeOddFaceOrientation (def) and odd_faceForwardCount_dualTreeOddFaceOrientation. Exact \
    hypotheses: finite simple graph [Fintype V] [DecidableEq V] [DecidableRel G.Adj] with \
    R : GraphRotationSystem G; odd_faceForwardCount_orientFromDualTree requires only \
    T : DualBFSTree R f₀ and any initial base : GraphOrientation G; \
    odd_faceForwardCount_dualTreeOddFaceOrientation requires [LinearOrder V], \
    (dualGraph R).Connected, and f₀ ∈ dartFaceSet R; exists_oddFaceOrientation drops \
    [LinearOrder V] via Fintype.truncEquivFin V. No combinatorial planarity \
    (orientableGenus R = 0) is required for the odd-face orientation itself; \
    dual_connected_of_connected supplies (dualGraph R).Connected from G.Connected and \
    0 < G.edgeFinset.card, and exists_dualBFSTree supplies T. Full Kasteleyn planar \
    interior-vertex parity and Pfaffian orientation existence (Little 1973 Theorem 2 / Remark; \
    Thomas 2006 Theorem 1.1, orientableGenus R = 0) are not proved in this module (companion \
    mod-2 cycle-space exactness and SimpleCycleInterior Euler/Jordan identities live in \
    PlanarDualSpanningTree and PlanarFaceCycleSpace for downstream use). Standard Lean axioms \
    only."
