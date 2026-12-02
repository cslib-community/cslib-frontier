/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT.Hardness

/-!
# Planar Boolean CSP dichotomy
-/

register_result "planar-boolean-csp-dichotomy" where
  title := "Planar Boolean CSP dichotomy for fixed finite constraint languages"
  topic := "complexity theory"
  sources := [
    { paper := KazdaKolmogorovRolinek2018,
      theorem := "Theorem 16",
      locator := "arXiv:1602.03124v6, §3, Definitions 12–14 and Theorem 16, pp. 0:6–0:7" },
    { paper := DvorakKupec2015, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.OrderedPolygonalCSPSAT.dichotomy,
    Cslib.Complexity.OrderedPolygonalCSPSAT.dichotomy_distinctRows
  ]
  corollaries := [Cslib.Complexity.OrderedPolygonalCSPSAT.mem_iff_continuousScopeFaceDrawing]
  scope := "Fixed finite Boolean languages of arbitrary arity. On the ordinary framed CSP \
    encoding with binary variable names, the problem is in P in the six Schaefer cases or \
    when every nonempty relation is self-complementary with an even-delta-matroid cyclic \
    difference. It is NP-complete otherwise. The incidence order preserves every argument \
    position, including repetitions. The continuous face model assigns positive-arity \
    constraints injectively to faces and permits unused faces. Nullary constraints contribute \
    to satisfiability without requiring a face. The second theorem restricts to distinct rows."
  review := .agentReviewed
  reviewNote := "Independent source check by reviewer-neon-6a8b-pr10357 against \
    arXiv:1602.03124v6, §3, Definitions 12–14 and Theorems 15–16, pp. 0:6–0:7, \
    including the Lean drawing, tractability and encoding definitions. The LNCS \
    version of DvorakKupec2015 was outside the source check. \
    https://github.com/cslib-community/cslib-frontier/pull/10357#issuecomment-7354428204"
