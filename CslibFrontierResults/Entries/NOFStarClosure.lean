/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.NOF.Discrepancy

/-!
# Jukna's star-closure characterization of NOF cylinder intersections
-/

register_result "jukna-nof-star-closure" where
  title := "Star-closed number-on-forehead sets are exactly cylinder intersections"
  topic := "communication complexity"
  sources := [
    { paper := Jukna2012, theorem := "Proposition 5.8",
      locator := "Author draft bool-V7.pdf (SHA-256 \
        c8eef12631c393e1947a82b088670da8445d1a438e2a1b95de2c51d577f1ded7), §5.4, \
        printed pp. 138–140 (PDF pp. 145–147); proposition at printed p. 140 (PDF p. 147)" }
  ]
  theorems := [Cslib.Communication.NOF.isStarClosed_iff_isViewCylinder]
  review := .agentReviewed
  reviewNote := "Agent check by star-exact-source of commit \
    ac71c647c218b8e0e17379b215b941391921ff89 against Jukna's author draft bool-V7.pdf, \
    §5.4, Proposition 5.8, printed p. 140 (PDF p. 147). \
    The same statement landed in commit 927fb0960199. \
    https://github.com/cslib-community/cslib-frontier/pull/25796#issuecomment-8291469692"
  scope := "For arbitrary player and coordinate types, closure under centers of strict stars \
    is equivalent to being a number-on-forehead view cylinder. The existing cylinder-intersection \
    bridge identifies these with the source's intersections of one cylinder per coordinate."
