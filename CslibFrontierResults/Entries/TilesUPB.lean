/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.Separability.TilesUPB

/-!
# Collected results: 3×3 Tiles Unextendible Product Basis and PPT entanglement
-/

register_result "tiles-upb-ppt-entangled-state" where
  title := "Bennett et al. 3×3 Tiles Unextendible Product Basis and PPT entangled complementary \
    state"
  topic := "quantum information"
  sources := [
    { paper := BennettDiVincenzoMorShorSmolinTerhal1999,
      theorem := "Definition 1, Eq. (3) (3×3 Tiles UPB), and Theorem 1 / Eq. (5) (PPT entangled \
        complementary mixed state)",
      locator := "arXiv:quant-ph/9808030v2 (SHA-256 633759d1), pp. 1–2, Definition 1, Eq. (3), \
        Theorem 1, and Eq. (5)" }
  ]
  theorems := [
    Cslib.Quantum.inner_tilesUPBVec,
    Cslib.Quantum.tilesUPB_unextendible,
    Cslib.Quantum.tilesUPBProj_prodState_lt,
    Cslib.Quantum.tilesUPBProj_separable_le,
    Cslib.Quantum.isDensityMatrix_tilesUPBState,
    Cslib.Quantum.isPPT_tilesUPBState,
    Cslib.Quantum.not_isSeparable_tilesUPBState
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against \
    BennettDiVincenzoMorShorSmolinTerhal1999 arXiv:quant-ph/9808030v2 (SHA-256 633759d1, pp. 1–2, \
    Definition 1, Eq. (3), Theorem 1, Eq. (5)); PRL 82(26) journal pagination was not inspected \
    locally. Independent non-author 6-point statement-and-definition check by agent \
    up-rev-12180-r3 (not human review; primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Explicit five-vector two-qutrit (3 × 3) Tiles UPB tilesUPBVec in ℂ³ ⊗ ℂ³ with \
    exposed unit product factors tilesLeft / tilesRight (tilesUPBVec_eq_prodState, matching \
    Eq. (3)). Proves orthonormality (inner_tilesUPBVec), unextendibility over all nonzero \
    product vectors u ⊗ v (tilesUPB_unextendible), an explicit quantitative < 6560 / 6561 \
    separable overlap bound for the rank-4 complementary projector tilesUPBProj \
    (tilesUPBProj_prodState_lt, tilesUPBProj_separable_le), and that the normalized uniform \
    complementary state tilesUPBState = (1/4) • tilesUPBProj (Eq. (5)) is a valid density \
    matrix (isDensityMatrix_tilesUPBState), positive under partial transpose \
    (isPPT_tilesUPBState), and non-separable (not_isSeparable_tilesUPBState). Proves the \
    PPT-entangled property (IsPPT ∧ ¬ IsSeparable); does not separately formalize LOCC \
    undistillability (Horodecki–Horodecki–Horodecki 1998, cited in Theorem 1's proof), Theorem 2 \
    on local POVM indistinguishability, or the Pyramid and Shifts UPBs."
