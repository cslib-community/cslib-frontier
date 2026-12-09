/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
import CslibFrontier.Computability.Complexity.ProofSystem.Resolution

/-!
# Collected results: feasible interpolation, weak automatability, and Resolution
-/

register_result "bonet-pitassi-raz-weak-automatability-interpolation" where
  title := "Bonet–Pitassi–Raz / Pudlák / Atserias–Bonet: weakly automatable proof systems \
    closed under polynomial-time restriction have polynomial-time and feasible interpolation"
  topic := "proof complexity"
  sources := [
    { paper := BonetPitassiRaz2000, theorem := "Theorem 1.1",
      locator := "SIAM J. Comput. 29(6), Section 1.1, p. 1941" },
    { paper := Pudlak2003, theorem := unverified, locator := unverified },
    { paper := AtseriasBonet2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation,
    Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasFeasibleInterpolation
  ]
  corollaries := [
    Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.hasFeasibleInterpolation,
    Cslib.Complexity.ProofSystem.HasFeasibleInterpolation.of_simulates,
    Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.of_pSimulates
  ]
  scope := "For every Cook–Reckhow refutation system S : ProofSystem encCNF UNSAT satisfying \
    S.IsWeaklyAutomatable and S.HasPolyTimeRestriction (polynomial-time closure of S-refutations \
    under partial literal assignments Clause ℕ), proves S.HasPolyTimeInterpolation and \
    S.HasFeasibleInterpolation over SplitCNFInstance with De Morgan Boolean circuit interpolants \
    (CNF.IsInterpolant: true on left-satisfiable shared assignments, false on right-satisfiable \
    shared assignments), compiled uniformly via Ladner's tableau construction. Bonet–Pitassi–Raz \
    Theorem 1.1 states the automatizable case; weak automatizability extends it via Pudlák (2003) \
    and Atserias–Bonet (2004)."
  review := .recorded
  reviewNote := "BonetPitassiRaz2000 Theorem 1.1 (SIAM J. Comput. 29(6), Section 1.1, p. 1941) was \
    verified firsthand in the R2 review \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7497675754; primary \
    PDFs for Pudlak2003 and AtseriasBonet2004 were not inspected locally, so their theorem/page \
    locators remain unverified before raising review status."

register_result "krajicek-pudlak-resolution-feasible-interpolation" where
  title := "Krajíček / Pudlák: canonical Cook–Reckhow Resolution has polynomial-time \
    interpolation, feasible interpolation, and polynomial-time restriction closure"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997, theorem := unverified, locator := unverified },
    { paper := Pudlak1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation,
    Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation,
    Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeRestriction
  ]
  scope := "Unconditional for the canonical Cook–Reckhow resolution refutation system \
    Cslib.Logic.PL.Resolution.proofSystem over encCNF. Resolution refutations are encoded as \
    explicit rule-tagged ProofCert certificates (proved equivalent to Resolution.IsProof via \
    isProof_of_checkCert and exists_checkCert_of_isProof). Extracts polynomial-size De Morgan \
    interpolant circuits uniformly in polynomial time and proves polynomial-time restriction \
    closure under arbitrary partial literal assignments."
  review := .recorded
  reviewNote := "Primary PDFs for Krajicek1997 and Pudlak1997 were not inspected locally; exact \
    theorem/page locators remain to be verified before raising review status. Six-point statement \
    check in https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."
