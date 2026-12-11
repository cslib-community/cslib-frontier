/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
import CslibFrontier.Computability.Complexity.ProofSystem.Resolution

/-!
# Collected results: feasible interpolation, weak automatability, and Resolution
-/

register_result "bonet-pitassi-raz-weak-automatability-interpolation" where
  title := "Bonet–Pitassi–Raz / Pudlák / Atserias–Bonet: weakly automatable proof systems \
    closed under restrictions have polynomial-time and feasible interpolation"
  topic := "proof complexity"
  sources := [
    { paper := BonetPitassiRaz2000, theorem := "Theorem 1.1",
      locator := "Author copy siam3.pdf (SHA-256 5a8a5c3f; SIAM J. Comput. 29(6) pagination), \
        Section 1.1, p. 1941 (PDF p. 3)" },
    { paper := Pudlak2003,
      theorem := "Section 3, Lemmas 1–2 and Corollary 2 (weak automatizability via polynomial \
        separability of the canonical NP-pair)",
      locator := "ECCC TR01-044 (SHA-256 39ce5e16), §3 PDF p. 6" },
    { paper := AtseriasBonet2004,
      theorem := "Section 1 (definition of weak automatizability) and Section 4 (canonical \
        NP-pair equivalence and restriction-based interpolation in proof of Theorem 3)",
      locator := "ECCC TR02-010 (2002-01-21, SHA-256 2b068226), §1 printed p. 1 (PDF p. 2), \
        §4 printed p. 6 (PDF p. 7) & pp. 8–9 (PDF pp. 9–10)" }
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
    S.IsWeaklyAutomatable and S.ClosedUnderRestrictions (polynomial-size closure of S-refutations \
    under arbitrary partial assignments ρ : ℕ → Option Bool), proves S.HasPolyTimeInterpolation \
    and S.HasFeasibleInterpolation over SplitCNFInstance with De Morgan Boolean circuit \
    interpolants (CNF.IsInterpolant: true on left-satisfiable shared assignments, false on \
    right-satisfiable shared assignments), compiled uniformly via \
    CircuitValue.exists_uniformCircuitFamily. Bonet–Pitassi–Raz Theorem 1.1 states the \
    automatizable case; weak automatizability extends it via Pudlák (2003) and Atserias–Bonet \
    (2004)."
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against BonetPitassiRaz2000 \
    (https://www.cs.upc.edu/~bonet/revistas/siam3.pdf, 29 pp., SHA-256 5a8a5c3f, §1.1 Thm. 1.1 \
    p. 1941 / PDF p. 3), Pudlak2003 ECCC TR01-044 \
    (https://eccc.weizmann.ac.il/report/2001/044/download/, 12 pp., SHA-256 39ce5e16, §3 Lemmas \
    1–2 & Corollary 2 PDF p. 6), and AtseriasBonet2004 ECCC TR02-010 \
    (https://eccc.weizmann.ac.il/report/2002/010/download/, 16 pp., SHA-256 2b068226, §1 printed \
    p. 1 / PDF p. 2, §4 printed p. 6 / PDF p. 7 and proof of Theorem 3 printed pp. 8–9 / PDF \
    pp. 9–10). Checked both primary theorems, all three corollaries, SplitCNFInstance, \
    SharedBounded, HasFeasibleInterpolation, HasPolyTimeInterpolation, ClosedUnderRestrictions, \
    and IsWeaklyAutomatable; journal pagination of Pudlak2003 (TCS) and AtseriasBonet2004 (IC) \
    not inspected."

register_result "krajicek-pudlak-resolution-feasible-interpolation" where
  title := "Krajíček / Pudlák: canonical Cook–Reckhow Resolution has polynomial-time and \
    feasible interpolation"
  topic := "proof complexity"
  sources := [
    { paper := Pudlak1997,
      theorem := "Section 3, Theorem 1 (feasible interpolation for Resolution)",
      locator := "Author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2), \
        Sec. 3 Thm. 1 (pp. 5–6)" }
  ]
  theorems := [
    Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation,
    Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation
  ]
  scope := "Unconditional for the canonical Cook–Reckhow resolution refutation system \
    Cslib.Logic.PL.Resolution.proofSystem over encCNF. Resolution refutations are encoded as \
    explicit rule-tagged ProofCert certificates (proved equivalent to CNF.IsProof via \
    isProof_of_checkCert and exists_checkCert_of_isProof). Extracts polynomial-size De Morgan \
    interpolant circuits uniformly in polynomial time via CNF.interpolantCode. Paywalled \
    historical credit Krajicek1997 (JSL 62(2):457–486) was not inspected locally."
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against Pudlak1997 (https://users.math.cas.cz/~pudlak/interpol.ps, \
    11.6.96, SHA-256 0e2217b2, Sec. 3 Theorem 1 pp. 5–6). Checked \
    proofSystem_hasPolyTimeInterpolation, proofSystem_hasFeasibleInterpolation, and \
    Resolution.proofSystem; paywalled JSL 1997 pagination of Pudlak1997 and Krajicek1997 \
    (JSL 62(2):457–486) were not inspected (Krajicek1997 retained as historical credit in \
    scope)."
