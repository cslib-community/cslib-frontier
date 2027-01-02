/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation -- shake: keep
import CslibFrontier.Computability.Complexity.ProofSystem.Resolution

/-!
# Collected results: feasible interpolation, weak automatability, and Resolution
-/

register_result "bonet-pitassi-raz-weak-automatability-interpolation" where
  title := "Bonet-Pitassi-Raz / Pudlák / Atserias-Bonet: weakly automatable proof systems \
    closed under restrictions have polynomial-time and feasible interpolation"
  topic := "proof complexity"
  sources := [
    { paper := BonetPitassiRaz2000, theorem := "Theorem 1.1",
      locator := "Author copy siam3.pdf (SHA-256 5a8a5c3f; SIAM J. Comput. 29(6) pagination), \
        Section 1.1, p. 1941 (PDF p. 3)" },
    { paper := Pudlak2003,
      theorem := "Section 3, Lemmas 1-2 and Corollary 2 (weak automatizability via polynomial \
        separability of the canonical NP-pair)",
      locator := "Author manuscript nppairs.ps (SHA-256 5f2e88e7), §3 pp. 6-7" },
    { paper := AtseriasBonet2004,
      theorem := "Section 2 Definitions 4 & 7, Section 3 Theorem 1 (weak automatizability \
        characterization) and Theorem 3 (projection-closed weakly automatable systems have \
        feasible interpolation)",
      locator := "Author manuscript infocomp.pdf (SHA-256 577f8c19), §2 pp. 5-6, §3 pp. 6-8" }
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
  scope := "For every Cook-Reckhow refutation system S : ProofSystem encCNF UNSAT satisfying \
    S.IsWeaklyAutomatable and S.ClosedUnderRestrictions (polynomial-size closure of S-refutations \
    under arbitrary partial assignments ρ : ℕ → Option Bool), proves S.HasPolyTimeInterpolation \
    and S.HasFeasibleInterpolation over arbitrary clause-partitioned CNF formulas \
    PartitionedCNF (arbitrary binary variable indices and arbitrary clause interleaving, with \
    |encPartitionedCNF P| ≤ 5 * |encCNF P.toCNF| and gate count bounded by a polynomial in \
    |encCNF P.toCNF| + |π|). Interpolants are De Morgan Boolean circuits over the deduplicated \
    occurring shared variables P.sharedVars (PartitionedCNF.IsInterpolant: true on \
    P.left-satisfying assignments, false on P.right-satisfying assignments), compiled uniformly \
    via CircuitValue.exists_uniformCircuitFamily. Bonet-Pitassi-Raz Theorem 1.1 states the \
    automatizable case; weak automatizability extends it via Pudlák (2003) and Atserias-Bonet \
    (2004)."
  review := .recorded
  reviewNote := "Reset to .recorded after generalizing HasFeasibleInterpolation and \
    HasPolyTimeInterpolation from SplitCNFInstance (unary shared bound and fixed splitVarToNat / \
    left ++ right layout) to arbitrary PartitionedCNF formulas measured in |encCNF P.toCNF| + |π|; \
    awaiting independent source re-review."

register_result "krajicek-pudlak-resolution-feasible-interpolation" where
  title := "Krajíček / Pudlák: canonical Cook-Reckhow Resolution has polynomial-time and \
    feasible interpolation"
  topic := "proof complexity"
  sources := [
    { paper := Pudlak1997,
      theorem := "Section 3, Theorem 1 (feasible interpolation for Resolution)",
      locator := "Author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2), \
        Sec. 3 Thm. 1 (pp. 5-6)" }
  ]
  theorems := [
    Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation,
    Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation
  ]
  corollaries := [
    Cslib.Logic.PL.Resolution.exists_proof_of_refutableInSize,
    Cslib.Logic.PL.Resolution.exists_refutableInSize_of_proofSystem,
    Cslib.Logic.PL.Resolution.proofSystem_closedUnderRestrictions,
    Cslib.Logic.PL.Resolution.ofCode_certInterpolantCode
  ]
  scope := "Unconditional for the canonical Cook-Reckhow resolution refutation system \
    Cslib.Logic.PL.Resolution.proofSystem over encCNF. Resolution refutations are encoded as \
    explicit rule-tagged deduplicated ProofCert certificates with binary (encNat) premise indices \
    and List.eraseDups deduplication at every resolution step, proved polynomially bit-size \
    equivalent to canonical set-clause CNF.RefutableInSize via exists_proof_of_refutableInSize \
    (O(s * (|encCNF φ| + log s)) bit-length compilation from s-line CNF.IsProof refutations) and \
    exists_refutableInSize_of_proofSystem. Extracts polynomial-size De Morgan interpolant circuits \
    over P.sharedVars directly from deduplicated ProofCert lines in polynomial time (4 gates per \
    line, independent of variable indices) for arbitrary clause-partitioned CNF formulas \
    PartitionedCNF. Paywalled historical credit Krajicek1997 (JSL 62(2):457-486) was not \
    inspected locally."
  review := .recorded
  reviewNote := "Reset to .recorded after generalizing HasFeasibleInterpolation and \
    HasPolyTimeInterpolation to arbitrary PartitionedCNF formulas measured in |encCNF P.toCNF| + \
    |π| and exposing certInterpolantCode / ofCode_certInterpolantCode; awaiting independent \
    source re-review."
