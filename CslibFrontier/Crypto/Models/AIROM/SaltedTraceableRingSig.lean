/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Algebra
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Anon
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Exculp
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Forge
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Separation
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.TagLink

/-!
# Salted Random-Oracle Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the public API for salted random-oracle Fujisaki-Suzuki (PKC 2007)
traceable ring signatures over an additive `ZMod q`-module `(G, g)` with ring size `n < q`.
Internal proof scaffolding under `SaltedTraceableRingSig/Internal/` is intentionally hidden.

* `Defs`: core records (`SaltedTRSTag`, `SaltedTRSSig`, `SaltedTRSTraceResult`,
  `SaltedTRSSignCoins`, `SaltedTRSSimCoins`), domain-separated salted random-oracle domain
  `SaltedTRSDomain`, pure signing/verification/tracing (`saltedTrsSign`, `saltedTrsVerify`,
  `saltedTrsTrace`), and oracle computations (`saltedTrsSignRand`, `saltedTrsVerifyComp`).
* `Algebra`: exact verification correctness (`saltedTrsVerify_sign`), exact tracing correctness
  (`saltedTrsTrace_sign_sign_{same_msg,diff_msg,diff_signer,diff_signer_same_msg}`), binding,
  2-special soundness (`saltedTrs_specialSoundness`), pigeonhole, and the special-HVZK coin
  bijection (`saltedTrsSimSignEquiv`).
* `Games`: the four single-stage oracle experiments and `(S, T)`-`AI-ROM` games
  (`saltedTrsTagLink*`, `saltedTrsForge*`, `saltedTrsExculp*`, `saltedTrsAnon*`), exact
  query-count bounds, and the search presampling budget (`trsSearchBudget`).
* `Reductions`: transparently exposed (`@[expose]`) shared two-channel oracle, forking DLog, and
  DDH distinguisher game components used by `Forge`, `Exculp`, `Anon`, and `Internal/*`.
* `TagLink`: unconditional `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` tag-linkability bounds,
  junk-free `S = 0` pure-ROM corollary, asymptotic `Negligible` theorem, and uniform-RO
  probabilistic tracing correctness bounds.
* `Forge`: trapdoor-free forking DLog game (`saltedTrsForgeDLogGame`), unconditional zero-query
  bound (`bfrom_saltedTrsForge_zero_le`), and concrete/asymptotic adaptive `EUF-CMA` reduction
  steps (intermediate reduction steps; standalone computational DLog security tracked in #25914).
* `Exculp`: trapdoor-free forking DLog game (`saltedTrsExculpDLogGame`) and concrete/asymptotic
  adaptive exculpability (framing resistance) reduction steps (#25914).
* `Anon`: trapdoor-free DDH game (`saltedTrsAnonDDHGame`) and concrete/asymptotic adaptive
  distinct-issue signer-anonymity reduction steps (asymptotic lift via
  `Cslib.Crypto.AIROM.negligible_of_airom_poly`, #25914).
* `Separation`: zero-RO-query unsalted (`Salt = Unit`) preprocessing forger, concrete 2-member
  ring separation (`salted_vs_unsalted_trs_separation`, `n = 2, q = 11, T = 0`), and closed
  `private example` non-vacuity and winning/distinguishing witnesses for every public game and
  experiment.
-/
