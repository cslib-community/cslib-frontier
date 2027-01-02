/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.SoundnessBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Forge
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.ForgeBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Separation

/-!
# Salted Random-Oracle Designated-Confirmer Signatures in `AI-ROM` and `BF-ROM`

Umbrella module for salted random-oracle Chaum / Camenisch-Michels-style designated-confirmer
signatures over a finite field `F` and pairing-equipped `F`-vector spaces `(G0, G1, Gt)`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Defs`: scheme definitions, domain-separated
  salted RO, confirmation / disavowal / conversion correctness, unique bad-challenge lemmas, and
  exact special honest-verifier zero-knowledge.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games`: soundness games, adaptive
  `q`-signing-query malicious-confirmer `EUF-CMA` game, trapdoor-free co-CDH target game, and
  query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs`: real-vs-random and
  left-vs-right invisibility / opacity games, trapdoor-free DDH target games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Soundness` & `SoundnessBounds`:
  unconditional `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` confirmation and disavowal soundness,
  pure-ROM (`S = 0`) bounds, sharp `Negligible` lifts, and negative / non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Forge` & `ForgeBounds`: unconditional
  `T = 0` and conditional `(P, T)`-`BF-ROM` / `(S, T)`-`AI-ROM` / pure-ROM / asymptotic `Negligible`
  malicious-confirmer unforgeability reduction steps (per `#25914`), plus negative / non-vacuity
  witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDDH`, `InvisZeroQuery`, &
  `InvisBounds`: unconditional `T = 0` and conditional `(P, T)`-`BF-ROM` / `(S, T)`-`AI-ROM` /
  pure-ROM / asymptotic `Negligible` real-vs-random and left-vs-right invisibility reduction steps
  (per `#25914`), plus negative / non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Separation`: zero-RO-query preprocessing
  breaks without salt (`Salt = Unit`) and concrete 3-way `ZMod 17` salted-vs-unsalted separation.
-/
