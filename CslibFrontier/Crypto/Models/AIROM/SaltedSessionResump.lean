/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketBridge
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketSecrecy
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpMid
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpPresample
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpSlice
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpHybrid
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpSecurity
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Separation

/-!
# Salted Random-Oracle TLS 1.3-Style PSK / Session Resumption Ticket Encryption

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs`: domain-separated salted session
  resumption oracle (`ResumpDomain`), stateless ticket sealing/opening (`sealTicket`, `openTicket`),
  resumption key derivation (`deriveResumpKey`, `serverResume`), exact decryption/resumption
  correctness, tidiness/injectivity, cross-session resumption `IND$` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs`: adaptive ticket `INT-CTXT`,
  `IND-CCA`, and `IND$-CPA` experiments and games with `(q + 1) * (T + 2)` query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketSecrecy`: `BF-ROM`, pure-ROM,
  zero-advice `AI-ROM`, `(S, T)`-`AI-ROM`, and asymptotic `Negligible` bounds for ticket
  `INT-CTXT`, `IND-CCA`, and `IND$-CPA`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpSecurity`: end-to-end `(P, T)`-
  `BF-ROM`, junk-free pure-ROM (`P = 0`) and zero-advice `AI-ROM` (`S = 0`), exponential,
  linearized, balanced square-root `(S, T)`-`AI-ROM`, and asymptotic `Negligible` bounds for
  cross-session resumption key `IND$`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attacks on ticket `IND$-CPA` and cross-session resumption `IND$`,
  salted-vs-unsalted separation witnesses (`>= 1 / 2` vs `< 1 / 4`), and closed `T = 1`
  non-vacuity witnesses.
-/
