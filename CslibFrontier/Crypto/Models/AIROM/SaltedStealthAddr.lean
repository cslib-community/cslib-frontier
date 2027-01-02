/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Unlink
public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.UnlinkAIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Spend
public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Separation

/-!
# Salted Random-Oracle Dual-Key Stealth Addresses in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs`: salted dual-key stealth address
  algorithms (`P = B + H(a, r * V) * g` with view key `(v, V = v * g)` and spend key
  `(b, B = b * g)`), exact recipient scanning and spend-key derivation correctness
  (`B + H(a, r * V) * g = (b + H(a, v * R)) * g`), unlinkability and faithful spend-key
  unforgeability experiments and `AI-ROM` games (giving the view-key holder the full announcement
  `(R, P)`), the discrete-log experiment `saltedStealthDLogExp` and target games
  `saltedStealthCDHGame`, `saltedStealthDDHRandGame`, and `saltedStealthDLogGame`, the `+1`-query
  reduction `spendToDLogOnline` / `spendToDLogAdversary`, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Unlink`: concrete `(P, T)`-`BF-ROM`
  recipient unlinkability bounds reducing to `saltedStealthCDHGame` and unconditional random-DH
  indistinguishability for `DDH`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.UnlinkAIROM`: concrete `(S, T)`-`AI-ROM`,
  junk-free `S = 0` pure-ROM, and sharp `Filter.Eventually` `Negligible` unlinkability lifts.
* `CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Spend`: tight `+1`-query reduction from
  faithful spend-key unforgeability against view-key holders to the discrete-log game
  `saltedStealthDLogGame` (with `BF-ROM`, `AI-ROM`, and `Negligible` lifts) plus `S = 0, T = 0`
  unbounded winning witnesses showing spend-key unforgeability is purely computational.
* `CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Separation`: zero-RO-query preprocessing
  attack against unsalted (`Salt = Unit`) unlinkability (`S >= |G|`) and concrete separation
  witness against `Salt = BitString 16` at `ZMod 3`.
-/
