/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.TwoDim
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Verifiable
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.VerifiableSecurity

/-!
# ReInsPIRe Partitioned-DB, Two-Dimensional, and Verifiable Single-Server cPIR

Hub module re-exporting:
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core` (asymmetric `(q_a, q_b)`
  modulus switching, shared-KSK multi-table `t = 1` correctness, and fixed-width wire codecs).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security` (`PartitionedCPIR`
  instantiation and 1-round Palette / 2-round adaptive Palette² computational privacy).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.TwoDim` (two-dimensional ReInsPIRe
  with RGSW CMux-tree and monomial folding).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Verifiable` (linear queries and
  linear-MAC verifiable vReinsPIRe: completeness and statistical soundness).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.VerifiableSecurity` (vReinsPIRe
  single-query masked-query statistical soundness and ideal client privacy).
-/
