/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.Examples

/-! # Unconditional `MAX ∈ FCLOG` and `MAX ∈ CLOG` -/

register_result "continuous-time-max-fclog" where
  title := "Unconditional MAX ∈ FCLOG and MAX ∈ CLOG via simplex replicator dynamics"
  topic := "continuous-time complexity"
  sources := [
    { paper := BenHurSiegelmannFishman2002, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.ContinuousTime.maxIndex_mem_FCLOG,
    Cslib.Complexity.ContinuousTime.maxZeroLang_mem_CLOG,
    Cslib.Complexity.ContinuousTime.boundedMaxIndex_mem_FCLOG,
    Cslib.Complexity.ContinuousTime.boundedMaxZeroLang_mem_CLOG
  ]
  review := .recorded
  scope := "Covers all arbitrary-bit-width positive integer MaxInstance lists (length m ≥ 2 \
    with a unique maximum entry) encoded by encMaxInstance := encIntList, and all bounded-entry \
    BoundedMaxInstance B (B ≥ 2) encoded by encBoundedMaxInstance B. Uses gap-preserving \
    parameter rescaling into {2, 3} for arbitrary-bit-width instances so parameter, speed, and \
    spectral bounds stay ≤ 3 with unit gap and τ_ref = 1, and discharges all five \
    nc1Discipline circuit-compilation obligations unconditionally via LogspaceUniformAC 0 and \
    LogspaceUniformTC 0 embeddings into LogspaceUniformNC 1 and LogspaceUniformNCAll."
