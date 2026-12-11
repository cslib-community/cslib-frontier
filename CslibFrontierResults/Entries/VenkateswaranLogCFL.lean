/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1

/-! # Balanced tree contraction and Venkateswaran's SAC¹ characterization of LogCFL -/

register_result "logcfl-in-ac1-and-logspace-uniform-nc2" where
  title := "LogCFL is contained in AC¹, logspace-uniform NC², and strictly inside PolyL and PSPACE"
  topic := "structural complexity"
  sources := [
    { paper := Venkateswaran1991, theorem := unverified, locator := unverified },
    { paper := Ruzzo1980, theorem := unverified, locator := unverified },
    { paper := Sudborough1978, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.LogCFL_subset_AC_one,
    Cslib.Circuits.Boolean.LogCFL_subset_LUniformNC_two,
    Cslib.Circuits.Boolean.LogCFL_subset_P_inter_PolyL,
    Cslib.Circuits.Boolean.LogCFL_ssubset_PolyL,
    Cslib.Circuits.Boolean.LogCFL_ssubset_DSPACE_id,
    Cslib.Circuits.Boolean.LogCFL_ssubset_PSPACE
  ]
  review := .recorded
  scope := "LogCFL encBits is defined via Sudborough's AuxPDA(O(log n), poly) machine \
    characterization; equivalence with logspace reducibility to context-free grammars is outside \
    the scope of this formalization. Balanced tree contraction compiles every language in \
    LogCFL encBits into L-uniform polynomial-size O(log n)-depth semi-unbounded/unbounded \
    fan-in circuits (LogspaceUniformAC 1), deriving both non-uniform AC 1 (via \
    LogspaceUniformDepthClass.subset_depthClass) and L-uniform NC 2 (LogspaceUniformNC 2, via \
    logspaceUniformAC_subset_NC_succ 1), yielding LogCFL ⊆ P ∩ PolyL and strict inclusions \
    LogCFL ⊂ PolyL, LogCFL ⊂ DSPACE(n), and LogCFL ⊂ PSPACE."

register_result "venkateswaran-logcfl-eq-logspace-uniform-sac1" where
  title := "Venkateswaran's theorem: LogCFL equals logspace-uniform SAC¹"
  topic := "circuit complexity"
  sources := [
    { paper := Venkateswaran1991, theorem := unverified, locator := unverified },
    { paper := Sudborough1978, theorem := unverified, locator := unverified },
    { paper := Vollmer1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.LogCFL_eq_LogspaceUniformSAC_one,
    Cslib.Circuits.Boolean.NL_subset_LogspaceUniformSAC_one,
    Cslib.Circuits.Boolean.LogspaceUniformSAC_subset_LogspaceUniformAC
  ]
  review := .recorded
  scope := "Exact circuit characterization LogCFL encBits = LogspaceUniformSAC 1, together with \
    NL encBits ⊆ LogspaceUniformSAC 1 and LogspaceUniformSAC i ⊆ LogspaceUniformAC i for every \
    i. LogCFL encBits uses the library's AuxPDA(O(log n), poly) definition and \
    LogspaceUniformSAC i uses L-uniform (Circuit.IsLogspaceUniform Unbounded.encOp) \
    O((⌊log₂ n⌋ + 1)^i)-depth circuits over Unbounded.signature satisfying \
    Circuit.IsSemiUnboundedNNF, which enforces both fan-in at most 2 on AND gates and leaf-only \
    NOT gates."
