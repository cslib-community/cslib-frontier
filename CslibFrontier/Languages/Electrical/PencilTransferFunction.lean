/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorTransferFunction
public import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Foundations.Analysis.ODE.Feedback

/-!
# The transfer function of a circuit from its modified nodal equations

The checked realization of a circuit (`Cslib.Electrical.Netlist.sparseRealization`) is built
from a structured index-one decoupling of the modified nodal equations `E ż = F z + G u + b`,
which is untrusted data. Its transfer function from the input ports to the probes is
nevertheless that of the equations themselves: `H (s E - F)⁻¹ G`, with the probe rows `H`,
wherever the pencil `s E - F` is invertible
(`Cslib.Electrical.Netlist.sparseRealization_transferFunction_eq`, from
`DescriptorSystem.IndexOneDecoupling.transferFunction_realization`).

For an accepted certificate of the text pipeline (`Cslib.Electrical.Text.NetlistCert`), the
Lyapunov certificate makes the reduced state matrix Hurwitz, so the pencil is invertible on the
closed right half-plane (`DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff`). There the
transfer function is `H (s E - F)⁻¹ G` (`Cslib.Electrical.Text.NetlistCert.transferFunction_eq`),
and two accepted certificates for the same circuit give the same transfer function
(`Cslib.Electrical.Text.NetlistCert.transferFunction_eq_of_check`), even if their decouplings
and state dimensions differ.

## Main results

* `Cslib.Electrical.Netlist.sparseRealization_transferFunction_eq`
* `Cslib.Electrical.Text.NetlistCert.transferFunction_eq`
* `Cslib.Electrical.Text.NetlistCert.transferFunction_eq_of_check`
-/

public section

open Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

variable {c : Netlist}

/-- **The checked realization has the transfer function of the modified nodal equations.** For
an accepted structured decoupling `d` with accepted input data `e`, at every `s` where the pencil
`s E - F` of `c.mna` is invertible, the transfer function of `c.sparseRealization d e probes` is
`H (s E - F)⁻¹ G`, with the probe rows `H` and the input matrix `G`. -/
theorem Netlist.sparseRealization_transferFunction_eq {d : SparseDecouplingCert}
    {e : SparseRealizationCert} (hd : d.check c.size c.eSparse c.fSparse = true)
    (he : e.check d c.size c.eSparse c.fSparse c.gSparse = true) (probes : List Probe) {s : ℂ}
    (hs : IsUnit (c.mna.pencil s)) :
    (c.sparseRealization d e probes).transferFunction s =
      (realOfRows probes.length c.size (c.probeRows probes)).map (algebraMap ℝ ℂ) *
        (c.mna.pencil s)⁻¹ * c.mna.G.map (algebraMap ℝ ℂ) := by
  rw [← (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
    hd).transferFunction_realization _ hs, ← realOfSparse_sparseOfRows,
    SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
      Netlist.mna_G_eq hd he]
  rfl

namespace Text.NetlistCert

/-- **The transfer function of an accepted certificate on the closed right half-plane.** If
`cert` is accepted for `c`, then at every `s` with `0 ≤ re s` the pencil `s E - F` of `c.mna` is
invertible and the checked realization has the transfer function `H (s E - F)⁻¹ G`. -/
theorem transferFunction_eq {cert : NetlistCert} (h : cert.check c = true) (probes : List Probe)
    {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (c.mna.pencil s) ∧
      (c.sparseRealization cert.dec cert.real probes).transferFunction s =
        (realOfRows probes.length c.size (c.probeRows probes)).map (algebraMap ℝ ℂ) *
          (c.mna.pencil s)⁻¹ * c.mna.G.map (algebraMap ℝ ℂ) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hd⟩, he⟩, -⟩, hl⟩ := h
  have hu : IsUnit (c.mna.pencil s) := by
    refine (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
      hd).isUnit_pencil_iff.2 ?_
    rw [SparseDecouplingCert.A_toDecoupling]
    exact LTISystem.isUnit_smul_one_sub_map_of_isHurwitz
      (isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check hl)) hs
  exact ⟨hu, Netlist.sparseRealization_transferFunction_eq hd he probes hu⟩

/-- **The transfer function does not depend on the certificate.** Two accepted certificates for
the same circuit give checked realizations with the same transfer function at every `s` with
`0 ≤ re s`, although their decouplings, and even their numbers of states, may differ. -/
theorem transferFunction_eq_of_check {cert cert' : NetlistCert} (h : cert.check c = true)
    (h' : cert'.check c = true) (probes : List Probe) {s : ℂ} (hs : 0 ≤ s.re) :
    (c.sparseRealization cert.dec cert.real probes).transferFunction s =
      (c.sparseRealization cert'.dec cert'.real probes).transferFunction s :=
  (transferFunction_eq h probes hs).2.trans (transferFunction_eq h' probes hs).2.symm

end Text.NetlistCert

end Cslib.Electrical
