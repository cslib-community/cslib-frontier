/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunctionDegree

/-!
# Index-one linear circuits: transfer-function degree at most the number of capacitors and inductors

For a well-formed linear netlist whose modified nodal equations `E ż = F z + G u + b`
(`Cslib.Electrical.Netlist.mna`) have an accepted index-one decoupling `d`, every entry of the
transfer function of the checked realization `Netlist.realization c d probes`, from any input port
to any probe, is a real-rational function `P(s) / Q(s)` whose degree `max (deg P) (deg Q)` is at
most the number of capacitors and inductors (`Netlist.exists_transferFunction_eq_div`). `Q` is
the characteristic polynomial of the reduced state matrix, so its roots are the eigenvalues of
`A`. The degree of the reduced fraction (the McMillan degree of the entry) is at most that of any
representation, so it obeys the same bound. The bound is for one entry and can be far from
attained: cancellation can lower an entry's degree (a probe from ground to ground has the zero
transfer function), and `Q` is not reduced, so it can vanish where the entry does not.

Only index-one circuits are covered: the hypothesis is an accepted `DecouplingCert`, the
checked certificate of an index-one decoupling of `E ż = F z + G u + b`.

The proof has two steps.

* The state dimension `d.k` of every accepted decoupling is `rank E` (`Netlist.k_eq_rank`, from
  `DescriptorSystem.IndexOneDecoupling.card_eq_rank`), so it does not depend on the certificate.
* A row of `E` vanishes unless it is the element equation of a capacitor or an inductor, so
  `rank E ≤ #C + #L` (`Netlist.rank_E_le_reactiveCount`).

The degree bound for a system with `d.k` states is `LTISystem.transferFunction_eq_div`.

`d.k = rank E` is the sharp count, and it can be smaller than `#C + #L`: two capacitors in parallel
give one state (the tests check this). For RLC networks the classical count is the number of
reactive elements less the number of independent capacitor-only loops and inductor-only cut-sets
([Bryant1959], §2.7, eq. (21), p. 179). [DesoerKuh1969], Ch. 14, §3, pp. 602–603, bounds the
number of natural frequencies by the number of energy-storing elements. That is a bound on natural
frequencies, not on the degree of one transfer entry. The identification of `rank E` with Bryant's
graph-theoretic count is not proved here. The theorem here also covers circuits with controlled
sources, whose `E` has the same capacitor and inductor stamps; Bryant's formula is stated for RLC
networks.

## Main definitions

* `Cslib.Electrical.Element.isReactive`: capacitors and inductors.
* `Cslib.Electrical.Netlist.reactiveCount`: the number of capacitor and inductor branches.

## Main results

* `Cslib.Electrical.Netlist.k_eq_rank`: an accepted decoupling has `rank E` states.
* `Cslib.Electrical.Netlist.rank_E_le_reactiveCount`: `rank E ≤ #C + #L`.
* `Cslib.Electrical.Netlist.exists_transferFunction_eq_div_of_check`: each transfer-function entry
  is `P / Q` with `deg P ≤ d.k` and `Q` the characteristic polynomial, of degree `d.k`.
* `Cslib.Electrical.Netlist.exists_transferFunction_eq_div`: the degree is at most `#C + #L`.

## References

* [Bryant1959], §2.7, eq. (21), p. 179.
* [DesoerKuh1969], Ch. 14, §3, pp. 602–603.
-/

public section

open Matrix Polynomial Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- Whether an element stores energy: a capacitor or an inductor. -/
@[expose] def Element.isReactive : Element → Bool
  | .capacitor _ | .inductor _ => true
  | _ => false

namespace Netlist

variable (c : Netlist)

/-- The number of capacitor and inductor branches of a netlist. -/
@[expose] def reactiveCount : ℕ := c.branches.countP (·.elem.isReactive)

variable {c}

/-- A row of `E` that is not the equation of a capacitor or an inductor vanishes. -/
private theorem eEntry_eq_zero {r : ℕ} (hr : r < c.nodes ∨
    (c.branch (r - c.nodes)).elem.isReactive = false) (j : ℕ) : c.eEntry r j = 0 := by
  unfold eEntry
  split_ifs with h
  · rfl
  · have hr' := hr.resolve_left h
    cases hb : (c.branch (r - c.nodes)).elem <;> simp_all [Element.isReactive, Element.stamp]

/-- **`rank E` is at most the number of capacitors and inductors.** -/
theorem rank_E_le_reactiveCount : c.mna.E.rank ≤ c.reactiveCount := by
  let s : Finset (Fin c.size) := ({b : Fin c.branches.length |
    (c.branches.get b).elem.isReactive} : Finset _).map (Fin.natAddEmb c.nodes)
  refine (rank_le_card_of_support_subset _ s fun r hr => ?_).trans ?_
  · by_contra hs
    refine hr (funext fun j => ?_)
    rw [row_apply, E_apply, eEntry_eq_zero _ j, Rat.cast_zero, Pi.zero_apply]
    by_cases h : (r : ℕ) < c.nodes
    · exact .inl h
    refine .inr (Bool.eq_false_iff.2 fun hb => hs ?_)
    have hlt : (r : ℕ) - c.nodes < c.branches.length := by
      have := r.is_lt; change (r : ℕ) < c.nodes + c.branches.length at this; omega
    refine Finset.mem_map.2 ⟨⟨_, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Fin.ext (by simp only [Fin.natAddEmb_apply, Fin.val_natAdd]; omega)⟩
    rwa [← branch_eq]
  · rw [Finset.card_map]
    exact (List.Vector.countP_toList (fun br : Branch => br.elem.isReactive)
      ⟨c.branches, rfl⟩).ge

/-- **An accepted decoupling has `rank E` states**, whichever certificate is used. -/
theorem k_eq_rank {d : DecouplingCert} (hd : d.check c.size c.eRows c.fRows = true) :
    d.k = c.mna.E.rank := by
  have := (DecouplingCert.toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList)
    hd).card_eq_rank
  rwa [Fintype.card_fin] at this

/-- **The transfer function has degree at most the number of states.** For an accepted
index-one decoupling `d` of a netlist's modified nodal equations, each entry of the transfer
function of the checked realization, from input port `q` to probe `o`, is `P(s) / Q(s)` off the
roots of `Q`, where `Q` is the characteristic polynomial of the reduced state matrix (degree
`d.k = rank E`) and `deg P ≤ d.k`. -/
theorem exists_transferFunction_eq_div_of_check {d : DecouplingCert}
    (hd : d.check c.size c.eRows c.fRows = true) (probes : List Probe) (o : Fin probes.length)
    (q : Fin c.inputs) :
    ∃ P Q : ℝ[X], Q = (c.realization d probes).A.charpoly ∧ P.natDegree ≤ c.mna.E.rank ∧
      Q.natDegree = c.mna.E.rank ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (c.realization d probes).transferFunction s o q = aeval s P / aeval s Q := by
  refine ⟨(c.realization d probes).numerator o q, (c.realization d probes).A.charpoly, rfl, ?_, ?_,
    fun s hs => (c.realization d probes).transferFunction_eq_div hs o q⟩
  · simpa [k_eq_rank hd] using (c.realization d probes).natDegree_numerator_le o q
  · simp [k_eq_rank hd]

/-- **Each transfer entry of an index-one linear circuit has degree at most `#C + #L`.** For an
accepted index-one decoupling `d` of a netlist's modified nodal equations, each entry of the
transfer function of the checked realization, from input port `q` to probe `o`, is `P(s) / Q(s)`
off the roots of `Q`, with `Q` the characteristic polynomial of the reduced state matrix and
`max (deg P) (deg Q) ≤ #C + #L`. -/
theorem exists_transferFunction_eq_div {d : DecouplingCert}
    (hd : d.check c.size c.eRows c.fRows = true) (probes : List Probe) (o : Fin probes.length)
    (q : Fin c.inputs) :
    ∃ P Q : ℝ[X], Q = (c.realization d probes).A.charpoly ∧
      max P.natDegree Q.natDegree ≤ c.reactiveCount ∧ ∀ s : ℂ, aeval s Q ≠ 0 →
        (c.realization d probes).transferFunction s o q = aeval s P / aeval s Q := by
  obtain ⟨P, Q, hQ, hP, hQd, h⟩ := exists_transferFunction_eq_div_of_check hd probes o q
  exact ⟨P, Q, hQ, max_le (hP.trans rank_E_le_reactiveCount)
    (hQd.trans_le rank_E_le_reactiveCount), h⟩

end Netlist

end Cslib.Electrical
