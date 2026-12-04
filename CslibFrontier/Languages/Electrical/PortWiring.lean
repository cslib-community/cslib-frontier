/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Port
public import CslibFrontier.Languages.Electrical.TwoPort
public import CslibFrontier.Languages.Electrical.NetlistDecomposition

/-!
# Wiring netlists at ports

`CslibFrontier.Languages.Electrical.Port` gives a netlist ports and a DC port behaviour, by
driving each port with a current source (`Netlist.withPorts`), and
`CslibFrontier.Languages.Electrical.TwoPort` connects port behaviours (`TwoPort.cascade`,
`seriesConn`, `parallelConn`). `CslibFrontier.Languages.Electrical.NetlistJoin` and
`CslibFrontier.Languages.Electrical.NetlistDecomposition` join netlists at their terminals, with
an open semantics for each part. This module connects the two: wiring netlists at their ports
gives the connection of their DC port behaviours, under a condition on the wiring.

## Driving ports is injecting currents into the open semantics

`Port.injection ports J x` is the current that port currents `J` inject into node `x`.
`Netlist.IsPortOperatingPoint c ports u φ i J` says that constant potentials and currents obey
every element law and that the current leaving each node through the branches of `c` is the
injected one. `Netlist.dcPortBehavior_iff_isPortOperatingPoint` proves that the DC port
behaviour of `Netlist.withPorts` is exactly this, and
`Netlist.isPortOperatingPoint_iff_isOpenTrajectoryOn` that it is the open semantics
`Netlist.IsOpenTrajectoryOn` of `NetlistJoin` with the ports' terminals as terminals and the
injected currents as terminal currents.

## Joins with ports driven, and Brune's condition

Let `D` be a checked decomposition of a netlist `N` (the joined netlist) into parts, part `r`
with ports `ports r` in its local names, and let `G` be ports of `N`. The port currents of a part
are **paired** when the part's terminal currents are those that some port currents of the part
inject: whatever enters a port at one terminal leaves it at the other, and no current circulates
between the parts outside their ports. `Decomposition.Paired` states this for every DC operating
point of `N` with its ports driven, that is on the joined netlist's terminal currents. This is the
condition usually attributed to Brune for series and parallel connections of two-ports. Stated on
the joined netlist, it is the fallback when no test on the parts alone is available (Brune's
tests and Sommariva's exact part-level conditions are not formalized here).

* `Decomposition.exists_isPortOperatingPoint_of_parts`: part operating points with potentials
  taken from global potentials, whose port currents balance at every node, always join into an
  operating point of `N`.
* `Decomposition.dcPortBehavior_iff_of_paired`: under Brune's condition the converse holds too,
  so the DC port behaviour of `N` is described by the parts.

## Two-ports wired in cascade, series and parallel

For two parts with two ports each:

* `Decomposition.dcPortBehavior_le_seriesConn_of_paired` and
  `Decomposition.dcPortBehavior_le_parallelConn_of_paired`: under Brune's condition, the port
  behaviour of a series (parallel) wiring is contained in the series (parallel) connection of
  the parts' behaviours. With `impedance_eq_add_of_le` and `admittance_eq_add_of_le` (in
  `CslibFrontier.Languages.Electrical.TwoPort`), if the joined netlist and the parts have
  impedance (admittance) matrices, they add. Containment is
  all that Brune's condition gives: the joined netlist need not have the matrix (Sommariva 2014,
  §IV, p. 251).
* **A structural sufficient condition.** A part is `GroundReferenced` when each of its ports has
  one terminal at the ground and its terminals are the other terminals of its ports. Then Brune's
  condition always holds (`Decomposition.paired_of_groundReferenced`), and the gluing of the
  parts' potentials gives equality (`Decomposition.dcPortBehavior_iff_of_groundReferenced`):
  - the **cascade** of two ground-referenced two-ports is `TwoPort.cascade`
    (`Decomposition.dcPortBehavior_eq_cascade`);
  - the **parallel–parallel** connection of two-ports with a common ground terminal is
    `parallelConn` (`Decomposition.dcPortBehavior_eq_parallelConn`);
  - the **series–series** connection with the common terminals joined at the ground (the second
    two-port turned upside down) is `seriesConn` (`Decomposition.dcPortBehavior_eq_seriesConn`).

## The direct check

`Decomposition.checkPaired` checks, exactly over `ℚ`, a certificate that the circulating
current of every part at every local node (`Decomposition.residualRow`: the terminal current
minus what the ports, carrying the currents read at their terminals, inject) vanishes at every
DC operating point of the joined netlist with its ports driven and zero input: multipliers `w`
with `wᵀ F = cᵀ` and `wᵀ b = 0`, for the modified nodal equations `F z + b = 0` of
`N.withPorts G`, as in `CslibFrontier.Languages.Electrical.DCCertificate`. The certificate is
untrusted (`Decomposition.pairedCert` solves `Fᵀ w = c` by elimination) and
`Decomposition.paired_of_checkPaired` proves the check sound. The check is per wiring, with
zero input, and DC only.

## Main definitions

* `Cslib.Electrical.Port.incidence`, `Port.rename`, `Port.injection`.
* `Cslib.Electrical.Netlist.IsPortOperatingPoint`.
* `Cslib.Electrical.Text.Decomposition.Paired`,
  `Cslib.Electrical.Text.Decomposition.GroundReferenced`.
* `Decomposition.residualRow`, `Decomposition.checkPaired`, `Decomposition.pairedCert`.

## Main results

* `Netlist.dcPortBehavior_iff_isPortOperatingPoint`,
  `Netlist.isPortOperatingPoint_iff_isOpenTrajectoryOn`.
* `Decomposition.dcPortBehavior_iff_of_paired`,
  `Decomposition.dcPortBehavior_iff_of_groundReferenced`,
  `Decomposition.paired_of_groundReferenced`.
* `Decomposition.dcPortBehavior_eq_cascade`, `Decomposition.dcPortBehavior_eq_parallelConn`,
  `Decomposition.dcPortBehavior_eq_seriesConn`.
* `Decomposition.dcPortBehavior_le_seriesConn_of_paired`,
  `Decomposition.dcPortBehavior_le_parallelConn_of_paired`.
* `Decomposition.paired_of_checkPaired`.

## References

* [Sommariva2014], §I (p. 249): the failure of the matrix sum rule is due to a circulating
  current that disturbs the ports (Baerwald, Brune); §IV (p. 251): a nonzero circulating current
  does not necessarily invalidate the sum rule, and a vanishing one is not sufficient for it.
  Neither statement is formalized here: `Decomposition.Paired` is the vanishing of the
  circulating current, and the theorems above give containment, with equality when the joined
  netlist has the matrix or the parts are ground-referenced.
* [HorrocksNightingale1976], p. 84, Fig. 3: a pair of two-ports that fails Brune's test and is
  compatible; it is a test of this module (`CslibFrontierTests.PortWiring`), where the direct
  check fails on it and the admittances add.

The structural condition and all proofs are original; neither paper states the
ground-referenced condition. Sommariva's exact part-level conditions are not formalized (see
#9014).
-/

public section

open Set Finset Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Port

/-- `1` at the terminal where the port current enters, `-1` at the terminal where it leaves, `0`
elsewhere (and at both if the two terminals coincide). This is `Branch.incidence` of any branch
from `p.pos` to `p.neg`; `Part.sum_injection_rename` uses that to apply `Part.incidence_rename`
to ports. -/
@[expose] def incidence (p : Port) (x : ℕ) : ℚ :=
  (if p.pos = x then 1 else 0) - (if p.neg = x then 1 else 0)

/-- The port with its terminals renamed by `f`. A part `P` renames its ports into global names by
`Port.rename P.node`. -/
@[expose] def rename (f : ℕ → ℕ) (p : Port) : Port := ⟨f p.pos, f p.neg⟩

/-- The current that the port currents `J` inject into node `x`: the sum of the currents of the
ports entering at `x`, minus those of the ports leaving at `x`. -/
@[expose] def injection {n : ℕ} (ports : Fin n → Port) (J : Fin n → ℝ) (x : ℕ) : ℝ :=
  ∑ j, ((ports j).incidence x : ℝ) * J j

end Port

namespace Netlist

variable {c : Netlist} {n : ℕ}

variable (c) in
/-- **A DC operating point with the port currents injected**: constant potentials `φ` and branch
currents `i` such that every branch obeys its element law with the constant input `u`, and the
current leaving each non-ground node through the branches of `c` is the current that the port
currents `J` inject there. -/
structure IsPortOperatingPoint (ports : Fin n → Port) (u : Fin c.inputs → ℝ)
    (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) (J : Fin n → ℝ) : Prop where
  /-- The element law of each branch, at every time. -/
  law : ∀ t b, (c.branches.get b).elem.Law
    (fun _ => potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg)
    (fun _ => i b) (fun _ => φ) (fun _ => u) univ t
  /-- Kirchhoff's current law with the injected port currents. -/
  kcl : ∀ k : Fin c.nodes,
    c.terminalCurrent i ((k : ℕ) + 1) = Port.injection ports J ((k : ℕ) + 1)

/-! ### Driving the ports agrees with the open semantics -/

private theorem potential_append_left {a b : ℕ} (φ : Fin a → ℝ) (ψ : Fin b → ℝ) {x : ℕ}
    (hx : x ≤ a) : potential (Fin.append φ ψ) x = potential φ x := by
  unfold potential
  by_cases h0 : x = 0
  · simp [h0]
  · have h1 : x ≠ 0 ∧ x - 1 < a + b := ⟨h0, by omega⟩
    have h2 : x ≠ 0 ∧ x - 1 < a := ⟨h0, by omega⟩
    simp only [h1, h2, ne_eq, not_false_eq_true, and_self, dite_true]
    exact Fin.append_left φ ψ ⟨x - 1, by omega⟩

private theorem potential_append_right {a b : ℕ} (φ : Fin a → ℝ) (ψ : Fin b → ℝ) (j : Fin b) :
    potential (Fin.append φ ψ) (a + j + 1) = ψ j := by
  unfold potential
  have h1 : a + j + 1 ≠ 0 ∧ a + j + 1 - 1 < a + b := ⟨by omega, by omega⟩
  simp only [h1, ne_eq, not_false_eq_true, and_self, dite_true]
  have : (⟨a + j + 1 - 1, h1.2⟩ : Fin (a + b)) = Fin.natAdd a j := Fin.ext (by simp)
  rw [this, Fin.append_right]

private theorem law_append_iff {e : Element} {a b m m' : ℕ} (he : e.check a m = true)
    (φ : Fin a → ℝ) (ψ : Fin b → ℝ) (v i : ℝ → ℝ) (w : ℝ → Fin m' → ℝ) (s : Set ℝ) (t : ℝ) :
    e.Law v i (fun _ => Fin.append φ ψ) w s t ↔ e.Law v i (fun _ => φ) w s t := by
  cases e <;> simp_all [Element.Law, Element.check, potential_append_left]

private theorem sum_split {a b d : ℕ} (h : d = a + b) (f : Fin d → ℝ) :
    ∑ x, f x = ∑ x : Fin a, f ⟨x, by omega⟩ + ∑ y : Fin b, f ⟨a + y, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

private theorem forall_split {a b d : ℕ} (h : d = a + b) (P : Fin d → Prop) :
    (∀ x, P x) ↔ (∀ x : Fin a, P ⟨x, by omega⟩) ∧ ∀ y : Fin b, P ⟨a + y, by omega⟩ := by
  subst h
  exact ⟨fun h => ⟨fun x => h _, fun y => h _⟩, fun h x => Fin.addCases (fun x => h.1 x)
    (fun y => h.2 y) x⟩

/-- `c.withPorts ports` has the branches of `c` and one branch per port. -/
private theorem length_withPorts (ports : Fin n → Port) :
    (c.withPorts ports).branches.length = c.branches.length + n := by
  simp [withPorts]

private theorem get_withPorts_left (ports : Fin n → Port) {b : ℕ} (hb : b < c.branches.length)
    (h : b < (c.withPorts ports).branches.length) :
    (c.withPorts ports).branches.get ⟨b, h⟩ = c.branches.get ⟨b, hb⟩ := by
  simp [withPorts, List.getElem_append_left hb]

private theorem get_withPorts_right (ports : Fin n → Port) (j : Fin n)
    (h : c.branches.length + j < (c.withPorts ports).branches.length) :
    (c.withPorts ports).branches.get ⟨c.branches.length + j, h⟩ =
      ⟨(ports j).neg, (ports j).pos, .vccs 1 (c.portNode j) 0⟩ := by
  simp [withPorts, List.getElem_append_right]

/-- The currents of the branches of `c` among the branch currents of `c.withPorts ports`. -/
private def innerCurrents (ports : Fin n → Port) (i : Fin (c.withPorts ports).branches.length → ℝ)
    (b : Fin c.branches.length) : ℝ :=
  i ⟨b, by rw [length_withPorts]; omega⟩

/-- The currents of the port branches among the branch currents of `c.withPorts ports`. -/
private def portCurrents (ports : Fin n → Port) (i : Fin (c.withPorts ports).branches.length → ℝ)
    (j : Fin n) : ℝ :=
  i ⟨c.branches.length + j, by rw [length_withPorts]; omega⟩

private theorem terminalCurrent_withPorts (ports : Fin n → Port)
    (i : Fin (c.withPorts ports).branches.length → ℝ) (x : ℕ) :
    (c.withPorts ports).terminalCurrent i x =
      c.terminalCurrent (innerCurrents ports i) x -
        Port.injection ports (portCurrents ports i) x := by
  rw [terminalCurrent, sum_split (length_withPorts ports), terminalCurrent, Port.injection,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [get_withPorts_left ports b.isLt]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [get_withPorts_right]
    simp only [Branch.incidence, Port.incidence, portCurrents]
    push_cast
    ring

private theorem incidence_eq_zero_of_check (hc : c.check = true) (b : Fin c.branches.length)
    {x : ℕ} (hx : c.nodes < x) : (c.branches.get b).incidence x = 0 := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hc (c.branches.get b) (List.get_mem c.branches b)
  have h3 : (c.branches.get b).pos ≠ x := by omega
  have h4 : (c.branches.get b).neg ≠ x := by omega
  simp only [Branch.incidence, List.get_eq_getElem] at h3 h4 ⊢
  simp [h3, h4]

private theorem injection_eq_zero_of_check {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) (J : Fin n → ℝ) {x : ℕ} (hx : c.nodes < x) :
    Port.injection ports J x = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have := hp j
  simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq] at this
  have h3 : (ports j).pos ≠ x := by omega
  have h4 : (ports j).neg ≠ x := by omega
  simp [Port.incidence, h3, h4]

private theorem terminalCurrent_eq_zero_of_check (hc : c.check = true)
    (i : Fin c.branches.length → ℝ) {x : ℕ} (hx : c.nodes < x) : c.terminalCurrent i x = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [incidence_eq_zero_of_check hc b hx]; simp

/-- **Operating points of the netlist with its ports driven**, split into the branches of `c` and
the port branches: the potentials are `Fin.append φ I`, with `I` the port currents on the port
nodes, and the currents of the port branches are `I`. -/
private theorem isOperatingPoint_withPorts_iff (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ} {φ : Fin c.nodes → ℝ}
    {I : Fin n → ℝ} {i : Fin (c.withPorts ports).branches.length → ℝ} :
    (c.withPorts ports).IsOperatingPoint u (Fin.append φ I) i ↔
      c.IsPortOperatingPoint ports u φ (innerCurrents ports i) I ∧ portCurrents ports i = I := by
  have hc' : ∀ b : Fin c.branches.length, (c.branches.get b).pos ≤ c.nodes ∧
      (c.branches.get b).neg ≤ c.nodes ∧ (c.branches.get b).elem.check c.nodes c.inputs := by
    intro b
    simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc (c.branches.get b) (List.get_mem c.branches b)
    exact ⟨h1, h2, h3⟩
  have hlaw : ∀ t, (∀ b, ((c.withPorts ports).branches.get b).elem.Law
      (fun _ => potential (Fin.append φ I) ((c.withPorts ports).branches.get b).pos -
        potential (Fin.append φ I) ((c.withPorts ports).branches.get b).neg)
      (fun _ => i b) (fun _ => Fin.append φ I) (fun _ => u) univ t) ↔
      (∀ b, (c.branches.get b).elem.Law
        (fun _ => potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg)
        (fun _ => innerCurrents ports i b) (fun _ => φ) (fun _ => u) univ t) ∧
      portCurrents ports i = I := by
    intro t
    rw [forall_split (length_withPorts ports)]
    refine and_congr (forall_congr' fun b => ?_) ?_
    · rw [get_withPorts_left ports b.isLt, law_append_iff (hc' b).2.2,
        potential_append_left _ _ (hc' b).1, potential_append_left _ _ (hc' b).2.1]
      rfl
    · rw [funext_iff]
      refine forall_congr' fun j => ?_
      rw [get_withPorts_right]
      simp only [Element.Law, potential_append_right, portCurrents, portNode]
      simp [potential]
  constructor
  · rintro ⟨hkcl, hl⟩
    obtain ⟨hl', hr⟩ := (hlaw 0).1 (hl 0 (mem_univ _))
    subst hr
    refine ⟨⟨fun t => ((hlaw t).1 (hl t (mem_univ _))).1, fun k => ?_⟩, rfl⟩
    have := hkcl 0 (mem_univ _) (Fin.castAdd n k)
    change (c.withPorts ports).terminalCurrent i _ = 0 at this
    rw [terminalCurrent_withPorts] at this
    simpa [sub_eq_zero] using this
  · rintro ⟨⟨hl, hk⟩, rfl⟩
    refine ⟨fun t _ k => ?_, fun t _ => ((hlaw t).2 ⟨hl t, rfl⟩)⟩
    change (c.withPorts ports).terminalCurrent i _ = 0
    rw [terminalCurrent_withPorts, sub_eq_zero]
    by_cases hk' : (k : ℕ) < c.nodes
    · exact hk ⟨k, hk'⟩
    · rw [terminalCurrent_eq_zero_of_check hc _ (by omega),
        injection_eq_zero_of_check hp _ (by omega)]

/-- Branch currents of `c` and port currents combine into branch currents of
`c.withPorts ports`. -/
private theorem exists_withPorts_currents (ports : Fin n → Port) (i : Fin c.branches.length → ℝ)
    (I : Fin n → ℝ) : ∃ i' : Fin (c.withPorts ports).branches.length → ℝ,
      innerCurrents ports i' = i ∧ portCurrents ports i' = I := by
  refine ⟨fun b => if hb : (b : ℕ) < c.branches.length then i ⟨b, hb⟩ else
    I ⟨b - c.branches.length, by
      have := b.isLt; have := length_withPorts (c := c) ports; omega⟩, ?_, ?_⟩
  · funext b; simp [innerCurrents]
  · funext j; simp [portCurrents]

/-- **The DC port behaviour is the open semantics with the port currents injected**: the port
voltages `V` and currents `I` are a DC port behaviour exactly when the netlist has an operating
point whose terminal currents are the currents that `I` injects. -/
theorem dcPortBehavior_iff_isPortOperatingPoint (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ} {V I : Fin n → ℝ} :
    c.DCPortBehavior ports u V I ↔ ∃ φ i, c.IsPortOperatingPoint ports u φ i I ∧
      ∀ k, V k = potential φ (ports k).pos - potential φ (ports k).neg := by
  have hpos : ∀ k, (ports k).pos ≤ c.nodes ∧ (ports k).neg ≤ c.nodes := fun k => by
    simpa [Port.check] using hp k
  constructor
  · rintro ⟨φ', i, hop, hk⟩
    obtain ⟨φ, ψ, rfl⟩ : ∃ (φ : Fin c.nodes → ℝ) (ψ : Fin n → ℝ), φ' = Fin.append φ ψ :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain rfl : ψ = I := funext fun j => by
      rw [(hk j).2, portNode]
      exact (potential_append_right φ ψ j).symm
    obtain ⟨h, -⟩ := (isOperatingPoint_withPorts_iff hc hp).1 hop
    refine ⟨_, _, h, fun k => ?_⟩
    rw [(hk k).1]
    exact congrArg₂ (· - ·) (potential_append_left φ ψ (hpos k).1)
      (potential_append_left φ ψ (hpos k).2)
  · rintro ⟨φ, i, h, hV⟩
    obtain ⟨i', hl, hr⟩ := exists_withPorts_currents (c := c) ports i I
    refine ⟨Fin.append φ I, i', (isOperatingPoint_withPorts_iff hc hp).2 ⟨hl ▸ h, hr⟩,
      fun k => ⟨?_, ?_⟩⟩
    · rw [hV k]
      exact (congrArg₂ (· - ·) (potential_append_left φ I (hpos k).1)
        (potential_append_left φ I (hpos k).2)).symm
    · rw [portNode]
      exact (potential_append_right φ I k).symm

/-- **Port operating points in the open semantics** (`Netlist.IsOpenTrajectoryOn`): if every
non-ground terminal of a port is in `T`, an operating point with injected port currents is an
open DC trajectory with terminals `T` whose terminal currents at `T` are the injected ones. -/
theorem isPortOperatingPoint_iff_isOpenTrajectoryOn {ports : Fin n → Port} {T : List ℕ}
    (hT : ∀ j, ((ports j).pos ≠ 0 → (ports j).pos ∈ T) ∧ ((ports j).neg ≠ 0 → (ports j).neg ∈ T))
    {u : Fin c.inputs → ℝ} {φ : Fin c.nodes → ℝ} {i : Fin c.branches.length → ℝ}
    {J : Fin n → ℝ} :
    c.IsPortOperatingPoint ports u φ i J ↔
      c.IsOpenTrajectoryOn T (fun _ => u) (fun _ => φ) (fun _ => i) univ ∧
        ∀ k : Fin c.nodes, (k : ℕ) + 1 ∈ T →
          c.terminalCurrent i ((k : ℕ) + 1) = Port.injection ports J ((k : ℕ) + 1) := by
  have h0 : ∀ k : Fin c.nodes, (k : ℕ) + 1 ∉ T → Port.injection ports J ((k : ℕ) + 1) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : (ports j).pos ≠ (k : ℕ) + 1 := fun h => hk (h ▸ (hT j).1 (by omega))
    have h2 : (ports j).neg ≠ (k : ℕ) + 1 := fun h => hk (h ▸ (hT j).2 (by omega))
    simp [Port.incidence, h1, h2]
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨⟨fun _ _ k hkT => (hk k).trans (h0 k hkT), fun t _ b => hl t b⟩, fun k _ => hk k⟩
  · rintro ⟨⟨hkcl, hl⟩, hk⟩
    refine ⟨fun t b => hl t (mem_univ _) b, fun k => ?_⟩
    by_cases hkT : (k : ℕ) + 1 ∈ T
    · exact hk k hkT
    · rw [hkcl 0 (mem_univ _) k hkT, h0 k hkT]

end Netlist

/-! ### Joins of parts with their ports driven -/

/-- **Port currents summed over the local nodes sent to a global node** are the currents that the
renamed ports inject there. -/
theorem Part.sum_injection_rename (P : Part) {m : ℕ} (ports : Fin m → Port) (J : Fin m → ℝ)
    {g : ℕ} (hg : g ≠ 0) :
    ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        Port.injection ports J ((k : ℕ) + 1) =
      Port.injection (fun j => (ports j).rename P.node) J g := by
  simp only [Port.injection]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have key : (Port.rename P.node (ports j)).incidence g =
      ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        (ports j).incidence ((k : ℕ) + 1) :=
    P.incidence_rename ⟨(ports j).pos, (ports j).neg, .resistor 1⟩ hg
  rw [key, Rat.cast_sum]

namespace Text.Decomposition

variable {N : ParsedNetlist} {D : Decomposition} {n : ℕ} {m : Fin D.parts.length → ℕ}

variable (N D) in
/-- **Brune's condition for a wiring, stated on the joined netlist.** `D` decomposes the joined
netlist `N` into parts, part `r` with the ports `ports r` (in its local names), and `G` are the
ports of `N`. The wiring keeps the port currents of the parts paired if at every DC operating
point of `N` with its ports driven (any port currents), the terminal currents of every part are
those that some port currents of that part inject: no current circulates between the parts
except through their ports. -/
@[expose] def Paired (ports : ∀ r, Fin (m r) → Port) (G : Fin n → Port)
    (u : Fin N.netlist.inputs → ℝ) : Prop :=
  ∀ φ i I, N.netlist.IsPortOperatingPoint G u φ i I → ∀ r, ∃ J : Fin (m r) → ℝ,
    ∀ k : Fin (D.part r).netlist.nodes,
      (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) ((k : ℕ) + 1) =
        Port.injection (ports r) J ((k : ℕ) + 1)

/-- **Part operating points join into an operating point of the joined netlist** (no condition
on the wiring): potentials `Φ` of the joined netlist, and for every part an operating point with
the potentials of `Φ` at its nodes and port currents `J r`, give an operating point of the joined
netlist with port currents `I` whenever the currents balance at every node. -/
theorem exists_isPortOperatingPoint_of_parts (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ}
    {I : Fin n → ℝ} {J : ∀ r, Fin (m r) → ℝ}
    (hparts : ∀ r, ∃ i, (D.part r).netlist.IsPortOperatingPoint (ports r)
      ((D.part r).inputSignal (fun _ => u) 0)
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i (J r))
    (hkcl : ∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
      (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
        Port.injection G I ((g : ℕ) + 1)) :
    ∃ i, N.netlist.IsPortOperatingPoint G u Φ i I := by
  choose ip hip using hparts
  obtain ⟨Ig, hIg⟩ := restrictCur_surjective h (fun r _ => ip r)
  have hi : ∀ r τ, D.restrictCur (fun _ => Ig 0) r τ = ip r := fun r τ => by
    rw [← congrFun (congrFun hIg r) 0]
    rfl
  refine ⟨Ig 0, fun t j => ?_, fun g => ?_⟩
  · refine (forall_law_iff (u := fun _ => u) (Φ := fun _ => Φ) (s := univ) h
      (fun _ => Ig 0) t).2 (fun r l => ?_) j
    have := (hip r).law t l
    simp only [hi]
    exact this
  · rw [terminalCurrent_eq_sum h (fun _ => Ig 0) 0 g, ← hkcl g]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Part.sum_injection_rename _ _ _ (Nat.add_one_ne_zero _), hi]
    exact Finset.sum_congr rfl fun k _ => (hip r).kcl k

/-- **Under Brune's condition, an operating point of the joined netlist splits into part
operating points** whose port currents balance at every node. -/
private theorem exists_parts_of_isPortOperatingPoint (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired N D ports G u) {Φ : Fin N.netlist.nodes → ℝ}
    {i : Fin N.netlist.branches.length → ℝ} {I : Fin n → ℝ}
    (hop : N.netlist.IsPortOperatingPoint G u Φ i I) :
    ∃ J : ∀ r, Fin (m r) → ℝ, (∀ r, (D.part r).netlist.IsPortOperatingPoint (ports r)
      ((D.part r).inputSignal (fun _ => u) 0)
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1)))
      (D.restrictCur (fun _ => i) r 0) (J r)) ∧
      ∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1) := by
  choose J hJ using hpaired Φ i I hop
  refine ⟨J, fun r => ⟨fun t l => ?_, hJ r⟩, fun g => ?_⟩
  · exact (forall_law_iff (u := fun _ => u) (Φ := fun _ => Φ) (s := univ) h
      (fun _ => i) t).1 (hop.law t) r l
  · rw [← hop.kcl g, terminalCurrent_eq_sum h (fun _ => i) 0 g]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Part.sum_injection_rename _ _ _ (Nat.add_one_ne_zero _)]
    exact Finset.sum_congr rfl fun k _ => (hJ r k).symm

/-- **Wiring netlists at ports, under Brune's condition.** If the decomposition `D` of the
joined netlist `N` is checked and the wiring keeps the parts' port currents paired, then the DC
port behaviour of `N` at its ports `G` consists of the port voltages of node potentials `Φ` of
`N` and the port currents `I` for which every part has an operating point with the potentials of
`Φ` and some port currents `J r`, balancing at every node. Without Brune's condition, the
right-hand side is still contained in the left-hand side
(`exists_isPortOperatingPoint_of_parts`). -/
theorem dcPortBehavior_iff_of_paired (h : D.check N = true) {G : Fin n → Port}
    (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {u : Fin N.netlist.inputs → ℝ} (hpaired : Paired N D ports G u) (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (J : ∀ r, Fin (m r) → ℝ),
      (∀ r, ∃ i, (D.part r).netlist.IsPortOperatingPoint (ports r)
        ((D.part r).inputSignal (fun _ => u) 0)
        (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i (J r)) ∧
      (∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  rw [Netlist.dcPortBehavior_iff_isPortOperatingPoint (check_netlist_of_check h) hG]
  constructor
  · rintro ⟨Φ, i, hop, hV⟩
    obtain ⟨J, hJ, hkcl⟩ := exists_parts_of_isPortOperatingPoint h hpaired hop
    exact ⟨Φ, J, fun r => ⟨_, hJ r⟩, hkcl, hV⟩
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    obtain ⟨i, hi⟩ := exists_isPortOperatingPoint_of_parts h hJ hkcl
    exact ⟨Φ, i, hi, hV⟩

private theorem potential_succ {a : ℕ} (ψ : Fin a → ℝ) (k : Fin a) :
    potential ψ ((k : ℕ) + 1) = ψ k := by
  simp [potential]

private theorem potential_zero {a : ℕ} (ψ : Fin a → ℝ) : potential ψ 0 = 0 := by
  simp [potential]

private theorem potential_of {Nn : ℕ} (Φ : Fin Nn → ℝ) {y : ℕ} (hy : y ≠ 0) (hyN : y ≤ Nn) :
    potential Φ y = Φ ⟨y - 1, by omega⟩ := by
  unfold potential
  rw [dite_eq_left (show y ≠ 0 ∧ y - 1 < Nn from ⟨hy, by omega⟩)]

private theorem Part.node_zero (P : Part) : P.node 0 = 0 := by
  simp [Part.node]

private theorem eq_of_heq_part {D : Decomposition}
    (ψ : ∀ r : Fin D.parts.length, Fin (D.part r).netlist.nodes → ℝ) {r r' : Fin D.parts.length}
    (hr : r = r') {k : Fin (D.part r).netlist.nodes} {k' : Fin (D.part r').netlist.nodes}
    (hk : (k : ℕ) = k') : ψ r k = ψ r' k' := by
  subst hr
  rw [Fin.ext hk]

/-! ### A structural sufficient condition: parts referenced to the common ground -/

/-- A part is **referenced to the ground** by its ports if every port has one terminal at the
ground, the other terminal of every port is a terminal of the part, and every terminal of the
part is a terminal of some port. The ground is the terminal common to all ports, and is shared
with every other part. -/
@[expose] def GroundReferenced (P : Part) {m : ℕ} (ports : Fin m → Port) : Prop :=
  (∀ j, ((ports j).pos = 0 ∨ (ports j).neg = 0) ∧
    ((ports j).pos ≠ 0 → (ports j).pos ∈ P.terminals) ∧
    ((ports j).neg ≠ 0 → (ports j).neg ∈ P.terminals)) ∧
  ∀ t ∈ P.terminals, ∃ j, (ports j).pos = t ∨ (ports j).neg = t

/-- `GroundReferenced` is decidable, so concrete parts are checked by `decide`. -/
instance (P : Part) {m : ℕ} (ports : Fin m → Port) : Decidable (GroundReferenced P ports) := by
  unfold GroundReferenced
  infer_instance

/-- A global node that is the image of a terminal is not the image of a non-terminal. -/
private theorem node_ne_of_mem_terminals (h : D.check N = true) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes} (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) {t : ℕ}
    (ht : t ∈ (D.part q).terminals) : (D.part q).node t ≠ (D.part p).node ((k : ℕ) + 1) := by
  intro he
  have h0 := (node_ne_zero_of_check h p k).1
  have ht' : t ≠ 0 ∧ t ≤ (D.part q).netlist.nodes := by
    by_contra hc
    exact h0 (he ▸ by simp [Part.node, hc])
  refine node_ne_of_not_mem_terminals h (q := q) (k' := ⟨t - 1, by omega⟩) hk ?_ ?_
  · rintro ⟨rfl, hkk⟩
    exact hk (by rw [hkk]; simpa [show t - 1 + 1 = t by omega] using ht)
  · simpa [show t - 1 + 1 = t by omega] using he

/-- At a local node that is not a terminal, a part of a joined netlist at an operating point has
no terminal current, provided every non-ground terminal of a port of the joined netlist is the
image of a terminal of some part. -/
private theorem terminalCurrent_eq_zero_of_not_mem (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x)
    {u : Fin N.netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ}
    {i : Fin N.netlist.branches.length → ℝ} {I : Fin n → ℝ}
    (hop : N.netlist.IsPortOperatingPoint G u Φ i I) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) :
    (D.part p).netlist.terminalCurrent (D.restrictCur (fun _ => i) p 0) ((k : ℕ) + 1) = 0 := by
  obtain ⟨h0, hn⟩ := node_ne_zero_of_check h p k
  have e : (((D.part p).node ((k : ℕ) + 1) - 1 : ℕ) + 1) = (D.part p).node ((k : ℕ) + 1) := by
    omega
  have hk0 := hop.kcl ⟨(D.part p).node ((k : ℕ) + 1) - 1, by omega⟩
  rw [terminalCurrent_eq_sum h (fun _ => i) 0] at hk0
  simp only [e] at hk0
  rw [Finset.sum_eq_single p, Finset.sum_eq_single_of_mem k (by simp)] at hk0
  · rw [hk0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hx : ∀ x ∈ [(G j).pos, (G j).neg], x ≠ (D.part p).node ((k : ℕ) + 1) := by
      intro x hx he
      obtain ⟨q, t, ht, hq⟩ := hGt j x hx (he ▸ h0)
      exact node_ne_of_mem_terminals h hk ht (hq.trans he)
    have h1 := hx (G j).pos (by simp)
    have h2 := hx (G j).neg (by simp)
    simp [Port.incidence, h1, h2]
  · intro k' hk' hne
    exact absurd (Finset.mem_filter.1 hk').2
      (node_ne_of_not_mem_terminals h hk fun h => hne (Fin.ext h.2.symm))
  · intro q _ hq
    refine Finset.sum_eq_zero fun k' hk' => absurd (Finset.mem_filter.1 hk').2
      (node_ne_of_not_mem_terminals h hk ?_)
    exact fun h => hq h.1.symm
  · simp

/-- **Parts referenced to the common ground are always wired with paired port currents.** If
every part's ports have one terminal at the ground and its terminals are the other terminals of
its ports, then whatever enters a part through a terminal is the current of a port of that part,
returning through the ground; and the ports of the joined netlist must end at terminals of the
parts. Then Brune's condition holds. -/
theorem paired_of_groundReferenced (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r))
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x) :
    Paired N D ports G u := by
  classical
  intro Φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  obtain ⟨hports, hterm⟩ := hgr r
  let ch : ℕ → Option (Fin (m r)) := fun t =>
    if hx : ∃ j, (ports r j).pos = t ∨ (ports r j).neg = t then some hx.choose else none
  have hch : ∀ t j, ch t = some j → (ports r j).pos = t ∨ (ports r j).neg = t := by
    intro t j hj
    simp only [ch] at hj
    split_ifs at hj with hx
    · cases hj
      exact hx.choose_spec
  let J : Fin (m r) → ℝ := fun j =>
    if (ports r j).pos ≠ 0 then (if ch (ports r j).pos = some j then tc (ports r j).pos else 0)
    else if ch (ports r j).neg = some j then -tc (ports r j).neg else 0
  refine ⟨J, fun k => ?_⟩
  by_cases hk : (k : ℕ) + 1 ∈ (D.part r).terminals
  · obtain ⟨j₀, hj₀⟩ := hterm _ hk
    have hx : ∃ j, (ports r j).pos = (k : ℕ) + 1 ∨ (ports r j).neg = (k : ℕ) + 1 := ⟨j₀, hj₀⟩
    have hc : ch ((k : ℕ) + 1) = some hx.choose := by
      simp only [ch]
      rw [dite_eq_left hx]
    have hterm' : ∀ j, ((ports r j).incidence ((k : ℕ) + 1) : ℝ) * J j =
        if ch ((k : ℕ) + 1) = some j then tc ((k : ℕ) + 1) else 0 := by
      intro j
      obtain ⟨h0, -, -⟩ := hports j
      by_cases hp : (ports r j).pos = (k : ℕ) + 1
      · have hn : (ports r j).neg = 0 := by omega
        simp [J, Port.incidence, hp, hn]
      · by_cases hn : (ports r j).neg = (k : ℕ) + 1
        · have hp0 : (ports r j).pos = 0 := by omega
          simp [J, Port.incidence, hn, hp0]
        · have : ch ((k : ℕ) + 1) ≠ some j := fun he => (hch _ _ he).elim hp hn
          simp [Port.incidence, hp, hn, this]
    simp only [Port.injection, hterm', hc]
    simp [tc]
  · rw [terminalCurrent_eq_zero_of_not_mem h hGt hop r k hk]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    obtain ⟨-, h1, h2⟩ := hports j
    have hp : (ports r j).pos ≠ (k : ℕ) + 1 := fun he => hk (he ▸ h1 (by omega))
    have hn : (ports r j).neg ≠ (k : ℕ) + 1 := fun he => hk (he ▸ h2 (by omega))
    simp [Port.incidence, hp, hn]

private theorem potential_part (P : Part) {Nn : ℕ} (Φ : Fin Nn → ℝ) (x : ℕ) :
    potential (fun k : Fin P.netlist.nodes => potential Φ (P.node ((k : ℕ) + 1))) x =
      potential Φ (P.node x) :=
  P.potential_eq (fun _ => rfl) x

/-- The ports of a part referenced to the ground end at local nodes of the part. -/
private theorem check_of_groundReferenced (h : D.check N = true) {r : Fin D.parts.length}
    {k : ℕ} {ports : Fin k → Port} (hgr : GroundReferenced (D.part r) ports) (j : Fin k) :
    (ports j).check (D.part r).netlist = true := by
  obtain ⟨-, h1, h2⟩ := hgr.1 j
  simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · by_cases h0 : (ports j).pos = 0
    · omega
    · exact (terminal_range_of_check h r (h1 h0)).2
  · by_cases h0 : (ports j).neg = 0
    · omega
    · exact (terminal_range_of_check h r (h2 h0)).2

/-- Ports whose non-ground terminals are images of terminals of parts end at nodes of the joined
netlist. -/
private theorem check_of_mem_terminals (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x) (j : Fin n) :
    (G j).check N.netlist = true := by
  have hx : ∀ x ∈ [(G j).pos, (G j).neg], x ≤ N.netlist.nodes := by
    intro x hx
    by_cases h0 : x = 0
    · omega
    · obtain ⟨q, t, -, rfl⟩ := hGt j x hx h0
      exact node_le_of_check h q t
  have h1 := hx (G j).pos (by simp)
  have h2 := hx (G j).neg (by simp)
  simp [Port.check, h1, h2]

private theorem dcPortBehavior_part (h : D.check N = true) (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (hports : ∀ j, (ports j).check (D.part r).netlist = true)
    {u : Fin (D.part r).netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ} {J : Fin (m r) → ℝ}
    {i : Fin (D.part r).netlist.branches.length → ℝ}
    (hi : (D.part r).netlist.IsPortOperatingPoint ports u
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i J) :
    (D.part r).netlist.DCPortBehavior ports u
      (fun j => potential Φ ((ports j).rename (D.part r).node).pos -
        potential Φ ((ports j).rename (D.part r).node).neg) J := by
  have hc : (D.part r).netlist.check = true :=
    (netlist_check_of_check h _ (List.getElem_mem r.isLt)).1
  rw [Netlist.dcPortBehavior_iff_isPortOperatingPoint hc hports]
  exact ⟨_, _, hi, fun j => by simp only [Port.rename, potential_part]⟩

/-- **Gluing part potentials.** Part potentials `ψ` that agree with the global potentials `Φ` at
the terminals glue into global potentials `Φ'` that give every part its potentials and agree with
`Φ` at every node that is not the image of a non-terminal. -/
private theorem exists_glued_potential (h : D.check N = true)
    (ψ : ∀ r : Fin D.parts.length, Fin (D.part r).netlist.nodes → ℝ) (Φ : Fin N.netlist.nodes → ℝ)
    (hterm : ∀ r (k : Fin (D.part r).netlist.nodes), (k : ℕ) + 1 ∈ (D.part r).terminals →
      ψ r k = potential Φ ((D.part r).node ((k : ℕ) + 1))) :
    ∃ Φ' : Fin N.netlist.nodes → ℝ,
      (∀ r, ψ r = fun k : Fin (D.part r).netlist.nodes =>
        potential Φ' ((D.part r).node ((k : ℕ) + 1))) ∧
      ∀ x, (∀ r (k : Fin (D.part r).netlist.nodes),
        (k : ℕ) + 1 ∉ (D.part r).terminals → (D.part r).node ((k : ℕ) + 1) ≠ x) →
        potential Φ' x = potential Φ x := by
  classical
  -- the global potentials: `ψ` at the images of non-terminals, `Φ` elsewhere
  let Φ' : Fin N.netlist.nodes → ℝ := fun g =>
    if hx : ∃ r, ∃ k : Fin (D.part r).netlist.nodes, (k : ℕ) + 1 ∉ (D.part r).terminals ∧
        (D.part r).node ((k : ℕ) + 1) = (g : ℕ) + 1
    then ψ hx.choose hx.choose_spec.choose else Φ g
  have hpot : ∀ x, (∀ r (k : Fin (D.part r).netlist.nodes),
      (k : ℕ) + 1 ∉ (D.part r).terminals → (D.part r).node ((k : ℕ) + 1) ≠ x) →
      potential Φ' x = potential Φ x := by
    intro x hx
    unfold potential
    split_ifs with h0
    · simp only [Φ']
      split_ifs with hx'
      · obtain ⟨r, k, hk, he⟩ := hx'
        exact absurd (by rw [he]; omega) (hx r k hk)
      · rfl
    · rfl
  refine ⟨Φ', fun r => funext fun k => ?_, hpot⟩
  show ψ r k = potential Φ' ((D.part r).node ((k : ℕ) + 1))
  obtain ⟨h0, hn⟩ := node_ne_zero_of_check h r k
  by_cases hk : (k : ℕ) + 1 ∈ (D.part r).terminals
  · rw [hpot _ fun q k' hk' => (node_ne_of_mem_terminals h hk' hk).symm]
    exact hterm r k hk
  · have hx : ∃ r', ∃ k' : Fin (D.part r').netlist.nodes,
        (k' : ℕ) + 1 ∉ (D.part r').terminals ∧
        (D.part r').node ((k' : ℕ) + 1) =
          ((⟨(D.part r).node ((k : ℕ) + 1) - 1, by omega⟩ : Fin N.netlist.nodes) : ℕ) + 1 :=
      ⟨r, k, hk, by simp only; omega⟩
    rw [potential_of Φ' h0 hn]
    simp only [Φ']
    rw [dite_eq_left hx]
    obtain ⟨hk', he⟩ := hx.choose_spec.choose_spec
    have := node_ne_of_not_mem_terminals h (k' := hx.choose_spec.choose) hk
    simp only at he
    have hrk : r = hx.choose ∧ (k : ℕ) = hx.choose_spec.choose := by
      by_contra hc
      exact this hc (by rw [he]; omega)
    exact eq_of_heq_part ψ hrk.1 hrk.2

/-- **Wiring parts referenced to the common ground.** If every part of a checked decomposition of
the joined netlist `N` is referenced to the ground by its ports (`GroundReferenced`), and every
non-ground terminal of a port of `N` is the image of a terminal of a part, then the DC port
behaviour of `N` consists of the port voltages of node potentials `Φ` and the port currents `I`
such that every part's port behaviour contains the voltages of its renamed ports under `Φ`, with
port currents `J r` that balance at every node. No condition on the wiring is needed
(`paired_of_groundReferenced`), and the parts enter only through their port behaviours. -/
theorem dcPortBehavior_iff_of_groundReferenced (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x)
    {ports : ∀ r, Fin (m r) → Port} (hgr : ∀ r, GroundReferenced (D.part r) (ports r))
    {u : Fin N.netlist.inputs → ℝ} (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (J : ∀ r, Fin (m r) → ℝ),
      (∀ r, (D.part r).netlist.DCPortBehavior (ports r) ((D.part r).inputSignal (fun _ => u) 0)
        (fun j => potential Φ ((ports r j).rename (D.part r).node).pos -
          potential Φ ((ports r j).rename (D.part r).node).neg) (J r)) ∧
      (∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  classical
  rw [dcPortBehavior_iff_of_paired h (check_of_mem_terminals h hGt)
    (paired_of_groundReferenced h hgr hGt)]
  have hports := fun r => check_of_groundReferenced h (hgr r)
  constructor
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    exact ⟨Φ, J, fun r => (hJ r).elim fun _ hi => dcPortBehavior_part h r (hports r) hi, hkcl, hV⟩
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    have hc : ∀ r, (D.part r).netlist.check = true := fun r =>
      (netlist_check_of_check h _ (List.getElem_mem r.isLt)).1
    have hJ' := fun r => (Netlist.dcPortBehavior_iff_isPortOperatingPoint (hc r) (hports r)).1
      (hJ r)
    choose ψ ip hip hψ using hJ'
    obtain ⟨Φ', hψΦ, hpot⟩ := exists_glued_potential h ψ Φ fun r k hk => by
      obtain ⟨j, hj⟩ := (hgr r).2 _ hk
      obtain ⟨hz, -, -⟩ := (hgr r).1 j
      have e := hψ r j
      simp only [Port.rename] at e
      rcases hj with hj | hj <;> rcases hz with hz | hz <;>
        simp only [hj, hz, potential_succ, Part.node_zero, potential_zero, sub_zero,
          zero_sub, neg_inj] at e <;> first | omega | linarith
    refine ⟨Φ', J, fun r => ⟨ip r, hψΦ r ▸ hip r⟩, hkcl, fun j => ?_⟩
    have hend : ∀ x ∈ [(G j).pos, (G j).neg], potential Φ' x = potential Φ x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        rfl
      obtain ⟨q, t, ht, hq⟩ := hGt j x hx hx0
      exact hpot x fun r k hk => hq ▸ (node_ne_of_mem_terminals h hk ht).symm
    rw [hV j, hend _ (by simp), hend _ (by simp)]

/-! ### Two two-ports: cascade, series and parallel wiring -/

section TwoParts

variable {p q : Fin D.parts.length}

private theorem sum_two (hpq : p ≠ q) (hall : ∀ r, r = p ∨ r = q) (f : Fin D.parts.length → ℝ) :
    ∑ r, f r = f p + f q := by
  have : (univ : Finset (Fin D.parts.length)) = {p, q} := by
    ext r
    simpa using hall r
  rw [this, Finset.sum_pair hpq]

private theorem exists_terminal (P : Part) {ports : Fin 2 → Port}
    (hgr : GroundReferenced P ports) {A : Fin 2 → Port}
    (hA : (fun j => (ports j).rename P.node) = A) {x : ℕ} (hx : x ≠ 0)
    (h : ∃ j, (A j).pos = x ∨ (A j).neg = x) : ∃ t ∈ P.terminals, P.node t = x := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨-, h1, h2⟩ := hgr.1 j
  have e := congrFun hA j
  simp only [Port.rename] at e
  rw [← e] at hj
  rcases hj with hj | hj
  · refine ⟨_, h1 fun h0 => hx ?_, hj⟩
    rw [← hj, h0, Part.node_zero]
  · refine ⟨_, h2 fun h0 => hx ?_, hj⟩
    rw [← hj, h0, Part.node_zero]

/-- The DC port behaviour of a joined netlist of two parts referenced to the ground, with the
renamed ports `A` and `B` of the parts. -/
private theorem dcPortBehavior_iff_two (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      (∃ j', (A j').pos = x ∨ (A j').neg = x) ∨ ∃ j', (B j').pos = x ∨ (B j').neg = x)
    {u : Fin N.netlist.inputs → ℝ} (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (JA JB : Fin 2 → ℝ),
      (D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (A j).pos - potential Φ (A j).neg) JA ∧
      (D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (B j).pos - potential Φ (B j).neg) JB ∧
      (∀ g : Fin N.netlist.nodes, Port.injection A JA ((g : ℕ) + 1) +
        Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  have hGt' : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ r, ∃ t ∈ (D.part r).terminals, (D.part r).node t = x := by
    intro j x hx hx0
    rcases hGt j x hx hx0 with hx' | hx'
    · exact ⟨p, exists_terminal _ (hgr p) hA hx0 hx'⟩
    · exact ⟨q, exists_terminal _ (hgr q) hB hx0 hx'⟩
  rw [dcPortBehavior_iff_of_groundReferenced (m := fun _ => 2) h hGt' hgr]
  subst hA hB
  constructor
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    refine ⟨Φ, J p, J q, hJ p, hJ q, fun g => ?_, hV⟩
    rw [← hkcl g, sum_two hpq hall]
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    refine ⟨Φ, fun r => if r = p then JA else JB, fun r => ?_, fun g => ?_, hV⟩
    · rcases hall r with rfl | rfl
      · simpa using hJA
      · simpa [Ne.symm hpq] using hJB
    · rw [sum_two hpq hall]
      simpa [Ne.symm hpq] using hkcl g

/-- The endpoints of the joined ports `G` come from the renamed part ports `A` and `B`: each
non-ground endpoint of `G j` is an endpoint of the port `sp j` (positive endpoint) or `sn j`
(negative endpoint), a port of `A` (`Sum.inl`) or of `B` (`Sum.inr`). This discharges the
covering premise of `dcPortBehavior_iff_two`. -/
private theorem endpoints_of_sources {A B : Fin 2 → Port} {G : Fin n → Port}
    (sp sn : Fin n → Fin 2 ⊕ Fin 2)
    (hp : ∀ j, (G j).pos = 0 ∨ (Sum.elim A B (sp j)).pos = (G j).pos ∨
      (Sum.elim A B (sp j)).neg = (G j).pos)
    (hn : ∀ j, (G j).neg = 0 ∨ (Sum.elim A B (sn j)).pos = (G j).neg ∨
      (Sum.elim A B (sn j)).neg = (G j).neg) :
    ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      (∃ j', (A j').pos = x ∨ (A j').neg = x) ∨ ∃ j', (B j').pos = x ∨ (B j').neg = x := by
  have key : ∀ (s : Fin 2 ⊕ Fin 2) {x : ℕ}, x = 0 ∨ (Sum.elim A B s).pos = x ∨
      (Sum.elim A B s).neg = x → x ≠ 0 →
      (∃ j', (A j').pos = x ∨ (A j').neg = x) ∨ ∃ j', (B j').pos = x ∨ (B j').neg = x := by
    rintro (k | k) x (h0 | h) hx
    exacts [absurd h0 hx, .inl ⟨k, h⟩, absurd h0 hx, .inr ⟨k, h⟩]
  intro j x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [key _ (hp j), key _ (hn j)]

private theorem le_of_rename (h : D.check N = true) {r : Fin D.parts.length} {k : ℕ}
    {ports : Fin k → Port} {A : Fin k → Port}
    (hA : (fun j => (ports j).rename (D.part r).node) = A) (j : Fin k) :
    (A j).pos ≤ N.netlist.nodes ∧ (A j).neg ≤ N.netlist.nodes := by
  subst hA
  exact ⟨node_le_of_check h r _, node_le_of_check h r _⟩

private theorem injection_eq_of_pos {m : ℕ} {P : Fin m → Port} (K : Fin m → ℝ) {y : ℕ}
    {j₀ : Fin m} (hpos : ∀ j, (P j).pos = y ↔ j = j₀) (hneg : ∀ j, (P j).neg ≠ y) :
    Port.injection P K y = K j₀ := by
  rw [Port.injection, Finset.sum_eq_single j₀]
  · simp [Port.incidence, (hpos j₀).2 rfl, hneg j₀]
  · intro j _ hj
    simp [Port.incidence, mt (hpos j).1 hj, hneg j]
  · simp

private theorem injection_eq_of_neg {m : ℕ} {P : Fin m → Port} (K : Fin m → ℝ) {y : ℕ}
    {j₀ : Fin m} (hneg : ∀ j, (P j).neg = y ↔ j = j₀) (hpos : ∀ j, (P j).pos ≠ y) :
    Port.injection P K y = -K j₀ := by
  rw [Port.injection, Finset.sum_eq_single j₀]
  · simp [Port.incidence, (hneg j₀).2 rfl, hpos j₀]
  · intro j _ hj
    simp [Port.incidence, mt (hneg j).1 hj, hpos j]
  · simp

private theorem injection_eq_zero {m : ℕ} {P : Fin m → Port} (K : Fin m → ℝ) {y : ℕ}
    (h : ∀ j, (P j).pos ≠ y ∧ (P j).neg ≠ y) : Port.injection P K y = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [Port.incidence, (h j).1, (h j).2]

private theorem injection_two (P : Fin 2 → Port) (K : Fin 2 → ℝ) (y : ℕ) :
    Port.injection P K y =
      ((if (P 0).pos = y then 1 else 0) - (if (P 0).neg = y then 1 else 0)) * K 0 +
        ((if (P 1).pos = y then 1 else 0) - (if (P 1).neg = y then 1 else 0)) * K 1 := by
  simp only [Port.injection, Fin.sum_univ_two, Port.incidence]
  split_ifs <;> simp

/-- **The cascade connection of two netlists.** Two parts with ports referenced to the ground, the
second port of the first (at node `x₂`) wired to the first port of the second: the joined netlist,
with ports at `x₁` and `x₃`, has the DC port behaviour of the cascade of the parts' behaviours. No
condition on the parts is needed beyond the ground reference: the current returning from each
port flows through the common ground. -/
theorem dcPortBehavior_eq_cascade (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ x₃ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₂, 0⟩, ⟨x₃, 0⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, 0⟩, ⟨x₃, 0⟩] u =
      TwoPort.cascade
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have hx₁ : x₁ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 0).1
  have hx₂ : x₂ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 1).1
  have hx₃ : x₃ ≤ N.netlist.nodes := by simpa using (le_of_rename h hB 1).1
  funext V I
  refine propext <| (dcPortBehavior_iff_two h hpq hall hgr hA hB (endpoints_of_sources
    ![.inl 0, .inr 1] ![.inl 0, .inr 1]
    (by exact Fin.forall_fin_two.2 ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
    (by exact Fin.forall_fin_two.2 ⟨.inl rfl, .inl rfl⟩)) V I).trans ?_
  constructor
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    have k₁ := hkcl ⟨x₁ - 1, by omega⟩
    have k₂ := hkcl ⟨x₂ - 1, by omega⟩
    have k₃ := hkcl ⟨x₃ - 1, by omega⟩
    simp only [show x₁ - 1 + 1 = x₁ by omega, show x₂ - 1 + 1 = x₂ by omega,
      show x₃ - 1 + 1 = x₃ by omega, injection_two] at k₁ k₂ k₃
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, ↓reduceIte,
      Ne.symm h₁, sub_zero, one_mul, cons_val_one, cons_val_fin_one, Ne.symm h₁₂, sub_self,
      zero_mul, add_zero, Ne.symm h₁₃, h₁₂, Ne.symm h₂, zero_add, Ne.symm h₂₃, h₁₃, Ne.symm h₃,
      h₂₃] at k₁ k₂ k₃
    refine ⟨potential Φ x₂, JA 1, ?_, ?_⟩
    · convert hJA using 1
      · ext j; fin_cases j <;> simp [hV, potential_zero]
      · ext j; fin_cases j <;> simp [k₁]
    · convert hJB using 1
      · ext j; fin_cases j <;> simp [hV, potential_zero]
      · ext j; fin_cases j <;> simp <;> linarith
  · rintro ⟨v, i, hP, hQ⟩
    let Φ : Fin N.netlist.nodes → ℝ := fun g =>
      if (g : ℕ) + 1 = x₁ then V 0 else if (g : ℕ) + 1 = x₂ then v else
        if (g : ℕ) + 1 = x₃ then V 1 else 0
    have p₁ : potential Φ x₁ = V 0 := by
      rw [potential_of Φ h₁ hx₁]; simp [Φ, show x₁ - 1 + 1 = x₁ by omega]
    have p₂ : potential Φ x₂ = v := by
      rw [potential_of Φ h₂ hx₂]; simp [Φ, show x₂ - 1 + 1 = x₂ by omega, Ne.symm h₁₂]
    have p₃ : potential Φ x₃ = V 1 := by
      rw [potential_of Φ h₃ hx₃]
      simp [Φ, show x₃ - 1 + 1 = x₃ by omega, Ne.symm h₁₃, Ne.symm h₂₃]
    refine ⟨Φ, ![I 0, i], ![-i, I 1], ?_, ?_, fun g => ?_, fun j => ?_⟩
    · convert hP using 1
      ext j; fin_cases j <;> simp [p₁, p₂, potential_zero]
    · convert hQ using 1
      ext j; fin_cases j <;> simp [p₂, p₃, potential_zero]
    · simp only [Port.injection, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Port.incidence]
      push_cast
      ring_nf
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, p₁, p₃, potential_zero, sub_zero]


/-- **The series connection of two netlists, the second turned upside down.** The first part's
ports are referenced to the ground at their negative terminals (positive terminals `x₁`, `x₂`),
the second part's at their positive terminals (negative terminals `y₁`, `y₂`); the common
terminals meet at the ground. The joined netlist, with ports `(x₁, y₁)` and `(x₂, y₂)`, has the
DC port behaviour of the series connection of the parts' behaviours. -/
theorem dcPortBehavior_eq_seriesConn (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hxx : x₁ ≠ x₂) (hyy : y₁ ≠ y₂) (h₁₁ : x₁ ≠ y₁) (h₁₂ : x₁ ≠ y₂) (h₂₁ : x₂ ≠ y₁)
    (h₂₂ : x₂ ≠ y₂)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨0, y₁⟩, ⟨0, y₂⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, y₁⟩, ⟨x₂, y₂⟩] u =
      seriesConn
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have bx₁ : x₁ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 0).1
  have bx₂ : x₂ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 1).1
  have by₁ : y₁ ≤ N.netlist.nodes := by simpa using (le_of_rename h hB 0).2
  have by₂ : y₂ ≤ N.netlist.nodes := by simpa using (le_of_rename h hB 1).2
  funext V I
  refine propext <| (dcPortBehavior_iff_two h hpq hall hgr hA hB (endpoints_of_sources
    ![.inl 0, .inl 1] ![.inr 0, .inr 1]
    (by exact Fin.forall_fin_two.2 ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
    (by exact Fin.forall_fin_two.2 ⟨.inr (.inr rfl), .inr (.inr rfl)⟩)) V I).trans ?_
  constructor
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    have k₁ := hkcl ⟨x₁ - 1, by omega⟩
    have k₂ := hkcl ⟨x₂ - 1, by omega⟩
    have k₃ := hkcl ⟨y₁ - 1, by omega⟩
    have k₄ := hkcl ⟨y₂ - 1, by omega⟩
    simp only [show x₁ - 1 + 1 = x₁ by omega, show x₂ - 1 + 1 = x₂ by omega,
      show y₁ - 1 + 1 = y₁ by omega, show y₂ - 1 + 1 = y₂ by omega, injection_two]
      at k₁ k₂ k₃ k₄
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, ↓reduceIte,
      Ne.symm hx₁, sub_zero, one_mul, cons_val_one, cons_val_fin_one, Ne.symm hxx, sub_self,
      zero_mul, add_zero, Ne.symm h₁₁, Ne.symm h₁₂, hxx, Ne.symm hx₂, zero_add, Ne.symm h₂₁,
      Ne.symm h₂₂, h₁₁, Ne.symm hy₁, h₂₁, zero_sub, neg_mul, Ne.symm hyy, neg_inj, h₁₂,
      Ne.symm hy₂, h₂₂, hyy] at k₁ k₂ k₃ k₄
    have eA : JA = I := by ext j; fin_cases j <;> simp <;> linarith
    have eB : JB = I := by ext j; fin_cases j <;> simp <;> linarith
    refine ⟨_, _, eA ▸ hJA, eB ▸ hJB, ?_⟩
    ext j; fin_cases j <;> simp [hV, potential_zero] <;> ring
  · rintro ⟨VA, VB, hP, hQ, rfl⟩
    let Φ : Fin N.netlist.nodes → ℝ := fun g =>
      if (g : ℕ) + 1 = x₁ then VA 0 else if (g : ℕ) + 1 = x₂ then VA 1 else
        if (g : ℕ) + 1 = y₁ then -VB 0 else if (g : ℕ) + 1 = y₂ then -VB 1 else 0
    have p₁ : potential Φ x₁ = VA 0 := by
      rw [potential_of Φ hx₁ bx₁]; simp [Φ, show x₁ - 1 + 1 = x₁ by omega]
    have p₂ : potential Φ x₂ = VA 1 := by
      rw [potential_of Φ hx₂ bx₂]; simp [Φ, show x₂ - 1 + 1 = x₂ by omega, Ne.symm hxx]
    have p₃ : potential Φ y₁ = -VB 0 := by
      rw [potential_of Φ hy₁ by₁]
      simp [Φ, show y₁ - 1 + 1 = y₁ by omega, Ne.symm h₁₁, Ne.symm h₂₁]
    have p₄ : potential Φ y₂ = -VB 1 := by
      rw [potential_of Φ hy₂ by₂]
      simp [Φ, show y₂ - 1 + 1 = y₂ by omega, Ne.symm h₁₂, Ne.symm h₂₂, Ne.symm hyy]
    refine ⟨Φ, I, I, ?_, ?_, fun g => ?_, fun j => ?_⟩
    · convert hP using 1
      ext j; fin_cases j <;> simp [p₁, p₂, potential_zero]
    · convert hQ using 1
      ext j; fin_cases j <;> simp [p₃, p₄, potential_zero]
    · simp only [Port.injection, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Port.incidence]
      push_cast
      ring_nf
    · fin_cases j <;> simp [p₁, p₂, p₃, p₄]

/-- **Series wiring under Brune's condition.** Two parts wired in series: the first part's port `j`
from `x j` to `z j`, the second's from `z j` to `y j`, the joined netlist's port `j` from `x j`
to `y j` (the `y j` may coincide, or be the ground). If the wiring keeps the port currents paired
(`Paired`), the DC port behaviour of the joined netlist is contained in the series connection of
the parts' behaviours. -/
theorem dcPortBehavior_le_seriesConn_of_paired (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q)
    {ports : Fin D.parts.length → Fin 2 → Port}
    (hports : ∀ r j, (ports r j).check (D.part r).netlist = true) {x y z : Fin 2 → ℕ}
    (hx : x 0 ≠ x 1) (hz : z 0 ≠ z 1) (hx0 : ∀ j, x j ≠ 0) (hz0 : ∀ j, z j ≠ 0)
    (hxy : ∀ j j', x j ≠ y j') (hxz : ∀ j j', x j ≠ z j') (hzy : ∀ j j', z j ≠ y j')
    (hA : (fun j => (ports p j).rename (D.part p).node) = fun j => ⟨x j, z j⟩)
    (hB : (fun j => (ports q j).rename (D.part q).node) = fun j => ⟨z j, y j⟩)
    {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired (m := fun _ => 2) N D ports (fun j => ⟨x j, y j⟩) u) (V I : Fin 2 → ℝ)
    (hVI : N.netlist.DCPortBehavior (fun j => ⟨x j, y j⟩) u V I) :
    seriesConn
      ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
      ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0))
      V I := by
  have bx : ∀ j, x j ≤ N.netlist.nodes := fun j => (le_of_rename h hA j).1
  have bz : ∀ j, z j ≤ N.netlist.nodes := fun j => (le_of_rename h hA j).2
  have hG : ∀ j, (⟨x j, y j⟩ : Port).check N.netlist = true := fun j => by
    have h1 := bx j
    have h2 : y j ≤ N.netlist.nodes := (le_of_rename h hB j).2
    simp [Port.check, h1, h2]
  obtain ⟨Φ, J, hJ, hkcl, hV⟩ := (dcPortBehavior_iff_of_paired h hG hpaired V I).1 hVI
  have hP := (hJ p).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h p (hports p) hi
  have hQ := (hJ q).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h q (hports q) hi
  have hxi : ∀ a b, x a = x b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [hx, Ne.symm hx]
  have hzi : ∀ a b, z a = z b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [hz, Ne.symm hz]
  have kx : ∀ j, J p j = I j := by
    intro j
    have k := hkcl ⟨x j - 1, by have := bx j; have := hx0 j; omega⟩
    rw [sum_two hpq hall, hA, hB] at k
    simp only [show x j - 1 + 1 = x j by have := hx0 j; omega] at k
    rw [injection_eq_of_pos (P := fun j => ⟨x j, z j⟩) _ (fun j' => hxi j' j)
        (fun j' => (hxz j j').symm),
      injection_eq_zero (P := fun j => ⟨z j, y j⟩) _ (fun j' => ⟨(hxz j j').symm, (hxy j j').symm⟩),
      injection_eq_of_pos (P := fun j => ⟨x j, y j⟩) _ (fun j' => hxi j' j)
        (fun j' => (hxy j j').symm)] at k
    linarith
  have kz : ∀ j, J q j = J p j := by
    intro j
    have k := hkcl ⟨z j - 1, by have := bz j; have := hz0 j; omega⟩
    rw [sum_two hpq hall, hA, hB] at k
    simp only [show z j - 1 + 1 = z j by have := hz0 j; omega] at k
    rw [injection_eq_of_neg (P := fun j => ⟨x j, z j⟩) _ (fun j' => hzi j' j) (fun j' => hxz j' j),
      injection_eq_of_pos (P := fun j => ⟨z j, y j⟩) _ (fun j' => hzi j' j)
        (fun j' => (hzy j j').symm),
      injection_eq_zero (P := fun j => ⟨x j, y j⟩) _ (fun j' => ⟨hxz j' j, (hzy j j').symm⟩)] at k
    linarith
  have eP : J p = I := funext kx
  have eQ : J q = I := funext fun j => (kz j).trans (kx j)
  have hA' : ∀ j, Port.rename (D.part p).node (ports p j) = ⟨x j, z j⟩ := fun j => congrFun hA j
  have hB' : ∀ j, Port.rename (D.part q).node (ports q j) = ⟨z j, y j⟩ := fun j => congrFun hB j
  simp only [hA'] at hP
  simp only [hB'] at hQ
  refine ⟨_, _, eP ▸ hP, eQ ▸ hQ, ?_⟩
  ext j
  simp [hV]

/-- **Parallel wiring under Brune's condition.** Two parts wired in parallel at the same ports, port
`j` from `x j` to `z j` (the `z j` may be shared, or the ground). If the wiring keeps the port
currents paired (`Paired`), the DC port behaviour of the joined netlist is contained in the
parallel connection of the parts' behaviours. -/
theorem dcPortBehavior_le_parallelConn_of_paired (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q)
    {ports : Fin D.parts.length → Fin 2 → Port}
    (hports : ∀ r j, (ports r j).check (D.part r).netlist = true) {x z : Fin 2 → ℕ}
    (hx : x 0 ≠ x 1) (hx0 : ∀ j, x j ≠ 0) (hxz : ∀ j j', x j ≠ z j')
    (hA : (fun j => (ports p j).rename (D.part p).node) = fun j => ⟨x j, z j⟩)
    (hB : (fun j => (ports q j).rename (D.part q).node) = fun j => ⟨x j, z j⟩)
    {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired (m := fun _ => 2) N D ports (fun j => ⟨x j, z j⟩) u) (V I : Fin 2 → ℝ)
    (hVI : N.netlist.DCPortBehavior (fun j => ⟨x j, z j⟩) u V I) :
    parallelConn
      ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
      ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0))
      V I := by
  have bx : ∀ j, x j ≤ N.netlist.nodes := fun j => (le_of_rename h hA j).1
  have hG : ∀ j, (⟨x j, z j⟩ : Port).check N.netlist = true := fun j => by
    have h1 := bx j
    have h2 : z j ≤ N.netlist.nodes := (le_of_rename h hA j).2
    simp [Port.check, h1, h2]
  obtain ⟨Φ, J, hJ, hkcl, hV⟩ := (dcPortBehavior_iff_of_paired h hG hpaired V I).1 hVI
  have hP := (hJ p).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h p (hports p) hi
  have hQ := (hJ q).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h q (hports q) hi
  have hxi : ∀ a b, x a = x b ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [hx, Ne.symm hx]
  have kx : ∀ j, J p j + J q j = I j := by
    intro j
    have k := hkcl ⟨x j - 1, by have := bx j; have := hx0 j; omega⟩
    rw [sum_two hpq hall, hA, hB] at k
    simp only [show x j - 1 + 1 = x j by have := hx0 j; omega] at k
    rw [injection_eq_of_pos (P := fun j => ⟨x j, z j⟩) _ (fun j' => hxi j' j)
        (fun j' => (hxz j j').symm),
      injection_eq_of_pos (P := fun j => ⟨x j, z j⟩) _ (fun j' => hxi j' j)
        (fun j' => (hxz j j').symm),
      injection_eq_of_pos (P := fun j => ⟨x j, z j⟩) _ (fun j' => hxi j' j)
        (fun j' => (hxz j j').symm)] at k
    exact k
  have hV' : (fun j => potential Φ ((⟨x j, z j⟩ : Port)).pos -
      potential Φ ((⟨x j, z j⟩ : Port)).neg) = V := funext fun j => (hV j).symm
  have hA' : ∀ j, Port.rename (D.part p).node (ports p j) = ⟨x j, z j⟩ := fun j => congrFun hA j
  have hB' : ∀ j, Port.rename (D.part q).node (ports q j) = ⟨x j, z j⟩ := fun j => congrFun hB j
  simp only [hA'] at hP
  simp only [hB'] at hQ
  exact ⟨J p, J q, hV' ▸ hP, hV' ▸ hQ, funext fun j => (kx j).symm⟩

/-- **The parallel connection of two netlists referenced to a common ground.** Two parts whose
ports are referenced to the ground, wired terminal to terminal at nodes `x₁` and `x₂`: the joined
netlist, with its ports at the same nodes, has the DC port behaviour of the parallel connection
of the parts' behaviours. Brune's condition holds by `paired_of_groundReferenced`, so one
inclusion is `dcPortBehavior_le_parallelConn_of_paired`; the gluing of the parts' potentials gives
the other. -/
theorem dcPortBehavior_eq_parallelConn (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₁₂ : x₁ ≠ x₂)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, 0⟩, ⟨x₂, 0⟩] u =
      parallelConn
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have hx₁ : x₁ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 0).1
  have hx₂ : x₂ ≤ N.netlist.nodes := by simpa using (le_of_rename h hA 1).1
  have hGt := endpoints_of_sources (A := ![⟨x₁, 0⟩, ⟨x₂, 0⟩]) (B := ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (G := ![⟨x₁, 0⟩, ⟨x₂, 0⟩]) ![.inl 0, .inl 1] ![.inl 0, .inl 1]
    (by exact Fin.forall_fin_two.2 ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
    (by exact Fin.forall_fin_two.2 ⟨.inl rfl, .inl rfl⟩)
  have hxz : (fun j => (⟨![x₁, x₂] j, ![0, 0] j⟩ : Port)) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩] := by
    funext j; fin_cases j <;> rfl
  have hpaired : Paired (m := fun _ => 2) N D ports (fun j => ⟨![x₁, x₂] j, ![0, 0] j⟩) u :=
    hxz ▸ paired_of_groundReferenced h hgr fun j x hx hx0 => (hGt j x hx hx0).elim
      (fun h' => ⟨p, exists_terminal _ (hgr p) hA hx0 h'⟩)
      (fun h' => ⟨q, exists_terminal _ (hgr q) hB hx0 h'⟩)
  funext V I
  refine propext ⟨fun hVI => dcPortBehavior_le_parallelConn_of_paired h hpq hall
    (fun r => check_of_groundReferenced h (hgr r)) (x := ![x₁, x₂]) (z := ![0, 0]) h₁₂
    (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂]) (hA.trans hxz.symm) (hB.trans hxz.symm) hpaired V I
    (hxz ▸ hVI), fun hVI => (dcPortBehavior_iff_two h hpq hall hgr hA hB hGt V I).2 ?_⟩
  obtain ⟨I₁, I₂, hP, hQ, rfl⟩ := hVI
  let Φ : Fin N.netlist.nodes → ℝ := fun g =>
    if (g : ℕ) + 1 = x₁ then V 0 else if (g : ℕ) + 1 = x₂ then V 1 else 0
  have p₁ : potential Φ x₁ = V 0 := by
    rw [potential_of Φ h₁ hx₁]; simp [Φ, show x₁ - 1 + 1 = x₁ by omega]
  have p₂ : potential Φ x₂ = V 1 := by
    rw [potential_of Φ h₂ hx₂]; simp [Φ, show x₂ - 1 + 1 = x₂ by omega, Ne.symm h₁₂]
  have hV' : (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
      potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) = V := by
    ext j; fin_cases j <;> simp [p₁, p₂, potential_zero]
  refine ⟨Φ, I₁, I₂, hV' ▸ hP, hV' ▸ hQ, fun g => ?_, fun j => ?_⟩
  · simp only [injection_two, Pi.add_apply]
    ring
  · rw [← hV']

end TwoParts

/-! ### The direct check of Brune's condition -/

/-- The coefficient of the current of local branch `l` in the current that the port `p` is read
to carry: the terminal current at its positive terminal, or minus the terminal current at its
negative terminal when the positive one is the ground. -/
@[expose] def readCoeff (c : Netlist) (p : Port) (l : ℕ) : ℚ :=
  if p.pos ≠ 0 then (c.branch l).incidence p.pos else -(c.branch l).incidence p.neg

/-- The coefficient of the current of local branch `l` in the **circulating current** at local
node `x`: the terminal current at `x` minus the current that the ports, carrying the currents
read by `readCoeff`, inject at `x`. -/
@[expose] def residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x l : ℕ) : ℚ :=
  (c.branch l).incidence x -
    (List.ofFn fun j : Fin m => (ports j).incidence x * readCoeff c (ports j) l).sum

/-- The row, over the unknowns of the joined netlist `N` with its ports `G` driven, of the
circulating current of part `P` at its local node `x`: the part's branch currents are read at the
global positions of its branch map. -/
@[expose] def residualRow (N : Netlist) {n : ℕ} (G : Fin n → Port) (P : DecompositionPart)
    {m : ℕ} (ports : Fin m → Port) (x : ℕ) : List ℚ :=
  List.ofFn fun col : Fin (N.withPorts G).size =>
    if (N.withPorts G).nodes ≤ col ∧ (col : ℕ) - (N.withPorts G).nodes < N.branches.length then
      (List.ofFn fun l : Fin P.netlist.branches.length =>
        if P.branchMap.getD l 0 = (col : ℕ) - (N.withPorts G).nodes then
          residualCoeff P.netlist ports x l else 0).sum
    else 0

variable (N D) in
/-- **The direct check of Brune's condition**, with zero input. For every part `r` and every local
node `k + 1`, the certificate gives multipliers `w` (one per equation of the joined netlist with
its ports driven, `F z + b = 0`) with `wᵀ F` equal to the row of the circulating current and
`wᵀ b = 0`. Then the circulating current is `wᵀ F z = -wᵀ b = 0` at every operating point. -/
@[expose] def checkPaired {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) (W : List (List (List ℚ))) : Bool :=
  (List.finRange D.parts.length).all fun r => (List.finRange (D.part r).netlist.nodes).all fun k =>
    let c' := N.netlist.withPorts G
    let w := (W.getD r []).getD k []
    isZeroRows 1 c'.size (rowsMap₂ (· - ·) 1 c'.size (rowsMul 1 c'.size c'.size [w] c'.fRows)
        [residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)]) &&
      sumIsZero 1 (rowsMulVec 1 c'.size [w] c'.bList) []

variable (N D) in
/-- **The generator** (untrusted) of the multipliers for `checkPaired`: for each part and local
node, a solution of `Fᵀ w = row` by Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`). -/
@[expose] def pairedCert {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) : List (List (List ℚ)) :=
  let c' := N.netlist.withPorts G
  let Ft : RatTable := ⟨c'.size, c'.size, ListMatrix.transpose c'.size c'.fRows⟩
  (List.finRange D.parts.length).map fun r => (List.finRange (D.part r).netlist.nodes).map fun k =>
    ((ratSolve ⟨Ft, residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)⟩).solution
      ).getD []

private theorem getD_ofFn {k : ℕ} (e : Fin k → ℚ) (j : Fin k) : (List.ofFn e).getD j 0 = e j := by
  simp [List.getD_eq_getElem?_getD]

/-- The circulating current of a part at a local node, in terms of its terminal currents. -/
private theorem sum_residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x : ℕ)
    (i : Fin c.branches.length → ℝ) :
    ∑ l : Fin c.branches.length, (residualCoeff c ports x l : ℝ) * i l =
      c.terminalCurrent i x - Port.injection ports (fun j =>
        if (ports j).pos ≠ 0 then c.terminalCurrent i (ports j).pos
        else -c.terminalCurrent i (ports j).neg) x := by
  simp only [residualCoeff, readCoeff, List.sum_ofFn, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    sub_mul, Finset.sum_sub_distrib, Netlist.terminalCurrent, Port.injection, Netlist.branch_eq,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [Rat.cast_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The row of the circulating current, applied to the unknowns of the joined netlist with its
ports driven, is the circulating current of the restricted part currents. -/
private theorem residualRow_mulVec {G : Fin n → Port} (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (x : ℕ) {φ : Fin (N.netlist.withPorts G).nodes → ℝ}
    {i' : Fin (N.netlist.withPorts G).branches.length → ℝ} :
    (realOfRows 1 (N.netlist.withPorts G).size [residualRow N.netlist G (D.parts.get r) ports x]
        *ᵥ Fin.append φ i') 0 =
      ∑ l : Fin (D.part r).netlist.branches.length,
        (residualCoeff (D.part r).netlist ports x l : ℝ) *
        D.restrictCur (fun _ => Netlist.innerCurrents G i') r 0 l := by
  classical
  have hent : ∀ col : Fin (N.netlist.withPorts G).size,
      realOfRows 1 (N.netlist.withPorts G).size
          [residualRow N.netlist G (D.parts.get r) ports x] 0 col =
        ∑ l : Fin (D.part r).netlist.branches.length,
          if (N.netlist.withPorts G).nodes ≤ col ∧
              (col : ℕ) - (N.netlist.withPorts G).nodes < N.netlist.branches.length ∧
              (D.parts.get r).branchMap.getD l 0 = (col : ℕ) - (N.netlist.withPorts G).nodes
          then (residualCoeff (D.part r).netlist ports x l : ℝ) else 0 := by
    intro col
    simp only [realOfRows, Matrix.map_apply, ofLists_apply, ofList_apply, Fin.val_zero,
      List.getD_cons_zero, residualRow, getD_ofFn]
    split_ifs with hc
    · rw [List.sum_ofFn, Rat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (D.parts.get r).branchMap.getD l 0 = (col : ℕ) - (N.netlist.withPorts G).nodes
      · rw [ite_eq_left hl, ite_eq_left ⟨hc.1, hc.2, hl⟩]
        rfl
      · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2.2), Rat.cast_zero]
    · rw [Rat.cast_zero]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1⟩)]
  simp only [mulVec, dotProduct, hent, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [restrictCur, ite_mul, zero_mul]
  split_ifs with hb
  · have hb' : (D.parts.get r).branchMap.getD l 0 < N.netlist.branches.length := hb
    rw [Finset.sum_eq_single ⟨(N.netlist.withPorts G).nodes + (D.parts.get r).branchMap.getD l 0,
      by have := Netlist.length_withPorts (c := N.netlist) G; simp only [Netlist.size]; omega⟩]
    · rw [ite_eq_left ⟨by simp, by simpa using hb, by simp⟩]
      congr 1
      have h0 : (D.parts.get r).branchMap.getD l 0 < (N.netlist.withPorts G).branches.length := by
        have := Netlist.length_withPorts (c := N.netlist) G; omega
      exact Fin.append_right φ i' ⟨_, h0⟩
    · intro col _ hne
      rw [ite_eq_right]
      rintro ⟨h1, -, h3⟩
      exact hne (Fin.ext (by simp only; omega))
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun col _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h2, h3⟩
    exact hb (h3 ▸ h2)

/-- **Soundness of the direct check.** If `checkPaired` accepts a certificate, the wiring keeps
the parts' port currents paired at every DC operating point with zero input. -/
theorem paired_of_checkPaired (hN : N.netlist.check = true)
    {G : Fin n → Port} (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {W : List (List (List ℚ))} (hW : checkPaired N D ports G W = true) :
    Paired N D ports G 0 := by
  intro φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  refine ⟨fun j => if (ports r j).pos ≠ 0 then tc (ports r j).pos else -tc (ports r j).neg,
    fun k => ?_⟩
  obtain ⟨i', hi', hI'⟩ := Netlist.exists_withPorts_currents (c := N.netlist) G i I
  have hop' := (Netlist.isOperatingPoint_withPorts_iff hN hG).2 ⟨hi' ▸ hop, hI'⟩
  have hc' := Netlist.withPorts_check hN hG
  replace hop' := (Netlist.isOperatingPoint_iff hc').1 hop'
  erw [mulVec_zero, add_zero] at hop'
  simp only [checkPaired, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    at hW
  obtain ⟨h1, h2⟩ := hW r k
  have h1' := realOfRows_eq_zero h1
  rw [← realOfRows_sub, ← realOfRows_mul] at h1'
  have h2' : realOfRows 1 (N.netlist.withPorts G).size [((W.getD r []).getD k [])] *ᵥ
      realOfList _ (N.netlist.withPorts G).bList = 0 := by
    rw [realOfRows_mulVec]
    funext a
    have := sumIsZero_iff.1 h2 a a.is_lt
    simp only [List.getD_nil, add_zero] at this
    simp only [realOfList, ofList_apply, this, Rat.cast_zero, Pi.zero_apply]
  have key := congrArg (fun M => (M *ᵥ Fin.append (Fin.append φ I) i') 0) (sub_eq_zero.1 h1')
  beta_reduce at key
  erw [← mulVec_mulVec] at key
  erw [eq_neg_of_add_eq_zero_left hop', mulVec_neg, h2', neg_zero, residualRow_mulVec,
    hi'] at key
  have := sum_residualCoeff (D.part r).netlist (ports r) ((k : ℕ) + 1)
    (D.restrictCur (fun _ => i) r 0)
  rw [← key] at this
  simp only [Pi.zero_apply] at this
  linarith


end Text.Decomposition

end Cslib.Electrical
