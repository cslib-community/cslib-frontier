/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the differential half circuit)

import CslibFrontier.Languages.Electrical.MirrorSymmetry
import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
import CslibFrontier.Tactic.DecideParse

/-! # Tests: differential half circuits of two symmetric filters

Two fully differential filters are each read whole from netlist text, their mirror symmetry is
checked, and their differential half circuit (`Cslib.Electrical.Mirror.diffHalf`) is certified:
stability, the realization of the response from the first input port to the half output, and
pass and stop bands of its gain. `rc_response` and `lc_response` state the result for the full
circuit: for every trajectory of the whole filter that starts mirror-symmetric (for instance at
rest) and every input continuous on `[0, ∞)`, the differential output is twice the response of the
half circuit to the antisymmetric part `(u₀ - u₁) / 2` of the input. In particular the symmetric
part of the input does not reach the differential output.

* `rcText`: two sections of `1 kohm` in series per leg, `C1 = 10 nF` and `C2 = 4.7 nF` across
  the legs and `100 kohm` from each output to the ground. Its half circuit is `1 kohm`, `20 nF`,
  `1 kohm`, `9.4 nF` in parallel with `100 kohm`. Passband: `|H|² ≥ 9/10` (at least `-0.46 dB`)
  for `|ω| ≤ 6000 rad/s`; stopband: `|H|² ≤ 1/5000` (at most `-36.98 dB`) for
  `|ω| ≥ 630000 rad/s`.
* `lcText`: `50 ohm` source resistance and two `800 nH` inductors per leg, `330 pF` across the
  legs between them and a `100 ohm` load across the outputs. Its half circuit is a doubly
  terminated `50 ohm` third-order ladder `800 nH`, `660 pF`, `800 nH`, with DC gain `1/2`.
  Passband: `|H|² ≥ 6/25` (within `0.18 dB` of the DC gain) for `|ω| ≤ 30000000 rad/s`; stopband:
  `|H|² ≤ 1/50000` for `|ω| ≥ 315000000 rad/s` (about `50 MHz`).

Both filters keep the positive terminal of their crossing branches. `revNetlist` checks the other
orientation: a `2 ohm` resistor oriented `2 → 1` across the axis, with potentials `(-1, +1)` in
terminal order, carries full current `-1` and half current `+1` in its `1 ohm` half resistor
(`rev_half`). `pairNetlist`, two exchanged nodes and no branches, shows that the mode
decomposition does not determine the odd part: it has distinct odd trajectories with the same zero
input and initial potentials (`pair_odd_not_unique`).

The certificates were produced by an untrusted exact generator and are checked by the kernel
(`decide +kernel`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DifferentialHalfCircuit

open Set Matrix Complex Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

private theorem potential_const_zero {n : ℕ} (k : ℕ) :
    potential (fun _ : Fin n => (0 : ℝ)) k = 0 := by
  simp [potential]

private theorem potential_ground {n : ℕ} (f : Fin n → ℝ) : potential f 0 = 0 := by
  simp [potential]

private theorem append_zero {a b : ℕ} : Fin.append (0 : Fin a → ℝ) (0 : Fin b → ℝ) = 0 :=
  Fin.append_castAdd_natAdd (f := 0)

/-- **The response of a full filter from its certified half circuit**, shared by both filters.
For an input continuous on `[0, ∞)` and a trajectory of `c` that starts mirror-symmetric, the
differential output at a node `k` of side `A` is twice the response of the certified half circuit
(feedthrough and response kernel of `L`) to the antisymmetric part of the input. The certificate
has the zero operating point, and `L` is equal to its realization for the probe of `halfNode k`. -/
private theorem response_of_half {c : Netlist} {S : Mirror} (hS : S.check c = true)
    (hH : S.halfCheck c = true) {cert : NetlistCert} (hcert : cert.check (S.diffHalf c) = true)
    (hz : cert.z₀ = []) {k k' kh : ℕ} (hk : k < S.node k) (hk' : S.node k = k')
    (hkh : S.halfNode c k = kh) {L : RatLTI cert.dec.k c.inputs 1}
    (hL : (S.diffHalf c).sparseRealization cert.dec cert.real [.voltage kh 0] = L.toSystem)
    {u : ℝ → Fin c.inputs → ℝ} (hu : ContinuousOn u (Ici 0))
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin c.branches.length → ℝ}
    (h : c.IsTrajectoryOn u φ i (Ici 0))
    (hφ : S.mapPotential (φ 0) = φ 0) (hi : S.mapCurrent (i 0) = i 0) {t : ℝ} (ht : 0 ≤ t) :
    potential (φ t) k - potential (φ t) k' =
      2 * ((L.toSystem.D *ᵥ S.oddInput (u t)) 0 +
        (∫ s in 0..t, L.toSystem.responseKernel (t - s) *ᵥ S.oddInput (u s)) 0) := by
  have hh := h.diffHalf hS hH
  simp only [NetlistCert.check, Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨hc, hd⟩, he⟩, hz'⟩, -⟩ := hcert
  have hu' : ContinuousOn (fun t => S.oddInput (u t)) (Ici 0) := by
    have : ContinuousOn (fun t => S.mapInput (u t)) (Ici 0) := by
      refine continuousOn_pi.2 fun q => ?_
      by_cases hq : S.input q < c.inputs
      · simpa [Mirror.mapInput, inputValue, hq] using continuousOn_pi.1 hu ⟨_, hq⟩
      · simpa [Mirror.mapInput, inputValue, hq] using continuousOn_const
    exact (hu.sub this).div_const 2
  have key := hh.probe_sub_eq_integral_sparse hc hd he hz' [.voltage kh 0] hu' ?_ ht
  · have e := congrFun key (0 : Fin 1)
    rw [hL] at e
    change potential (S.halfPotential c (φ t)) kh - potential (S.halfPotential c (φ t)) 0 -
        (potential (fun j => realOfList (S.diffHalf c).size cert.z₀ (Fin.castAdd _ j)) kh -
          potential (fun j => realOfList (S.diffHalf c).size cert.z₀ (Fin.castAdd _ j)) 0) = _ at e
    rw [hz, realOfList_nil] at e
    simp only [Pi.zero_apply, potential_const_zero, potential_ground, sub_zero] at e
    rw [← hkh, Netlist.potential_halfPotential hS (φ t) hk.le, Mirror.oddPotential, hk',
      Pi.add_apply] at e
    have e' : (potential (φ t) k - potential (φ t) k') / 2 =
        (L.toSystem.D *ᵥ S.oddInput (u t)) 0 +
          (∫ s in 0..t, L.toSystem.responseKernel (t - s) *ᵥ S.oddInput (u s)) 0 := e
    linarith [e']
  · rw [Netlist.halfPotential_eq_zero hS hφ, Netlist.halfCurrent_eq_zero hi, hz, realOfList_nil,
      append_zero, sub_zero, mulVec_zero]


/-! ### The RC anti-alias filter -/

/-- The text of the filter. -/
def rcText : String := "fully differential RC anti-alias filter\n\
  VP inp 0 ac\n\
  VN inn 0 ac\n\
  R1P inp ap 1k\n\
  R1N inn an 1k\n\
  C1 ap an 10n\n\
  R2P ap bp 1k\n\
  R2N an bn 1k\n\
  C2 bp bn 4.7n\n\
  RBP bp 0 100k\n\
  RBN bn 0 100k\n\
  .probe v bp bn\n\
  .end\n"

/-- The netlist that `rcText` describes. -/
abbrev rcParsed : ParsedNetlist where
  netlist := { nodes := 6, inputs := 2
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨2, 0, .voltageSource 0 (some 1)⟩,
                 ⟨1, 3, .resistor 1000⟩,
                 ⟨2, 4, .resistor 1000⟩,
                 ⟨3, 4, .capacitor (1/100000000)⟩,
                 ⟨3, 5, .resistor 1000⟩,
                 ⟨4, 6, .resistor 1000⟩,
                 ⟨5, 6, .capacitor (47/10000000000)⟩,
                 ⟨5, 0, .resistor 100000⟩,
                 ⟨6, 0, .resistor 100000⟩] }
  probes := [.voltage 5 6]
  nodeNames := ["inp".toList, "inn".toList, "ap".toList, "an".toList, "bp".toList, "bn".toList]
  branchNames := ["VP".toList, "VN".toList, "R1P".toList, "R1N".toList, "C1".toList, "R2P".toList,
    "R2N".toList, "C2".toList, "RBP".toList, "RBN".toList]

theorem rcText_parse : parse rcText = .ok rcParsed := by decide_parse

/-- The mirror symmetry exchanging the two legs and the two input ports. -/
def rcMirror : Mirror := .ofNodes rcParsed.netlist [0, 2, 1, 4, 3, 6, 5] [1, 0]

theorem rcMirror_check :
    rcMirror.check rcParsed.netlist = true ∧ rcMirror.halfCheck rcParsed.netlist = true := by
  decide +kernel

/-- The differential half circuit. -/
abbrev rcHalf : Netlist := rcMirror.diffHalf rcParsed.netlist

/-- The certificate of the differential half circuit of `rcText`. -/
def rcCert : NetlistCert where
  dec := {
    k := 2
    r := 7
    T := [[(7, 1)], [(5, 1)], [(8, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(4, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(6, 1)], [(1, 1)], [(3, 1)], [(0, 1)], [(2, 1)]]
    U := [[(8, 1)], [(1, 1)], [(0, 1)], [(4, 1)], [(6, 1)], [(5, 1)], [(3, 1)], [(7, 1)], [(2, 1)]]
    Uᵢ := [[(2, 1)], [(1, 1)], [(8, 1)], [(6, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(7, 1)], [(0, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (47/5000000000 : ℚ))], [(1, (1/50000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(1, (1/1000 : ℚ)), (3, 1)], [(4, 1)], [(0,
    (1/100000 : ℚ)), (1, (-1/1000 : ℚ)), (5, 1)], [(6, 1)]]
    UF := [[(0, (-100000))], [(1, (-1000))], [(2, (-1)), (4, (-1))], [(3, (-1)), (4, 1)], [(4,
    (-1000)), (6, 1)], [(5, (-1))], [(6, (-1))]]
    K := [[(0, (-1/100000 : ℚ))], [(0, (1/1000 : ℚ)), (1, (-1/1000 : ℚ))], [(1, (-1/1000 : ℚ))],
    [(0, (-1/1000 : ℚ)), (1, (1/500 : ℚ))], [(1, (1/1000 : ℚ))], [(0, (101/100000 : ℚ)), (1,
    (-1/1000 : ℚ))], []]
    A := [[(-5050000/47 : ℚ), (5000000/47 : ℚ)], [50000, -100000]] }
  real := { W := [[], [], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [],
    [(0, (-1))]]
            B := [[], [(0, 50000)]] }
  z₀ := []
  P := [[(8755739/1099511627776 : ℚ), (15640815/2199023255552 : ℚ)],
    [(15640815/2199023255552 : ℚ), (13817141/1099511627776 : ℚ)]]
  lyap := ⟨⟨[[1], [(15640815/17511478 : ℚ), 1]], [(8755739/1099511627776 : ℚ),
    (239282027424571/38508147361087225856 : ℚ)]⟩,
    ⟨[[1], [(-129/2067081946 : ℚ), 1]], [(3229815540625/3229815406592 : ℚ),
    (13352587238046457796875/13352586231757945176064 : ℚ)]⟩⟩

theorem rcCert_check : rcCert.check rcHalf = true := by decide +kernel

/-- The probe of the half circuit: the potential of the node of the positive output. -/
abbrev rcProbes : List Probe := [.voltage 3 0]

/-- The checked realization of the half circuit as a rational model. -/
def rcLTI : RatLTI 2 2 1 where
  A := rcCert.dec.A
  B := [[0, 0], [50000, 0]]
  C := [[1, 0]]
  D := [[0, 0]]

theorem rc_rows :
    eqSparse rcCert.real.B (sparseOfRows rcLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows rcCert.dec (rcHalf.probeSparse rcProbes))
        (sparseOfRows rcLTI.C) = true ∧
      eqSparse (rcCert.real.feedthroughRows rcCert.dec (rcHalf.probeSparse rcProbes))
        (sparseOfRows rcLTI.D) = true := by
  decide +kernel

theorem rc_realization :
    rcHalf.sparseRealization rcCert.dec rcCert.real rcProbes = rcLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem,
    realOfSparse_eq_of_eqSparse rc_rows.1, realOfSparse_eq_of_eqSparse rc_rows.2.1,
    realOfSparse_eq_of_eqSparse rc_rows.2.2, realOfSparse_sparseOfRows]
  rfl

theorem rc_pass : rcLTI.gainGe 0 0 ⟨0, some 6000⟩ (9 / 10) = true := by decide +kernel

theorem rc_stop : rcLTI.gainLe 0 0 ⟨630000, none⟩ (1 / 5000) = true := by decide +kernel

/-- **Pass and stop bands of the differential gain.** -/
theorem rc_bands (ω : ℝ) :
    (|ω| ≤ 6000 →
        ((9 / 10 : ℚ) : ℝ) ≤ ‖rcLTI.toSystem.transferFunction (ω * I) 0 0‖ ^ 2) ∧
      (630000 ≤ |ω| →
        ‖rcLTI.toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ≤ ((1 / 5000 : ℚ) : ℝ)) :=
  ⟨fun h => rcLTI.le_sq_norm_of_gainGe rc_pass ⟨by simp, by simpa using h⟩,
    fun h => rcLTI.sq_norm_le_of_gainLe rc_stop ⟨by simpa using h, by simp⟩⟩

/-- **The response of the full filter.** For an input `u` continuous on `[0, ∞)` and a trajectory
of the whole filter that starts mirror-symmetric, the differential output is twice the response of
the certified half circuit (direct feedthrough and response kernel of `rcLTI`) to the
antisymmetric part of the input. -/
theorem rc_response {u : ℝ → Fin 2 → ℝ} (hu : ContinuousOn u (Ici 0))
    {φ : ℝ → Fin rcParsed.netlist.nodes → ℝ} {i : ℝ → Fin rcParsed.netlist.branches.length → ℝ}
    (h : rcParsed.netlist.IsTrajectoryOn u φ i (Ici 0))
    (hφ : rcMirror.mapPotential (φ 0) = φ 0) (hi : rcMirror.mapCurrent (i 0) = i 0)
    {t : ℝ} (ht : 0 ≤ t) :
    potential (φ t) 5 - potential (φ t) 6 =
      2 * ((rcLTI.toSystem.D *ᵥ rcMirror.oddInput (u t)) 0 +
        (∫ s in 0..t, rcLTI.toSystem.responseKernel (t - s) *ᵥ rcMirror.oddInput (u s)) 0) :=
  response_of_half rcMirror_check.1 rcMirror_check.2 rcCert_check rfl (k := 5) (by decide)
    (by decide) (by decide) rc_realization hu h hφ hi ht


/-! ### The LC low-pass filter -/

/-- The text of the filter. -/
def lcText : String := "differential LC low-pass, 100 ohm differential terminations\n\
  VP inp 0 ac\n\
  VN inn 0 ac\n\
  RSP inp ap 50\n\
  RSN inn an 50\n\
  L1P ap bp 800n\n\
  L1N an bn 800n\n\
  C1 bp bn 330p\n\
  L2P bp cp 800n\n\
  L2N bn cn 800n\n\
  RL cp cn 100\n\
  .probe v cp cn\n\
  .end\n"

/-- The netlist that `lcText` describes. -/
abbrev lcParsed : ParsedNetlist where
  netlist := { nodes := 8, inputs := 2
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨2, 0, .voltageSource 0 (some 1)⟩,
                 ⟨1, 3, .resistor 50⟩,
                 ⟨2, 4, .resistor 50⟩,
                 ⟨3, 5, .inductor (1/1250000)⟩,
                 ⟨4, 6, .inductor (1/1250000)⟩,
                 ⟨5, 6, .capacitor (33/100000000000)⟩,
                 ⟨5, 7, .inductor (1/1250000)⟩,
                 ⟨6, 8, .inductor (1/1250000)⟩,
                 ⟨7, 8, .resistor 100⟩] }
  probes := [.voltage 7 8]
  nodeNames := ["inp".toList, "inn".toList, "ap".toList, "an".toList, "bp".toList, "bn".toList,
    "cp".toList, "cn".toList]
  branchNames := ["VP".toList, "VN".toList, "RSP".toList, "RSN".toList, "L1P".toList, "L1N".toList,
    "C1".toList, "L2P".toList, "L2N".toList, "RL".toList]

theorem lcText_parse : parse lcText = .ok lcParsed := by decide_parse

/-- The mirror symmetry exchanging the two legs and the two input ports. -/
def lcMirror : Mirror := .ofNodes lcParsed.netlist [0, 2, 1, 4, 3, 6, 5, 8, 7] [1, 0]

theorem lcMirror_check :
    lcMirror.check lcParsed.netlist = true ∧ lcMirror.halfCheck lcParsed.netlist = true := by
  decide +kernel

/-- The differential half circuit. -/
abbrev lcHalf : Netlist := lcMirror.diffHalf lcParsed.netlist

/-- The certificate of the differential half circuit of `lcText`. -/
def lcCert : NetlistCert where
  dec := {
    k := 3
    r := 7
    T := [[(7, 1)], [(6, 1)], [(8, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5,
    1)], [(9, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(1, 1)], [(0, 1)], [(2,
    1)], [(9, 1)]]
    U := [[(7, 1)], [(8, 1)], [(0, 1)], [(9, 1)], [(3, 1)], [(4, 1)], [(1, 1)], [(5, 1)], [(2,
    1)], [(6, 1)]]
    Uᵢ := [[(2, 1)], [(6, 1)], [(8, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(9, 1)], [(0, 1)], [(1,
    1)], [(3, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, (33/50000000000 : ℚ))], [(1, (1/1250000 : ℚ))], [(2, (1/1250000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(1, (-50)), (4, (-1)), (5, 1)],
    [(3, 50), (6, 1)]]
    UF := [[(0, (-1)), (1, (-1))], [(1, 1)], [(2, (-1))], [(3, (-1))], [(4, (-1))], [(5, (-1))],
    [(6, 1)]]
    K := [[(1, 1)], [(1, (-1))], [(1, (-1)), (2, 1)], [(2, (-1))], [], [(1, 50)], [(2, (-50))]]
    A := [[0, (50000000000/33 : ℚ), (-50000000000/33 : ℚ)], [-1250000, -62500000, 0], [1250000,
    0, -62500000]] }
  real := { W := [[], [], [], [], [(0, (-1))], [(0, (-1))], []]
            B := [[], [(0, 1250000)], []] }
  z₀ := []
  P := [[(2287913/140737488355328 : ℚ), (14073749/70368744177664 : ℚ),
    (-14073749/70368744177664 : ℚ)], [(14073749/70368744177664 : ℚ),
    (10679523/2199023255552 : ℚ), (-10661931/2199023255552 : ℚ)],
    [(-14073749/70368744177664 : ℚ), (-10661931/2199023255552 : ℚ), (10679523/2199023255552 : ℚ)]]
  lyap := ⟨⟨[[1], [(28147498/2287913 : ℚ), 1], [(-28147498/2287913 : ℚ),
    (-192226717725047/192870701172983 : ℚ), 1]], [(2287913/140737488355328 : ℚ),
    (192870701172983/80498782298875887616 : ℚ),
    (423414612078383985/26507947324625626360446976 : ℚ)]⟩,
    ⟨[[1], [(637/928867434 : ℚ), 1], [(-637/928867434 : ℚ),
    (2972376194569/862782603087203831 : ℚ), 1]], [(1099511640625/1099511627776 : ℚ),
    (67404890866187799296875/67405835926800112287744 : ℚ),
    (1852785554622567741345703125/1852811531908644545115455488 : ℚ)]⟩⟩

theorem lcCert_check : lcCert.check lcHalf = true := by decide +kernel

/-- The probe of the half circuit: the potential of the node of the positive output. -/
abbrev lcProbes : List Probe := [.voltage 4 0]

/-- The checked realization of the half circuit as a rational model. -/
def lcLTI : RatLTI 3 2 1 where
  A := lcCert.dec.A
  B := [[0, 0], [1250000, 0], [0, 0]]
  C := [[0, 0, 50]]
  D := [[0, 0]]

theorem lc_rows :
    eqSparse lcCert.real.B (sparseOfRows lcLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows lcCert.dec (lcHalf.probeSparse lcProbes))
        (sparseOfRows lcLTI.C) = true ∧
      eqSparse (lcCert.real.feedthroughRows lcCert.dec (lcHalf.probeSparse lcProbes))
        (sparseOfRows lcLTI.D) = true := by
  decide +kernel

theorem lc_realization :
    lcHalf.sparseRealization lcCert.dec lcCert.real lcProbes = lcLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem,
    realOfSparse_eq_of_eqSparse lc_rows.1, realOfSparse_eq_of_eqSparse lc_rows.2.1,
    realOfSparse_eq_of_eqSparse lc_rows.2.2, realOfSparse_sparseOfRows]
  rfl

theorem lc_pass : lcLTI.gainGe 0 0 ⟨0, some 30000000⟩ (6 / 25) = true := by decide +kernel

theorem lc_stop : lcLTI.gainLe 0 0 ⟨315000000, none⟩ (1 / 50000) = true := by decide +kernel

/-- **Pass and stop bands of the differential gain.** -/
theorem lc_bands (ω : ℝ) :
    (|ω| ≤ 30000000 →
        ((6 / 25 : ℚ) : ℝ) ≤ ‖lcLTI.toSystem.transferFunction (ω * I) 0 0‖ ^ 2) ∧
      (315000000 ≤ |ω| →
        ‖lcLTI.toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ≤ ((1 / 50000 : ℚ) : ℝ)) :=
  ⟨fun h => lcLTI.le_sq_norm_of_gainGe lc_pass ⟨by simp, by simpa using h⟩,
    fun h => lcLTI.sq_norm_le_of_gainLe lc_stop ⟨by simpa using h, by simp⟩⟩

/-- **The response of the full filter.** For an input `u` continuous on `[0, ∞)` and a trajectory
of the whole filter that starts mirror-symmetric, the differential output is twice the response of
the certified half circuit (direct feedthrough and response kernel of `lcLTI`) to the
antisymmetric part of the input. -/
theorem lc_response {u : ℝ → Fin 2 → ℝ} (hu : ContinuousOn u (Ici 0))
    {φ : ℝ → Fin lcParsed.netlist.nodes → ℝ} {i : ℝ → Fin lcParsed.netlist.branches.length → ℝ}
    (h : lcParsed.netlist.IsTrajectoryOn u φ i (Ici 0))
    (hφ : lcMirror.mapPotential (φ 0) = φ 0) (hi : lcMirror.mapCurrent (i 0) = i 0)
    {t : ℝ} (ht : 0 ≤ t) :
    potential (φ t) 7 - potential (φ t) 8 =
      2 * ((lcLTI.toSystem.D *ᵥ lcMirror.oddInput (u t)) 0 +
        (∫ s in 0..t, lcLTI.toSystem.responseKernel (t - s) *ᵥ lcMirror.oddInput (u s)) 0) :=
  response_of_half lcMirror_check.1 lcMirror_check.2 lcCert_check rfl (k := 7) (by decide)
    (by decide) (by decide) lc_realization hu h hφ hi ht

/-! ### A crossing branch that keeps its negative terminal -/

/-- Two ideal sources drive nodes `1` and `2` from the input ports, and a `2 ohm` resistor oriented
from node `2` to node `1` crosses the axis of the symmetry that exchanges the two nodes. The half
circuit keeps node `1`, the negative terminal of the resistor. -/
abbrev revNetlist : Netlist where
  nodes := 2
  inputs := 2
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨2, 0, .voltageSource 0 (some 1)⟩,
    ⟨2, 1, .resistor 2⟩]

/-- The symmetry exchanging the two nodes, the two sources and the two input ports, and mapping
the resistor to itself flipped. -/
def revMirror : Mirror := ⟨[0, 2, 1], [1, 0, 2], [false, false, true], [1, 0]⟩

theorem revMirror_check :
    revMirror.check revNetlist = true ∧ revMirror.halfCheck revNetlist = true := by
  decide +kernel

/-- The half circuit: the source on the kept node and a `1 ohm` resistor from it to the ground. -/
theorem revHalf_eq :
    revMirror.diffHalf revNetlist =
      (⟨1, 2, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 0, .resistor 1⟩]⟩ : Netlist) := by
  simp only [Mirror.diffHalf, Netlist.mk.injEq]
  decide +kernel

/-- With inputs `(1, -1)`, potentials `(-1, +1)` in the resistor's terminal order (node `2` at
`-1`, node `1` at `+1`) and resistor current `-1` form a trajectory of the full circuit. -/
theorem rev_full :
    revNetlist.IsTrajectoryOn (fun _ => ![1, -1]) (fun _ => ![1, -1]) (fun _ => ![-1, 1, -1])
      univ := by
  refine ⟨fun _ _ k => ?_, fun _ _ b => ?_⟩
  · fin_cases k <;> simp [Branch.incidence, Fin.sum_univ_three]
  · fin_cases b <;> norm_num [Element.Law, potential, inputValue]

/-- **The reversed crossing case.** The half potential is `(1 - (-1)) / 2 = 1`, and the current of
the `1 ohm` half resistor is `+1`: the odd part `-1` of the resistor current, negated because the
kept node is the negative terminal. -/
theorem rev_half :
    revMirror.halfPotential revNetlist ![1, -1] ⟨0, by decide⟩ = 1 ∧
      revMirror.halfCurrent revNetlist ![-1, 1, -1] ⟨1, by decide⟩ = 1 ∧
      (revMirror.diffHalf revNetlist).IsTrajectoryOn (fun _ => revMirror.oddInput ![1, -1])
        (fun _ => revMirror.halfPotential revNetlist ![1, -1])
        (fun _ => revMirror.halfCurrent revNetlist ![-1, 1, -1]) univ := by
  have hside : (revMirror.sideNodes revNetlist).getD 0 0 = 1 := by decide
  have hbr : (revMirror.sideBranches revNetlist).getD 1 0 = 2 := by decide
  have hsign : revMirror.halfSign revNetlist 2 = -1 := by
    unfold Mirror.halfSign
    split_ifs with h
    · rfl
    · exact absurd (by decide) h
  refine ⟨?_, ?_, rev_full.diffHalf revMirror_check.1 revMirror_check.2⟩
  · simp only [Mirror.halfPotential, hside, Mirror.oddPotential,
      show revMirror.node 1 = 2 from rfl, potential]
    norm_num
  · simp only [Mirror.halfCurrent, hbr, hsign, Mirror.oddCurrent, Mirror.sign, Mirror.current,
      show revMirror.branch 2 = 2 from rfl, show revMirror.flip 2 = true from rfl]
    norm_num

/-! ### The odd part is not determined by the input and the initial state -/

/-- Two nodes and no branches. -/
abbrev pairNetlist : Netlist := { nodes := 2, inputs := 0, branches := [] }

/-- The symmetry exchanging the two nodes. -/
def pairMirror : Mirror := ⟨[0, 2, 1], [], [], []⟩

theorem pairMirror_check : pairMirror.check pairNetlist = true := by decide +kernel

/-- Every pair of potentials is a trajectory of the branchless netlist. -/
theorem pair_isTrajectoryOn (φ : ℝ → Fin 2 → ℝ) :
    pairNetlist.IsTrajectoryOn (fun _ => 0) φ (fun _ => 0) (Ici 0) :=
  ⟨fun _ _ _ => by simp, fun _ _ b => b.elim0⟩

/-- **No uniqueness.** `φ = 0` and `φ t = (t, -t)` are both odd trajectories (`P φ = -φ`, so each
is its own odd part) with the same zero input, zero currents and zero initial potentials, but
they differ at `t = 1`. So `IsTrajectoryOn.modes` alone does not determine the odd part from the
antisymmetric input and the initial state. -/
theorem pair_odd_not_unique :
    ∃ φ₁ φ₂ : ℝ → Fin 2 → ℝ,
      pairNetlist.IsTrajectoryOn (fun _ => 0) φ₁ (fun _ => 0) (Ici 0) ∧
      pairNetlist.IsTrajectoryOn (fun _ => 0) φ₂ (fun _ => 0) (Ici 0) ∧
      (∀ t, pairMirror.mapPotential (φ₁ t) = -φ₁ t) ∧
      (∀ t, pairMirror.mapPotential (φ₂ t) = -φ₂ t) ∧ φ₁ 0 = φ₂ 0 ∧ φ₁ 1 ≠ φ₂ 1 := by
  refine ⟨fun _ => 0, fun t => ![t, -t], pair_isTrajectoryOn _, pair_isTrajectoryOn _,
    fun t => ?_, fun t => ?_, ?_, ?_⟩
  · funext j
    simp [Mirror.mapPotential, potential]
  · funext j
    fin_cases j <;> simp [Mirror.mapPotential, potential, Mirror.node, pairMirror]
  · funext j
    fin_cases j <;> simp
  · intro h
    have := congrFun h 0
    norm_num at this

end CslibFrontierTests.DifferentialHalfCircuit
