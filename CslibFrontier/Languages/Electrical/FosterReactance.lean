/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PhasorCircuit
public import CslibFrontier.Languages.Electrical.PortImmittance
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The reactance slope of lossless one-ports, and a negative certificate

## Impedance of a one-port

A one-port `c` with port `p` has **impedance `z` at `s`** (`Cslib.Electrical.Netlist.ImpedanceAt`)
when its phasor port behaviour (`Netlist.PhasorPortBehavior` of
`CslibFrontier.Languages.Electrical.PhasorCircuit`) has a solution with unit port current and
every solution has port voltage `z` times its port current: each port current has exactly one port
voltage, the convention of `Netlist.exists_impedance_of_unique` for DC port behaviours. A
rational impedance `F` (`Cslib.Electrical.Immittance`) is **realized** by the one-port
(`Netlist.RealizesImpedance`) when its denominator polynomial is nonzero and `c` has impedance
`F (s)` at every `s` with `Re s ≥ 0` and `den (s) ≠ 0`, except at finitely many points (an
internal resonance on the imaginary axis can leave the driven netlist without a unit-current
solution there). The weaker this hypothesis, the stronger the impossibility results below.

## The reactance slope

For a lossless netlist (`Netlist.isLC`: capacitors and inductors with positive values), the energy
identity `z = s Σ_L L |i|² + conj(s) Σ_C C |v|²` of a unit-current solution
(`Netlist.ImpedanceAt.exists_eq`) gives at once:

* `Re s · |z| ≤ |s| · Re z` on `Re s ≥ 0`, and `Re z = 0` on the imaginary axis
  (`Netlist.ImpedanceAt.re_bounds`): a lossless one-port is positive real and purely reactive;
* `Z (-s) = -Z (s)` (`Netlist.ImpedanceAt.neg`, by negating the potentials of the netlist's
  nodes).

For a realization of `F` and a positive frequency `ω` with `den (i ω) ≠ 0`:

* `Re F (i ω) = 0` (`Netlist.RealizesImpedance.re_eval_eq_zero`), also at the exceptional points,
  by continuity;
* the reactance `X (ω) = Im F (i ω)` has derivative `X' (ω) = Re F' (i ω)`, and
  `X' (ω) ≥ |X (ω)| / ω` (`Netlist.RealizesImpedance.exists_hasDerivAt_reactance`): the one-sided
  derivative of `Re F` in the direction of `Re s` at `i ω`, where `Re F = 0`, is at least the limit
  of `|F (s)| / |s|`;
* on a band `[ω₁, ω₂] ⊂ (0, ∞)` without poles, `X (ω₁) < X (ω₂)`, unless `X` vanishes at both ends
  (`Netlist.RealizesImpedance.reactance_lt`): `X` is monotone, and if it is constant on the band
  its derivative `0` forces `X = 0` there.

Monotonicity of the reactance is part of Foster's reactance theorem as usually stated (cited from
memory, unchecked; see References). The bound `X' ≥ |X| / ω` and its proof are not taken from a
source. The classical statement adds that the poles and zeros of `F` are simple and alternate on
the imaginary axis, which needs the partial-fraction (synthesis) form and is not proved here
(cslib-community/cslib-frontier#11877). `CslibFrontier.Languages.Electrical.LosslessBank` proves
the monotonicity for one explicit family, parallel banks of series L–C branches.

## The negative certificate

A `Cslib.Electrical.FosterWitness` is a rational frequency `ω` with `Re F (i ω) ≠ 0`, or rational
`0 < ω₁ < ω₂` with no pole of `F` on `[ω₁, ω₂]` (checked by `Immittance.checkOn`) and
`X (ω₂) < X (ω₁)`, or `X (ω₂) ≤ X (ω₁) ≠ 0`. `Immittance.fosterRefutes` checks it by rational
arithmetic, so a client closes it with `decide +kernel`, and
`Netlist.not_realizesImpedance_of_fosterRefutes` proves that then no lossless netlist realizes `F`,
at any port.

## Main definitions

* `Cslib.Electrical.Netlist.ImpedanceAt`, `Cslib.Electrical.Netlist.RealizesImpedance`.
* `Cslib.Electrical.FosterWitness`, `Cslib.Electrical.Immittance.reactanceAt`,
  `Cslib.Electrical.Immittance.fosterRefutes`.

## Main results

* `Cslib.Electrical.Netlist.ImpedanceAt.re_bounds`, `Cslib.Electrical.Netlist.ImpedanceAt.neg`.
* `Cslib.Electrical.Netlist.RealizesImpedance.exists_hasDerivAt_reactance`,
  `Cslib.Electrical.Netlist.RealizesImpedance.reactance_lt`.
* `Cslib.Electrical.Netlist.not_realizesImpedance_of_fosterRefutes`.

## References

* [DesoerKuh1969], Ch. 9, §5.3, Case 4 (p. 400): the driving-point impedance of an LC one-port is
  purely imaginary at every `ω`.
* [Brune1931], Part I, §2, p. 192: Foster's conditions on the impedance of a purely reactive
  network (poles and zeros pure imaginary and mutually separating), citing [Foster1924]. Foster's
  paper itself was not consulted; its monotonicity statement is cited from memory (unchecked).
  The slope bound and its proof here are not taken from either source.
-/

public section

open Complex ComplexConjugate Polynomial Filter Topology Set Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist)

/-- The one-port `c` with port `p` has **impedance `z` at `s`**: a phasor solution with unit port
current exists, and every phasor solution has port voltage `z` times its port current. -/
@[expose] def ImpedanceAt (p : Port) (s z : ℂ) : Prop :=
  c.PhasorPortBehavior (fun _ : Fin 1 => p) s (fun _ => z) (fun _ => 1) ∧
    ∀ V I : Fin 1 → ℂ, c.PhasorPortBehavior (fun _ : Fin 1 => p) s V I → V 0 = z * I 0

/-- The one-port `c` with port `p` **realizes** the rational impedance `F`: the denominator of `F`
is not the zero polynomial, and `c` has impedance `F (s)` at every `s` of the closed right
half-plane where `den (s) ≠ 0`, except at finitely many points. -/
@[expose] def RealizesImpedance (p : Port) (F : Immittance) : Prop :=
  ofCoeffList F.den ≠ 0 ∧ ∃ T : Set ℂ, T.Finite ∧
    ∀ s, 0 ≤ s.re → s ∉ T → aeval s (ofCoeffList F.den) ≠ 0 → c.ImpedanceAt p s (F.eval s)

variable {c}

/-- **The impedance of a lossless one-port** is `s a + conj(s) b` with `a, b ≥ 0` (the inductor
and capacitor sums of a unit-current solution). -/
theorem ImpedanceAt.exists_eq (hc : c.isLC = true) {p : Port} {s z : ℂ}
    (h : c.ImpedanceAt p s z) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = s * a + conj s * b := by
  obtain ⟨⟨φ, i, hφ, hV⟩, -⟩ := h
  have hE := hφ.sum_port_mul_conj (isRLC_of_isLC hc)
  obtain ⟨hV0, hI0⟩ := hV 0
  rw [Fin.sum_univ_one, ← hV0, ← hI0, map_one, mul_one, lossSum_withPorts_eq_zero hc,
    ofReal_zero, zero_add] at hE
  exact ⟨_, _, inductorSum_withPorts_nonneg (isRLC_of_isLC hc) i,
    capacitorSum_withPorts_nonneg (isRLC_of_isLC hc) φ, hE⟩

/-- On the closed right half-plane, a lossless one-port's impedance satisfies
`Re(s) |z| ≤ |s| Re(z)`; on the imaginary axis, `Re z = 0`. -/
theorem ImpedanceAt.re_bounds (hc : c.isLC = true) {p : Port} {s z : ℂ}
    (h : c.ImpedanceAt p s z) (hs : 0 ≤ s.re) :
    s.re * ‖z‖ ≤ ‖s‖ * z.re ∧ (s.re = 0 → z.re = 0) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_eq hc
  have hre : (s * a + conj s * b).re = s.re * (a + b) := by
    simp [mul_re]; ring
  refine ⟨?_, fun h0 => by rw [hre, h0, zero_mul]⟩
  rw [hre]
  have hn : ‖s * a + conj s * b‖ ≤ ‖s‖ * (a + b) := by
    calc ‖s * a + conj s * b‖ ≤ ‖s * a‖ + ‖conj s * b‖ := norm_add_le _ _
      _ = ‖s‖ * (a + b) := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
  nlinarith [mul_le_mul_of_nonneg_left hn hs]

/-! #### Oddness: `Z (-s) = -Z (s)` -/

variable {n : ℕ} {ports : Fin n → Port}

/-- Negate the potentials of the nodes of `c`, keep those of the port nodes. -/
private def flipInner (c : Netlist) (φ : Fin (c.withPorts ports).nodes → ℂ) :
    Fin (c.withPorts ports).nodes → ℂ :=
  fun k => if k.val < c.nodes then -φ k else φ k

private theorem potential_flipInner (φ : Fin (c.withPorts ports).nodes → ℂ) {p : ℕ}
    (hp : p ≤ c.nodes) : potential (flipInner c φ) p = -potential φ p := by
  unfold potential flipInner
  by_cases h : p ≠ 0 ∧ p - 1 < (c.withPorts ports).nodes
  · have : p - 1 < c.nodes := by omega
    simp [h, this]
  · simp [h]

private theorem potential_flipInner_port (φ : Fin (c.withPorts ports).nodes → ℂ) (k : ℕ) :
    potential (flipInner c φ) (c.portNode k) = potential φ (c.portNode k) := by
  unfold potential flipInner portNode
  simp

/-- For a well-formed lossless netlist, negating the potentials of its own nodes maps phasor
solutions of the driven netlist at `s` to phasor solutions at `-s`, with the same port currents
and negated port voltages. -/
private theorem IsPhasor.flip (hc : c.isLC = true) (hck : c.check = true) {s : ℂ}
    {φ : Fin (c.withPorts ports).nodes → ℂ} {i : Fin (c.withPorts ports).branches.length → ℂ}
    (h : (c.withPorts ports).IsPhasor s 0 φ i) :
    (c.withPorts ports).IsPhasor (-s) 0 (flipInner c φ) i := by
  refine ⟨h.kcl, fun b => ?_⟩
  have hl := h.law b
  obtain ⟨b, hb⟩ := b
  rcases Nat.lt_or_ge b c.branches.length with hb' | hb'
  · have hlc := List.all_eq_true.1 hc _ (List.get_mem c.branches ⟨b, hb'⟩)
    have hck' := List.all_eq_true.1 hck _ (List.get_mem c.branches ⟨b, hb'⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck'
    have hv : (c.withPorts ports).branchVoltage (flipInner c φ) ⟨b, hb⟩ =
        -(c.withPorts ports).branchVoltage φ ⟨b, hb⟩ := by
      simp only [branchVoltage, get_withPorts_left ports hb' hb, potential_flipInner φ hck'.1.1,
        potential_flipInner φ hck'.1.2]
      ring
    rw [hv]
    rw [get_withPorts_left ports hb' hb] at hl ⊢
    generalize (c.branches.get ⟨b, hb'⟩).elem = e at hl hlc ⊢
    cases e <;>
      simp only [Element.isLC, Bool.false_eq_true] at hlc <;>
      simp only [Element.PhasorLaw] at hl ⊢ <;> rw [hl] <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k, b = c.branches.length + k := ⟨b - c.branches.length, by omega⟩
    have hk : k < n := by have := hb; rw [length_withPorts] at this; omega
    rw [get_withPorts_right ports ⟨k, hk⟩ hb] at hl ⊢
    simp only [Element.PhasorLaw] at hl ⊢
    rw [hl, potential_flipInner_port]
    simp [potential]

/-- Flipping a one-port behaviour: a port behaviour at `s` with voltage `V` gives one at `-s` with
voltage `-V` and the same current. -/
private theorem PhasorPortBehavior.flip (hc : c.isLC = true) (hck : c.check = true) {p : Port}
    (hp : p.pos ≤ c.nodes ∧ p.neg ≤ c.nodes) {s : ℂ} {V I : Fin 1 → ℂ}
    (h : c.PhasorPortBehavior (fun _ => p) s V I) :
    c.PhasorPortBehavior (fun _ => p) (-s) (fun k => -V k) I := by
  obtain ⟨φ, i, hφ, hV⟩ := h
  refine ⟨flipInner c φ, i, hφ.flip hc hck, fun k => ?_⟩
  obtain ⟨hV0, hI0⟩ := hV k
  simp only at hV0 hI0 ⊢
  rw [potential_flipInner φ hp.1, potential_flipInner φ hp.2, potential_flipInner_port, hV0, hI0]
  exact ⟨by ring, rfl⟩

/-- **A lossless one-port's impedance is odd**: impedance `z` at `s` gives impedance `-z` at
`-s` (for a well-formed netlist and port). -/
theorem ImpedanceAt.neg (hc : c.isLC = true) (hck : c.check = true) {p : Port}
    (hp : p.check c = true) {s z : ℂ} (h : c.ImpedanceAt p s z) : c.ImpedanceAt p (-s) (-z) := by
  simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨h.1.flip hc hck hp, fun V I hVI => ?_⟩
  have := h.2 (fun k => -V k) I (by simpa only [neg_neg] using hVI.flip hc hck hp)
  linear_combination -this

end Netlist

/-! ### Analysis of a rational function near the imaginary axis -/

namespace Immittance

/-- A rational impedance is complex-differentiable where its denominator does not vanish. -/
private theorem hasDerivAt_eval (F : Immittance) {s : ℂ}
    (hs : aeval s (ofCoeffList F.den) ≠ 0) :
    ∃ d, HasDerivAt F.eval d s := by
  have hp := Polynomial.hasDerivAt_aeval (ofCoeffList F.num) s
  have hq := Polynomial.hasDerivAt_aeval (ofCoeffList F.den) s
  have he : F.eval = fun x => aeval x (ofCoeffList F.num) / aeval x (ofCoeffList F.den) :=
    funext F.eval_def
  rw [he]
  exact ⟨_, hp.div hq hs⟩

/-- Near a point where `den ≠ 0`, the denominator stays nonzero. -/
private theorem eventually_den_ne (F : Immittance) {s : ℂ}
    (hs : aeval s (ofCoeffList F.den) ≠ 0) :
    ∀ᶠ w in 𝓝 s, aeval w (ofCoeffList F.den) ≠ 0 :=
  ((ofCoeffList F.den).continuous_aeval.continuousAt).eventually_ne hs

end Immittance

/-- Along a ray `s₀ + t d` (`d ≠ 0`), a finite set is avoided for all small `t > 0`. -/
private theorem eventually_not_mem_ray {T : Set ℂ} (hT : T.Finite) (s₀ d : ℂ) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, s₀ + t * d ∉ T := by
  have hP : {t : ℝ | s₀ + t * d ∈ T}.Finite :=
    hT.preimage fun x _ y _ h => by
      have := mul_right_cancel₀ hd (add_left_cancel h)
      exact_mod_cast this
  have h0 : ({t : ℝ | s₀ + t * d ∈ T} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    (hP.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with t ht ht0
  exact fun hm => ht ⟨hm, ne_of_gt ht0⟩

/-- The one-sided derivative step: if `f` has complex derivative `d` at `s₀ = ω i` (`ω > 0`),
`Re f (s₀) = 0` and `t ‖f (s₀ + t)‖ ≤ ‖s₀ + t‖ Re f (s₀ + t)` for small `t > 0`, then
`‖f (s₀)‖ / ω ≤ Re d`. -/
private theorem norm_div_le_re_deriv {f : ℂ → ℂ} {d : ℂ} {ω : ℝ} (hω : 0 < ω)
    (hf : HasDerivAt f d (ω * I)) (h0 : (f (ω * I)).re = 0)
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t * ‖f (ω * I + t)‖ ≤ ‖(ω * I + t : ℂ)‖ * (f (ω * I + t)).re) :
    ‖f (ω * I)‖ / ω ≤ d.re := by
  have hg : HasDerivAt (fun t : ℝ => (f (ω * I + t)).re) d.re 0 := by
    have h1 : HasDerivAt (fun w : ℂ => f (ω * I + w)) d 0 := by
      simpa using (HasDerivAt.comp_const_add (ω * I) 0 (by simpa using hf))
    simpa using h1.real_of_complex
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun t (ht : 0 < t) => ne_of_gt ht)
  have hcont : Filter.Tendsto (fun t : ℝ => ‖f (ω * I + t)‖ / ‖(ω * I + t : ℂ)‖) (𝓝[>] 0)
      (𝓝 (‖f (ω * I)‖ / ω)) := by
    have hc : ContinuousAt (fun t : ℝ => ‖f (ω * I + t)‖ / ‖(ω * I + t : ℂ)‖) 0 := by
      have hfc : ContinuousAt (fun t : ℝ => f (ω * I + t)) 0 := by
        have h1 : ContinuousAt f ((ω : ℂ) * I + ((0 : ℝ) : ℂ)) := by
          rw [ofReal_zero, add_zero]; exact hf.continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ => (ω : ℂ) * I + t) h1 (by fun_prop)
      refine hfc.norm.div (by fun_prop) ?_
      simp [abs_of_pos hω, hω.ne']
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [abs_of_pos hω] using this
  refine le_of_tendsto_of_tendsto hcont hslope ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
  have hn : 0 < ‖(ω * I + t : ℂ)‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have ht0' : (0 : ℝ) < t := ht0
  rw [slope_def_field]
  simp only [ofReal_zero, add_zero, h0, sub_zero]
  rw [div_le_div_iff₀ hn ht0']
  linarith

/-- The reactance `X (ω') = Im f (ω' i)` has derivative `Re d` at `ω` if `f` has complex
derivative `d` at `ω i`. -/
private theorem hasDerivAt_im_axis {f : ℂ → ℂ} {d : ℂ} {ω : ℝ} (hf : HasDerivAt f d (ω * I)) :
    HasDerivAt (fun ω' : ℝ => (f (ω' * I)).im) d.re ω := by
  have h1 : HasDerivAt (fun w : ℂ => f (w * I)) (d * (1 * I)) ω :=
    hf.comp (ω : ℂ) ((hasDerivAt_id _).mul_const I)
  have h2 := h1.comp_ofReal
  have := imCLM.hasFDerivAt.comp_hasDerivAt ω h2
  simpa [Function.comp_def] using this

/-! ### The reactance slope bound -/

namespace Netlist

variable {c : Netlist} {p : Port} {F : Immittance}

/-- **A lossless realization is purely reactive on the imaginary axis**: `Re F (i ω) = 0` wherever
`den (i ω) ≠ 0`, including the finitely many exceptional points of the realization. -/
theorem RealizesImpedance.re_eval_eq_zero (hc : c.isLC = true) (hR : c.RealizesImpedance p F)
    {ω : ℝ} (hden : aeval (ω * I) (ofCoeffList F.den) ≠ 0) : (F.eval (ω * I)).re = 0 := by
  obtain ⟨-, T, hT, hTR⟩ := hR
  have hcont : ContinuousAt (fun t : ℝ => (ω : ℂ) * I + t * I) 0 := by fun_prop
  have hden' : ∀ᶠ t : ℝ in 𝓝 0, aeval ((ω : ℂ) * I + t * I) (ofCoeffList F.den) ≠ 0 :=
    hcont.tendsto.eventually (by simpa using F.eventually_den_ne hden)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (F.eval ((ω : ℂ) * I + t * I)).re = 0 := by
    filter_upwards [eventually_not_mem_ray hT (ω * I) I I_ne_zero,
      nhdsWithin_le_nhds hden'] with t ht hd
    have hs : ((ω : ℂ) * I + t * I).re = 0 := by simp
    exact ((hTR _ hs.ge ht hd).re_bounds hc hs.ge).2 hs
  obtain ⟨d, hd⟩ := F.hasDerivAt_eval hden
  have hc' : ContinuousAt (fun t : ℝ => (F.eval ((ω : ℂ) * I + t * I)).re) 0 := by
    have : ContinuousAt F.eval ((ω : ℂ) * I + ((0 : ℝ) : ℂ) * I) := by
      rw [ofReal_zero, zero_mul, add_zero]; exact hd.continuousAt
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun t : ℝ => (ω : ℂ) * I + t * I) this hcont)
  have hlim := hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [ofReal_zero, zero_mul, add_zero] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))

/-- **Reactance slope bound.** For a lossless realization of `F` and `ω > 0` with
`den (i ω) ≠ 0`, the reactance `X (ω') = Im F (i ω')` is differentiable at `ω` with
`X' (ω) ≥ |X (ω)| / ω`. -/
theorem RealizesImpedance.exists_hasDerivAt_reactance (hc : c.isLC = true)
    (hR : c.RealizesImpedance p F) {ω : ℝ} (hω : 0 < ω)
    (hden : aeval (ω * I) (ofCoeffList F.den) ≠ 0) :
    ∃ X', HasDerivAt (fun ω' : ℝ => (F.eval (ω' * I)).im) X' ω ∧
      |(F.eval (ω * I)).im| / ω ≤ X' := by
  obtain ⟨d, hd⟩ := F.hasDerivAt_eval hden
  have h0 := hR.re_eval_eq_zero hc hden
  refine ⟨d.re, hasDerivAt_im_axis hd, ?_⟩
  have hnorm : ‖F.eval (ω * I)‖ = |(F.eval (ω * I)).im| := by
    conv_lhs => rw [← Complex.re_add_im (F.eval (ω * I)), h0]
    simp
  rw [← hnorm]
  obtain ⟨-, T, hT, hTR⟩ := hR
  have hcont : ContinuousAt (fun t : ℝ => (ω : ℂ) * I + t) 0 := by fun_prop
  have hden' : ∀ᶠ t : ℝ in 𝓝 0, aeval ((ω : ℂ) * I + t) (ofCoeffList F.den) ≠ 0 :=
    hcont.tendsto.eventually (by simpa using F.eventually_den_ne hden)
  refine norm_div_le_re_deriv hω hd h0 ?_
  filter_upwards [eventually_not_mem_ray hT (ω * I) 1 one_ne_zero, nhdsWithin_le_nhds hden',
    self_mem_nhdsWithin] with t ht hdt ht0
  have hs : ((ω : ℂ) * I + t).re = t := by simp
  have hre : 0 ≤ ((ω : ℂ) * I + t).re := by rw [hs]; exact le_of_lt ht0
  have := ((hTR _ hre (by simpa using ht) hdt).re_bounds hc hre).1
  rwa [hs] at this

/-- **The reactance increases on a pole-free band** (the monotonicity part of Foster's reactance
theorem, not the full theorem). For a lossless realization of `F` and a
band `[ω₁, ω₂]` of positive frequencies on which `den (i ω) ≠ 0`, the reactance
`X (ω) = Im F (i ω)` increases strictly from `ω₁` to `ω₂`, unless it vanishes at both ends (and
then on the whole band). -/
theorem RealizesImpedance.reactance_lt (hc : c.isLC = true) (hR : c.RealizesImpedance p F)
    {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₁₂ : ω₁ < ω₂)
    (hden : ∀ ω ∈ Icc ω₁ ω₂, aeval (ω * I) (ofCoeffList F.den) ≠ 0) :
    (F.eval (ω₁ * I)).im < (F.eval (ω₂ * I)).im ∨
      ((F.eval (ω₁ * I)).im = 0 ∧ (F.eval (ω₂ * I)).im = 0) := by
  set X : ℝ → ℝ := fun ω => (F.eval (ω * I)).im with hX
  have hD : ∀ ω ∈ Icc ω₁ ω₂, ∃ X', HasDerivAt X X' ω ∧ |X ω| / ω ≤ X' := fun ω hω =>
    hR.exists_hasDerivAt_reactance hc (h₁.trans_le hω.1) (hden ω hω)
  have hmono : MonotoneOn X (Icc ω₁ ω₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun ω hω => (hD ω hω).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun ω hω => (hD ω (Ioo_subset_Icc_self hω)).choose_spec.1.differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]
      intro ω hω
      obtain ⟨X', hX', hle⟩ := hD ω (Ioo_subset_Icc_self hω)
      rw [hX'.deriv]
      exact le_trans (div_nonneg (abs_nonneg _) (h₁.trans hω.1).le) hle
  have hm₁ : ω₁ ∈ Icc ω₁ ω₂ := ⟨le_rfl, h₁₂.le⟩
  have hm₂ : ω₂ ∈ Icc ω₁ ω₂ := ⟨h₁₂.le, le_rfl⟩
  rcases (hmono hm₁ hm₂ h₁₂.le).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  right
  obtain ⟨m, hm⟩ : ∃ m, m ∈ Ioo ω₁ ω₂ := ⟨(ω₁ + ω₂) / 2, by constructor <;> linarith⟩
  have hconst : ∀ ω ∈ Icc ω₁ ω₂, X ω = X ω₁ := fun ω hω =>
    le_antisymm (heq ▸ hmono hω hm₂ hω.2) (hmono hm₁ hω hω.1)
  obtain ⟨X', hX', hle⟩ := hD m (Ioo_subset_Icc_self hm)
  have h0 : HasDerivAt X 0 m := (hasDerivAt_const m (X ω₁)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun ω hω =>
      hconst ω (Ioo_subset_Icc_self hω))
  rw [hX'.unique h0] at hle
  have hXm : X m = 0 := abs_eq_zero.1 (le_antisymm
    ((div_nonpos_iff.1 hle).elim (fun h => by linarith [h.2, (h₁.trans hm.1)]) fun h => h.1)
    (abs_nonneg _))
  have h1 : X ω₁ = 0 := (hconst m (Ioo_subset_Icc_self hm)).symm.trans hXm
  refine ⟨h1, ?_⟩
  change X ω₂ = 0
  rw [← heq]
  exact h1

end Netlist

/-! ### The negative certificate -/

/-- A witness that a rational impedance has no lossless (LC) realization: a frequency where its
real part is nonzero, or two positive frequencies `ω₁ < ω₂` of a pole-free band where its
reactance does not increase. -/
inductive FosterWitness
  /-- `Re F (i ω) ≠ 0`. -/
  | realPart (ω : ℚ)
  /-- `X (ω₂) < X (ω₁)`, or `X (ω₂) ≤ X (ω₁) ≠ 0`, with `den (i ω) ≠ 0` on `[ω₁, ω₂]`. -/
  | decrease (ω₁ ω₂ : ℚ)
  deriving DecidableEq, Repr

namespace Immittance

/-- The reactance at a rational frequency, `ω imNum (ω²) / absDen (ω²)` (`= Im F (i ω)`). -/
@[expose] def reactanceAt (F : Immittance) (ω : ℚ) : ℚ :=
  ω * evalAt F.imNum (ω * ω) / evalAt F.absDen (ω * ω)

/-- **The Foster check** of a witness, by rational arithmetic and the band check `checkOn`. -/
@[expose] def fosterRefutes (F : Immittance) : FosterWitness → Bool
  | .realPart ω => evalAt F.absDen (ω * ω) != 0 && evalAt F.reNum (ω * ω) != 0
  | .decrease ω₁ ω₂ =>
      let x₁ := F.reactanceAt ω₁
      let x₂ := F.reactanceAt ω₂
      decide (0 < ω₁) && decide (ω₁ < ω₂) && F.checkOn ⟨ω₁, some ω₂⟩ {} &&
        decide (x₂ ≤ x₁ ∧ (x₂ < x₁ ∨ x₁ ≠ 0))

private theorem re_eval_ratCast (F : Immittance) (ω : ℚ) :
    (F.eval (((ω : ℝ) : ℂ) * I)).re =
      ((evalAt F.reNum (ω * ω) / evalAt F.absDen (ω * ω) : ℚ) : ℝ) := by
  obtain ⟨hre, -, -, -⟩ := F.parts_eval ω
  rw [hre]
  simp only [sq, ← Rat.cast_mul, aeval_ratCast, Rat.cast_div]

private theorem im_eval_ratCast (F : Immittance) (ω : ℚ) :
    (F.eval (((ω : ℝ) : ℂ) * I)).im = (F.reactanceAt ω : ℝ) := by
  obtain ⟨-, him, -, -⟩ := F.parts_eval ω
  rw [him, reactanceAt]
  simp only [sq, ← Rat.cast_mul, aeval_ratCast, Rat.cast_div]

private theorem den_ne_zero_of_absDen (F : Immittance) {ω : ℚ}
    (h : evalAt F.absDen (ω * ω) ≠ 0) :
    aeval (((ω : ℝ) : ℂ) * I) (ofCoeffList F.den) ≠ 0 := by
  obtain ⟨-, -, -, hQd⟩ := F.parts_eval ω
  have hQ' : aeval ((ω : ℝ) ^ 2) (ofCoeffList F.absDen) ≠ 0 := by
    rw [← Rat.cast_pow, aeval_ratCast, sq]
    exact_mod_cast h
  exact fun h0 => hQ' (by rw [hQd, h0, map_zero])

end Immittance

namespace Netlist

/-- **Soundness of the Foster check**: a witness accepted by `fosterRefutes` shows that no
lossless netlist realizes `F`, at any port. -/
theorem not_realizesImpedance_of_fosterRefutes {F : Immittance} {w : FosterWitness}
    (hw : F.fosterRefutes w = true) {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p F := by
  intro hR
  cases w with
  | realPart ω =>
    simp only [Immittance.fosterRefutes, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    have h := hR.re_eval_eq_zero hc (F.den_ne_zero_of_absDen hw.1)
    rw [Immittance.re_eval_ratCast] at h
    have h' : evalAt F.reNum (ω * ω) / evalAt F.absDen (ω * ω) = 0 := by exact_mod_cast h
    exact (div_eq_zero_iff.1 h').elim hw.2 hw.1
  | decrease ω₁ ω₂ =>
    simp only [Immittance.fosterRefutes, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h0, h12⟩, hchk⟩, hle, hdec⟩ := hw
    have hden : ∀ ω ∈ Icc (ω₁ : ℝ) ω₂, aeval (ω * I) (ofCoeffList F.den) ≠ 0 := by
      intro ω hω
      have hω0 : (0 : ℝ) ≤ ω := le_trans (by exact_mod_cast h0.le) hω.1
      refine (Immittance.encloses_of_checkOn hchk hω0 ⟨?_, ?_⟩).1
      · rw [abs_of_nonneg hω0]; exact hω.1
      · intro b hb
        rw [Option.mem_some_iff] at hb
        rw [abs_of_nonneg hω0, ← hb]; exact hω.2
    rcases hR.reactance_lt hc (by exact_mod_cast h0) (by exact_mod_cast h12) hden with h | h
    · rw [Immittance.im_eval_ratCast, Immittance.im_eval_ratCast] at h
      have h' : F.reactanceAt ω₁ < F.reactanceAt ω₂ := by exact_mod_cast h
      exact absurd h' (not_lt.2 hle)
    · rw [Immittance.im_eval_ratCast, Immittance.im_eval_ratCast] at h
      have h1 : F.reactanceAt ω₁ = 0 := by exact_mod_cast h.1
      have h2 : F.reactanceAt ω₂ = 0 := by exact_mod_cast h.2
      rw [h1, h2] at hdec
      simp at hdec

/-! ### Witnesses -/

/-- A `2 H` inductor from node 1 to ground has impedance `2 s` at every `s`. -/
private theorem inductor_impedanceAt (s : ℂ) :
    ImpedanceAt ⟨1, 0, [⟨1, 0, .inductor 2⟩]⟩ ⟨1, 0⟩ s (2 * s) := by
  refine ⟨⟨![2 * s, 1], ![1, 1], ⟨fun k => ?_, fun b => ?_⟩, fun _ => ?_⟩, ?_⟩
  · fin_cases k <;> erw [Fin.sum_univ_two] <;>
      simp +decide [Branch.incidence, portNode]
  · fin_cases b
    · change 2 * s - 0 = s * ((2 : ℚ) : ℂ) * 1
      push_cast; ring
    · change (1 : ℂ) = ((1 : ℚ) : ℂ) * (1 - 0)
      push_cast; ring
  · simp [potential, portNode, withPorts]
  · rintro V I ⟨φ, i, h, hV⟩
    obtain ⟨hV0, hI0⟩ := hV 0
    have hk := h.kcl ⟨0, by simp [withPorts]⟩
    have h0 := h.law ⟨0, by simp [withPorts]⟩
    have h1 := h.law ⟨1, by simp [withPorts]⟩
    erw [Fin.sum_univ_two] at hk
    change ((1 - 0 : ℚ) : ℂ) * i ⟨0, by simp [withPorts]⟩ +
      ((0 - 1 : ℚ) : ℂ) * i ⟨1, by simp [withPorts]⟩ = 0 at hk
    change potential φ 1 - potential φ 0 = s * ((2 : ℚ) : ℂ) * i ⟨0, by simp [withPorts]⟩ at h0
    change i ⟨1, by simp [withPorts]⟩ = ((1 : ℚ) : ℂ) * (potential φ 2 - potential φ 0) at h1
    change V 0 = potential φ 1 - potential φ 0 at hV0
    change I 0 = potential φ 2 at hI0
    have hz : potential φ 0 = 0 := by simp [potential]
    push_cast at h0 h1 hk
    rw [hV0, hI0]
    linear_combination h0 + 2 * s * hk + 2 * s * h1 - 2 * s * hz

/-- The realization hypothesis is satisfiable: a `2 H` inductor realizes `F (s) = 2 s`, with no
exceptional points. -/
private example : RealizesImpedance ⟨1, 0, [⟨1, 0, .inductor 2⟩]⟩ ⟨1, 0⟩ ⟨[0, 2], [1]⟩ :=
  ⟨by simp [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil], ∅, Set.finite_empty,
    fun s _ _ _ => by
    have : Immittance.eval ⟨[0, 2], [1]⟩ s = 2 * s := by
      simp [Immittance.eval_def, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]
    rw [this]
    exact inductor_impedanceAt s⟩

/-- A lossy inductor `1 + 2 s` is refuted by its real part at `ω = 1`. -/
private example {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p ⟨[1, 2], [1]⟩ :=
  not_realizesImpedance_of_fosterRefutes (w := .realPart 1) (by decide +kernel) hc p

/-- A negative inductor `-s` is refuted by its decreasing reactance on `[1, 2]`. -/
private example {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p ⟨[0, -1], [1]⟩ :=
  not_realizesImpedance_of_fosterRefutes (w := .decrease 1 2) (by decide +kernel) hc p

/-- A flat nonzero reactance is refuted: `F (s) = -s³ - 7 s` has `X (ω) = ω³ - 7 ω`, with
`X (1) = X (2) = -6 ≠ 0` and no pole. -/
private example {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p ⟨[0, -7, 0, -1], [1]⟩ :=
  not_realizesImpedance_of_fosterRefutes (w := .decrease 1 2) (by decide +kernel) hc p

/-- A resistance is refuted at `ω = 0`: `F (s) = 1` has `Re F (0) = 1`. -/
private example {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p ⟨[1], [1]⟩ :=
  not_realizesImpedance_of_fosterRefutes (w := .realPart 0) (by decide +kernel) hc p

/-- The boundary case of `reactance_lt`: the empty netlist with the port `(0, 0)` realizes
`F = 0`, whose reactance is `0` on every band. -/
private example : RealizesImpedance ⟨0, 0, []⟩ ⟨0, 0⟩ ⟨[], [1]⟩ := by
  refine ⟨by simp [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil], ∅, Set.finite_empty,
    fun s _ _ _ => ?_⟩
  have : Immittance.eval ⟨[], [1]⟩ s = 0 := by
    simp [Immittance.eval_def, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]
  rw [this]
  refine ⟨⟨![1], ![1], ⟨fun k => ?_, fun b => ?_⟩, fun _ => ?_⟩, fun V I ⟨φ, i, _, hV⟩ => ?_⟩
  · fin_cases k
    erw [Fin.sum_univ_one]
    simp +decide [Branch.incidence]
  · fin_cases b
    change (1 : ℂ) = ((1 : ℚ) : ℂ) * (1 - 0)
    push_cast
    ring
  · simp [potential, portNode, withPorts]
  · obtain ⟨hV0, -⟩ := hV 0
    rw [hV0]
    simp

end Netlist

end Cslib.Electrical
