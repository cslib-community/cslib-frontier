/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PhasorCircuit

/-!
# Natural frequencies of lossless networks

The **characteristic polynomial** of a netlist (`Cslib.Electrical.Netlist.charPoly`) is
`χ (s) = det (s E - F)` for the modified nodal equations `E ż = F z + G u + b` of
`CslibFrontier.Languages.Electrical.LinearCircuit` (`Netlist.aeval_charPoly`), computed from the
rational stamps (`Netlist.pencil`). For a lossless netlist (`Netlist.isLC`: capacitors and
inductors with positive values):

* **Parity** (`Netlist.charPoly_comp_neg`): `χ (-s) = ± χ (s)`. Replacing `s` by `-s` is undone
  by negating the KCL rows, the capacitor rows and the branch-current columns of `s E - F`.
* **Natural frequencies on the imaginary axis** (`Netlist.re_eq_zero_of_aeval_charPoly`): if
  `χ ≠ 0`, every root has `Re s = 0`. A kernel vector of `s E - F` satisfies KCL and the
  phasor element laws, and by
  Tellegen's theorem with the conjugate currents
  `0 = Re (s) (Σ_L L |i|² + Σ_C C |v|²)`; off the axis all branch quantities vanish, so the same
  vector is a kernel vector at every `s` and `χ = 0`. (`χ = 0` happens, for example, when a part
  of the network is not connected to the ground: its potential is undetermined.)
* **The degree has the parity of the mode at `0`**
  (`Netlist.rootMultiplicity_zero_mod_two`): writing `χ = sᵏ q (s²)` with `q (0) ≠ 0`, the
  degree of `χ` has the parity of `k`, the multiplicity of the natural frequency `0` (from
  inductor-only loops or capacitor-only cutsets, say).

This is the corrected form of "an LC network has even order": a single inductor driven by a
current source, or the doubly terminated third-order ladder, has odd order. Note that `deg χ` is
the number of finite natural frequencies of the MNA pencil, with multiplicity; the order bound of
cslib-community/cslib-frontier#10482 milestone 5 concerns transfer functions.

## Main definitions

* `Cslib.Electrical.Netlist.pencil`, `Cslib.Electrical.Netlist.charPoly`.

## Main results

* `Cslib.Electrical.Netlist.aeval_charPoly`.
* `Cslib.Electrical.Netlist.charPoly_comp_neg`.
* `Cslib.Electrical.Netlist.re_eq_zero_of_aeval_charPoly`.
* `Cslib.Electrical.Netlist.rootMultiplicity_zero_mod_two`.

## References

* [DesoerKuh1969], Ch. 5, §4 (p. 207): the natural frequencies of the lossless parallel LC
  circuit are `± j ω₀`, and "the zero-input response of a lossless circuit is in sustained
  oscillation". The general statement and its proof here are not taken from a source.
-/

public section

open Complex ComplexConjugate Polynomial Matrix

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist)

/-- The **pencil** `X E - F` of the modified nodal equations of `c`, with polynomial entries. -/
@[expose] noncomputable def pencil : Matrix (Fin c.size) (Fin c.size) ℚ[X] :=
  fun r j => C (c.eEntry r j) * X - C (c.fEntry r j)

/-- The **characteristic polynomial** `det (X E - F)` of the modified nodal equations. -/
@[expose] noncomputable def charPoly : ℚ[X] := c.pencil.det

variable {c}

/-- The characteristic polynomial at `s` is `det (s E - F)` for the real matrices `E`, `F` of
`Netlist.mna`. -/
theorem aeval_charPoly (s : ℂ) :
    aeval s c.charPoly = (s • c.mna.E.map ofReal - c.mna.F.map ofReal).det := by
  rw [charPoly, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext r j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, E_apply, F_apply]
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom, map_sub,
    map_mul, aeval_C, aeval_X, eq_ratCast, smul_eq_mul, ofReal_ratCast]
  ring

/-! ### Parity of the characteristic polynomial -/

/-- The row signs: `-1` for KCL rows and capacitor rows, `1` for the other branch rows. -/
private def rowSign (c : Netlist) (r : ℕ) : ℚ :=
  if r < c.nodes then -1 else
    match (c.branch (r - c.nodes)).elem with
    | .capacitor _ => -1
    | _ => 1

/-- The column signs: `1` for potentials, `-1` for branch currents. -/
private def colSign (c : Netlist) (j : ℕ) : ℚ := if j < c.nodes then 1 else -1

private theorem vrow_of_ge {n p q j : ℕ} (hj : n ≤ j) : vrow n p q j = 0 := by
  simp [vrow, show ¬ j < n by omega]

private theorem crow_of_lt {n b j : ℕ} (hj : j < n) : crow n b j = 0 := by
  simp [crow, show j ≠ n + b by omega]

/-- Replacing `X` by `-X` in the pencil of a lossless netlist multiplies its rows and columns by
signs. -/
private theorem pencil_comp_neg (hc : c.isLC = true) (r j : Fin c.size) :
    (c.pencil r j).comp (-X) = C (rowSign c r) * c.pencil r j * C (colSign c j) := by
  simp only [pencil, sub_comp, mul_comp, C_comp, X_comp]
  by_cases hr : (r : ℕ) < c.nodes
  · simp only [rowSign, colSign, hr, ↓reduceIte, eEntry, fEntry, map_zero, zero_mul]
    split_ifs with h1 h2 <;> simp only [map_zero, map_neg, map_one] <;> first | omega | ring
  · have hb : (r : ℕ) - c.nodes < c.branches.length := by
      have := r.is_lt; simp only [Netlist.size] at this; omega
    have hmem : c.branch (r - c.nodes) ∈ c.branches := by
      rw [show r.val - c.nodes = (⟨_, hb⟩ : Fin c.branches.length).val from rfl, branch_eq]
      exact List.get_mem _ _
    have hlc := List.all_eq_true.1 hc _ hmem
    simp only [rowSign, colSign, hr, ↓reduceIte, eEntry, fEntry]
    generalize c.branch (r - c.nodes) = br at hlc ⊢
    obtain ⟨pos, neg, e⟩ := br
    rcases lt_or_ge (j : ℕ) c.nodes with hj | hj
    · have hj' : ∀ b, crow c.nodes b j = 0 := fun b => crow_of_lt hj
      cases e <;> simp only [Element.isLC, Bool.false_eq_true] at hlc <;>
        simp only [Element.stamp, hj, ↓reduceIte, hj', mul_zero, add_zero, zero_mul,
          map_zero, map_neg, map_one, sub_zero, zero_sub] <;> ring
    · have hj' : ∀ p q, vrow c.nodes p q j = 0 := fun p q => vrow_of_ge hj
      have hj2 : ¬ (j : ℕ) < c.nodes := not_lt.2 hj
      cases e <;> simp only [Element.isLC, Bool.false_eq_true] at hlc <;>
        simp only [Element.stamp, hj2, ↓reduceIte, hj', mul_zero, add_zero, zero_mul, zero_add,
          map_zero, map_neg, map_one, sub_zero, zero_sub] <;> ring

private theorem prod_sign {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) : ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    rcases hf a with h | h <;> rcases ih with h' | h' <;> simp [h, h']

/-- **The characteristic polynomial of a lossless netlist is even or odd**:
`χ (-s) = χ (s)` or `χ (-s) = -χ (s)`. -/
theorem charPoly_comp_neg (hc : c.isLC = true) :
    c.charPoly.comp (-X) = c.charPoly ∨ c.charPoly.comp (-X) = -c.charPoly := by
  have hmap : c.pencil.map (fun p => p.comp (-X)) =
      Matrix.diagonal (fun r : Fin c.size => C (rowSign c r)) * c.pencil *
        Matrix.diagonal (fun j : Fin c.size => C (colSign c j)) := by
    ext r j
    rw [Matrix.map_apply, pencil_comp_neg hc, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hdet : c.charPoly.comp (-X) = (c.pencil.map (fun p => p.comp (-X))).det := by
    rw [charPoly]
    exact (compRingHom (-X)).map_det c.pencil
  rw [hdet, hmap, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← map_prod, ← map_prod, ← charPoly]
  have h1 := prod_sign Finset.univ (fun r : Fin c.size => rowSign c r) fun r => by
    unfold rowSign; split_ifs
    · right; rfl
    · split <;> simp
  have h2 := prod_sign Finset.univ (fun j : Fin c.size => colSign c j) fun j => by
    unfold colSign; split_ifs <;> simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- **The degree has the parity of the multiplicity of the mode at `0`.** For a lossless netlist
with `χ ≠ 0`, the multiplicity of the root `0` of `χ` has the parity of its degree:
`χ = sᵏ q (s²)` with `q (0) ≠ 0` and `deg χ ≡ k (mod 2)`. -/
theorem rootMultiplicity_zero_mod_two (hc : c.isLC = true) (h0 : c.charPoly ≠ 0) :
    c.charPoly.rootMultiplicity 0 % 2 = c.charPoly.natDegree % 2 := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  have key : ∀ n, c.charPoly.coeff n ≠ 0 →
      (c.charPoly.comp (-X) = c.charPoly ↔ Even n) := by
    intro n hn
    have hcoef : (c.charPoly.comp (-X)).coeff n = (-1) ^ n * c.charPoly.coeff n := by
      rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]
    rcases charPoly_comp_neg hc with h | h <;> rw [h] at hcoef
    · simp only [h, true_iff]
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at hcoef
      exact hn (by linarith)
    · constructor
      · intro h'
        rw [h'] at h
        have h2 : (2 : ℚ[X]) * c.charPoly = 0 := by linear_combination h
        exact absurd ((mul_eq_zero.1 h2).resolve_left two_ne_zero) h0
      · intro he
        rw [coeff_neg, he.neg_one_pow] at hcoef
        exact absurd (by linarith : c.charPoly.coeff n = 0) hn
  have hlead := key _ (mt leadingCoeff_eq_zero.1 h0)
  have htrail := key _ (mt trailingCoeff_eq_zero.1 h0)
  rw [hlead] at htrail
  rcases Nat.even_or_odd c.charPoly.natDegree with he | ho
  · rw [Nat.even_iff.1 he, Nat.even_iff.1 (htrail.1 he)]
  · have : ¬ Even c.charPoly.natTrailingDegree := fun h' => Nat.not_even_iff_odd.2 ho (htrail.2 h')
    rw [Nat.odd_iff.1 ho, Nat.odd_iff.1 (Nat.not_even_iff_odd.1 this)]

/-! ### Natural frequencies on the imaginary axis -/

/-- The pencil evaluated at `s`. -/
private noncomputable abbrev pencilAt (c : Netlist) (s : ℂ) : Matrix (Fin c.size) (Fin c.size) ℂ :=
  (aeval s : ℚ[X] →ₐ[ℚ] ℂ).toRingHom.mapMatrix c.pencil

private theorem pencilAt_apply (s : ℂ) (r j : Fin c.size) :
    pencilAt c s r j = s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ) := by
  simp only [pencilAt, RingHom.mapMatrix_apply, Matrix.map_apply, pencil, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, map_sub, map_mul, aeval_C, aeval_X, eq_ratCast]
  ring

private theorem det_pencilAt (s : ℂ) : (pencilAt c s).det = aeval s c.charPoly := by
  rw [charPoly, pencilAt, ← RingHom.map_det]; rfl

/-- The KCL rows of `(s E - F) z`. -/
private theorem pencilAt_mulVec_castAdd (s : ℂ) (φ : Fin c.nodes → ℂ)
    (i : Fin c.branches.length → ℂ) (k : Fin c.nodes) :
    (pencilAt c s *ᵥ Fin.append φ i) (Fin.castAdd _ k) =
      ∑ b, ((c.branches.get b).incidence (k + 1) : ℂ) * i b := by
  simp only [mulVec, dotProduct, pencilAt_apply]
  rw [Fin.sum_univ_add, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [eEntry, fEntry, branch_eq]
  · intro j _
    have : ¬ c.nodes ≤ j.val := by omega
    simp [eEntry, fEntry, this]

/-- The branch rows of `(s E - F) z`. -/
private theorem pencilAt_mulVec_natAdd (s : ℂ) (φ : Fin c.nodes → ℂ)
    (i : Fin c.branches.length → ℂ) (b : Fin c.branches.length) :
    (pencilAt c s *ᵥ Fin.append φ i) (Fin.natAdd _ b) =
      s * (((c.branches.get b).elem.stamp.eV : ℂ) * c.branchVoltage φ b +
        ((c.branches.get b).elem.stamp.eI : ℂ) * i b) -
      (((c.branches.get b).elem.stamp.fV : ℂ) * c.branchVoltage φ b +
        ((c.branches.get b).elem.stamp.fI : ℂ) * i b +
        ((c.branches.get b).elem.stamp.fC : ℂ) *
          (potential φ (c.branches.get b).elem.stamp.cp -
            potential φ (c.branches.get b).elem.stamp.cn)) := by
  simp only [mulVec, dotProduct, pencilAt_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  simp only [eEntry, fEntry, Fin.val_natAdd, show ¬ (c.nodes + b.val < c.nodes) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, branch_eq, Rat.cast_add, Rat.cast_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_vrow, sum_crow, branchVoltage]

/-- The branch rows of a kernel vector of `s E - F`, for a lossless element: the real part of
`v conj(i)` is `Re(s) (L |i|² + C |v|²)`. -/
private theorem re_mul_conj_of_row (hc : c.isLC = true) {s : ℂ} {φ : Fin c.nodes → ℂ}
    {i : Fin c.branches.length → ℂ} (b : Fin c.branches.length)
    (hrow : (pencilAt c s *ᵥ Fin.append φ i) (Fin.natAdd _ b) = 0) :
    (c.branchVoltage φ b * conj (i b)).re =
      s.re * (((c.branches.get b).elem.inductance : ℝ) * ‖i b‖ ^ 2 +
        ((c.branches.get b).elem.capacitance : ℝ) * ‖c.branchVoltage φ b‖ ^ 2) ∧
    0 ≤ ((c.branches.get b).elem.inductance : ℝ) * ‖i b‖ ^ 2 +
        ((c.branches.get b).elem.capacitance : ℝ) * ‖c.branchVoltage φ b‖ ^ 2 ∧
    (((c.branches.get b).elem.inductance : ℝ) * ‖i b‖ ^ 2 +
        ((c.branches.get b).elem.capacitance : ℝ) * ‖c.branchVoltage φ b‖ ^ 2 = 0 →
      i b = 0 ∧ c.branchVoltage φ b = 0) := by
  rw [pencilAt_mulVec_natAdd] at hrow
  have hl := List.all_eq_true.1 hc _ (List.get_mem c.branches b)
  generalize (c.branches.get b).elem = e at hrow hl ⊢
  cases e <;> simp only [Element.isLC, Bool.false_eq_true, decide_eq_true_eq] at hl <;>
    simp only [Element.stamp, Element.inductance, Element.capacitance, Rat.cast_zero,
      zero_mul, add_zero, zero_add, Rat.cast_one, one_mul] at hrow ⊢
  · rename_i C
    have hi : i b = s * (C : ℂ) * c.branchVoltage φ b := by linear_combination -hrow
    refine ⟨?_, by positivity, fun hb => ?_⟩
    · rw [hi]
      simp only [map_mul, map_ratCast, mul_re, mul_im, conj_re, conj_im, ratCast_re, ratCast_im,
        Complex.sq_norm, normSq_apply]
      ring
    · have hv : c.branchVoltage φ b = 0 := by
        have : ‖c.branchVoltage φ b‖ ^ 2 = 0 :=
          (mul_eq_zero.1 hb).resolve_left (by exact_mod_cast hl.ne')
        simpa using this
      exact ⟨by rw [hi, hv, mul_zero], hv⟩
  · rename_i L
    have hv : c.branchVoltage φ b = s * (L : ℂ) * i b := by linear_combination -hrow
    refine ⟨?_, by positivity, fun hb => ?_⟩
    · rw [hv]
      simp only [mul_re, mul_im, ratCast_re, ratCast_im, conj_re, conj_im, Complex.sq_norm,
        normSq_apply]
      ring
    · have hi : i b = 0 := by
        have : ‖i b‖ ^ 2 = 0 := (mul_eq_zero.1 hb).resolve_left (by exact_mod_cast hl.ne')
        simpa using this
      exact ⟨hi, by rw [hv, hi, mul_zero]⟩

/-- Off the imaginary axis, a kernel vector of `s E - F` of a lossless netlist has all branch
voltages and currents `0`: by Tellegen's theorem with the conjugate currents,
`0 = Re(s) (Σ_L L |i|² + Σ_C C |v|²)`. -/
private theorem branch_eq_zero_of_kernel (hc : c.isLC = true) {s : ℂ} (hre : s.re ≠ 0)
    {φ : Fin c.nodes → ℂ} {i : Fin c.branches.length → ℂ}
    (hM : pencilAt c s *ᵥ Fin.append φ i = 0) (b : Fin c.branches.length) :
    i b = 0 ∧ c.branchVoltage φ b = 0 := by
  have hrow := fun b : Fin c.branches.length => congrFun hM (Fin.natAdd _ b)
  have hT := c.sum_branchVoltage_mul_eq_zero φ (fun b => conj (i b)) fun k => by
    have := congrArg conj ((pencilAt_mulVec_castAdd s φ i k).symm.trans (congrFun hM _))
    simpa only [map_sum, map_mul, map_ratCast, map_zero, Pi.zero_apply] using this
  have hsum := congrArg Complex.re hT
  rw [Complex.re_sum, Complex.zero_re] at hsum
  have H := fun b => re_mul_conj_of_row hc b (hrow b)
  simp only [fun b => (H b).1, ← Finset.mul_sum] at hsum
  have hnn : ∀ b ∈ Finset.univ, 0 ≤ ((c.branches.get b).elem.inductance : ℝ) * ‖i b‖ ^ 2 +
      ((c.branches.get b).elem.capacitance : ℝ) * ‖c.branchVoltage φ b‖ ^ 2 := fun b _ => by
    obtain ⟨-, h, -⟩ := H b
    exact h
  obtain ⟨-, -, hzero⟩ := H b
  exact hzero ((Finset.sum_eq_zero_iff_of_nonneg hnn).1
    ((mul_eq_zero.1 hsum).resolve_left hre) b (Finset.mem_univ _))

/-- A nonzero vector whose branch voltages and currents vanish is a kernel vector of `s E - F` at
every `s`, so the characteristic polynomial of a lossless netlist is then `0`. -/
private theorem charPoly_eq_zero_of_branch_eq_zero (hc : c.isLC = true) {φ : Fin c.nodes → ℂ}
    {i : Fin c.branches.length → ℂ} (hz : Fin.append φ i ≠ 0)
    (hzero : ∀ b, i b = 0 ∧ c.branchVoltage φ b = 0) : c.charPoly = 0 := by
  have hall : ∀ t : ℂ, aeval t c.charPoly = 0 := by
    intro t
    rw [← det_pencilAt]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hz, funext fun r => ?_⟩
    refine Fin.addCases (fun k => ?_) (fun b => ?_) r
    · rw [pencilAt_mulVec_castAdd]
      simp [fun b => (hzero b).1]
    · rw [pencilAt_mulVec_natAdd, (hzero b).1, (hzero b).2]
      have hl := List.all_eq_true.1 hc _ (List.get_mem c.branches b)
      generalize (c.branches.get b).elem = e at hl
      cases e <;> simp only [Element.isLC, Bool.false_eq_true] at hl <;>
        simp [Element.stamp]
  have hmap : c.charPoly.map (algebraMap ℚ ℂ) = 0 :=
    eq_zero_of_infinite_isRoot _ (by
      refine Set.infinite_univ.mono fun t _ => ?_
      simp only [Set.mem_ofPred_eq, IsRoot, eval_map_algebraMap, hall])
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).1 hmap

/-- **The natural frequencies of a lossless network lie on the imaginary axis.** If the
characteristic polynomial of a lossless netlist is not identically zero, each of its roots `s`
has `Re s = 0`. (It is identically zero when a node has an undetermined potential, for example a
part of the network not connected to the ground.) -/
theorem re_eq_zero_of_aeval_charPoly (hc : c.isLC = true) (h0 : c.charPoly ≠ 0) {s : ℂ}
    (hs : aeval s c.charPoly = 0) : s.re = 0 := by
  by_contra hre
  obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (det_pencilAt (c := c) s ▸ hs)
  rw [← Fin.append_castAdd_natAdd (f := z)] at hMz hz
  exact h0 (charPoly_eq_zero_of_branch_eq_zero hc hz (branch_eq_zero_of_kernel hc hre hMz))

/-! ### Witnesses -/

/-- `χ (t)` as the determinant of the rational matrix `t E - F`. -/
private theorem eval_charPoly (c : Netlist) (t : ℚ) :
    c.charPoly.eval t =
      (Matrix.of fun r j : Fin c.size => t * c.eEntry r j - c.fEntry r j).det := by
  rw [charPoly, ← coe_evalRingHom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun r j => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pencil, coe_evalRingHom,
    eval_sub, eval_mul, eval_C, eval_X, Matrix.of_apply]
  ring

/-- A `1 H` inductor and a `1 F` capacitor in parallel (a tank): `χ (1) = -2` (checked below), and
`χ (0) = -1`, so `χ ≠ 0` and every natural frequency lies on the imaginary axis. -/
private example {s : ℂ}
    (hs : aeval s (⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .capacitor 1⟩]⟩ : Netlist).charPoly = 0) :
    s.re = 0 := by
  have h :
      (⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .capacitor 1⟩]⟩ : Netlist).charPoly.eval 0 = -1 := by
    rw [eval_charPoly]
    erw [Matrix.det_fin_three]
    decide +kernel
  exact re_eq_zero_of_aeval_charPoly (by decide) (fun h0 => by rw [h0] at h; simp at h) hs

/-- The tank's `χ (1) = -2`, the value quoted above. -/
private example :
    (⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .capacitor 1⟩]⟩ : Netlist).charPoly.eval 1 = -2 := by
  rw [eval_charPoly]
  erw [Matrix.det_fin_three]
  decide +kernel

/-- Two `1 H` inductors in parallel (an inductor-only loop): `χ (0) = 0` and `χ (1) = 2`
(`χ = 2 s`, odd), a natural frequency at `0` with `χ ≠ 0`. "An LC network has even order" is
false. -/
private example :
    (⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .inductor 1⟩]⟩ : Netlist).charPoly.eval 0 = 0 ∧
      (⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .inductor 1⟩]⟩ : Netlist).charPoly.eval 1 = 2 := by
  rw [eval_charPoly, eval_charPoly]
  constructor
  · erw [Matrix.det_fin_three]
    decide +kernel
  · erw [Matrix.det_fin_three]
    decide +kernel

end Netlist

end Cslib.Electrical
