/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.RankOneEnclosure
public import CslibFrontier.Languages.Electrical.DCRange
public import CslibFrontier.Languages.Electrical.NetlistBoxStability
import CslibFrontier.Tactic.LinarithCast

/-!
# DC ranges of a netlist by an enclosure around one instance

TODO
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Affine forms of inputs in ranges -/

namespace SignalRange

/-- The middle of the range. -/
@[expose] def mid (r : SignalRange) : ℚ := (r.lo + r.hi) / 2

/-- Half the width of the range. -/
@[expose] def rad (r : SignalRange) : ℚ := (r.hi - r.lo) / 2

/-- A value in the range is within half the width of the middle. -/
theorem abs_sub_mid_le {r : SignalRange} {x : ℝ} (h : x ∈ r.toSet) : |x - r.mid| ≤ r.rad := by
  rw [toSet, mem_Icc] at h
  rw [abs_le, mid, rad]
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- The value of `a₀ + Σ_k a_k u_k` with every input `u_k` at the middle of its range in `U`. -/
@[expose] def affineMid (U : List SignalRange) (a₀ : ℚ) (a : List ℚ) : ℚ :=
  a₀ + rowDot a ((List.range a.length).map fun k => (U.getD k default).mid)

/-- The greatest distance of `a₀ + Σ_k a_k u_k` from its value at the middle of the ranges `U`,
over all inputs in these ranges. -/
@[expose] def affineRad (U : List SignalRange) (a : List ℚ) : ℚ :=
  rowDot (a.map (|·|)) ((List.range a.length).map fun k => (U.getD k default).rad)

/-- **An affine form of inputs in their ranges** stays within `affineRad` of `affineMid`. -/
theorem abs_affine_sub_le {q : ℕ} {U : List SignalRange} {a : List ℚ} (ha : a.length = q)
    (a₀ : ℚ) {u : Fin q → ℝ} (hu : ∀ k : Fin q, u k ∈ (U.getD k default).toSet) :
    |(a₀ : ℝ) + ∑ k : Fin q, (a.getD k 0 : ℝ) * u k - affineMid U a₀ a| ≤ affineRad U a := by
  have hk (k : Fin q) : (k : ℕ) < a.length := ha ▸ k.isLt
  have hmid : (affineMid U a₀ a : ℝ) =
      a₀ + ∑ k : Fin q, (a.getD k 0 : ℝ) * ((U.getD k default).mid : ℚ) := by
    rw [affineMid, rowDot_eq_sum _ ha.le]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by
      simp [List.getD_eq_getElem?_getD, hk k])
  have hrad : (affineRad U a : ℝ) =
      ∑ k : Fin q, |(a.getD k 0 : ℝ)| * ((U.getD k default).rad : ℚ) := by
    rw [affineRad, rowDot_eq_sum (n := q) _ (by simp [ha])]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [List.getD_eq_getElem?_getD, hk k]
  rw [hmid, hrad, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub_mid_le (hu k)) (abs_nonneg _)

end SignalRange

namespace Netlist

open SignalRange (affineMid affineRad)

variable (c : Netlist) (rs : List ValueRange)

/-! ### The DC equations as rank-one changes of a centre -/

/-- **The DC equations of the netlists that vary from `c` in the values of `rs`**, with `n`
unknowns: the matrix of `c`, and for each range one rank-one term. A resistance `R` enters the
equation `v - R i = 0` of its branch, so a resistor that differs from its value in `c` by `δ`
changes one entry by `-δ`; the radius is the greatest distance of the range from the value in `c`.
Capacitances and inductances do not enter the DC equations: their terms are zero. -/
@[expose] def dcBox (n : ℕ) : RankOneBox where
  center := rowsOf n n c.fEntry
  a := rs.map fun r => (List.range n).map fun i =>
    if i = c.nodes + r.branch ∧ (c.branch r.branch).elem.isReactive = false then 1 else 0
  b := rs.map fun r => (List.range n).map fun j => if j = c.nodes + r.branch then -1 else 0
  radius := rs.map fun r => max (r.hi - c.value r.branch) (c.value r.branch - r.lo)

/-- The structural conditions of the enclosure: `c` is well formed; the probe reads a node or a
branch of `c`; the ranges are on distinct branches of `c` with a resistor, capacitor or inductor,
and are nonempty with positive lower ends; the input ranges are ordered. -/
@[expose] def dcGuard (p : Probe) (U : List SignalRange) : Bool :=
  c.check && p.check c && decide (rs.map (·.branch)).Nodup &&
    (rs.all fun r => decide (r.branch < c.branches.length) &&
      (c.branch r.branch).elem.value?.isSome && decide (0 < r.lo) && decide (r.lo ≤ r.hi)) &&
    U.all fun r => decide (r.lo ≤ r.hi)

/-- The solution `Y (-b)` of the DC equations of `c` at zero inputs, for a candidate inverse `Y`
of their matrix. -/
@[expose] def dcOffset (n : ℕ) (inv : List (List ℚ)) : List ℚ :=
  rowsMulVec n n inv ((List.range n).map fun i => -c.bEntry i)

/-- The change `Y (-G e_k)` of the solution of the DC equations of `c` per unit of each of its
`q` inputs. -/
@[expose] def dcPerInput (n q : ℕ) (inv : List (List ℚ)) : List (List ℚ) :=
  (List.range q).map fun k => rowsMulVec n n inv ((List.range n).map fun i => -c.gEntry i k)

/-- `dcEnclosure` with the numbers `n` of unknowns and `q` of inputs as arguments. -/
@[expose] def dcEnclosureOn (n q : ℕ) (p : Probe) (U : List SignalRange) (cert : RankOneCert) :
    Option SignalRange :=
  let m := rs.length
  let B := c.dcBox rs n
  let G := cert.gain n m B
  let y₀ := c.dcOffset n cert.inv
  let ys := c.dcPerInput n q cert.inv
  let h := (List.range n).map (p.entry c.nodes)
  let h₀ := rowDotNZ (h.take n) y₀
  let hs := ys.map (rowDotNZ (h.take n))
  let spread := cert.spread n m B h
  if c.dcGuard rs p U && cert.checkBox n m B &&
      (List.range m).all (fun k =>
        decide (|affineMid U (rowDotNZ ((B.b.getD k []).take n) y₀)
            (ys.map (rowDotNZ ((B.b.getD k []).take n)))| +
          affineRad U (ys.map (rowDotNZ ((B.b.getD k []).take n))) +
          rowDot (G.getD k []) cert.t ≤ cert.t.getD k 0)) then
    some ⟨affineMid U h₀ hs - affineRad U hs - spread, affineMid U h₀ hs + affineRad U hs + spread⟩
  else none

/-- **The enclosure of a DC reading.** For the netlist `c`, ranges `rs` of the values of some of
its resistors, capacitors and inductors, a probe `p`, ranges `U` of the inputs and an untrusted
certificate `cert` (an inverse of the DC matrix of `c`, and the vectors `v` and `t` of
`Cslib.LinearAlgebra.RankOneCert`): an interval that contains the reading of `p` at the operating
point of every netlist that varies from `c` in these ranges, for all inputs in their ranges; or
`none` if the structural conditions fail or the certificate is rejected.

With `Y` the inverse, the interval is the reading of the solution `Y r` of `c`, taken over the
input ranges, widened by `Σ_k |hᵀ Y a_k| ρ_k t_k`
(`Cslib.LinearAlgebra.IsRankOneContraction.abs_dotProduct_sub_le`). The vector `t` has to satisfy
its condition for every right side `r` of the family, so the condition is checked with the
greatest `|b_kᵀ Y r|` over the input ranges. -/
@[expose] def dcEnclosure (p : Probe) (U : List SignalRange) (cert : RankOneCert) :
    Option SignalRange :=
  c.dcEnclosureOn rs c.size c.inputs p U cert

variable {c rs}

/-! ### The instances are in the box -/

/-- The DC matrix of a netlist that varies from `c` in the values of `rs` is the matrix of `c`
plus one rank-one term per range, with the difference of the values as its parameter. -/
private theorem VariesTo.F_eq_matrix {v : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs v c')
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome)
    (hnd : (rs.map (·.branch)).Nodup) :
    c'.mna.F = (c.dcBox rs c'.size).matrix c'.size fun k : Fin rs.length =>
      ((v rs[k].branch : ℚ) : ℝ) - (c.value rs[k].branch : ℚ) := by
  have hsize : c'.size = c.size := by simp only [size, h.nodes, h.length]
  ext r j
  have hr : (r : ℕ) < c.size := hsize ▸ r.isLt
  have hj : (j : ℕ) < c.size := hsize ▸ j.isLt
  rw [F_apply, (h.entries hrs hr).2.1 j hj, RankOneBox.matrix_apply]
  have hcen : rowsEntry (c.dcBox rs c'.size).center r j = c.fEntry r j := by
    simp [dcBox, rowsEntry, rowsOf, List.getD_eq_getElem?_getD]
  have ha (k : Fin rs.length) : ((c.dcBox rs c'.size).a.getD k []).getD r 0 =
      if (r : ℕ) = c.nodes + rs[k].branch ∧ (c.branch rs[k].branch).elem.isReactive = false
        then 1 else 0 := by
    simp only [dcBox, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem k.isLt, List.getElem?_range r.isLt, Option.map_some,
      Option.getD_some, Fin.getElem_fin]
  have hb (k : Fin rs.length) : ((c.dcBox rs c'.size).b.getD k []).getD j 0 =
      if (j : ℕ) = c.nodes + rs[k].branch then -1 else 0 := by
    simp only [dcBox, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem k.isLt, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some, Fin.getElem_fin]
  have hmem (k : Fin rs.length) : rs[k].branch ∈ rs.map (·.branch) :=
    List.mem_map.2 ⟨rs[k], List.getElem_mem _, rfl⟩
  simp only [hcen, ha, hb]
  rw [fEntryWithValues]
  split_ifs with hcond
  · obtain ⟨hn, hm, hres⟩ := hcond
    obtain ⟨ρ, hρ, hbr⟩ := List.mem_map.1 hm
    obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hρ
    have hrk : (r : ℕ) = c.nodes + rs[k₀].branch := by rw [hbr]; omega
    rw [Finset.sum_eq_single (⟨k₀, hk₀⟩ : Fin rs.length)]
    · obtain ⟨R, he⟩ : ∃ R, (c.branch (r - c.nodes)).elem = .resistor R := by
        cases he : (c.branch (r - c.nodes)).elem with
        | resistor R => exact ⟨R, rfl⟩
        | _ => simp [he] at hres
      have hfe : c.fEntry r j = vrow c.nodes (c.branch (r - c.nodes)).pos
          (c.branch (r - c.nodes)).neg j -
            c.value (r - c.nodes) * crow c.nodes (r - c.nodes) j := by
        rw [fEntry, ite_eq_right (by omega)]
        simp [he, Element.stamp, value, Element.value?, sub_eq_add_neg]
      simp only [Fin.getElem_fin, hbr] at hrk ⊢
      rw [hfe, ite_eq_left ⟨hrk, by simp [he, Element.isReactive]⟩, crow]
      split_ifs <;> push_cast <;> ring
    · intro k _ hk
      rw [ite_eq_right, zero_mul, Rat.cast_zero, mul_zero]
      rintro ⟨hkr, -⟩
      refine hk (Fin.ext ((hnd.getElem_inj_iff (hi := by simp)
        (hj := by simpa using hk₀)).1 ?_))
      simp only [List.getElem_map, Fin.getElem_fin] at hkr ⊢
      omega
    · simp
  · rw [Finset.sum_eq_zero, add_zero]
    intro k _
    rw [ite_eq_right, zero_mul, Rat.cast_zero, mul_zero]
    rintro ⟨hkr, hres⟩
    have hv := hrs _ (hmem k)
    refine hcond ⟨by omega, ?_, ?_⟩
    · rw [hkr, Nat.add_sub_cancel_left]
      exact hmem k
    · rw [hkr, Nat.add_sub_cancel_left]
      simp only [Fin.getElem_fin] at hv hres ⊢
      generalize (c.branch rs[(k : ℕ)].branch).elem = e at hv hres ⊢
      cases e <;> first | rfl | simp [Element.value?, Element.isReactive] at hv hres

/-- The values of an instance are within the radii of the box. -/
private theorem VariesTo.abs_sub_le {v : ℕ → ℚ} (hmem : ∀ r ∈ rs, r.lo ≤ v r.branch ∧
    v r.branch ≤ r.hi) (n : ℕ) (k : Fin rs.length) :
    |((v rs[k].branch : ℚ) : ℝ) - (c.value rs[k].branch : ℚ)| ≤
      realOfList rs.length (c.dcBox rs n).radius k := by
  obtain ⟨h₁, h₂⟩ : rs[k].lo ≤ v rs[k].branch ∧ v rs[k].branch ≤ rs[k].hi :=
    hmem _ (List.getElem_mem k.isLt)
  have hl := le_max_left (rs[k].hi - c.value rs[k].branch) (c.value rs[k].branch - rs[k].lo)
  have hr := le_max_right (rs[k].hi - c.value rs[k].branch) (c.value rs[k].branch - rs[k].lo)
  have e : realOfList rs.length (c.dcBox rs n).radius k =
      ((max (rs[k].hi - c.value rs[k].branch) (c.value rs[k].branch - rs[k].lo) : ℚ) : ℝ) := by
    simp [dcBox, realOfList, ofList_apply, List.getD_eq_getElem?_getD]
  rw [e, abs_le]
  constructor <;> cast_linarith only [h₁, h₂, hl, hr]

/-! ### Operating points and readings -/

/-- Operating points are the solutions of `F z = -(G u + b)`. -/
private theorem isOperatingPoint_iff_mulVec_eq (hc : c.check = true) {u : Fin c.inputs → ℝ}
    {φ : Fin c.nodes → ℝ} {i : Fin c.branches.length → ℝ} :
    c.IsOperatingPoint u φ i ↔ c.mna.F *ᵥ Fin.append φ i = -(c.mna.G *ᵥ u + c.mna.b) := by
  rw [isOperatingPoint_iff hc, add_assoc, add_eq_zero_iff_eq_neg]

/-- A unique solution of the DC equations is a unique operating point. -/
private theorem existsUnique_isOperatingPoint (hc : c.check = true) {u : Fin c.inputs → ℝ}
    (h : ∃! z : Fin c.size → ℝ, c.mna.F *ᵥ z = -(c.mna.G *ᵥ u + c.mna.b)) :
    ∃! z : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ), c.IsOperatingPoint u z.1 z.2 := by
  obtain ⟨z, hz, huniq⟩ := h
  refine ⟨(fun k => z (Fin.castAdd _ k), fun b => z (Fin.natAdd _ b)), ?_, fun y hy => ?_⟩
  · exact (isOperatingPoint_iff_mulVec_eq hc).2 (by rwa [Fin.append_castAdd_natAdd])
  · have h := huniq _ ((isOperatingPoint_iff_mulVec_eq hc).1 hy)
    refine Prod.ext (funext fun k => ?_) (funext fun b => ?_)
    · simp [← h]
    · simp [← h]

/-- The row of a probe applied to the unknowns is the reading. -/
private theorem dotProduct_probe (p : Probe) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) {nodes : ℕ} (hn : c.nodes = nodes) :
    realOfList c.size ((List.range c.size).map (p.entry nodes)) ⬝ᵥ Fin.append φ i =
      p.eval φ i := by
  subst hn
  have h := congrFun (probeRows_mulVec (c := c) [p] φ i) ⟨0, Nat.zero_lt_one⟩
  simpa [mulVec, dotProduct, probeRows, rowsOf, realOfList, ofLists_apply, ofList_apply,
    List.getD_eq_getElem?_getD] using h

/-- **The solution of the centre for the right side of an instance**, read by `f`: an affine form
of the inputs, with the computed coefficients. The instance `c'` has the sources of `c`. -/
private theorem dotProduct_inv_mulVec_rhs {c' : Netlist}
    (hG : ∀ (r : Fin c'.size) (k : ℕ), c'.gEntry r k = c.gEntry r k)
    (hb : ∀ r : Fin c'.size, c'.bEntry r = c.bEntry r) (inv : List (List ℚ)) (f : List ℚ)
    (u : Fin c'.inputs → ℝ) :
    realOfList c'.size f ⬝ᵥ realOfRows c'.size c'.size inv *ᵥ (-(c'.mna.G *ᵥ u + c'.mna.b)) =
      (rowDotNZ (f.take c'.size) (c.dcOffset c'.size inv) : ℚ) + ∑ k : Fin c'.inputs,
        (((c.dcPerInput c'.size c'.inputs inv).map (rowDotNZ (f.take c'.size))).getD k 0 : ℚ) *
          u k := by
  have hr : -(c'.mna.G *ᵥ u + c'.mna.b) =
      realOfList c'.size ((List.range c'.size).map fun i => -c.bEntry i) +
        ∑ k : Fin c'.inputs,
          u k • realOfList c'.size ((List.range c'.size).map fun i => -c.gEntry i k) := by
    funext r
    simp only [Pi.neg_apply, Pi.add_apply, mulVec, dotProduct, G_apply, b_apply, hG, hb,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realOfList, ofList_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt, Option.map_some,
      Option.getD_some, Rat.cast_neg]
    rw [neg_add, add_comm, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  rw [hr, mulVec_add, mulVec_sum, dotProduct_add, dotProduct_sum]
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, realOfRows_mulVec, ← cast_rowDot_take,
    rowDotNZ_eq]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
  simp [dcPerInput, List.getD_eq_getElem?_getD, mul_comm, rowDotNZ_eq]

/-- The same reading stays within `affineRad` of `affineMid` over the input ranges. -/
private theorem abs_dotProduct_rhs_sub_le {c' : Netlist}
    (hG : ∀ (r : Fin c'.size) (k : ℕ), c'.gEntry r k = c.gEntry r k)
    (hb : ∀ r : Fin c'.size, c'.bEntry r = c.bEntry r) (inv : List (List ℚ)) (f : List ℚ)
    {U : List SignalRange} {u : Fin c'.inputs → ℝ} (hu : c'.InputsWithin U u) :
    |realOfList c'.size f ⬝ᵥ realOfRows c'.size c'.size inv *ᵥ (-(c'.mna.G *ᵥ u + c'.mna.b)) -
        affineMid U (rowDotNZ (f.take c'.size) (c.dcOffset c'.size inv))
          ((c.dcPerInput c'.size c'.inputs inv).map (rowDotNZ (f.take c'.size)))| ≤
      affineRad U ((c.dcPerInput c'.size c'.inputs inv).map (rowDotNZ (f.take c'.size))) := by
  rw [dotProduct_inv_mulVec_rhs hG hb]
  exact SignalRange.abs_affine_sub_le (by simp [dcPerInput]) _ hu

/-- **The enclosure is sound.** If `dcEnclosure` returns the interval `R`, then every netlist `c'`
that varies from `c` in the values of the ranges `rs`, with these values in their ranges, has, for
all inputs in their ranges, exactly one operating point, and the probe reads a value in `R`
there. -/
theorem mem_of_dcEnclosure {p : Probe} {U : List SignalRange} {cert : RankOneCert}
    {R : SignalRange} (hR : c.dcEnclosure rs p U cert = some R) {v : ℕ → ℚ} {c' : Netlist}
    (hv : c.VariesTo rs v c') (hmem : ∀ r ∈ rs, r.lo ≤ v r.branch ∧ v r.branch ≤ r.hi)
    {u : Fin c'.inputs → ℝ} (hu : c'.InputsWithin U u) :
    (∃! z : (Fin c'.nodes → ℝ) × (Fin c'.branches.length → ℝ), c'.IsOperatingPoint u z.1 z.2) ∧
      ∀ φ i, c'.IsOperatingPoint u φ i → p.eval φ i ∈ R.toSet := by
  have hsize : c.size = c'.size := by simp only [size, hv.nodes, hv.length]
  rw [dcEnclosure, hsize, ← hv.inputs] at hR
  simp only [dcEnclosureOn, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, dcGuard] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hp⟩, hnd⟩, hrs⟩, hU⟩, hbox⟩, ht⟩, rfl⟩ := hR
  have hrs' : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact (hrs r hr).1.1.2
  have hc' : c'.check = true := hv.check hc fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact (hrs r hr).1.2.trans_le (hmem r hr).1
  have hF := hv.F_eq_matrix hrs' hnd
  have hδ := VariesTo.abs_sub_le (c := c) hmem c'.size
  have hG (r : Fin c'.size) (k : ℕ) : c'.gEntry r k = c.gEntry r k :=
    (hv.entries hrs' (r.isLt.trans_eq hsize.symm)).2.2.1 k
  have hb (r : Fin c'.size) : c'.bEntry r = c.bEntry r :=
    (hv.entries hrs' (r.isLt.trans_eq hsize.symm)).2.2.2
  have ht' (k : Fin rs.length) :
      |(c.dcBox rs c'.size).bVec c'.size k ⬝ᵥ
          realOfRows c'.size c'.size cert.inv *ᵥ (-(c'.mna.G *ᵥ u + c'.mna.b))| +
        ((rowDot ((cert.gain c'.size rs.length (c.dcBox rs c'.size)).getD k []) cert.t : ℚ) : ℝ) ≤
      (cert.t.getD k 0 : ℚ) := by
    have h₁ := abs_dotProduct_rhs_sub_le hG hb cert.inv ((c.dcBox rs c'.size).b.getD k []) hu
    have h₂ := (Rat.cast_le (K := ℝ)).2 (ht k k.isLt)
    push_cast at h₂
    linarith [abs_sub_abs_le_abs_sub
      ((c.dcBox rs c'.size).bVec c'.size k ⬝ᵥ
        realOfRows c'.size c'.size cert.inv *ᵥ (-(c'.mna.G *ᵥ u + c'.mna.b)))
      (affineMid U (rowDotNZ (((c.dcBox rs c'.size).b.getD k []).take c'.size)
        (c.dcOffset c'.size cert.inv)) ((c.dcPerInput c'.size c'.inputs cert.inv).map
          (rowDotNZ (((c.dcBox rs c'.size).b.getD k []).take c'.size))) : ℝ)]
  refine ⟨existsUnique_isOperatingPoint hc'
    (hF ▸ RankOneCert.existsUnique_of_checkBox hbox hδ _), fun φ i hop => ?_⟩
  have hz := (isOperatingPoint_iff_mulVec_eq hc').1 hop
  rw [hF] at hz
  have h₁ := RankOneCert.abs_dotProduct_sub_le_of_checkBox hbox hδ hz ht'
    ((List.range c'.size).map (p.entry c.nodes))
  have h₂ := abs_dotProduct_rhs_sub_le hG hb cert.inv
    ((List.range c'.size).map (p.entry c.nodes)) hu
  rw [dotProduct_probe p φ i hv.nodes, abs_le] at h₁
  rw [abs_le] at h₂
  rw [SignalRange.toSet, mem_Icc]
  push_cast
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end Netlist

namespace Text

namespace DCRange

variable (S : DCRange) (P : ParsedNetlist)

/-- **The enclosure of the reading of a range requirement**, from untrusted data: the parameter
values `centre` of one instance and a certificate for the DC equations of that instance
(`Netlist.dcEnclosure`, with the ranges `ToleranceDecl.valueRanges` of the declared elements).
A parameter that sets several elements is treated as independent values of these elements, each in
its range. The centre need not be admitted. -/
@[expose] def enclosure (centre : List ℚ) (cert : RankOneCert) : Option SignalRange :=
  (S.tol.substitute centre P).netlist.dcEnclosure (S.tol.valueRanges P) S.reading S.sources cert

/-- **The range check by an enclosure**: the declaration is attached to the netlist, and the
enclosure of the reading is within the required bounds. -/
@[expose] def checkEnclosure (centre : List ℚ) (cert : RankOneCert) : Bool :=
  decide (S.tol.Declared P S.nominal) &&
    match S.enclosure P centre cert with
    | some R => S.within R.lo && S.within R.hi
    | none => false

variable {S P}

/-- **The enclosure contains every reading**: for every admitted instance and all input values in
their ranges there is exactly one operating point, and the probe reads a value in the enclosure
there. -/
theorem mem_of_enclosure {centre : List ℚ} {cert : RankOneCert} {R : SignalRange}
    (h : S.enclosure P centre cert = some R) {θ : List ℚ} (hθ : S.tol.Admits θ)
    {u : Fin (S.circuit P θ).inputs → ℝ} (hu : (S.circuit P θ).InputsWithin S.sources u) :
    (∃! z : (Fin (S.circuit P θ).nodes → ℝ) × (Fin (S.circuit P θ).branches.length → ℝ),
      (S.circuit P θ).IsOperatingPoint u z.1 z.2) ∧
    ∀ φ i, (S.circuit P θ).IsOperatingPoint u φ i → S.reading.eval φ i ∈ R.toSet := by
  obtain ⟨hv, hmem⟩ := ToleranceDecl.variesTo_substitute (P := P) centre hθ
  exact Netlist.mem_of_dcEnclosure h hv hmem hu

/-- Bounds that hold at both ends of an interval hold on it. -/
private theorem within_of_mem {R : SignalRange} (hlo : S.within R.lo = true)
    (hhi : S.within R.hi = true) {y : ℝ} (hy : y ∈ R.toSet) : S.Within y := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · simp only [within, Option.mem_def.1 ha, Bool.and_eq_true, decide_eq_true_eq] at hlo
    exact (Rat.cast_le.2 hlo.1).trans hy.1
  · simp only [within, Option.mem_def.1 hb, Bool.and_eq_true, decide_eq_true_eq] at hhi
    exact hy.2.trans (Rat.cast_le.2 hhi.2)

/-- **An accepted enclosure proves the claim**: for every admitted instance of the netlist and
all input values in their ranges there is exactly one operating point, and the probe reads a value
within the bounds there. -/
theorem holds_of_checkEnclosure {centre : List ℚ} {cert : RankOneCert}
    (h : S.checkEnclosure P centre cert = true) : S.Holds P := by
  simp only [checkEnclosure, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next R hR =>
    simp only [Bool.and_eq_true] at h
    exact fun θ hθ u hu => ⟨(mem_of_enclosure hR hθ hu).1, fun φ i hop =>
      within_of_mem h.1 h.2 ((mem_of_enclosure hR hθ hu).2 φ i hop)⟩
  · exact absurd h (by simp)

end DCRange

end Text

end Cslib.Electrical
