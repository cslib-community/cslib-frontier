/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery

/-!
# Cutting an interval out of a vertex rotation

Swapping the outgoing successors at the end of a proper interval and before its beginning
closes the interval and its complement into separate cycles. The orbit relation remembers
the original vertex and which side of the interval each dart lies on.

## Main results

* `Cslib.Complexity.Graph.RotationSystem.sameCycle_swap_cutInterval_iff` identifies those orbits.
* `Cslib.Complexity.Graph.RotationSystem.rotationDistance_eq_of_cutInterval` preserves the
  first-hit ranks measured from the start of the transferred interval.
* `Cslib.Complexity.Graph.RotationSystem.mem_rotationInterval_iff_of_cutInterval` preserves
  clockwise betweenness within either resulting vertex cycle.
* `Cslib.Complexity.Graph.RotationSystem.exists_split_cutInterval` realizes the swap as a rotation
  system on the graph with the selected ends moved to the new vertex label.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv

variable {G : Graph} (r : RotationSystem G)

/-- The outgoing swap at the last dart of a proper directed interval and at the predecessor
of its first dart preserves the original vertex fibers and divides the selected fiber into
exactly two orbits, the inclusive interval and its complement. -/
theorem sameCycle_swap_cutInterval_iff (a b : Dart G) (hab : a.vertex = b.vertex)
    (hproper : r.rotate b ≠ a) (d e : Dart G) :
    (r.rotate * swap b (r.rotate.symm a)).SameCycle d e ↔ d.vertex = e.vertex ∧
      ((d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b) ↔
        (e.vertex = a.vertex ∧ r.rotationDistance a e ≤ r.rotationDistance a b)) := by
  let c := r.rotate.symm a
  let selected (x : Dart G) := x.vertex = a.vertex ∧
    r.rotationDistance a x ≤ r.rotationDistance a b
  have hca : r.rotate c = a := r.rotate.apply_symm_apply a
  have hc : a.vertex = c.vertex := hca ▸ r.vertex_rotate c
  have hnext := r.rotationDistance_rotate_of_ne a b hab hproper
  have hlast := r.rotationDistance_of_rotate_eq a c hc hca
  have hperiod := r.rotationDistance_lt_period (hab.trans (r.vertex_rotate b).symm)
  have hb : selected b := ⟨hab.symm, le_rfl⟩
  have hcOut : ¬ selected c := fun ⟨_, h⟩ => by omega
  have hnextOut : ¬ selected (r.rotate b) := fun ⟨_, h⟩ => by omega
  have hstable (x : Dart G) : selected ((r.rotate * swap b c) x) ↔ selected x := by
    rcases eq_or_ne x b with rfl | hxb
    · rw [Perm.mul_apply, swap_apply_left, hca]
      exact iff_of_true ⟨rfl, by rw [r.rotationDistance_self]; omega⟩ hb
    rcases eq_or_ne x c with rfl | hxc
    · rw [Perm.mul_apply, swap_apply_right]
      exact iff_of_false hnextOut hcOut
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxb hxc]
    by_cases hv : x.vertex = a.vertex
    · have hdist := r.rotationDistance_rotate_of_ne a x hv.symm fun h =>
        hxc (r.rotate.injective (h.trans hca.symm))
      have hdiff : r.rotationDistance a x ≠ r.rotationDistance a b := fun h =>
        hxb ((r.pow_rotationDistance a x hv.symm).symm.trans (h ▸ r.pow_rotationDistance a b hab))
      simp only [selected, r.vertex_rotate, hv, true_and, hdist]; omega
    · simp [selected, hv, r.vertex_rotate]
  change (r.rotate * swap b c).SameCycle d e ↔ d.vertex = e.vertex ∧ (selected d ↔ selected e)
  rw [Perm.CycleSurgery.sameCycle_mul_swap_iff_of_separating
    ((r.sameCycle_iff b c).mpr (hab.symm.trans hc)) selected hb hcOut hstable,
    r.sameCycle_iff]

private theorem pow_swap_cutInterval (a b : Dart G) (hab : a.vertex = b.vertex)
    (n : ℕ) (hn : n ≤ r.rotationDistance a b) :
    ((r.rotate * swap b (r.rotate.symm a)) ^ n) a = (r.rotate ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnb := r.pow_ne_of_lt_rotationDistance a b hab (show n < _ from hn)
    have hna : (r.rotate ^ n) a ≠ r.rotate.symm a := by
      intro h
      have hreturn : (r.rotate ^ (n + 1)) a = a := by
        rw [pow_succ', Perm.mul_apply, h, Equiv.apply_symm_apply]
      have hrank := r.rotationDistance_pow a (n + 1)
      rw [hreturn, r.rotationDistance_self,
        Nat.mod_eq_of_lt (hn.trans_lt (r.rotationDistance_lt_period hab))] at hrank
      omega
    rw [pow_succ', Perm.mul_apply, ih (Nat.le_of_succ_le hn),
      Perm.mul_apply, swap_apply_of_ne_of_ne hnb hna, pow_succ', Perm.mul_apply]

/-- The cut preserves first-hit ranks from the first dart through the last dart
of the transferred interval, even when the target reindexes the darts. -/
theorem rotationDistance_eq_of_cutInterval {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (a b d : Dart G) (hab : a.vertex = b.vertex)
    (had : a.vertex = d.vertex) (hend : (e a).vertex = (e d).vertex)
    (hcut : r.rotationDistance a d ≤ r.rotationDistance a b)
    (hrotate : Function.Semiconj e
      (r.rotate * swap b (r.rotate.symm a) : Perm (Dart G)) s.rotate) :
    s.rotationDistance (e a) (e d) = r.rotationDistance a d := by
  have hit (n : ℕ) (hn : n ≤ r.rotationDistance a b) :
      (s.rotate ^ n) (e a) = e ((r.rotate ^ n) a) := by
    calc
      _ = e (((r.rotate * swap b (r.rotate.symm a)) ^ n) a) := by
        simpa only [Perm.iterate_eq_pow] using (hrotate.iterate_right n a).symm
      _ = _ := congrArg e (r.pow_swap_cutInterval a b hab n hn)
  apply s.rotationDistance_eq _ _ hend
  · rw [hit _ hcut, r.pow_rotationDistance a d had]
  · intro k hk heq
    rw [hit k (hk.le.trans hcut)] at heq
    exact r.pow_ne_of_lt_rotationDistance a d had hk (e.injective heq)

private theorem rotationDistance_eq_of_cutInterval_complement {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (a b d : Dart G) (hab : a.vertex = b.vertex)
    (hproper : r.rotate b ≠ a) (had : a.vertex = d.vertex)
    (hend : (e (r.rotate b)).vertex = (e d).vertex)
    (hcut : r.rotationDistance a b < r.rotationDistance a d)
    (hrotate : Function.Semiconj e
      (r.rotate * swap b (r.rotate.symm a) : Perm (Dart G)) s.rotate) :
    s.rotationDistance (e (r.rotate b)) (e d) = r.rotationDistance (r.rotate b) d := by
  let first := r.rotate b
  let last := r.rotate.symm a
  have hfirst : a.vertex = first.vertex := hab.trans (r.vertex_rotate b).symm
  have hlast : a.vertex = last.vertex := by
    simpa only [last, Equiv.apply_symm_apply] using r.vertex_rotate last
  have hfirst_rank : r.rotationDistance a first = r.rotationDistance a b + 1 :=
    r.rotationDistance_rotate_of_ne a b hab hproper
  have hlast_rank : r.rotationDistance a last = Function.minimalPeriod r.rotate a - 1 :=
    r.rotationDistance_of_rotate_eq a last hlast (r.rotate.apply_symm_apply a)
  have hle : r.rotationDistance a d ≤ r.rotationDistance a last := by
    have h := r.rotationDistance_lt_period had
    omega
  have hfd : r.rotationDistance a first ≤ r.rotationDistance a d := by omega
  have hfl := hfd.trans hle
  apply r.rotationDistance_eq_of_cutInterval s e first last d
    (hfirst.symm.trans hlast) (hfirst.symm.trans had) hend
  · rw [r.rotationDistance_eq_sub_of_le hfirst had hfd,
      r.rotationDistance_eq_sub_of_le hfirst hlast hfl]
    omega
  · change Function.Semiconj e (r.rotate * swap last (r.rotate.symm (r.rotate b)) :
      Perm (Dart G)) s.rotate
    rw [Equiv.symm_apply_apply, swap_comm last b]
    exact hrotate

/-- Three distinct darts at a common vertex after a proper interval cut have
the same clockwise betweenness as before the cut. The darts can lie in the
transferred interval, its complement, or an untouched vertex cycle. -/
theorem mem_rotationInterval_iff_of_cutInterval {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (a b : Dart G) (hab : a.vertex = b.vertex)
    (hproper : r.rotate b ≠ a)
    (hrotate : Function.Semiconj e
      (r.rotate * swap b (r.rotate.symm a) : Perm (Dart G)) s.rotate)
    (p q t : Dart G) (hpq : (e p).vertex = (e q).vertex) (hpt : (e p).vertex = (e t).vertex)
    (hnepq : p ≠ q) (hneqt : q ≠ t) (hnept : p ≠ t) :
    e q ∈ s.rotationInterval (e p) (e t) ↔ q ∈ r.rotationInterval p t := by
  let cut : Perm (Dart G) := r.rotate * swap b (r.rotate.symm a)
  let selected (d : Dart G) := d.vertex = a.vertex ∧
    r.rotationDistance a d ≤ r.rotationDistance a b
  have hpow (d : Dart G) (n : ℕ) : (s.rotate ^ n) (e d) = e ((cut ^ n) d) := by
    simpa only [Perm.iterate_eq_pow] using (hrotate.iterate_right n d).symm
  have same (d f : Dart G) (h : (e d).vertex = (e f).vertex) :
      d.vertex = f.vertex ∧ (selected d ↔ selected f) := by
    obtain ⟨n, hn⟩ := ((s.sameCycle_iff _ _).mpr h).exists_nat_pow_eq
    rw [hpow] at hn
    exact (r.sameCycle_swap_cutInterval_iff a b hab hproper d f).mp
      ⟨(n : ℤ), by rw [zpow_natCast]; exact e.injective hn⟩
  have horigin (o : Dart G) (hop : o.vertex = p.vertex) (hep : (e o).vertex = (e p).vertex)
      (eqRank : ∀ d, o.vertex = d.vertex → (e o).vertex = (e d).vertex →
        s.rotationDistance (e o) (e d) = r.rotationDistance o d) :
      e q ∈ s.rotationInterval (e p) (e t) ↔ q ∈ r.rotationInterval p t := by
    have hoq := hop.trans (same p q hpq).1
    have hot := hop.trans (same p t hpt).1
    rw [s.mem_rotationInterval_iff_ranks (e o) (e p) (e q) (e t) hep (hep.trans hpq)
      (hep.trans hpt) (e.injective.ne hnepq) (e.injective.ne hneqt) (e.injective.ne hnept),
      r.mem_rotationInterval_iff_ranks o p q t hop hoq hot hnepq hneqt hnept,
      eqRank p hop hep, eqRank q hoq (hep.trans hpq), eqRank t hot (hep.trans hpt)]
  have cycle_vertex (d f : Dart G) (h : cut.SameCycle d f) : (e d).vertex = (e f).vertex :=
    (s.sameCycle_iff _ _).mp (h.map_of_semiconj hrotate)
  by_cases hv : p.vertex = a.vertex
  · by_cases hp : selected p
    · have hsel : selected a := ⟨rfl, by rw [r.rotationDistance_self]; exact Nat.zero_le _⟩
      have hep := cycle_vertex a p
        ((r.sameCycle_swap_cutInterval_iff a b hab hproper a p).mpr
          ⟨hv.symm, (iff_of_true hsel hp)⟩)
      apply horigin a hv.symm hep
      intro d had hend
      exact r.rotationDistance_eq_of_cutInterval s e a b d hab had hend
        (((same a d hend).2.mp hsel).2) hrotate
    · have hnext := r.rotationDistance_rotate_of_ne a b hab hproper
      have hnsel : ¬selected (r.rotate b) := fun ⟨_, h⟩ => by omega
      have hop : (r.rotate b).vertex = p.vertex :=
        (r.vertex_rotate b).trans (hab.symm.trans hv.symm)
      have hep := cycle_vertex (r.rotate b) p
        ((r.sameCycle_swap_cutInterval_iff a b hab hproper (r.rotate b) p).mpr
          ⟨hop, iff_of_false hnsel hp⟩)
      apply horigin (r.rotate b) hop hep
      intro d htarget hend
      have had : a.vertex = d.vertex := (hab.trans (r.vertex_rotate b).symm).trans htarget
      have hd : r.rotationDistance a b < r.rotationDistance a d :=
        lt_of_not_ge fun h => hnsel ((same (r.rotate b) d hend).2.mpr ⟨had.symm, h⟩)
      exact r.rotationDistance_eq_of_cutInterval_complement s e a b d hab hproper had hend hd
        hrotate
  · apply horigin p rfl rfl
    intro d hpd hend
    have huncut (n : ℕ) : (cut ^ n) p = (r.rotate ^ n) p := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have h := (r.sameCycle_iff p ((r.rotate ^ n) p)).mp
          (Perm.sameCycle_pow_right.mpr .rfl)
        have hnb : (r.rotate ^ n) p ≠ b := fun he =>
          hv (h.trans ((congrArg Dart.vertex he).trans hab.symm))
        have hnc : (r.rotate ^ n) p ≠ r.rotate.symm a := by
          intro he
          have hc := r.vertex_rotate (r.rotate.symm a)
          rw [Equiv.apply_symm_apply] at hc
          exact hv (h.trans ((congrArg Dart.vertex he).trans hc.symm))
        rw [pow_succ', Perm.mul_apply, ih]
        change r.rotate (swap b (r.rotate.symm a) ((r.rotate ^ n) p)) = _
        rw [swap_apply_of_ne_of_ne hnb hnc, pow_succ', Perm.mul_apply]
    apply s.rotationDistance_eq _ _ hend
    · rw [hpow, huncut, r.pow_rotationDistance p d hpd]
    · intro n hn he
      rw [hpow, huncut] at he
      exact r.pow_ne_of_lt_rotationDistance p d hpd hn (e.injective he)

/-- Move a proper directed interval to a vertex label distinct from all original incident
vertices. The split retains every edge occurrence and end tag, and its rotation in these
coordinates is the literal outgoing swap at the two ends of the cut. -/
theorem exists_split_cutInterval (a b : Dart G) (hab : a.vertex = b.vertex)
    (hproper : r.rotate b ≠ a) (w : ℕ) (hfresh : ∀ d : Dart G, d.vertex ≠ w) :
    ∃ (H : Graph) (E : Fin G.edges.length ≃ Fin H.edges.length) (s : RotationSystem H),
      H.vertices = w :: G.vertices ∧
      (∀ d : Dart G, Dart.vertex (G := H) (E d.1, d.2) =
        if d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
        then w else d.vertex) ∧
      s.rotate = (Equiv.prodCongr E (Equiv.refl Bool)).permCongr
        (r.rotate * swap b (r.rotate.symm a)) := by
  classical
  let selected (d : Dart G) := d.vertex = a.vertex ∧
    r.rotationDistance a d ≤ r.rotationDistance a b
  obtain ⟨H, E, hdecl, hEnds⟩ := G.exists_split_darts selected w
  let D : Dart G ≃ Dart H := Equiv.prodCongr E (Equiv.refl Bool)
  let f := r.rotate * swap b (r.rotate.symm a)
  refine ⟨H, E, ⟨D.permCongr f, fun d e => ?_⟩, hdecl, hEnds, rfl⟩
  obtain ⟨d, rfl⟩ := D.surjective d
  obtain ⟨e, rfl⟩ := D.surjective e
  have hvertex (d : Dart G) : (D d).vertex = _ := hEnds d
  rw [Perm.sameCycle_equiv_iff D f _ fun x => by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply],
    r.sameCycle_swap_cutInterval_iff a b hab hproper, hvertex, hvertex]
  change d.vertex = e.vertex ∧ (selected d ↔ selected e) ↔
    (if selected d then w else d.vertex) = (if selected e then w else e.vertex)
  by_cases hd : selected d <;> by_cases he : selected e
  · simp [hd, he, hd.1.trans he.1.symm]
  · simp [hd, he, Ne.symm (hfresh e)]
  · simp [hd, he, hfresh d]
  · simp [hd, he]

end Cslib.Complexity.Graph.RotationSystem
