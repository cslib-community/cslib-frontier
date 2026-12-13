/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
public import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Dynamics.PeriodicPts.Lemmas
import CslibFrontier.Tactic.LRATTauto

/-!
# Linear ranks and literal directed rotation intervals

Cutting a finite vertex cycle at any one of its darts gives first-hit ranks. These ranks
retain the direction of the supplied rotation, without a geometric realization or any
restriction on the graph's loops or components.

* `Cslib.Complexity.Graph.RotationSystem.exists_consecutive_class_of_no_alternates` finds a
  class that forms a consecutive interval when distinct classes do not alternate.
* `Cslib.Complexity.Graph.RotationSystem.rotationDistance_le_iff_portRank_between` turns an
  inclusive interval of linear ranks into an interval of first-hit distances.

These support the cut-vertex argument in Claim A of [FulekKynclPalvolgyi2017], §3,
tracked in [issue #3091](https://github.com/cslib-community/cslib-frontier/issues/3091).
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

variable {G : Graph} (r : RotationSystem G)

private theorem pow_apply_eq_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a : Dart G) (n : ℕ) :
    (s.rotate ^ n) (e a) = e ((r.rotate ^ n) a) := by
  simpa only [Equiv.Perm.iterate_eq_pow] using (h.iterate_right n a).symm

/-- An injective map that commutes with the successors preserves first-hit distance. -/
private theorem rotationDistance_eq_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a b : Dart G) :
    s.rotationDistance (e a) (e b) = r.rotationDistance a b := by
  classical
  have hpow := r.pow_apply_eq_of_semiconj s e h a
  have hcycle : s.rotate.SameCycle (e a) (e b) ↔ r.rotate.SameCycle a b := by
    refine ⟨fun hs => ?_, fun hr => hr.map_of_semiconj h⟩
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    rw [hpow] at hn
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact e.injective hn⟩
  by_cases hab : r.rotate.SameCycle a b
  · have hv := (r.sameCycle_iff a b).mp hab
    apply s.rotationDistance_eq _ _ ((s.sameCycle_iff _ _).mp (hcycle.mpr hab))
    · rw [hpow, r.pow_rotationDistance a b hv]
    · intro n hn heq
      rw [hpow] at heq
      exact r.pow_ne_of_lt_rotationDistance a b hv hn (e.injective heq)
  · simp only [rotationDistance, hab, hcycle, ↓reduceDIte]

/-- An injective map that commutes with the successors preserves membership in each
literal directed rotation interval. -/
theorem mem_rotationInterval_iff_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a b c : Dart G) :
    e b ∈ s.rotationInterval (e a) (e c) ↔ b ∈ r.rotationInterval a c := by
  classical
  simp only [rotationInterval, r.rotationDistance_eq_of_semiconj s e h, Finset.mem_image,
    r.pow_apply_eq_of_semiconj s e h, e.injective.eq_iff]

/-- First-hit distance is bounded by any successful forward iterate. -/
theorem rotationDistance_le {a b : Dart G} (hab : a.vertex = b.vertex) {n : ℕ}
    (hn : (r.rotate ^ n) a = b) : r.rotationDistance a b ≤ n := by
  classical
  rw [rotationDistance, dite_eq_left ((r.sameCycle_iff a b).mpr hab)]
  exact Nat.find_min' _ hn

private theorem period_pos (a : Dart G) : 0 < Function.minimalPeriod r.rotate a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (r.rotate.injective.mem_periodicPts a)

/-- First-hit ranks fit in one complete vertex cycle, including singleton cycles. -/
theorem rotationDistance_lt_period {a b : Dart G} (hab : a.vertex = b.vertex) :
    r.rotationDistance a b < Function.minimalPeriod r.rotate a := by
  have hm : (r.rotate ^ (r.rotationDistance a b % Function.minimalPeriod r.rotate a)) a = b := by
    rw [← r.rotate.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
      r.rotate.iterate_eq_pow]
    exact r.pow_rotationDistance a b hab
  exact (r.rotationDistance_le hab hm).trans_lt (Nat.mod_lt _ (r.period_pos a))

/-- First-hit ranks from a common origin distinguish darts on that vertex cycle. -/
theorem rotationDistance_eq_iff_eq (o a b : Dart G) (hoa : o.vertex = a.vertex)
    (hob : o.vertex = b.vertex) :
    r.rotationDistance o a = r.rotationDistance o b ↔ a = b :=
  ⟨fun h => (r.pow_rotationDistance o a hoa).symm.trans (h ▸ r.pow_rotationDistance o b hob),
    congrArg _⟩

/-- The rank of a forward iterate is its exponent reduced modulo the vertex period. -/
theorem rotationDistance_pow (o : Dart G) (k : ℕ) :
    r.rotationDistance o ((r.rotate ^ k) o) = k % Function.minimalPeriod r.rotate o := by
  have hv : o.vertex = ((r.rotate ^ k) o).vertex :=
    (r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_right.mpr .rfl)
  apply r.rotationDistance_eq _ _ hv
  · rw [← r.rotate.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
      r.rotate.iterate_eq_pow]
  · intro j hj heq
    have hlt := Nat.mod_lt k (r.period_pos o)
    have hiter : (r.rotate^[j]) o = (r.rotate^[k % Function.minimalPeriod r.rotate o]) o := by
      rw [r.rotate.iterate_eq_pow, heq, ← r.rotate.iterate_eq_pow,
        Function.iterate_mod_minimalPeriod_eq]
    exact hj.ne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hj.trans hlt) hlt).mp hiter)

/-- Forward rotation adds to a rank modulo the same vertex period. -/
theorem rotationDistance_pow_from (o a : Dart G) (hoa : o.vertex = a.vertex) (k : ℕ) :
    r.rotationDistance o ((r.rotate ^ k) a) =
      (r.rotationDistance o a + k) % Function.minimalPeriod r.rotate o := by
  calc
    _ = r.rotationDistance o ((r.rotate ^ (r.rotationDistance o a + k)) o) := by
      rw [Nat.add_comm (r.rotationDistance o a) k, pow_add, Equiv.Perm.mul_apply,
        r.pow_rotationDistance o a hoa]
    _ = _ := r.rotationDistance_pow _ _

private theorem period_eq (o a : Dart G) (hoa : o.vertex = a.vertex) :
    Function.minimalPeriod r.rotate a = Function.minimalPeriod r.rotate o := by
  simpa only [r.rotate.iterate_eq_pow, r.pow_rotationDistance o a hoa] using
    Function.minimalPeriod_apply_iterate (r.rotate.injective.mem_periodicPts o)
      (r.rotationDistance o a)

private theorem add_mod_eq_iff {a b c n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (a + b) % n = c ↔ a + b = c ∨ a + b = c + n := by
  by_cases h : a + b < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The directed distance is the difference of the two ranks, with one period
added when the walk passes through the origin. -/
theorem rotationDistance_eq_rank_diff {o a b : Dart G}
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex) :
    r.rotationDistance a b = if r.rotationDistance o a ≤ r.rotationDistance o b then
      r.rotationDistance o b - r.rotationDistance o a
    else r.rotationDistance o b + Function.minimalPeriod r.rotate o - r.rotationDistance o a := by
  have hab := hoa.symm.trans hob
  have hp := r.rotationDistance_lt_period hab
  rw [r.period_eq o a hoa] at hp
  have h := r.rotationDistance_pow_from o a hoa (r.rotationDistance a b)
  rw [r.pow_rotationDistance a b hab] at h
  rcases (add_mod_eq_iff (r.rotationDistance_lt_period hoa) hp
    (r.rotationDistance_lt_period hob)).mp h.symm with h | h <;> split_ifs <;> omega

/-- If two darts occur in order from a common origin, the distance between
them is the difference of their first-hit ranks. -/
theorem rotationDistance_eq_sub_of_le {o a b : Dart G}
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex)
    (hle : r.rotationDistance o a ≤ r.rotationDistance o b) :
    r.rotationDistance a b = r.rotationDistance o b - r.rotationDistance o a := by
  rw [r.rotationDistance_eq_rank_diff hoa hob, ite_eq_left hle]

/-- The actual directed rotation interval is the cyclic order of first-hit ranks at
any chosen cut. All three darts must be distinct and belong to that vertex cycle. -/
theorem mem_rotationInterval_iff_ranks (o a b c : Dart G)
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex) (hoc : o.vertex = c.vertex)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔
      (r.rotationDistance o a < r.rotationDistance o b ∧
        r.rotationDistance o b < r.rotationDistance o c) ∨
      (r.rotationDistance o b < r.rotationDistance o c ∧
        r.rotationDistance o c < r.rotationDistance o a) ∨
      (r.rotationDistance o c < r.rotationDistance o a ∧
        r.rotationDistance o a < r.rotationDistance o b) := by
  classical
  let n := Function.minimalPeriod r.rotate o
  let ra := r.rotationDistance o a
  let rb := r.rotationDistance o b
  let rc := r.rotationDistance o c
  let dist := r.rotationDistance a c
  have ha : ra < n := r.rotationDistance_lt_period hoa
  have hb : rb < n := r.rotationDistance_lt_period hob
  have hc : rc < n := r.rotationDistance_lt_period hoc
  have hd : dist < n := by
    simpa only [r.period_eq o a hoa] using r.rotationDistance_lt_period (hoa.symm.trans hoc)
  have hneab : ra ≠ rb := fun h => hab ((r.rotationDistance_eq_iff_eq o a b hoa hob).mp h)
  have hnebc : rb ≠ rc := fun h => hbc ((r.rotationDistance_eq_iff_eq o b c hob hoc).mp h)
  have hneac : ra ≠ rc := fun h => hac ((r.rotationDistance_eq_iff_eq o a c hoa hoc).mp h)
  have hdist : ra + dist = rc ∨ ra + dist = rc + n :=
    (add_mod_eq_iff ha hd hc).mp <| by
      simpa only [ra, rc, n, dist, r.pow_rotationDistance a c (hoa.symm.trans hoc)] using
        (r.rotationDistance_pow_from o a hoa dist).symm
  have pow_iff (k : ℕ) : (r.rotate ^ k) a = b ↔ (ra + k) % n = rb := by
    have hv : o.vertex = ((r.rotate ^ k) a).vertex :=
      hoa.trans ((r.sameCycle_iff _ _).mp
        (Equiv.Perm.sameCycle_pow_right.mpr .rfl))
    rw [← r.rotationDistance_eq_iff_eq o _ b hv hob, r.rotationDistance_pow_from o a hoa]
  constructor
  · intro hmem
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
    have hk' : k < dist := Finset.mem_range.mp hk
    have hsum := (add_mod_eq_iff ha (show k + 1 < n by omega) hb).mp
      ((pow_iff (k + 1)).mp heq)
    change (ra < rb ∧ rb < rc) ∨ (rb < rc ∧ rc < ra) ∨ (rc < ra ∧ ra < rb)
    omega
  · intro horder
    change (ra < rb ∧ rb < rc) ∨ (rb < rc ∧ rc < ra) ∨ (rc < ra ∧ ra < rb) at horder
    let m := if ra < rb then rb - ra else rb + n - ra
    have hm : 0 < m ∧ m ≤ dist ∧ (ra + m = rb ∨ ra + m = rb + n) := by
      dsimp only [m]
      split_ifs <;> omega
    refine Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), (pow_iff _).mpr ?_⟩
    rw [Nat.sub_add_cancel hm.1]
    exact (add_mod_eq_iff ha (by omega) hb).mpr hm.2.2

private noncomputable def vertexDart (v : ℕ) (h : ∃ d : Dart G, d.vertex = v) : Dart G :=
  Classical.choose h

/-- A zero-based linear rank of an incident dart, cutting each literal vertex cycle at
one classically chosen dart. Different indexed ends, including loop ends, remain distinct. -/
noncomputable def portRank (d : Dart G) : ℕ :=
  r.rotationDistance (vertexDart d.vertex ⟨d, rfl⟩) d

private theorem portRank_at (a d : Dart G) (had : a.vertex = d.vertex) :
    r.portRank d = r.rotationDistance (vertexDart a.vertex ⟨a, rfl⟩) d := by
  simp only [portRank, ← had]

/-- Ranks distinguish every actual dart at a vertex. -/
theorem portRank_injective (a b : Dart G) (hab : a.vertex = b.vertex)
    (heq : r.portRank a = r.portRank b) : a = b := by
  have hoa := Classical.choose_spec (p := fun d : Dart G => d.vertex = a.vertex) ⟨a, rfl⟩
  rw [r.portRank_at a a rfl, r.portRank_at a b hab] at heq
  exact (r.rotationDistance_eq_iff_eq _ a b hoa (hoa.trans hab)).mp heq

/-- The chosen linear ranks retain the supplied clockwise cyclic interval. -/
theorem mem_rotationInterval_iff_portRank (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hbc : b.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔
      (r.portRank a < r.portRank b ∧ r.portRank b < r.portRank c) ∨
      (r.portRank b < r.portRank c ∧ r.portRank c < r.portRank a) ∨
      (r.portRank c < r.portRank a ∧ r.portRank a < r.portRank b) := by
  have hoa := Classical.choose_spec (p := fun d : Dart G => d.vertex = a.vertex) ⟨a, rfl⟩
  rw [r.portRank_at a a rfl, r.portRank_at a b hab, r.portRank_at a c (hab.trans hbc)]
  exact r.mem_rotationInterval_iff_ranks _ a b c hoa (hoa.trans hab)
    (hoa.trans (hab.trans hbc)) hneab hnebc hneac

/-- If no two distinct color classes alternate at a vertex, some nonempty class forms
a consecutive interval in the linear ranks cut from its clockwise rotation.
This is the order-theoretic step in Claim A of [FulekKynclPalvolgyi2017], §3. -/
theorem exists_consecutive_class_of_no_alternates {ι : Type*} (color : Dart G → ι) {v : ℕ}
    (hv : ∃ a : Dart G, a.vertex = v)
    (hnonalt : ∀ a b c d : Dart G, a.vertex = v → color a = color b → color c = color d →
      color a ≠ color c → ¬r.Alternates a b c d) :
    ∃ a b : Dart G, a.vertex = v ∧ b.vertex = v ∧ color a = color b ∧
      ∀ d : Dart G, d.vertex = v →
        (color d = color a ↔ r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b) := by
  classical
  let covers (a b : Dart G) : Prop :=
    a.vertex = v ∧ b.vertex = v ∧ color a = color b ∧
      ∀ d : Dart G, d.vertex = v → color d = color a →
        r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b
  have classBounds (w : Dart G) (hw : w.vertex = v) :
      ∃ a b, covers a b ∧ color a = color w := by
    let S := Finset.univ.filter fun d : Dart G => d.vertex = v ∧ color d = color w
    have hmem (d : Dart G) : d ∈ S ↔ d.vertex = v ∧ color d = color w := by simp [S]
    have hne : S.Nonempty := ⟨w, (hmem w).mpr ⟨hw, rfl⟩⟩
    obtain ⟨a, has, hmin⟩ := S.exists_min_image r.portRank hne
    obtain ⟨b, hbs, hmax⟩ := S.exists_max_image r.portRank hne
    obtain ⟨ha, hac⟩ := (hmem a).mp has
    obtain ⟨hb, hbc⟩ := (hmem b).mp hbs
    refine ⟨a, b, ⟨ha, hb, hac.trans hbc.symm, fun d hd hc =>
      ⟨hmin d ((hmem d).mpr ⟨hd, hc.trans hac⟩), hmax d ((hmem d).mpr ⟨hd, hc.trans hac⟩)⟩⟩, hac⟩
  have hex : ∃ n : ℕ, ∃ a b, covers a b ∧ r.portRank b - r.portRank a = n := by
    obtain ⟨w, hw⟩ := hv
    obtain ⟨a, b, hab, _⟩ := classBounds w hw
    exact ⟨_, a, b, hab, rfl⟩
  obtain ⟨a, b, hbounds, hwidth⟩ := Nat.find_spec hex
  obtain ⟨ha, hb, hab, hcover⟩ := hbounds
  refine ⟨a, b, ha, hb, hab, fun z hz => ⟨hcover z hz, fun hzspan => ?_⟩⟩
  by_contra hza
  have hnA (d : Dart G) (hd : d.vertex = v) (hc : color d ≠ color a) :
      r.portRank d ≠ r.portRank a :=
    fun h => hc (congrArg color (r.portRank_injective d a (hd.trans ha.symm) h))
  have hnB (d : Dart G) (hd : d.vertex = v) (hc : color d ≠ color a) :
      r.portRank d ≠ r.portRank b :=
    fun h => hc ((congrArg color (r.portRank_injective d b (hd.trans hb.symm) h)).trans hab.symm)
  have hzi : r.portRank a < r.portRank z ∧ r.portRank z < r.portRank b :=
    ⟨lt_of_le_of_ne hzspan.1 (hnA z hz hza).symm, lt_of_le_of_ne hzspan.2 (hnB z hz hza)⟩
  have inside (d : Dart G) (hd : d.vertex = v) (hc : color d = color z) :
      r.portRank a < r.portRank d ∧ r.portRank d < r.portRank b := by
    by_contra hn
    have hda : color d ≠ color a := fun h => hza (hc.symm.trans h)
    have hA := hnA d hd hda
    have hB := hnB d hd hda
    have hout : r.portRank d < r.portRank a ∨ r.portRank b < r.portRank d := by omega
    have hzda : z ≠ d := ne_of_apply_ne r.portRank (by omega)
    have hab' : a ≠ b := ne_of_apply_ne r.portRank (by omega)
    have hza' : z ≠ a := fun h => hza (congrArg color h)
    have hzb' : z ≠ b := fun h => hza ((congrArg color h).trans hab.symm)
    have hda' : d ≠ a := fun h => hda (congrArg color h)
    have hdb' : d ≠ b := fun h => hda ((congrArg color h).trans hab.symm)
    have hzm := (r.mem_rotationInterval_iff_portRank a z b (ha.trans hz.symm)
      (hz.trans hb.symm) hza'.symm hzb' hab').mpr (Or.inl hzi)
    have hdm : d ∉ r.rotationInterval a b := by
      rw [r.mem_rotationInterval_iff_portRank a d b (ha.trans hd.symm)
        (hd.trans hb.symm) hda'.symm hdb' hab']
      omega
    exact hnonalt z d a b hz hc.symm hab hza
      ⟨hzda, hab', hza', hzb', hda', hdb', hz.trans hd.symm, ha.trans hb.symm,
        hz.trans ha.symm, iff_of_true hzm hdm⟩
  obtain ⟨c, d, hcd, hcz⟩ := classBounds z hz
  have hci := inside c hcd.1 hcz
  have hdi := inside d hcd.2.1 (hcd.2.2.1.symm.trans hcz)
  have hmin := Nat.find_min' hex ⟨c, d, hcd, rfl⟩
  omega

/-- A vertex cycle first reaches its starting dart at exponent zero. -/
@[simp] theorem rotationDistance_self (a : Dart G) : r.rotationDistance a a = 0 :=
  r.rotationDistance_eq a a rfl 0 rfl fun _ hk => (Nat.not_lt_zero _ hk).elim

/-- A different dart in the same source cycle has positive first-hit rank. -/
theorem rotationDistance_pos_of_ne {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (hne : a ≠ o) :
    0 < r.rotationDistance o a :=
  Nat.pos_of_ne_zero fun hzero => hne <| by
    simpa [hzero] using (r.pow_rotationDistance o a hoa).symm

/-- A forward source step adds one to the first-hit rank until it returns to the
specified cycle cut. -/
theorem rotationDistance_rotate_of_ne {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (hne : r.rotate a ≠ o) :
    r.rotationDistance o (r.rotate a) = r.rotationDistance o a + 1 := by
  have hk := r.rotationDistance_lt_period hoa
  have hkn : r.rotationDistance o a + 1 < Function.minimalPeriod r.rotate o := by
    refine lt_of_le_of_ne hk fun heq => hne ?_
    calc r.rotate a = (r.rotate ^ (r.rotationDistance o a + 1)) o := by
          rw [pow_succ', Equiv.Perm.mul_apply, r.pow_rotationDistance o a hoa]
      _ = o := by rw [heq, ← r.rotate.iterate_eq_pow, Function.iterate_minimalPeriod]
  have hp := r.rotationDistance_pow_from o a hoa 1
  rwa [pow_one, Nat.mod_eq_of_lt hkn] at hp

/-- The predecessor of a source cycle cut has its last rank, including unary cycles. -/
theorem rotationDistance_of_rotate_eq {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (heq : r.rotate a = o) :
    r.rotationDistance o a = Function.minimalPeriod r.rotate o - 1 := by
  have hperiod : Function.IsPeriodicPt r.rotate (r.rotationDistance o a + 1) o := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, r.rotate.iterate_eq_pow, pow_succ',
      Equiv.Perm.mul_apply, r.pow_rotationDistance o a hoa, heq]
  have hle := hperiod.minimalPeriod_le (Nat.succ_pos _)
  have hlt := r.rotationDistance_lt_period hoa
  omega

/-- The source vertex cycle after omitting its specified dart, in the original forward
order. A unary vertex cycle gives `Fin 0`, without inventing a corner dart. -/
@[expose] noncomputable def sourceTailEquiv {G : Graph} (r : RotationSystem G) (o : Dart G) :
    {d : Dart G // d.vertex = o.vertex ∧ d ≠ o} ≃
      Fin (Function.minimalPeriod r.rotate o - 1) where
  toFun d := ⟨r.rotationDistance o d.val - 1, by
    have hlt := r.rotationDistance_lt_period d.property.1.symm
    have hpos := r.rotationDistance_pos_of_ne o d.val d.property.1.symm d.property.2
    omega⟩
  invFun i := ⟨(r.rotate ^ (i.val + 1)) o, by
    have hv : ((r.rotate ^ (i.val + 1)) o).vertex = o.vertex :=
      (r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_left.mpr .rfl)
    refine ⟨hv, ?_⟩
    intro heq
    have hi : i.val + 1 < Function.minimalPeriod r.rotate o := by omega
    have hzero := r.rotationDistance_self o
    have hrank := r.rotationDistance_pow o (i.val + 1)
    rw [heq, Nat.mod_eq_of_lt hi] at hrank
    omega⟩
  left_inv d := by
    apply Subtype.ext
    have hpos := r.rotationDistance_pos_of_ne o d.val d.property.1.symm d.property.2
    change (r.rotate ^ (r.rotationDistance o d.val - 1 + 1)) o = d.val
    rw [Nat.sub_add_cancel hpos, r.pow_rotationDistance o d.val d.property.1.symm]
  right_inv i := by
    apply Fin.ext
    change r.rotationDistance o ((r.rotate ^ (i.val + 1)) o) - 1 = i.val
    rw [r.rotationDistance_pow, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The actual tail enumeration follows the original successor powers, rather than
reusing contracted distances that have changed when the selected darts were removed. -/
theorem sourceTailEquiv_symm_val {G : Graph} (r : RotationSystem G) (o : Dart G)
    (i : Fin (Function.minimalPeriod r.rotate o - 1)) :
    ((r.sourceTailEquiv o).symm i).val = (r.rotate ^ (i.val + 1)) o := rfl

/-- The clockwise dart list of the source cycle, starting just after the cut dart. -/
@[expose] noncomputable def sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) :
    List (Dart G) :=
  List.ofFn fun i => ((r.sourceTailEquiv o).symm i).val

/-- The source tail lists each remaining dart once. -/
theorem nodup_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) :
    (r.sourceTail o).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => (r.sourceTailEquiv o).symm.injective (Subtype.ext h))

/-- The source tail contains all other darts of the cut dart's vertex. -/
theorem mem_sourceTail_iff {G : Graph} (r : RotationSystem G) (o d : Dart G) :
    d ∈ r.sourceTail o ↔ d.vertex = o.vertex ∧ d ≠ o := by
  let e := r.sourceTailEquiv o
  rw [sourceTail, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro h
    exact ⟨e ⟨d, h⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- Reading one rooted cycle by successor iteration gives the cut dart followed by the
source tail. The readout can map into another graph's dart coordinates. -/
theorem map_range_eq_cons_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) {α : Type*}
    (read : Dart G → α) :
    ((List.range (Function.minimalPeriod r.rotate o)).map fun i => read (r.rotate^[i] o)) =
      read o :: (r.sourceTail o).map read := by
  let n := Function.minimalPeriod r.rotate o
  have hpos : 0 < n := r.period_pos o
  have hn : n = (n - 1).succ := by omega
  calc
    _ = (List.range (n - 1).succ).map (fun i => read (r.rotate^[i] o)) := by
      exact congrArg (fun k => (List.range k).map fun i => read (r.rotate^[i] o)) hn
    _ = _ := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.iterate_zero_apply, sourceTail, List.ofFn_eq_map, List.map_map,
        sourceTailEquiv_symm_val, ← r.rotate.iterate_eq_pow]
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      rfl

/-- A dart embedding that commutes with the clockwise successors on the chosen
vertex fiber carries its full ordered tail. -/
theorem sourceTail_eq_map_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (o : Dart G)
    (h : ∀ d, d.vertex = o.vertex → e (r.rotate d) = s.rotate (e d)) :
    s.sourceTail (e o) = (r.sourceTail o).map e := by
  have iterates (n : ℕ) : e (r.rotate^[n] o) = s.rotate^[n] (e o) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      apply h
      rw [r.rotate.iterate_eq_pow]
      exact (r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_left.mpr .rfl)
  have hperiod : Function.minimalPeriod s.rotate (e o) = Function.minimalPeriod r.rotate o :=
    Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun k => by
      change s.rotate^[k] (e o) = e o ↔ r.rotate^[k] o = o
      rw [← iterates k, e.injective.eq_iff]
  have hword : ((List.range (Function.minimalPeriod s.rotate (e o))).map
      fun k => id (s.rotate^[k] (e o))) =
      (List.range (Function.minimalPeriod r.rotate o)).map fun k => e (r.rotate^[k] o) := by
    rw [hperiod]
    exact List.map_congr_left fun k _ => (iterates k).symm
  rw [s.map_range_eq_cons_sourceTail (e o) id, r.map_range_eq_cons_sourceTail o e,
    List.map_id] at hword
  exact (List.cons.inj hword).2

/-- Reading a vertex cycle through an injective map gives a repetition-free word
with the same clockwise successor at each dart. -/
theorem formPerm_map_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G)
    {α : Type*} [DecidableEq α] (read : Dart G → α)
    (hinj : Set.InjOn read {d | d.vertex = o.vertex}) :
    (read o :: (r.sourceTail o).map read).Nodup ∧
      ∀ d : Dart G, d.vertex = o.vertex →
        (read o :: (r.sourceTail o).map read).formPerm (read d) = read (r.rotate d) := by
  let period := Function.minimalPeriod r.rotate o
  let orbit := (List.range period).map (fun k => r.rotate^[k] o)
  have horbit : orbit = o :: r.sourceTail o := by
    simpa only [id_eq, List.map_id] using r.map_range_eq_cons_sourceTail o id
  have hmem (d : Dart G) : d ∈ orbit ↔ d.vertex = o.vertex := by
    rw [horbit, List.mem_cons, r.mem_sourceTail_iff]
    exact ⟨fun h => h.elim (congrArg Dart.vertex) And.left,
      fun h => (eq_or_ne d o).elim Or.inl (fun hn => Or.inr ⟨h, hn⟩)⟩
  let readAt (k : ℕ) := read (r.rotate^[k] o)
  let word := (List.range period).map readAt
  have hword : word = read o :: (r.sourceTail o).map read := by
    exact r.map_range_eq_cons_sourceTail o read
  have hn : word.Nodup := by
    have hrooted : (o :: r.sourceTail o).Nodup := List.nodup_cons.mpr
      ⟨fun h => ((r.mem_sourceTail_iff o o).mp h).2 rfl, r.nodup_sourceTail o⟩
    rw [hword, ← List.map_cons, ← horbit]
    exact (horbit.symm ▸ hrooted).map_on fun d hd e he => hinj ((hmem d).mp hd) ((hmem e).mp he)
  rw [← hword]
  refine ⟨hn, fun d hd => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((hmem d).mpr hd)
  have get (j : ℕ) (hj : j < word.length) : word[j] = readAt j := by
    simp only [word, List.getElem_map, List.getElem_range]
  have hi' : i < word.length := by
    simpa only [word, List.length_map, List.length_range] using List.mem_range.mp hi
  change word.formPerm (readAt i) = _
  rw [← get i hi', List.formPerm_apply_getElem word hn i hi', get]
  simp only [word, List.length_map, List.length_range, readAt, period,
    Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

/-- A strict interval based at its rank origin compares the two terminal ranks. -/
theorem mem_rotationInterval_iff_lt_distance (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hac : a.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔ r.rotationDistance a b < r.rotationDistance a c := by
  rw [r.mem_rotationInterval_iff_ranks a a b c rfl hab hac hneab hnebc hneac,
    r.rotationDistance_self]
  have hpos := r.rotationDistance_pos_of_ne a b hab hneab.symm
  omega

/-- Strict literal rotation intervals are cyclic in three distinct incident darts. -/
theorem mem_rotationInterval_cyclic (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hbc : b.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔ c ∈ r.rotationInterval b a := by
  rw [r.mem_rotationInterval_iff_portRank a b c hab hbc hneab hnebc hneac,
    r.mem_rotationInterval_iff_portRank b c a hbc (hab.trans hbc).symm
      hnebc hneac.symm hneab.symm]
  lrat_tauto

/-- Between ordered endpoints in the chosen linear ranks, the inclusive interval starts at
the first endpoint and ends at its first forward visit to the last endpoint. -/
theorem rotationDistance_le_iff_portRank_between (a b d : Dart G)
    (hab : a.vertex = b.vertex) (had : a.vertex = d.vertex)
    (hrank : r.portRank a ≤ r.portRank b) :
    r.rotationDistance a d ≤ r.rotationDistance a b ↔
      r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b := by
  by_cases hda : d = a
  · simp [hda, hrank]
  by_cases hdb : d = b
  · simp [hdb, hrank]
  have hrd : r.portRank d ≠ r.portRank a :=
    fun h => hda (r.portRank_injective d a had.symm h)
  have hrb : r.portRank d ≠ r.portRank b :=
    fun h => hdb (r.portRank_injective d b (had.symm.trans hab) h)
  have hdist : r.rotationDistance a d ≠ r.rotationDistance a b := fun h =>
    hdb ((r.pow_rotationDistance a d had).symm.trans (h ▸ r.pow_rotationDistance a b hab))
  rcases eq_or_ne a b with rfl | he
  · have hpos := r.rotationDistance_pos_of_ne a d had hda
    rw [r.rotationDistance_self]; omega
  have hinterval := (r.mem_rotationInterval_iff_lt_distance a d b had hab
    (Ne.symm hda) hdb he).symm.trans
      (r.mem_rotationInterval_iff_portRank a d b had (had.symm.trans hab) (Ne.symm hda) hdb he)
  omega

/-- A different dart at the same vertex is the successor exactly when its forward interval
contains no third dart. -/
theorem rotate_eq_iff_no_intermediate (a c : Dart G) (hac : a.vertex = c.vertex) (hne : a ≠ c) :
    r.rotate a = c ↔
      ∀ b, b.vertex = a.vertex → b ≠ a → b ≠ c → b ∉ r.rotationInterval a c := by
  have hmove : r.rotate a ≠ a := fun h => hne (((r.sameCycle_iff a c).mpr hac).eq_of_left h)
  have hone : r.rotationDistance a (r.rotate a) = 1 := by
    rw [r.rotationDistance_rotate_of_ne a a rfl hmove, r.rotationDistance_self]
  constructor
  · intro he b hb hba hbc hm
    have hlt := (r.mem_rotationInterval_iff_lt_distance a b c hb.symm hac
      hba.symm hbc hne).mp hm
    have hpos := r.rotationDistance_pos_of_ne a b hb.symm hba
    rw [← he, hone] at hlt
    omega
  · intro hempty
    by_contra hnc
    have hpos := r.rotationDistance_pos_of_ne a c hac hne.symm
    have hlt : 1 < r.rotationDistance a c := by
      apply lt_of_le_of_ne (Nat.succ_le_of_lt hpos)
      intro he
      apply hnc
      simpa only [← he, pow_one] using r.pow_rotationDistance a c hac
    apply hempty (r.rotate a) (r.vertex_rotate a) hmove hnc
    apply (r.mem_rotationInterval_iff_lt_distance a (r.rotate a) c (r.vertex_rotate a).symm
      hac hmove.symm hnc hne).mpr
    simpa only [hone] using hlt

/-- A dart embedding that covers one target vertex fiber and matches its directed
intervals carries the successor there. -/
theorem rotate_eq_of_embedding_incident_intervals {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (a : Dart G)
    (hfiber : ∀ d, d.vertex = a.vertex ↔ (e d).vertex = (e a).vertex)
    (hcover : ∀ d, d.vertex = (e a).vertex → d ∈ Set.range e)
    (horder : ∀ b c : Dart G, a.vertex = b.vertex → b.vertex = c.vertex →
      a ≠ b → b ≠ c → a ≠ c →
      (b ∈ r.rotationInterval a c ↔ e b ∈ s.rotationInterval (e a) (e c))) :
    e (r.rotate a) = s.rotate (e a) := by
  classical
  obtain ⟨b, hb⟩ := hcover (s.rotate (e a)) (s.vertex_rotate (e a))
  have hab : a.vertex = b.vertex :=
    ((hfiber b).mpr ((congrArg Dart.vertex hb).trans (s.vertex_rotate (e a)))).symm
  have hc := r.vertex_rotate a
  have hc' := (hfiber (r.rotate a)).mp hc
  have fixed {K : Graph} (t : RotationSystem K) (x y : Dart K)
      (ht : t.rotate x = x) (hxy : x.vertex = y.vertex) : y = x :=
    (t.pow_rotationDistance x y hxy).symm.trans (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ht _)
  by_cases hr : r.rotate a = a
  · rw [hr, ← hb, fixed r a b hr hab]
  by_cases hs : s.rotate (e a) = e a
  · exact (fixed s (e a) (e (r.rotate a)) hs hc'.symm).trans hs.symm
  have hab' : a ≠ b := fun he => hs (hb.symm.trans (congrArg e he.symm))
  have hrs : r.rotate a = b := by
    apply (r.rotate_eq_iff_no_intermediate a b hab hab').mpr
    intro d hd hda hdb hm
    apply (s.rotate_eq_iff_no_intermediate (e a) (s.rotate (e a))
      (s.vertex_rotate (e a)).symm (Ne.symm hs)).mp rfl (e d) ((hfiber d).mp hd)
      (e.injective.ne hda) (fun he => hdb (e.injective (he.trans hb.symm)))
    rw [← hb]
    exact (horder d b hd.symm (hd.trans hab) hda.symm hdb hab').mp hm
  exact (congrArg e hrs).trans hb

/-- A dart equivalence matching one vertex fiber and its directed intervals
carries the successor on that fiber. -/
theorem rotate_eq_of_equiv_incident_intervals {H : Graph} (s : RotationSystem H)
    (e : Dart G ≃ Dart H) (a : Dart G)
    (hfiber : ∀ d, d.vertex = a.vertex ↔ (e d).vertex = (e a).vertex)
    (horder : ∀ b c : Dart G, a.vertex = b.vertex → b.vertex = c.vertex →
      a ≠ b → b ≠ c → a ≠ c →
        (b ∈ r.rotationInterval a c ↔ e b ∈ s.rotationInterval (e a) (e c))) :
    e (r.rotate a) = s.rotate (e a) :=
  r.rotate_eq_of_embedding_incident_intervals s e.toEmbedding a hfiber
    (fun d _ => e.surjective d) horder

end Cslib.Complexity.Graph.RotationSystem
